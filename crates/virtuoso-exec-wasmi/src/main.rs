use std::os::unix::io::FromRawFd;
use virtuoso_proto as proto;
use wasmi::{Config, Engine, Linker, Memory, Module, Store, StoreLimits, StoreLimitsBuilder};
use zeroize::Zeroize;

const FD_READ: i32 = 3;
const FD_WRITE: i32 = 4;

const INIT_FUEL: u64 = 10_000_000;
const MAX_MEMORY_PAGES: usize = 256;
const MAX_TABLE_ELEMENTS: u32 = 10_000;
const MAX_ACTION_SIZE: usize = 1024 * 1024;

type ReactFn = wasmi::TypedFunc<(u32, u32), u64>;
type AllocFn = wasmi::TypedFunc<u32, u32>;
type DeallocFn = wasmi::TypedFunc<(u32, u32), ()>;

struct WasmCtx {
    store: Store<StoreLimits>,
    mem: Memory,
    alloc: AllocFn,
    react: ReactFn,
    dealloc: DeallocFn,
}

fn main() {
    virtuoso_exec_wasmi::stage2_confine();
    let mut reader = unsafe { std::fs::File::from_raw_fd(FD_READ) };
    let mut writer = unsafe { std::fs::File::from_raw_fd(FD_WRITE) };
    if let Err(code) = run(&mut reader, &mut writer) {
        let _ = proto::write_frame(&mut writer, proto::TAG_FAULT, &[code]);
        let _ = std::io::Write::flush(&mut writer);
        std::process::exit(1);
    }
}

fn run(reader: &mut std::fs::File, writer: &mut std::fs::File) -> Result<(), u8> {
    let (tag, mut wasm_bytes) = proto::read_frame(reader).map_err(|_| proto::FAULT_INVALID_MODULE)?;
    if tag != proto::TAG_LOAD_WASM {
        wasm_bytes.zeroize();
        return Err(proto::FAULT_INVALID_MODULE);
    }

    let mut cfg = Config::default();
    cfg.consume_fuel(true);
    cfg.wasm_bulk_memory(true);
    cfg.wasm_reference_types(false);
    let engine = Engine::new(&cfg);

    let module_res = Module::new(&engine, &wasm_bytes[..]);
    wasm_bytes.zeroize();
    drop(wasm_bytes);
    let module = module_res.map_err(|_| proto::FAULT_INVALID_MODULE)?;
    validate_module(&module)?;

    let limits = StoreLimitsBuilder::new()
        .memory_size(MAX_MEMORY_PAGES * 65536)
        .table_elements(MAX_TABLE_ELEMENTS)
        .memories(1)
        .tables(1)
        .instances(1)
        .trap_on_grow_failure(true)
        .build();

    let mut store: Store<StoreLimits> = Store::new(&engine, limits);
    store.limiter(|s| s);
    store.set_fuel(INIT_FUEL).map_err(|_| proto::FAULT_INIT_FAILED)?;

    let linker: Linker<StoreLimits> = Linker::new(&engine);
    let instance = linker
        .instantiate(&mut store, &module)
        .map_err(|_| proto::FAULT_INVALID_MODULE)?
        .ensure_no_start(&mut store)
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;

    let abi_fn = instance.get_typed_func::<(), u32>(&store, "virtuoso_abi_version")
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;
    let init_fn = instance.get_typed_func::<(), i32>(&store, "virtuoso_init")
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;
    let alloc: AllocFn = instance.get_typed_func::<u32, u32>(&store, "virtuoso_alloc")
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;
    let react: ReactFn = instance.get_typed_func::<(u32, u32), u64>(&store, "virtuoso_react")
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;
    let dealloc: DeallocFn = instance.get_typed_func::<(u32, u32), ()>(&store, "virtuoso_dealloc")
        .map_err(|_| proto::FAULT_INVALID_MODULE)?;
    let mem = instance.get_memory(&store, "memory").ok_or(proto::FAULT_INVALID_MODULE)?;

    if abi_fn.call(&mut store, ()).map_err(|_| proto::FAULT_INIT_FAILED)? != 1 {
        return Err(proto::FAULT_INVALID_MODULE);
    }
    if init_fn.call(&mut store, ()).map_err(|_| proto::FAULT_INIT_FAILED)? != 0 {
        return Err(proto::FAULT_INIT_FAILED);
    }

    let init_fuel_used = INIT_FUEL.saturating_sub(store.get_fuel().unwrap_or(0));
    proto::write_frame(writer, proto::TAG_READY, &init_fuel_used.to_le_bytes())
        .map_err(|_| proto::FAULT_INIT_FAILED)?;
    std::io::Write::flush(writer).map_err(|_| proto::FAULT_INIT_FAILED)?;

    let mut ctx = WasmCtx { store, mem, alloc, react, dealloc };

    loop {
        let (step_tag, mut step_payload) = match proto::read_frame(reader) {
            Ok(frame) => frame,
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(_) => return Err(proto::FAULT_EXEC_TRAP),
        };
        let stage2 = match step_tag {
            proto::TAG_STEP => false,
            proto::TAG_STEP_S2 => true,
            _ => {
                step_payload.zeroize();
                return Err(proto::FAULT_EXEC_TRAP);
            }
        };
        let (fuel, event_slice) = proto::decode_step(&step_payload).ok_or(proto::FAULT_EXEC_TRAP)?;
        let initial_event = event_slice.to_vec();
        step_payload.zeroize();
        run_turn(reader, writer, &mut ctx, fuel, initial_event, stage2)?;
    }
}

fn invoke_react(ctx: &mut WasmCtx, fuel: u64, mut event: Vec<u8>) -> Result<(Vec<u8>, u64), u8> {
    let event_len = u32::try_from(event.len()).map_err(|_| proto::FAULT_EXEC_TRAP)?;
    ctx.store.set_fuel(fuel).map_err(|_| proto::FAULT_EXEC_TRAP)?;

    let guest_ptr = ctx.alloc.call(&mut ctx.store, event_len).map_err(|_| proto::FAULT_EXEC_TRAP)?;
    if event_len > 0 && guest_ptr == 0 {
        event.zeroize();
        return Err(proto::FAULT_EXEC_TRAP);
    }
    ctx.mem.write(&mut ctx.store, guest_ptr as usize, &event).map_err(|_| proto::FAULT_EXEC_TRAP)?;
    event.zeroize();

    let packed = ctx.react.call(&mut ctx.store, (guest_ptr, event_len)).map_err(|_| proto::FAULT_EXEC_TRAP)?;
    ctx.dealloc.call(&mut ctx.store, (guest_ptr, event_len)).map_err(|_| proto::FAULT_EXEC_TRAP)?;

    let fuel_used = fuel.saturating_sub(ctx.store.get_fuel().unwrap_or(0));

    let out_ptr = (packed >> 32) as usize;
    let out_len = (packed & 0xFFFF_FFFF) as usize;
    let mem_size = ctx.mem.data_size(&ctx.store);
    if out_len == 0
        || out_len > MAX_ACTION_SIZE
        || out_ptr.checked_add(out_len).is_none_or(|end| end > mem_size)
    {
        return Err(proto::FAULT_BAD_OUTPUT);
    }

    let mut action = vec![0u8; out_len];
    ctx.mem.read(&ctx.store, out_ptr, &mut action).map_err(|_| proto::FAULT_BAD_OUTPUT)?;
    Ok((action, fuel_used))
}

fn send_frame(writer: &mut std::fs::File, tag: u8, payload: &[u8]) -> Result<(), u8> {
    proto::write_frame(writer, tag, payload)
        .and_then(|_| std::io::Write::flush(writer))
        .map_err(|_| proto::FAULT_EXEC_TRAP)
}

fn run_turn(
    reader: &mut std::fs::File,
    writer: &mut std::fs::File,
    ctx: &mut WasmCtx,
    mut fuel: u64,
    mut event: Vec<u8>,
    stage2: bool,
) -> Result<(), u8> {
    loop {
        let (mut action, fuel_used) = invoke_react(ctx, fuel, event)?;
        let kind = action.first().copied().ok_or(proto::FAULT_BAD_OUTPUT)?;
        match kind {
            proto::ABI_ACTION_REPLY => {
                let res = if stage2 {
                    let payload = proto::encode_u64_payload(fuel_used, &action[1..]);
                    send_frame(writer, proto::TAG_REPLY_S2, &payload)
                } else {
                    send_frame(writer, proto::TAG_REPLY, &action[1..])
                };
                action.zeroize();
                return res;
            }
            proto::ABI_ACTION_DONE if stage2 => {
                action.zeroize();
                return send_frame(writer, proto::TAG_DONE, &fuel_used.to_le_bytes());
            }
            proto::ABI_ACTION_YIELDED if stage2 => {
                action.zeroize();
                send_frame(writer, proto::TAG_YIELDED, &fuel_used.to_le_bytes())?;
                let (rtag, rpayload) = proto::read_frame(reader).map_err(|_| proto::FAULT_EXEC_TRAP)?;
                if rtag != proto::TAG_RESUME {
                    return Err(proto::FAULT_EXEC_TRAP);
                }
                fuel = proto::decode_u64(&rpayload).ok_or(proto::FAULT_EXEC_TRAP)?;
                event = vec![proto::ABI_EVENT_RESUME];
            }
            proto::ABI_ACTION_GET_STATE if stage2 => {
                action.zeroize();
                send_frame(writer, proto::TAG_GET_STATE, &fuel_used.to_le_bytes())?;
                let (rtag, mut rpayload) = proto::read_frame(reader).map_err(|_| proto::FAULT_EXEC_TRAP)?;
                if rtag != proto::TAG_STATE_RESULT {
                    rpayload.zeroize();
                    return Err(proto::FAULT_EXEC_TRAP);
                }
                let (next_fuel, state_slice) = proto::decode_u64_payload(&rpayload).ok_or(proto::FAULT_EXEC_TRAP)?;
                fuel = next_fuel;
                event = Vec::with_capacity(1 + state_slice.len());
                event.push(proto::ABI_EVENT_STATE_RESULT);
                event.extend_from_slice(state_slice);
                rpayload.zeroize();
            }
            proto::ABI_ACTION_PUT_STATE if stage2 => {
                let payload = proto::encode_u64_payload(fuel_used, &action[1..]);
                action.zeroize();
                send_frame(writer, proto::TAG_PUT_STATE, &payload)?;
                let (rtag, rpayload) = proto::read_frame(reader).map_err(|_| proto::FAULT_EXEC_TRAP)?;
                if rtag != proto::TAG_RESUME {
                    return Err(proto::FAULT_EXEC_TRAP);
                }
                fuel = proto::decode_u64(&rpayload).ok_or(proto::FAULT_EXEC_TRAP)?;
                event = vec![proto::ABI_EVENT_STATE_RESULT];
            }
            proto::ABI_ACTION_INFER if stage2 => {
                let Some((endpoint_id, model_id, max_tokens, prompt)) = proto::decode_abi_infer(&action[1..]) else {
                    action.zeroize();
                    return Err(proto::FAULT_BAD_OUTPUT);
                };
                let infer_payload = proto::encode_infer_tag(fuel_used, endpoint_id, model_id, max_tokens, prompt);
                action.zeroize();
                send_frame(writer, proto::TAG_INFER, &infer_payload)?;
                let (rtag, mut rpayload) = proto::read_frame(reader).map_err(|_| proto::FAULT_EXEC_TRAP)?;
                if rtag != proto::TAG_INFER_RESULT {
                    rpayload.zeroize();
                    return Err(proto::FAULT_EXEC_TRAP);
                }
                let (next_fuel, ok, response) = proto::decode_infer_result_tag(&rpayload).ok_or(proto::FAULT_EXEC_TRAP)?;
                fuel = next_fuel;
                event = Vec::with_capacity(2 + response.len());
                event.push(proto::ABI_EVENT_INFER_RESULT);
                event.push(ok as u8);
                event.extend_from_slice(response);
                rpayload.zeroize();
            }
            _ => {
                action.zeroize();
                return Err(proto::FAULT_BAD_OUTPUT);
            }
        }
    }
}

fn validate_module(module: &Module) -> Result<(), u8> {
    if module.imports().count() != 0 {
        return Err(proto::FAULT_INVALID_MODULE);
    }
    let mem_count = module
        .exports()
        .filter(|e| matches!(e.ty(), wasmi::ExternType::Memory(_)))
        .count();
    if mem_count != 1 {
        return Err(proto::FAULT_INVALID_MODULE);
    }
    Ok(())
}
