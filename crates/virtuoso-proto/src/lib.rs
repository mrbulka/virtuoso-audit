pub const MAX_FRAME: usize = 8 * 1024 * 1024 + 64;

pub const TAG_LOAD_WASM: u8 = 0x01;
pub const TAG_STEP: u8 = 0x02;
pub const TAG_READY: u8 = 0x10;
pub const TAG_REPLY: u8 = 0x11;
pub const TAG_FAULT: u8 = 0x12;
pub const TAG_RESUME: u8 = 0x13;
pub const TAG_STATE_RESULT: u8 = 0x14;
pub const TAG_STEP_S2: u8 = 0x15;
pub const TAG_REPLY_S2: u8 = 0x16;
pub const TAG_YIELDED: u8 = 0x20;
pub const TAG_GET_STATE: u8 = 0x21;
pub const TAG_PUT_STATE: u8 = 0x22;
pub const TAG_DONE: u8 = 0x23;
pub const TAG_INFER: u8 = 0x24;
pub const TAG_INFER_RESULT: u8 = 0x17;

pub const ABI_EVENT_USER_REQUEST: u8 = 0x01;
pub const ABI_EVENT_STATE_RESULT: u8 = 0x02;
pub const ABI_EVENT_RESUME: u8 = 0x03;

pub const ABI_ACTION_REPLY: u8 = 0x01;
pub const ABI_ACTION_DONE: u8 = 0x02;
pub const ABI_ACTION_GET_STATE: u8 = 0x03;
pub const ABI_ACTION_PUT_STATE: u8 = 0x04;
pub const ABI_ACTION_YIELDED: u8 = 0x05;
pub const ABI_ACTION_INFER: u8 = 0x06;

pub const ABI_EVENT_INFER_RESULT: u8 = 0x04;

pub const FAULT_INVALID_MODULE: u8 = 1;
pub const FAULT_INIT_FAILED: u8 = 2;
pub const FAULT_EXEC_TRAP: u8 = 3;
pub const FAULT_BAD_OUTPUT: u8 = 4;

pub const MSG_GET_QUOTE: u8 = 0x01;
pub const MSG_QUOTE_RESP: u8 = 0x02;
pub const MSG_LOAD_WORKER: u8 = 0x03;
pub const MSG_WORKER_READY: u8 = 0x04;
pub const MSG_REQUEST: u8 = 0x05;
pub const MSG_REPLY: u8 = 0x06;
pub const MSG_ERROR: u8 = 0xFF;

pub const MSG_DEPLOY_WORKER: u8 = 0x10;
pub const MSG_WORKER_DEPLOYED: u8 = 0x11;
pub const MSG_OPEN_SESSION: u8 = 0x12;
pub const MSG_OPEN_ACK: u8 = 0x13;
pub const MSG_OPEN_FAILED: u8 = 0x14;
pub const MSG_SESSION_REQUEST: u8 = 0x15;
pub const MSG_BUSY: u8 = 0x16;
pub const MSG_DONE: u8 = 0x17;
pub const MSG_CLOSE_SESSION: u8 = 0x18;
pub const MSG_CLOSED: u8 = 0x19;
pub const MSG_GET_QUOTE_S3: u8 = 0x1A;
pub const MSG_QUOTE_S3_RESP: u8 = 0x1B;
pub const MSG_E2E_INIT: u8 = 0x20;
pub const MSG_E2E_ACK: u8 = 0x21;
pub const MSG_E2E_FRAME: u8 = 0x22;
pub const MSG_DEPLOY_SEALED: u8 = 0x23;
pub const MSG_OPEN_VOUCHER: u8 = 0x24;

pub fn write_frame(w: &mut impl std::io::Write, tag: u8, payload: &[u8]) -> std::io::Result<()> {
    let total = 1usize
        .checked_add(payload.len())
        .filter(|&n| n <= MAX_FRAME)
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "frame too large"))?;
    w.write_all(&(total as u32).to_le_bytes())?;
    w.write_all(&[tag])?;
    w.write_all(payload)
}

pub fn read_frame(r: &mut impl std::io::Read) -> std::io::Result<(u8, Vec<u8>)> {
    let mut hdr = [0u8; 4];
    r.read_exact(&mut hdr)?;
    let total = u32::from_le_bytes(hdr) as usize;
    if total == 0 || total > MAX_FRAME {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "frame size"));
    }
    let mut buf = vec![0u8; total];
    r.read_exact(&mut buf)?;
    Ok((buf[0], buf[1..].to_vec()))
}

pub fn encode_step(fuel: u64, event_bytes: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(8 + event_bytes.len());
    v.extend_from_slice(&fuel.to_le_bytes());
    v.extend_from_slice(event_bytes);
    v
}

pub fn decode_step(payload: &[u8]) -> Option<(u64, &[u8])> {
    if payload.len() < 8 {
        return None;
    }
    let fuel = u64::from_le_bytes(payload[..8].try_into().ok()?);
    Some((fuel, &payload[8..]))
}

pub fn encode_user_request(input: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(1 + input.len());
    v.push(ABI_EVENT_USER_REQUEST);
    v.extend_from_slice(input);
    v
}

pub fn encode_u64_payload(val: u64, data: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(8 + data.len());
    v.extend_from_slice(&val.to_le_bytes());
    v.extend_from_slice(data);
    v
}

pub fn decode_u64_payload(payload: &[u8]) -> Option<(u64, &[u8])> {
    if payload.len() < 8 {
        return None;
    }
    let val = u64::from_le_bytes(payload[..8].try_into().ok()?);
    Some((val, &payload[8..]))
}

pub fn decode_u64(payload: &[u8]) -> Option<u64> {
    if payload.len() < 8 {
        return None;
    }
    Some(u64::from_le_bytes(payload[..8].try_into().ok()?))
}

pub fn encode_infer_tag(fuel_used: u64, endpoint_id: u32, model_id: u32, max_tokens: u64, prompt: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(8 + 2 + 2 + 8 + prompt.len());
    v.extend_from_slice(&fuel_used.to_le_bytes());
    v.extend_from_slice(&(endpoint_id as u16).to_le_bytes());
    v.extend_from_slice(&(model_id as u16).to_le_bytes());
    v.extend_from_slice(&max_tokens.to_le_bytes());
    v.extend_from_slice(prompt);
    v
}

pub fn decode_infer_tag(payload: &[u8]) -> Option<(u64, u32, u32, u64, &[u8])> {
    if payload.len() < 20 {
        return None;
    }
    let fuel_used = u64::from_le_bytes(payload[..8].try_into().ok()?);
    let endpoint_id = u16::from_le_bytes(payload[8..10].try_into().ok()?) as u32;
    let model_id = u16::from_le_bytes(payload[10..12].try_into().ok()?) as u32;
    let max_tokens = u64::from_le_bytes(payload[12..20].try_into().ok()?);
    Some((fuel_used, endpoint_id, model_id, max_tokens, &payload[20..]))
}

pub fn encode_infer_result_tag(next_fuel: u64, ok: bool, response: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(9 + response.len());
    v.extend_from_slice(&next_fuel.to_le_bytes());
    v.push(ok as u8);
    v.extend_from_slice(response);
    v
}

pub fn decode_infer_result_tag(payload: &[u8]) -> Option<(u64, bool, &[u8])> {
    if payload.len() < 9 {
        return None;
    }
    let next_fuel = u64::from_le_bytes(payload[..8].try_into().ok()?);
    let ok = payload[8] != 0;
    Some((next_fuel, ok, &payload[9..]))
}

pub fn encode_abi_infer(endpoint_id: u16, model_id: u16, max_tokens: u32, prompt: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(1 + 2 + 2 + 4 + prompt.len());
    v.push(ABI_ACTION_INFER);
    v.extend_from_slice(&endpoint_id.to_le_bytes());
    v.extend_from_slice(&model_id.to_le_bytes());
    v.extend_from_slice(&max_tokens.to_le_bytes());
    v.extend_from_slice(prompt);
    v
}

pub fn decode_abi_infer(action: &[u8]) -> Option<(u32, u32, u64, &[u8])> {
    if action.len() < 8 {
        return None;
    }
    let endpoint_id = u16::from_le_bytes(action[0..2].try_into().ok()?) as u32;
    let model_id = u16::from_le_bytes(action[2..4].try_into().ok()?) as u32;
    let max_tokens = u32::from_le_bytes(action[4..8].try_into().ok()?) as u64;
    Some((endpoint_id, model_id, max_tokens, &action[8..]))
}
