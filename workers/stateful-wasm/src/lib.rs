#![no_std]
#![no_main]

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

const ABI_EVENT_USER_REQUEST: u8 = 0x01;
const ABI_EVENT_STATE_RESULT: u8 = 0x02;
const ABI_EVENT_RESUME: u8 = 0x03;

const ABI_ACTION_REPLY: u8 = 0x01;
const ABI_ACTION_DONE: u8 = 0x02;
const ABI_ACTION_GET_STATE: u8 = 0x03;
const ABI_ACTION_PUT_STATE: u8 = 0x04;
const ABI_ACTION_YIELDED: u8 = 0x05;

struct BumpAlloc {
    heap: UnsafeCell<[u8; 262144]>,
    pos: UnsafeCell<usize>,
}

unsafe impl Sync for BumpAlloc {}

unsafe impl GlobalAlloc for BumpAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let pos = unsafe { &mut *self.pos.get() };
        let heap = unsafe { (*self.heap.get()).as_mut_ptr() };
        let align = layout.align();
        let Some(aligned) = pos.checked_add(align - 1).map(|v| v & !(align - 1)) else {
            return core::ptr::null_mut();
        };
        let Some(end) = aligned.checked_add(layout.size()) else {
            return core::ptr::null_mut();
        };
        if end > 262144 {
            return core::ptr::null_mut();
        }
        *pos = end;
        unsafe { heap.add(aligned) }
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: BumpAlloc = BumpAlloc {
    heap: UnsafeCell::new([0u8; 262144]),
    pos: UnsafeCell::new(0),
};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[no_mangle]
pub extern "C" fn virtuoso_abi_version() -> u32 {
    1
}

#[no_mangle]
pub extern "C" fn virtuoso_init() -> i32 {
    0
}

#[no_mangle]
pub extern "C" fn virtuoso_alloc(len: u32) -> u32 {
    let Ok(layout) = Layout::from_size_align(len as usize, 1) else {
        return 0;
    };
    unsafe { ALLOC.alloc(layout) as u32 }
}

static mut OUT_BUF: [u8; 70000] = [0u8; 70000];
static mut PHASE: u8 = 0;
static mut PENDING_VAL: u64 = 0;
static mut YIELDS_LEFT: u8 = 0;

#[no_mangle]
pub extern "C" fn virtuoso_react(ptr: u32, len: u32) -> u64 {
    if len == 0 || ptr == 0 {
        return 0;
    }
    let slice = unsafe { core::slice::from_raw_parts(ptr as *const u8, len as usize) };
    let out_ptr = core::ptr::addr_of_mut!(OUT_BUF) as u32;
    let phase = unsafe { PHASE };

    match phase {
        0 => {
            if slice[0] != ABI_EVENT_USER_REQUEST {
                return 0;
            }
            let op = if len >= 2 { slice[1] } else { 1 };
            match op {
                0xFD => {
                    unsafe { OUT_BUF[0] = ABI_ACTION_DONE; }
                    (out_ptr as u64) << 32 | 1u64
                }
                0xFE => {
                    unsafe { OUT_BUF[0] = ABI_ACTION_PUT_STATE; }
                    (out_ptr as u64) << 32 | 66001u64
                }
                0xFF => {
                    let count = if len >= 3 { slice[2] } else { 2 };
                    unsafe {
                        YIELDS_LEFT = count;
                        PHASE = 3;
                        OUT_BUF[0] = ABI_ACTION_YIELDED;
                    }
                    (out_ptr as u64) << 32 | 1u64
                }
                inc => {
                    unsafe {
                        PENDING_VAL = inc as u64;
                        PHASE = 1;
                        OUT_BUF[0] = ABI_ACTION_GET_STATE;
                    }
                    (out_ptr as u64) << 32 | 1u64
                }
            }
        }
        1 => {
            if slice[0] != ABI_EVENT_STATE_RESULT {
                return 0;
            }
            let stored = if len >= 9 {
                let mut b = [0u8; 8];
                b.copy_from_slice(&slice[1..9]);
                u64::from_le_bytes(b)
            } else {
                0u64
            };
            let new_val = stored.wrapping_add(unsafe { PENDING_VAL });
            let new_bytes = new_val.to_le_bytes();
            unsafe {
                OUT_BUF[0] = ABI_ACTION_PUT_STATE;
                OUT_BUF[1..9].copy_from_slice(&new_bytes);
                PHASE = 2;
                PENDING_VAL = new_val;
            }
            (out_ptr as u64) << 32 | 9u64
        }
        2 => {
            if slice[0] != ABI_EVENT_STATE_RESULT {
                return 0;
            }
            let val_bytes = unsafe { PENDING_VAL }.to_le_bytes();
            unsafe {
                OUT_BUF[0] = ABI_ACTION_REPLY;
                OUT_BUF[1..9].copy_from_slice(&val_bytes);
                PHASE = 0;
            }
            (out_ptr as u64) << 32 | 9u64
        }
        _ => {
            if slice[0] != ABI_EVENT_RESUME {
                return 0;
            }
            let rem = unsafe { YIELDS_LEFT };
            if rem > 1 {
                unsafe {
                    YIELDS_LEFT = rem - 1;
                    OUT_BUF[0] = ABI_ACTION_YIELDED;
                }
                (out_ptr as u64) << 32 | 1u64
            } else {
                unsafe {
                    PHASE = 0;
                    OUT_BUF[0] = ABI_ACTION_REPLY;
                    OUT_BUF[1..9].copy_from_slice(&0xCAFEu64.to_le_bytes());
                }
                (out_ptr as u64) << 32 | 9u64
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn virtuoso_dealloc(_ptr: u32, _len: u32) {
    unsafe { *ALLOC.pos.get() = 0; }
}
