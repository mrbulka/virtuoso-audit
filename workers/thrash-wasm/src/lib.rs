#![no_std]
#![no_main]

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

const ABI_EVENT_USER_REQUEST: u8 = 0x01;
const ABI_EVENT_RESUME: u8 = 0x03;

const ABI_ACTION_REPLY: u8 = 0x01;
const ABI_ACTION_YIELDED: u8 = 0x05;

const ARENA_LEN: usize = 2 * 1024 * 1024;
const STRIDE: usize = 256;

struct BumpAlloc {
    heap: UnsafeCell<[u8; 16384]>,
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
        if end > 16384 {
            return core::ptr::null_mut();
        }
        *pos = end;
        unsafe { heap.add(aligned) }
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: BumpAlloc = BumpAlloc {
    heap: UnsafeCell::new([0u8; 16384]),
    pos: UnsafeCell::new(0),
};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

static mut ARENA: [u8; ARENA_LEN] = [0u8; ARENA_LEN];
static mut OUT_BUF: [u8; 16] = [0u8; 16];
static mut ROUNDS_LEFT: u8 = 0;
static mut YIELDS_LEFT: u8 = 0;
static mut CHECKSUM: u64 = 0;

fn sweep_once(seed: u64) -> u64 {
    let base = core::ptr::addr_of_mut!(ARENA) as *mut u8;
    let mut acc = seed;
    let mut i = 0usize;
    while i < ARENA_LEN {
        unsafe {
            let v = (*base.add(i)).wrapping_add((acc & 0xFF) as u8).wrapping_add(1);
            *base.add(i) = v;
            acc = acc.wrapping_mul(6364136223846793005).wrapping_add(v as u64);
        }
        i += STRIDE;
    }
    acc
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

#[no_mangle]
pub extern "C" fn virtuoso_react(ptr: u32, len: u32) -> u64 {
    if len == 0 || ptr == 0 {
        return 0;
    }
    let in_ptr = ptr as *const u8;
    let first = unsafe { *in_ptr };
    let out_ptr = core::ptr::addr_of_mut!(OUT_BUF) as *mut u8;
    let out_addr = out_ptr as u32;

    if first == ABI_EVENT_USER_REQUEST {
        let rounds = if len >= 2 { unsafe { *in_ptr.add(1) } } else { 1 };
        let yields = if len >= 3 { unsafe { *in_ptr.add(2) } } else { 0 };
        unsafe {
            ROUNDS_LEFT = rounds;
            YIELDS_LEFT = yields;
            CHECKSUM = 0x9E37_79B9_7F4A_7C15;
        }
    } else if first != ABI_EVENT_RESUME {
        return 0;
    }

    let rounds = unsafe { ROUNDS_LEFT };
    if rounds > 0 {
        let c = sweep_once(unsafe { CHECKSUM });
        unsafe {
            CHECKSUM = c;
            ROUNDS_LEFT = rounds - 1;
        }
    }

    let rem_r = unsafe { ROUNDS_LEFT };
    let rem_y = unsafe { YIELDS_LEFT };
    if rem_r > 0 || rem_y > 0 {
        if rem_y > 0 {
            unsafe { YIELDS_LEFT = rem_y - 1; }
        }
        unsafe { *out_ptr = ABI_ACTION_YIELDED; }
        return ((out_addr as u64) << 32) | 1u64;
    }

    let final_sum = unsafe { CHECKSUM }.to_le_bytes();
    unsafe {
        *out_ptr = ABI_ACTION_REPLY;
        let mut i = 0usize;
        while i < 8 {
            *out_ptr.add(1 + i) = final_sum[i];
            i += 1;
        }
    }
    ((out_addr as u64) << 32) | 9u64
}

#[no_mangle]
pub extern "C" fn virtuoso_dealloc(_ptr: u32, _len: u32) {
    unsafe { *ALLOC.pos.get() = 0; }
}
