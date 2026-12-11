#![no_std]
#![no_main]

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;

const ABI_EVENT_USER_REQUEST: u8 = 0x01;
const ABI_ACTION_REPLY: u8 = 0x01;

struct BumpAlloc {
    heap: UnsafeCell<[u8; 65536]>,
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
        if end > 65536 {
            return core::ptr::null_mut();
        }
        *pos = end;
        unsafe { heap.add(aligned) }
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: BumpAlloc = BumpAlloc {
    heap: UnsafeCell::new([0u8; 65536]),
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

static mut OUT_BUF: [u8; 512] = [0u8; 512];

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
    let (slice, out_ptr_raw, out) = unsafe {
        let s = core::slice::from_raw_parts(ptr as *const u8, len as usize);
        let p = core::ptr::addr_of_mut!(OUT_BUF);
        (s, p, &mut *p)
    };
    if slice[0] != ABI_EVENT_USER_REQUEST {
        return 0;
    }

    out[0] = ABI_ACTION_REPLY;
    let input = &slice[1..];
    let prefix = b"hello ";
    let body_len = if input.is_empty() {
        let msg = b"hello world";
        out[1..1 + msg.len()].copy_from_slice(msg);
        msg.len()
    } else {
        let n = input.len().min(out.len() - 1 - prefix.len());
        out[1..1 + prefix.len()].copy_from_slice(prefix);
        out[1 + prefix.len()..1 + prefix.len() + n].copy_from_slice(&input[..n]);
        prefix.len() + n
    };

    ((out_ptr_raw as u64) << 32) | ((1 + body_len) as u64)
}

#[no_mangle]
pub extern "C" fn virtuoso_dealloc(_ptr: u32, _len: u32) {}
