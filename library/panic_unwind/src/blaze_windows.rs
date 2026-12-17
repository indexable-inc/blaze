//! Blaze Windows ARM64 raises a private, noncontinuable SEH exception. Each
//! cleanup can unwind the throwing frame, so the payload must outlive it.

use alloc::boxed::Box;
use alloc::panicking::PanicPayload;
use core::any::Any;

// Keep this prefix and code in sync with std's SEH personality and the ARM64
// lowering of Resume. Each raise passes the very same two words to Windows.
const RUST_PANIC: u32 = 0xe042_4c5a;
const NONCONTINUABLE: u32 = 1;

#[repr(C)]
struct Exception {
    arguments: [usize; 2],
    payload: Box<dyn Any + Send>,
}

unsafe extern "Rust" {
    #[rustc_std_internal_symbol]
    safe fn __blaze_seh_cookie_v1() -> usize;
}

#[link(name = "kernel32.dll", kind = "raw-dylib", modifiers = "+verbatim")]
unsafe extern "system-unwind" {
    fn RaiseException(code: u32, flags: u32, count: u32, arguments: *const usize);
}

pub(crate) fn panic(data: &mut dyn PanicPayload) -> u32 {
    let exception = Box::into_raw(Box::new(Exception {
        arguments: [__blaze_seh_cookie_v1(), 0],
        payload: data.take_box(),
    }));
    // SAFETY: this allocation is exclusively ours. Windows copies the two
    // arguments. Landing pads borrow the original allocation until the catch
    // takes ownership via cleanup. No Rust destructor owns it in the meantime.
    unsafe {
        (*exception).arguments[1] = exception as usize;
        RaiseException(RUST_PANIC, NONCONTINUABLE, 2, exception.cast());
    }
    core::intrinsics::abort_immediate()
}

pub(crate) unsafe fn cleanup(payload: *mut u8) -> Box<dyn Any + Send> {
    let exception = payload.cast::<Exception>();
    // SAFETY: only the matching personality transfers an exception to a catch.
    // Validate its prefix before taking the one owning reference back.
    unsafe {
        if exception.is_null()
            || (*exception).arguments[0] != __blaze_seh_cookie_v1()
            || (*exception).arguments[1] != payload as usize
        {
            super::__rust_foreign_exception();
        }
        let exception = Box::from_raw(exception);
        exception.payload
    }
}
