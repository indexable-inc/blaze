//! Build as a standalone Windows ARM64 executable with panic = "unwind".
//! Normal execution must exit 0 and print "windows unwind ok".
//! Run --abort and --abort-ffi as separate child processes. Each must reach
//! its stderr marker and terminate abnormally, without printing "failed".

use std::panic;
use std::sync::atomic::{AtomicUsize, Ordering};

static TRACE: AtomicUsize = AtomicUsize::new(0);
static HOOKS: AtomicUsize = AtomicUsize::new(0);

fn fail(code: i32) -> ! {
    eprintln!("windows unwind failed {code}");
    std::process::exit(code)
}

// Only the main thread touches this trace. Recording a drop must never panic.
fn record(digit: usize) {
    let trace = TRACE.load(Ordering::SeqCst);
    TRACE.store(trace.wrapping_mul(10).wrapping_add(digit), Ordering::SeqCst);
}

struct Guard(usize);

impl Drop for Guard {
    fn drop(&mut self) {
        record(self.0);
    }
}

struct Payload(u32);

impl Drop for Payload {
    fn drop(&mut self) {
        record(5);
    }
}

#[inline(never)]
fn nested(depth: usize) {
    let _guard = Guard(depth + 1);
    if depth == 0 {
        panic::panic_any(Payload(0xface_cafe));
    }
    nested(depth - 1);
}

// A frame with no cleanup between the protected frames and the catch.
#[inline(never)]
extern "system-unwind" fn relay(depth: usize) {
    nested(depth);
    fail(10)
}

#[inline(never)]
fn rethrow() {
    let _guard = Guard(4);
    let Err(payload) = panic::catch_unwind(|| relay(2)) else { fail(11) };
    if TRACE.load(Ordering::SeqCst) != 123 {
        fail(12);
    }
    let Some(value) = payload.downcast_ref::<Payload>() else { fail(13) };
    if value.0 != 0xface_cafe {
        fail(14);
    }
    panic::resume_unwind(payload)
}

struct PanicOnDrop;

impl Drop for PanicOnDrop {
    fn drop(&mut self) {
        eprintln!("windows unwind entering second panic");
        panic!("panic during cleanup");
    }
}

#[inline(never)]
extern "system" fn nounwind() {
    eprintln!("windows unwind entering nounwind panic");
    panic!("panic across a non-unwinding ABI");
}

fn main() {
    if !cfg!(panic = "unwind") {
        fail(1);
    }
    panic::set_hook(Box::new(|_| {
        HOOKS.fetch_add(1, Ordering::SeqCst);
    }));
    match std::env::args().nth(1).as_deref() {
        Some("--abort") => {
            let _result = panic::catch_unwind(|| -> () {
                let _guard = PanicOnDrop;
                panic!("first panic");
            });
            fail(2);
        }
        Some("--abort-ffi") => {
            let _result = panic::catch_unwind(|| nounwind());
            fail(3);
        }
        Some(_) => fail(4),
        None => {}
    }

    // Repeat to catch a stale exception pointer or an unbalanced panic count.
    for iteration in 1..=2 {
        TRACE.store(0, Ordering::SeqCst);
        let Err(payload) = panic::catch_unwind(rethrow) else { fail(20) };
        if TRACE.load(Ordering::SeqCst) != 1234 {
            fail(21);
        }
        let Ok(value) = payload.downcast::<Payload>() else { fail(22) };
        if value.0 != 0xface_cafe {
            fail(23);
        }
        drop(value);
        if TRACE.load(Ordering::SeqCst) != 12345 {
            fail(24);
        }
        if HOOKS.load(Ordering::SeqCst) != iteration || std::thread::panicking() {
            fail(25);
        }
    }
    if panic::catch_unwind(|| 42).ok() != Some(42) {
        fail(26);
    }
    println!("windows unwind ok");
}
