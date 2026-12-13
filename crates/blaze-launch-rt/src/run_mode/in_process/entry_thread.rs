//! The guest must finish its thread-local destructors before the runner stops serving code.
//! Test directly with `blaze test crates/blaze-launch-rt/src/run_mode/in_process/entry_thread.rs --bin entry_thread --workers 2`.

use std::thread;

/// Join explicitly. Returning from the entry closure alone does not end the OS thread.
pub(crate) fn run<R: Send>(stack_bytes: usize, entry: impl FnOnce() -> R + Send) -> Result<R, &'static str> {
    thread::scope(|scope| {
        let handle = thread::Builder::new()
            .name("blaze-jit-inproc-main".to_owned())
            .stack_size(stack_bytes)
            .spawn_scoped(scope, entry)
            .map_err(|_| "in-process jit entry (spawn failed)")?;
        handle.join().map_err(|_| "in-process jit entry (panicked)")
    })
}

#[test]
fn large_caller_joins_guest_tls_before_shutdown() {
    use std::cell::OnceCell;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    struct Guest(Arc<AtomicBool>);
    impl Drop for Guest {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    std::thread_local! {
        static GUEST: OnceCell<Guest> = const { OnceCell::new() };
    }

    const STACK: usize = 64 << 20;
    thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let dropped = Arc::new(AtomicBool::new(false));
            let status = run(STACK, || {
                let guest = Guest(Arc::clone(&dropped));
                GUEST.with(|cell| assert!(cell.set(guest).is_ok()));
                7
            }).expect("guest");
            assert_eq!(status, 7);
            assert!(dropped.load(Ordering::Acquire), "guest TLS still live at control shutdown");
        })
        .expect("large caller")
        .join()
        .expect("caller");
}
