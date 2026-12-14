//! Exercise std's lang_start shim in the single-use Windows ARM64 launcher.
use std::cell::Cell;
use std::panic;
use std::process::ExitCode;
use std::sync::atomic::{AtomicU32, Ordering};

static FINISHED: AtomicU32 = AtomicU32::new(0);

std::thread_local! {
    static COUNT: Cell<u32> = const { Cell::new(0) };
    static END: Finish = const { Finish };
}

struct Finish;
impl Drop for Finish {
    fn drop(&mut self) {
        let count = COUNT.with(Cell::get);
        // The worker exits first. The entry's FLS callback runs after main.
        assert_eq!(FINISHED.fetch_add(1, Ordering::SeqCst) + 1, count);
        println!("windows jit cleanup {count}");
    }
}

struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {
        COUNT.with(|cell| cell.set(cell.get() + 1));
    }
}

#[inline(never)]
fn raise() {
    let _guard = Guard;
    panic::panic_any(0xface_cafeu32);
}

fn exercise(times: u32) {
    END.with(|_| {});
    assert_eq!(COUNT.with(Cell::get), 0);
    for n in 1..=times {
        let payload = panic::catch_unwind(raise).unwrap_err();
        assert_eq!(payload.downcast_ref::<u32>(), Some(&0xface_cafeu32));
        assert_eq!(COUNT.with(Cell::get), n);
        assert!(!std::thread::panicking());
    }
}

fn main() -> ExitCode {
    assert!(cfg!(panic = "unwind"));
    assert!(std::env::current_exe().unwrap().ends_with("blaze-launcher.exe"));
    assert_eq!(std::env::args().nth(1).as_deref(), Some("guest argument"));
    assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_CHANNEL").is_none());
    assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_ENTRY").is_none());
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    exercise(2);
    std::thread::spawn(|| exercise(1)).join().unwrap();
    panic::set_hook(hook);
    assert_eq!(FINISHED.load(Ordering::SeqCst), 1);
    assert_eq!(COUNT.with(Cell::get), 2);
    ExitCode::from(42)
}
