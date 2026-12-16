//! Exercise std's lang_start shim in the single-use Windows ARM64 launcher.
use std::cell::Cell;
use std::io::Write;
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

// Query the actual guest process independently of the attributes requested
// by the parent. Both a std main and an unwrapped test must be confined.
fn assert_confined() {
    #[link(name = "advapi32", kind = "raw-dylib")]
    unsafe extern "system" {
        fn GetTokenInformation(token: isize, class: u32, value: *mut u32, bytes: u32, used: *mut u32) -> i32;
    }
    const CURRENT_PROCESS_TOKEN: isize = -4;
    const TOKEN_IS_APP_CONTAINER: u32 = 29;
    let mut flag = 0u32;
    let mut used = 0u32;
    // SAFETY: GetCurrentProcessToken's pseudo-handle is valid for this query.
    // TokenIsAppContainer writes a DWORD, with the length in a second DWORD.
    let ok = unsafe {
        GetTokenInformation(CURRENT_PROCESS_TOKEN, TOKEN_IS_APP_CONTAINER, &mut flag, 4, &mut used)
    };
    assert_ne!(ok, 0);
    assert_eq!(used, 4);
    assert_ne!(flag, 0);
    assert!(std::env::var_os("BLAZE_TEST_PARENT_ONLY").is_none());
    assert!(std::env::var_os("BLAZE_LAUNCHER").is_none());
}

fn main() -> ExitCode {
    assert!(cfg!(panic = "unwind"));
    assert!(std::env::current_exe().unwrap().ends_with("blaze-launcher.exe"));
    assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_CHANNEL").is_none());
    assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_ENTRY").is_none());
    let mut args = std::env::args().skip(1);
    let Some(first) = args.next() else {
        assert_confined();
        println!("hello windows");
        return ExitCode::SUCCESS;
    };
    assert_eq!(first, "guest argument");
    let confined = match args.next().as_deref() {
        Some("confined") => true,
        None => false,
        _ => panic!("unexpected guest argument"),
    };
    assert!(args.next().is_none());
    if confined {
        assert_confined();
    }
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    exercise(2);
    // Each writer exceeds its 64 KiB pipe while the launcher can still
    // request code. Keep stdout ordered with respect to the worker cleanup.
    let worker = std::thread::spawn(move || {
        if confined {
            for _ in 0..96 {
                std::io::stdout().write_all(&[b'o'; 1024]).unwrap();
            }
        }
        exercise(1);
    });
    if confined {
        for _ in 0..96 {
            std::io::stderr().write_all(&[b'@'; 1024]).unwrap();
        }
    }
    worker.join().unwrap();
    panic::set_hook(hook);
    assert_eq!(FINISHED.load(Ordering::SeqCst), 1);
    assert_eq!(COUNT.with(Cell::get), 2);
    ExitCode::from(42)
}

#[cfg(all(test, target_os = "windows", target_arch = "aarch64"))]
mod tests {
    #[test]
    fn confined_guest() {
        super::assert_confined();
        assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_CHANNEL").is_none());
        assert!(std::env::var_os("BLAZE_LAUNCH_WINDOWS_ENTRY").is_none());
    }

    #[test]
    #[should_panic(expected = "guest panic marker")]
    fn guest_unwinds() {
        panic!("guest panic marker");
    }

    #[test]
    fn reported_result() -> Result<(), &'static str> {
        Ok(())
    }

    // Negative control run explicitly by the release smoke test.
    #[test]
    #[ignore]
    #[should_panic]
    fn exits_without_panicking() {
        std::process::exit(101);
    }
}
