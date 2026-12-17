//! The entry line and the hosted call (run.md, "Every program runs in the child"): the parent's
//! `BLAZE_LAUNCH_ENTRY` reads `hosted:<symbol>` as bstd's hosted entry and still refuses an
//! unknown form by name; and a hosted entry is called with the host's table, its `i32` the
//! status the process exits with.

use core::ffi::{c_int, c_void};
use core::ptr::NonNull;

use blaze_code::record::Symbol as CodeSymbol;

use super::{EntryExit, EntryForm, Handed, HostTableAt, Start, call_entry};

const HEX: &str = "00112233445566778899aabbccddeeff00112233445566778899AABBCCDDEEFF";

fn symbol() -> CodeSymbol {
    let mut bytes = [0u8; 32];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = (u8::try_from(index).expect("small index") % 16) * 0x11;
    }
    CodeSymbol(bytes)
}

/// `hosted:<64 hex>` reads as [`EntryForm::Hosted`] with the symbol's bytes (either case of
/// hex), beside the two forms there were; before this piece it was refused with "a hosted entry
/// needs bstd's host table", which this assertion fails on.
#[test]
fn a_hosted_entry_line_reads_as_the_hosted_form() {
    let line = format!("hosted:{HEX}");
    assert_eq!(Start::parse(line.as_bytes()), Ok(Start { entry: symbol(), form: EntryForm::Hosted }));
    assert_eq!(Start::parse(format!("unit:{HEX}").as_bytes()).map(|it| it.form), Ok(EntryForm::Unit));
    assert_eq!(Start::parse(format!("c-main:{HEX}").as_bytes()).map(|it| it.form), Ok(EntryForm::CMain));
}

/// `comptime:<64 hex>` (D175) reads as [`EntryForm::Comptime`] with the symbol's bytes; a
/// compile-time line with a short symbol is refused as any other form's is. Before this piece it
/// was refused as a form none of the three.
#[test]
fn a_comptime_entry_line_reads_as_the_comptime_form() {
    let line = format!("comptime:{HEX}");
    assert_eq!(Start::parse(line.as_bytes()), Ok(Start { entry: symbol(), form: EntryForm::Comptime }));
    assert_eq!(Start::parse(b"comptime:abcd").map_err(|why| why.why), Err("the symbol is not 64 hex digits"));
}

/// An unknown form is refused, naming the four there are; a hosted line with a short symbol or
/// a byte that is no hex digit is refused as any other form's is.
#[test]
fn an_unknown_form_or_a_bad_symbol_is_refused_by_name() {
    let refused = |line: &str| Start::parse(line.as_bytes()).map_err(|why| why.why);
    let none = "the form is none of `unit`, `c-main`, `hosted` and `comptime`";
    assert_eq!(refused(&format!("lib:{HEX}")), Err(none));
    assert_eq!(refused(&format!("Hosted:{HEX}")), Err(none));
    assert_eq!(refused(&format!("comptime-{HEX}")), Err(none));
    assert_eq!(refused("hosted:abcd"), Err("the symbol is not 64 hex digits"));
    assert_eq!(refused(&format!("hosted:{}", "g".repeat(64))), Err("the symbol holds a character that is no hex digit"));
    let said = Start::parse(b"lib:00").expect_err("an unknown form").to_string();
    assert!(said.contains("`unit`, `c-main`, `hosted` or `comptime`"), "{said}");
}

/// A compile-time entry is called as C `main` with the host's arguments, not the process's:
/// handed two arguments it answers 2; the control, handed none, answers 0.
#[test]
fn a_comptime_entry_is_called_with_the_hosts_arguments() {
    use super::ComptimeArgs;
    extern "C-unwind" fn count(argc: c_int, argv: *const *const core::ffi::c_char) -> c_int {
        // SAFETY: both calls forward the nonnegative count and matching live pointer
        // array from build_guest_args, including the aligned slot at index argc.
        if unsafe { !(*argv.add(usize::try_from(argc).expect("nonnegative argc"))).is_null() } { -1 } else { argc }
    }
    // SAFETY: count has the guest C main signature.
    let entry = unsafe { crate::fn_address::<extern "C-unwind" fn(c_int, *const *const core::ffi::c_char) -> c_int>(count) };
    let (argc, words) = super::in_process::build_guest_args(&["macro", "--derive"]).expect("guest args");
    // SAFETY: the builder retains both C strings and the null-terminated array for
    // the process lifetime. The only consumer, count, reads the terminator.
    let two = unsafe { ComptimeArgs::new(argc, words) };
    assert_eq!(call_entry(entry, Handed::Comptime(two)), EntryExit::Returned(2));
    let (argc, empty) = super::in_process::build_guest_args(&[]).expect("empty guest args");
    // SAFETY: the sole pointer slot stays null and live for the process lifetime.
    let none = unsafe { ComptimeArgs::new(argc, empty) };
    assert_eq!(call_entry(entry, Handed::Comptime(none)), EntryExit::Returned(0));
}

/// A stand-in for bstd's host table: only its address is compared, never read.
static TABLE: [u64; 4] = [0; 4];

/// A hosted entry of this form: 7 when handed [`TABLE`], 1 when handed anything else.
extern "C-unwind" fn hosted_seven(table: *const c_void) -> c_int {
    if core::ptr::eq(table, core::ptr::from_ref(&TABLE).cast()) { 7 } else { 1 }
}

/// A hosted entry is called as `extern "C-unwind" fn(*const HostTable) -> i32` with the table the
/// launcher made, and what it returns is the status `run` hands `exit` (7 here). Control: handed
/// another table, the same entry answers 1, so the 7 is the table's arriving, not a constant.
#[test]
fn a_hosted_entry_returning_seven_ends_with_seven() {
    // These fixtures are address tokens only. Keep them private to hosted_seven,
    // which compares pointers and never reads a wire table.
    // SAFETY: hosted_seven takes the host table pointer and returns a C status.
    let entry = unsafe { crate::fn_address::<extern "C-unwind" fn(*const c_void) -> c_int>(hosted_seven) };
    let table = HostTableAt(NonNull::from(&TABLE).cast::<c_void>());
    assert_eq!(call_entry(entry, Handed::Hosted(table)), EntryExit::Returned(7));
    static OTHER: [u64; 4] = [0; 4];
    let other = HostTableAt(NonNull::from(&OTHER).cast::<c_void>());
    assert_eq!(call_entry(entry, Handed::Hosted(other)), EntryExit::Returned(1));
}

/// An uncaught guest panic raised by the guest's `panic_unwind` carries `MOZ\0RUST` with the
/// guest's own `CANARY` address (different from the launcher host's `CANARY`). `call_entry`
/// catches it at the host/guest boundary via `core::intrinsics::catch_unwind`: guest
/// destructors run in phase 2, `exception_cleanup` is not invoked, and host
/// `panic_unwind::__rust_panic_cleanup` is never reached (before this fix, letting the
/// exception unwind into `std::thread::scope` / `libtest` aborted with
/// `"fatal runtime error: Rust cannot catch foreign exceptions, aborting"`).
#[test]
fn a_guest_unwind_with_foreign_canary_is_caught_at_the_entry_boundary() {
    use core::cell::UnsafeCell;
    use core::sync::atomic::{AtomicBool, Ordering};

    const RUST_EXCEPTION_CLASS: u64 = u64::from_ne_bytes(*b"MOZ\0RUST");
    static GUEST_CANARY: u8 = 0;
    static DROPPED: AtomicBool = AtomicBool::new(false);
    static CLEANUP_CALLED: AtomicBool = AtomicBool::new(false);

    #[repr(C, align(16))]
    struct ForeignRustException {
        exception_class: u64,
        exception_cleanup: Option<extern "C" fn(c_int, *mut ForeignRustException)>,
        private: [*const u8; 2],
        canary: *const u8,
    }

    #[thread_local]
    static EXC: UnsafeCell<ForeignRustException> = UnsafeCell::new(ForeignRustException {
        exception_class: RUST_EXCEPTION_CLASS,
        exception_cleanup: Some(on_cleanup),
        private: [core::ptr::null(); 2],
        canary: &raw const GUEST_CANARY,
    });

    extern "C" fn on_cleanup(_code: c_int, _exc: *mut ForeignRustException) {
        CLEANUP_CALLED.store(true, Ordering::Relaxed);
    }

    // SAFETY: the Itanium unwinder takes one exception pointer, returns a C reason
    // code on failure and may unwind through its caller on success.
    unsafe extern "C-unwind" {
        fn _Unwind_RaiseException(exception: *mut ForeignRustException) -> c_int;
    }

    struct Guard;
    impl Drop for Guard {
        fn drop(&mut self) {
            DROPPED.store(true, Ordering::Relaxed);
        }
    }

    extern "C-unwind" fn guest_unwinds() {
        let _guard = Guard;
        let exc = EXC.get();
        // SAFETY: the sole raise on this thread owns the aligned, thread-local
        // Itanium header through both unwind phases. Its storage survives the
        // guest frame and the catch, and no other thread can access it.
        unsafe {
            (*exc).private = [core::ptr::null(); 2];
            _Unwind_RaiseException(exc);
        }
    }

    extern "C-unwind" fn guest_returns() {}

    DROPPED.store(false, Ordering::Relaxed);
    CLEANUP_CALLED.store(false, Ordering::Relaxed);

    // SAFETY: both unit entries are thin C-unwind pointers taking no arguments.
    let (returns, unwinds) = unsafe {
        (crate::fn_address::<extern "C-unwind" fn()>(guest_returns), crate::fn_address::<extern "C-unwind" fn()>(guest_unwinds))
    };
    assert_eq!(call_entry(returns, Handed::Unit), EntryExit::Returned(0));
    assert_eq!(call_entry(unwinds, Handed::Unit), EntryExit::Unwound);
    assert!(DROPPED.load(Ordering::Relaxed), "phase 2 unwinding must run guest destructors before stopping at call_entry");
    assert!(!CLEANUP_CALLED.load(Ordering::Relaxed), "call_entry must not invoke _Unwind_DeleteException on a guest panic");
}

/// Causal proof (Bug 2 / Rule 23): `should_use_large_entry_thread` triggers on an 8 MiB main
/// stack (macOS default) for `CMain`/`Unit`/`Hosted`, respects `Comptime` and `force_main`,
/// and `run_with_jit_stack` provides >10 MiB of live recursive stack frames without overflowing
/// an 8 MiB stack!
#[test]
fn jit_stack_headroom_policy_and_deep_large_frame_execution() {
    use super::{
        ComptimeArgs, JIT_ENTRY_STACK_BYTES, JIT_MIN_STACK_BYTES, run_on_tiny_stack,
        run_with_jit_stack, should_use_large_entry_thread,
    };

    const MACOS_DEFAULT_STACK: usize = 8 << 20;
    assert!(should_use_large_entry_thread(&Handed::CMain, Some(MACOS_DEFAULT_STACK), false));
    assert!(should_use_large_entry_thread(&Handed::Unit, Some(MACOS_DEFAULT_STACK), false));
    assert!(!should_use_large_entry_thread(&Handed::CMain, Some(JIT_ENTRY_STACK_BYTES), false));
    assert!(!should_use_large_entry_thread(&Handed::CMain, Some(JIT_MIN_STACK_BYTES), false));
    assert!(!should_use_large_entry_thread(&Handed::CMain, Some(MACOS_DEFAULT_STACK), true));
    let (argc, empty) = super::in_process::build_guest_args(&[]).expect("empty guest args");
    // SAFETY: the builder retains a single null slot for the process lifetime.
    let comptime = Handed::Comptime(unsafe { ComptimeArgs::new(argc, empty) });
    assert!(!should_use_large_entry_thread(&comptime, Some(MACOS_DEFAULT_STACK), false));

    // Recursive function allocating 64 KiB per frame across 192 levels = 12 MiB of live stack,
    // which would deterministically blow macOS's 8 MiB main stack (`si_addr == sp`).
    #[inline(never)]
    fn deep_stack_sum(depth: usize, seed: u64) -> u64 {
        let mut buf = [0u8; 64 * 1024];
        let idx = depth % buf.len();
        buf[idx] = u8::try_from((seed.wrapping_add(u64::try_from(depth).unwrap_or(0))) & 0xff).unwrap_or(0);
        let here = core::hint::black_box(u64::from(buf[idx]));
        if depth == 0 {
            here
        } else {
            here.wrapping_add(deep_stack_sum(depth - 1, seed.wrapping_add(1)))
        }
    }

    // Run from a deliberately tiny 1 MiB thread so `run_with_jit_stack` MUST promote onto a
    // 64 MiB stack thread on BOTH macOS and Linux!
    let result = run_on_tiny_stack(|| {
        run_with_jit_stack(true, || {
            let got = deep_stack_sum(192, 7);
            assert!(got > 0);
            got
        })
        .expect("64 MiB JIT stack thread must start")
    });
    assert!(result > 0);
}
