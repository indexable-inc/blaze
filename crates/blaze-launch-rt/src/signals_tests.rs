//! The launcher's fault handler, installed and chained (signals.rs). A fault ends or redirects
//! a process, so each case runs in a child: the parent re-runs this test binary with
//! `BLAZE_SIGNALS_CASE` naming the case and the filter naming [`child`], and reads the child's
//! exit and its stderr under a deadline.
//!
//! The rule the cases rest on, LIB std/src/sys/pal/unix/stack_overflow/handler_signal.rs
//! `init` (lines 117-145): "if action.sa_sigaction == SIG_DFL { .. sigaction(signal, &action,
//! ptr::null_mut()) }": the program's std installs its handler only when its `sigaction` reports
//! SIG_DFL, so the launcher's `sigaction` must report SIG_DFL to a program that has recorded
//! nothing, and must then run what the program recorded.
//!
//! Without signals.rs's piece nothing is installed: case `retired` prints no report and ends
//! by the signal, and case `handler` never reaches the program's handler.

use core::ffi::{c_int, c_void};
use core::ptr;
use std::io::Read;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use blaze_launch::Slot;
use blaze_sys::posix::{io, signal as os};

use super::{Path, ProgramAction, install, own, sigaction};
use crate::retired::{Retired, Table};

/// The environment variable naming the case a child runs.
const CASE: &str = "BLAZE_SIGNALS_CASE";
/// The full name of [`child`], as the test binary's filter takes it.
const CHILD: &str = "signals::tests::child";
/// How long a child may take (rule 18): each case is one fault.
const DEADLINE: Duration = Duration::from_secs(60);

/// The program's handler of cases `handler` and `retired`: ends the process with 42.
extern "C" fn exit_42(_sig: c_int, _info: *mut os::siginfo_t, _ctx: *mut c_void) {
    os::exit_now(42)
}

fn page() -> usize {
    crate::sys::page().expect("the page size")
}

/// A fresh page mapped with no access: a read of it faults (SIGSEGV on Linux, SIGBUS on macOS).
fn no_access_page() -> usize {
    // SAFETY: a fresh private anonymous mapping that nothing else names.
    let at = unsafe { io::mmap(None, page(), io::Prot::NONE, io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS, None, 0) }
        .expect("mmap of a PROT_NONE page");
    at.as_ptr().expose_provenance()
}

/// The launcher's code area for a child: a reserved page apart from every page a case faults on.
fn area() -> core::ops::Range<usize> {
    let at = no_access_page();
    at..at + page()
}

/// A Rust volatile load requires a nontrapping access. Issue the faulting
/// instruction in the child against a page that stays mapped throughout.
fn fault(at: usize) -> ! {
    // SAFETY: every case owns this private PROT_NONE mapping until process exit.
    // The CPU raises a protection fault before the load completes. Neither
    // instruction modifies the stack or any undeclared register.
    unsafe {
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("ldrb wzr, [{at}]", at = in(reg) at, options(nostack));
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("mov al, byte ptr [{at}]", at = in(reg) at, lateout("al") _, options(nostack));
    }
    panic!("the read of a PROT_NONE page returned")
}

/// Records `exit_42` as the program's action on both owned signals through the launcher's
/// `sigaction`, and checks each reported SIG_DFL before.
fn program_handler() {
    for sig in [os::SIGSEGV, os::SIGBUS] {
        // SAFETY: an all-zero `sigaction` is a valid value of the C struct.
        let mut h: ProgramAction = unsafe { core::mem::zeroed() };
        let handler: extern "C" fn(c_int, *mut os::siginfo_t, *mut c_void) = exit_42;
        // SAFETY: handler is a thin C function pointer.
        h.sa_sigaction = unsafe { crate::fn_raw_ptr(handler) }.expose_provenance();
        h.sa_flags = os::SA_SIGINFO | os::SA_ONSTACK;
        let mut old = h;
        old.sa_sigaction = 7;
        // SAFETY: disjoint initialized C actions, with a process-lifetime
        // three-argument handler that only calls the signal-safe exit primitive.
        let answered = unsafe { sigaction(sig, ptr::from_ref(&h).cast(), ptr::from_mut(&mut old).cast()) };
        assert_eq!(answered, 0, "the launcher's sigaction({sig}) answered {answered}");
        assert_eq!(old.sa_sigaction, os::SIG_DFL, "the launcher's sigaction({sig}) reported {:#x}, not SIG_DFL", old.sa_sigaction);
    }
}

/// The case a child runs; in the parent's own run (no `BLAZE_SIGNALS_CASE`) it does nothing.
#[test]
fn child() {
    let Some(case) = std::env::var_os(CASE) else {
        return;
    };
    static TABLE: Table<4> = Table::new();
    match case.to_str() {
        Some("handler") => {
            // SAFETY: the child's first install; no other thread installs an action.
            unsafe { install(&TABLE, area()) }.expect("install");
            program_handler();
            fault(no_access_page());
        }
        Some("retired") => {
            let at = no_access_page();
            let mut appender = TABLE.appender().expect("the table's appender");
            appender.append(Retired { start: at, len: page(), function: Slot(7), version: 3 }).expect("append");
            // SAFETY: this isolated child's only installation, with a static table.
            unsafe { install(&TABLE, area()) }.expect("install");
            program_handler();
            fault(at);
        }
        Some("default") => {
            // SAFETY: this isolated child's only installation, with a static table.
            unsafe { install(&TABLE, area()) }.expect("install");
            fault(no_access_page());
        }
        Some("errno") => {
            use core::sync::atomic::{AtomicBool, Ordering};
            static CALLED: AtomicBool = AtomicBool::new(false);
            extern "C" fn clobber(_: c_int) {
                CALLED.store(true, Ordering::Release);
                super::set_errno(99);
            }
            // SAFETY: this isolated child's only installation, with a static table.
            unsafe { install(&TABLE, area()) }.expect("install");
            // SAFETY: clobber is a permanent one-argument signal-safe C handler.
            let old = unsafe { super::signal(os::SIGBUS, crate::fn_raw_ptr::<extern "C" fn(c_int)>(clobber).expose_provenance()) };
            assert_eq!(old, os::SIG_DFL);
            super::set_errno(37);
            let sent = os::raise_signal(os::SIGBUS);
            let after = super::errno();
            sent.expect("raise SIGBUS");
            assert!(CALLED.load(Ordering::Acquire));
            assert_eq!(after, 37);
            os::exit_now(42)
        }
        Some("native-mask") => {
            native_mask();
            os::exit_now(42)
        }
        Some("reset-error") => {
            super::required::<()>(os::SIGBUS, b"restoring default action", Err(blaze_sys::Errno::Inval));
            panic!("a failed reset returned");
        }
        Some(_) | None => panic!("{CASE} names no case: {case:?}"),
    }
}

#[test]
fn a_returning_plain_handler_preserves_interrupted_errno() {
    let (status, err) = run("errno");
    assert_eq!(status.code(), Some(42), "{status}: {err}");
}

#[test]
fn only_uninstalled_alt_stacks_release_their_mapping() {
    let error = super::failed("sigaltstack", blaze_sys::Errno::NoMem);
    let mut unmapped = false;
    assert_eq!(super::finish_alt_stack(Err(error), || {
        unmapped = true;
        Ok(())
    }), Err(super::failed("sigaltstack", blaze_sys::Errno::NoMem)));
    assert!(unmapped);
    assert_eq!(super::finish_alt_stack(Ok(()), || panic!("released a live stack")), Ok(()));
}

#[test]
fn a_failed_default_reset_stops_instead_of_retrying_the_fault() {
    let (status, err) = run("reset-error");
    assert_eq!(status.code(), Some(70));
    assert!(err.contains("SIGBUS failed while restoring default action errno="), "{err}");
}

#[test]
fn action_update_blocks_unrelated_handlers_and_restores_the_mask() {
    let mask = || os::set_mask(os::SIG_BLOCK, &os::SIGSET_EMPTY).expect("read mask");
    let before = mask();
    let during = super::with_blocked(os::SIGBUS, &os::full_set(), mask);
    assert_eq!(mask(), before);
    #[cfg(target_os = "linux")]
    let bits = during.0;
    #[cfg(target_os = "macos")]
    let bits = u64::from(during);
    for sig in [os::SIGBUS, os::SIGSEGV, os::SIGUSR1] {
        assert_ne!(bits & (1u64 << (sig - 1)), 0);
    }
}

#[test]
fn sigaction_accepts_only_initialized_native_fields_and_rejects_sig_err() {
    // PROGRAM is process-wide. Avoid replacing another test's SIGBUS action.
    let (status, err) = run("native-mask");
    assert_eq!(status.code(), Some(42), "{status}: {err}");
}

fn native_mask() {
    let mut input = core::mem::MaybeUninit::<ProgramAction>::uninit();
    let act = input.as_mut_ptr();
    let mut old = core::mem::MaybeUninit::<ProgramAction>::uninit();
    // SAFETY: disjoint, aligned storage. Initialize every input field the
    // interposer consumes, leaving the unused mask tail and restorer unset.
    // SIG_ERR is a rejected sentinel. Only successful calls initialize outputs.
    unsafe {
        (&raw mut (*act).sa_sigaction).write(os::SIG_IGN);
        (&raw mut (*act).sa_flags).write(os::SA_RESTART);
        (&raw mut (*act).sa_mask).cast::<os::sigset_t>().write(os::full_set());
        assert_eq!(super::MASK_WORDS, 1);
        assert_eq!(sigaction(os::SIGBUS, act, old.as_mut_ptr()), 0);
        let original = old.assume_init();
        let mut previous = core::mem::MaybeUninit::<ProgramAction>::uninit();
        (&raw mut (*act).sa_sigaction).write(os::SIG_ERR);
        assert_eq!(sigaction(os::SIGBUS, act, ptr::null_mut()), -1);
        assert_eq!(super::errno(), i32::from(blaze_sys::Errno::Inval.raw()));
        assert_eq!(sigaction(os::SIGBUS, &original, previous.as_mut_ptr()), 0);
        let previous = previous.assume_init();
        assert_eq!(previous.sa_sigaction, os::SIG_IGN);
        assert_eq!(previous.sa_flags, os::SA_RESTART);
        assert_eq!((&raw const previous.sa_mask).cast::<os::sigset_t>().read(), os::full_set());
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn osr_reads_only_the_fast_frame_and_spills_only_off_the_signal_stack() {
    use crate::poll::StackMemory;
    let mut words = [1u64, 2, 3, 4, 5, 6];
    let base = crate::wide(words.as_mut_ptr().expose_provenance());
    let mut stack = super::SignalStack { new_sp: base, sp: base + 16, fp: base + 32 };
    assert_eq!(stack.read(base + 8), None);
    assert_eq!(stack.read(base + 16), Some(3));
    assert_eq!(stack.read(base + 24), Some(4));
    assert_eq!(stack.read(base + 32), None);
    assert_eq!(stack.read(u64::MAX - 7), None);
    assert_eq!(stack.write(base + 16, 9), None);
    assert_eq!(stack.write(base + 8, 9), Some(()));
    assert_eq!(words, [1, 9, 3, 4, 5, 6]);

    let mut alt = os::stack_t::DISABLED;
    alt.ss_flags = 0;
    alt.ss_sp = ptr::without_provenance_mut(0x8000);
    alt.ss_size = 0x1000;
    let mut stack = super::SignalStack { new_sp: 0x2010, sp: 0x2020, fp: 0x2100 };
    assert!(stack.can_spill(0x8100, &alt));
    assert!(!stack.can_spill(0x1900, &alt));
    assert!(!stack.can_spill(0x8100, &os::stack_t::DISABLED));
    stack.new_sp = 0x2018;
    assert!(!stack.can_spill(0x8100, &alt));
    stack.new_sp = 0x1ff0;
    assert!(!stack.can_spill(0x8100, &alt));
    stack.new_sp = 0x2010;
    stack.fp = 0x8000;
    assert!(!stack.can_spill(0x8100, &alt));
    stack.fp = u64::MAX - 15;
    assert!(!stack.usable(&alt));
    stack.new_sp = 0x8010;
    stack.sp = 0x8020;
    stack.fp = 0x8100;
    assert!(!stack.can_spill(0x8100, &alt));
}

/// Runs `case` in a child; its exit and its stderr.
fn run(case: &str) -> (ExitStatus, String) {
    let exe = std::env::current_exe().expect("this test binary's path");
    let mut child = Command::new(exe)
        .args([CHILD, "--exact", "--nocapture", "--test-threads=1"])
        .env(CASE, case)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the child starts");
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("the child's status") {
            break status;
        }
        if started.elapsed() > DEADLINE {
            let _ = child.kill();
            panic!("case {case}: the child did not end within {DEADLINE:?} (rule 18)");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let mut err = String::new();
    child.stderr.take().expect("the child's stderr").read_to_string(&mut err).expect("the child's stderr reads");
    (status, err)
}

/// The program's SIGSEGV handler runs behind the launcher's: after `install`, the launcher's
/// `sigaction` reports SIG_DFL (so the program's std would install), and a fault then runs the
/// program's handler, which ends the child with 42.
/// Prints `test signals::tests::the_programs_handler_runs_behind_the_launchers ... ok`.
#[test]
fn the_programs_handler_runs_behind_the_launchers() {
    let (status, err) = run("handler");
    assert_eq!(status.code(), Some(42), "the child ended {status:?}; its stderr:\n{err}");
}

/// A fault on an address in the retired table ends the child with fault.rs's report and status
/// 134, and the program's handler (exit 42) does NOT run.
/// Prints `test signals::tests::a_retired_address_reports_and_skips_the_program ... ok`.
#[test]
fn a_retired_address_reports_and_skips_the_program() {
    let (status, err) = run("retired");
    assert!(
        err.starts_with("stopped: a call reached retired code of function 7 version 3 at 0x"),
        "the child's stderr does not start with the retired-code report ({status:?}):\n{err}"
    );
    assert_eq!(status.code(), Some(134), "the child ended {status:?}; its stderr:\n{err}");
}

/// With no program handler, the OS defaults terminate the child on a protection fault.
#[test]
fn with_no_program_handler_a_fault_ends_by_the_native_signal() {
    let (status, err) = run("default");
    #[cfg(target_os = "macos")]
    let expected = os::SIGBUS;
    #[cfg(target_os = "linux")]
    let expected = os::SIGSEGV;
    assert_eq!(status.signal(), Some(expected), "the child ended {status:?}; its stderr:\n{err}");
}

/// The one own-symbol table: `pthread_create` is the launcher's only on its own path; the
/// signal functions are the launcher's on both.
/// Prints `test signals::tests::own_binds_pthread_create_only_on_the_launcher_path ... ok`.
#[test]
fn own_binds_pthread_create_only_on_the_launcher_path() {
    assert!(own("pthread_create", Path::Launcher).is_some());
    assert_eq!(own("pthread_create", Path::InProcess), None);
    let ours: unsafe extern "C" fn(c_int, *const ProgramAction, *mut ProgramAction) -> c_int = sigaction;
    // SAFETY: ours is a thin C function pointer.
    let address = unsafe { crate::fn_address(ours) };
    for path in [Path::Launcher, Path::InProcess] {
        assert_eq!(own("sigaction", path), Some(address));
        assert!(own("signal", path).is_some());
        assert!(own("__dso_handle", path).is_some());
        assert_eq!(own("malloc", path), None);
    }
}
