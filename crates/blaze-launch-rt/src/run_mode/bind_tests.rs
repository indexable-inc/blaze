//! The binder seam's composable strategies (run_mode/bind.rs, rules 76 & 78):
//! - `Dlsym` vs `Table` agree on `Own` rows (`memcpy`, `malloc`), while `Table` walls off
//!   unlisted rows (`getpriority`) and never claims launcher intercepts.
//! - `LauncherOwn<Dlsym>` intercepts `pthread_create` (thread/sampler registration),
//!   `_Unwind_RaiseException` (span-unwind restoration), and `__dso_handle`, while
//!   delegating ordinary libc symbols identically to `Dlsym`.
//! - `ObservedBind<LauncherOwn<Dlsym>>` intercepts `malloc`/`free`/`read`/`write`/etc. into
//!   zero-touch telemetry wrappers that emit exact events into `crate::telemetry` and return
//!   identical results to unintercepted calls.

use core::ffi::{CStr, c_void};

use blaze_comptime_sys::Os;

use super::bind::{Bind, BindError, Dlsym, LauncherOwn, ObservedBind, Table};
use crate::telemetry::{AllocOp, EventKind, Telemetry, clear_global, install_global};

/// The system the test process runs on: the table is asked for the host's own rows.
const HOST: Os = if cfg!(target_os = "macos") { Os::Mac } else { Os::Linux };

fn both(name: &str, cname: &CStr) -> (Result<u64, BindError>, Result<u64, BindError>) {
    (Dlsym.address(name, cname), Table::no_data(HOST).address(name, cname))
}

/// Prints "bind: Own rows equal under both; a row-less name refused by the table only; an
/// undefined name refused by both".
#[test]
fn the_two_strategies_agree_on_own_rows_and_the_table_walls_the_rest() {
    for (name, cname) in [("memcpy", c"memcpy"), ("malloc", c"malloc")] {
        let (plain, table) = both(name, cname);
        assert!(plain.is_ok(), "this process defines `{name}`");
        assert_eq!(plain, table, "an `Own` row binds where an ordinary run binds `{name}`");
    }
    // `getpriority` is in every C library and in no row of the table: a compile-time program
    // reaches only what the table answers.
    let (plain, table) = both("getpriority", c"getpriority");
    assert!(plain.is_ok(), "the control: this process defines `getpriority`");
    assert_eq!(table, Err(BindError::NotInTable), "the table walls `getpriority`: {table:?}");
    let (plain, table) = both("blaze_no_such_c_name", c"blaze_no_such_c_name");
    assert_eq!(plain, Err(BindError::NotFound));
    assert!(table.is_err(), "nor does the table bind it");
    // Comptime Table never claims launcher intercepts (isolation by type).
    assert_eq!(Table::no_data(HOST).intercept("pthread_create"), None);
    assert_eq!(Table::no_data(HOST).intercept("malloc"), None);
    println!("bind: Own rows equal under both; a row-less name refused by the table only; an undefined name refused by both");
}

#[test]
fn launcher_own_intercepts_threads_and_unwind_without_touching_ordinary_symbols() {
    let mut own = LauncherOwn::new(Dlsym);
    assert_eq!(own.intercept("execve"), None);
    let mut remapped = LauncherOwn::with_bin_remap(Dlsym, true);
    assert!(remapped.intercept("execve").is_some());
    assert!(remapped.intercept("posix_spawn").is_some());
    assert!(remapped.intercept("stat").is_some());
    assert_eq!(
        own.intercept("pthread_create"),
        // SAFETY: the launcher callback has pthread_create's C signature.
        Some(unsafe { crate::fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(crate::threads::create) }),
        "user-spawned threads must go through threads::create"
    );
    assert_eq!(
        own.intercept("_Unwind_RaiseException"),
        // SAFETY: the unwind callback is a thin C-unwind pointer.
        Some(unsafe { crate::fn_address::<unsafe extern "C-unwind" fn(_) -> _>(crate::observe::unwind_raise_exception) }),
        "panics must restore span_exit frames before libunwind walks"
    );
    assert!(own.intercept("__dso_handle").is_some());
    assert_eq!(own.intercept("memcpy"), None);
    assert_eq!(own.intercept("malloc"), None);
    assert_eq!(own.address("memcpy", c"memcpy"), Dlsym.address("memcpy", c"memcpy"));
}

#[test]
fn observed_bind_traces_malloc_and_free_without_user_instrumentation() {
    let _guard = crate::telemetry::TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let prev_stride = crate::telemetry::alloc_sample_bytes();
    crate::telemetry::set_alloc_sample_bytes(0);

    let cap = 64u32;
    let bytes = Telemetry::bytes_for(cap).expect("bytes");
    let layout = core::alloc::Layout::from_size_align(bytes, 128).expect("layout");
    // SAFETY: bytes_for includes a nonempty ring header and Layout validated the alignment.
    let raw = unsafe { std::alloc::alloc_zeroed(layout) };
    let base = core::ptr::NonNull::new(raw).expect("nonnull");
    // SAFETY: the fresh allocation is exclusive, aligned and sized for cap until publication.
    let ring = unsafe { Telemetry::init(base, bytes, cap) }.expect("init");
    install_global(base, bytes).expect("install");

    let mut obs = ObservedBind::new(LauncherOwn::new(Dlsym));
    // LauncherOwn intercepts still win for pthread_create.
    // SAFETY: the launcher callback has pthread_create's C signature.
    let create = unsafe { crate::fn_address::<unsafe extern "C" fn(_, _, _, _) -> _>(crate::threads::create) };
    assert_eq!(obs.intercept("pthread_create"), Some(create));
    let malloc_addr = obs.intercept("malloc").expect("malloc intercepted");
    let free_addr = obs.intercept("free").expect("free intercepted");

    // SAFETY: ObservedBind exposed traced_malloc with exactly this C signature.
    let my_malloc: extern "C" fn(usize) -> *mut c_void =
        unsafe { core::mem::transmute(core::ptr::with_exposed_provenance::<()>(usize::try_from(malloc_addr).expect("native pointer"))) };
    // SAFETY: ObservedBind exposed traced_free with exactly this C signature.
    let my_free: unsafe extern "C" fn(*mut c_void) =
        unsafe { core::mem::transmute(core::ptr::with_exposed_provenance::<()>(usize::try_from(free_addr).expect("native pointer"))) };

    let ptr = my_malloc(128);
    assert!(!ptr.is_null());
    let address = crate::wide(ptr.addr());
    // SAFETY: this test owns the successful allocation from the paired allocator.
    unsafe { my_free(ptr) };

    let alloc = blaze_own::testing::heap().alloc();
    let mut events = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
    ring.drain(16, |e| events.extend([e]));
    let events = events.as_slice();
    crate::telemetry::set_alloc_sample_bytes(prev_stride);
    clear_global();
    // SAFETY: clear_global drained readers under TEST_GLOBAL_LOCK. The local ring's
    // last use was drain, and raw and layout are the original allocation pair.
    unsafe { std::alloc::dealloc(raw, layout) };
    assert_eq!(events.len(), 2, "malloc + free must emit 2 telemetry events: {events:?}");
    assert_eq!(events[0].event_kind(), Some(EventKind::Alloc));
    assert_eq!(events[0].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::Malloc, 0, 0, 0, [0; 3]).slot_or_op);
    assert_eq!(events[0].a, address);
    assert_eq!(events[0].b, 128);
    assert_eq!(events[1].event_kind(), Some(EventKind::Free));
    assert_eq!(events[1].slot_or_op, crate::telemetry::Event::alloc(0, AllocOp::Free, 0, 0, 0, [0; 3]).slot_or_op);
    assert_eq!(events[1].a, address);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn glibc_nonshared_symbols_resolve_through_dlsym_rtld_default() {
    use core::sync::atomic::{AtomicUsize, Ordering};

    // SAFETY: glibc takes an opaque DSO handle, three nullable fork handlers,
    // and a no-argument atexit callback in these respective C declarations.
    unsafe extern "C" {
        fn __cxa_finalize(dso_handle: *mut c_void);
        fn pthread_atfork(
            prepare: Option<unsafe extern "C" fn()>,
            parent: Option<unsafe extern "C" fn()>,
            child: Option<unsafe extern "C" fn()>,
        ) -> core::ffi::c_int;
        fn atexit(func: unsafe extern "C" fn()) -> core::ffi::c_int;
    }

    let atfork = Dlsym
        .address("pthread_atfork", c"pthread_atfork")
        .expect("`Dlsym` resolves glibc `libc_nonshared.a` `pthread_atfork`");
    // SAFETY: the declared libc function takes three optional callbacks.
    let host_atfork = unsafe { crate::fn_address::<unsafe extern "C" fn(_, _, _) -> _>(pthread_atfork) };
    assert_ne!(atfork, host_atfork, "must bind guest DSO handle wrapper, not launcher stub");
    assert_eq!(Dlsym.address("__pthread_atfork", c"__pthread_atfork"), Ok(atfork));
    let atfork_fn: unsafe extern "C" fn(
        Option<unsafe extern "C" fn()>,
        Option<unsafe extern "C" fn()>,
        Option<unsafe extern "C" fn()>,
    ) -> core::ffi::c_int =
        // SAFETY: Dlsym selects jit_pthread_atfork, whose nullable C handlers match exactly.
        unsafe { core::mem::transmute(core::ptr::with_exposed_provenance::<()>(usize::try_from(atfork).expect("native pointer"))) };
    // SAFETY: glibc accepts absent handlers for all three phases.
    assert_eq!(unsafe { atfork_fn(None, None, None) }, 0);

    // Live `__dso_handle` proof for pure-JIT runs: `atexit` binds against the exact same
    // `GUEST_DSO_HANDLE` that `LauncherOwn::intercept("__dso_handle")` returns.
    static JIT_ATEXIT_CALLS: AtomicUsize = AtomicUsize::new(0);
    // SAFETY: the zero-argument C callback only increments a process-lifetime counter.
    unsafe extern "C" fn on_jit_atexit() {
        JIT_ATEXIT_CALLS.fetch_add(1, Ordering::SeqCst);
    }
    let atexit_addr = Dlsym.address("atexit", c"atexit").expect("`Dlsym` resolves `atexit`");
    // SAFETY: the declared libc function takes a single callback.
    let host_atexit = unsafe { crate::fn_address::<unsafe extern "C" fn(_) -> _>(atexit) };
    assert_ne!(atexit_addr, host_atexit);
    let atexit_fn: unsafe extern "C" fn(Option<unsafe extern "C" fn()>) -> core::ffi::c_int =
        // SAFETY: Dlsym selects jit_atexit, which accepts a nullable void(void) callback.
        unsafe { core::mem::transmute(core::ptr::with_exposed_provenance::<()>(usize::try_from(atexit_addr).expect("native pointer"))) };
    // SAFETY: the callback and atomic counter live for the process and cannot unwind.
    assert_eq!(unsafe { atexit_fn(Some(on_jit_atexit)) }, 0);
    assert_eq!(JIT_ATEXIT_CALLS.load(Ordering::SeqCst), 0);

    let mut own = LauncherOwn::new(Dlsym);
    let guest_dso = own.intercept("__dso_handle").expect("guest __dso_handle");
    // SAFETY: LauncherOwn exposed the static guest handle used to register the live callback.
    unsafe { __cxa_finalize(core::ptr::with_exposed_provenance_mut(usize::try_from(guest_dso).expect("native pointer"))) };
    assert_eq!(JIT_ATEXIT_CALLS.load(Ordering::SeqCst), 1, "`__cxa_finalize(__dso_handle)` must run JIT guest `atexit`");

    assert!(Dlsym.address("at_quick_exit", c"at_quick_exit").is_ok());
    assert!(Dlsym.address("__stack_chk_fail_local", c"__stack_chk_fail_local").is_ok());

    // LauncherOwn delegates cleanly; comptime Table still walls off unlisted symbols.
    assert_eq!(own.address("pthread_atfork", c"pthread_atfork"), Ok(atfork));
    assert_eq!(
        Table::no_data(Os::Linux).address("pthread_atfork", c"pthread_atfork"),
        Err(BindError::NotInTable)
    );
    assert_eq!(
        Dlsym.address("blaze_no_such_nonshared_symbol", c"blaze_no_such_nonshared_symbol"),
        Err(BindError::NotFound)
    );
}
