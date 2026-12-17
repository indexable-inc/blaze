//! The program's own threads, told to the core.
//!
//! The core frees a replaced body only once every thread alive when it was unlinked has
//! reported or ended (`blaze_launch::launch`), so it must know of every thread that can run
//! the program's code. A thread the program starts is started through [`create`], which the
//! records bind the program's `pthread_create` to (`records::own`): the parent announces the
//! birth (`Shared::birth`, which loads the epoch first) and only then starts the thread, and
//! the new thread begins as a [`Mutator`] before it runs a byte of the program.
//!
//! When a thread is said to have ended: by a pthread key's destructor, on the last round the
//! system gives destructors (POSIX: at least four), re-armed until then. The program's own
//! thread-local destructors run in such rounds too and are the program's code, so the thread
//! is not "in no code any more" until they are done; a destructor that runs in the last
//! round after this one is the gap, and is not proven closed. A thread that ends without
//! running destructors (`pthread_exit` from a signal handler is the textbook case) is never
//! said to have ended and holds every batch from then on: memory, not safety.
//!
//! A thread nothing here started (one a C library spawns, which then calls back into the
//! program) is not known and is not waited for: not built (`Launch::thread_found` is the
//! core's side of it).

#[cfg(unix)]
use core::ffi::c_void;
#[cfg(target_os = "linux")]
use core::sync::atomic::AtomicBool;
#[cfg(target_os = "linux")]
use core::sync::atomic::AtomicPtr;
#[cfg(unix)]
use core::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

#[cfg(unix)]
use blaze_sys::posix::thread;

#[cfg(unix)]
use crate::table::Birth;
use crate::table::{Mutator, Shared};

/// The pthread destructor key (encoded as key + 1), and on Linux the process
/// exit quiesce hook's registration flag and leaked [`Shared`].
#[cfg(unix)]
struct ThreadState {
    #[cfg(target_os = "linux")]
    shared: AtomicPtr<Shared>,
    key: AtomicUsize,
    #[cfg(target_os = "linux")]
    exit_quiesce_registered: AtomicBool,
}

#[cfg(unix)]
static STATE: ThreadState = ThreadState {
    #[cfg(target_os = "linux")]
    shared: AtomicPtr::new(core::ptr::null_mut()),
    key: AtomicUsize::new(0),
    #[cfg(target_os = "linux")]
    exit_quiesce_registered: AtomicBool::new(false),
};

/// Returns the launcher's adopted [`Shared`] once [`adopt`] has run, or `None` before adoption.
#[cfg(target_os = "linux")]
pub(crate) fn adopted_shared() -> Option<&'static Shared> {
    let ptr = STATE.shared.load(Ordering::Acquire);
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `adopt` stored a leaked `Arc::into_raw` count that lives for the process.
    Some(unsafe { &*ptr })
}

/// Claims the one-time Linux `__cxa_atexit` quiesce registration slot.
#[cfg(target_os = "linux")]
pub(crate) fn claim_exit_quiesce_registration() -> bool {
    STATE
        .exit_quiesce_registered
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
}

/// Releases the one-time Linux `__cxa_atexit` registration slot if `__cxa_atexit` failed.
#[cfg(target_os = "linux")]
pub(crate) fn unclaim_exit_quiesce_registration() {
    STATE.exit_quiesce_registered.store(false, Ordering::Release);
}

/// Inherit the parent's run at pthread_create, before a detached child can outlive
/// its parent. The process-wide Shared pointer may already name a different run.
#[cfg(unix)]
#[thread_local]
static RUN: core::cell::RefCell<Option<Arc<crate::unwind_reg::RunRegistry>>> = core::cell::RefCell::new(None);

/// The same mutator's launcher. A concurrent adoption may change the process exit
/// hook's target, but must never redirect this thread's children to another epoch.
#[cfg(unix)]
#[thread_local]
static LAUNCHER: core::cell::RefCell<Option<Arc<Shared>>> = core::cell::RefCell::new(None);

#[cfg(unix)]
struct RunScope {
    previous: Option<Arc<crate::unwind_reg::RunRegistry>>,
    here: core::marker::PhantomData<*const ()>,
}

#[cfg(unix)]
impl RunScope {
    fn inherit() -> Option<Arc<crate::unwind_reg::RunRegistry>> {
        RUN.borrow().clone()
    }

    fn enter(run: Arc<crate::unwind_reg::RunRegistry>) -> Self {
        Self { previous: RUN.replace(Some(run)), here: core::marker::PhantomData }
    }
}

#[cfg(unix)]
impl Drop for RunScope {
    fn drop(&mut self) {
        drop(RUN.replace(self.previous.take()));
    }
}

/// A thread's [`Mutator`] and how many destructor rounds have passed.
#[cfg(unix)]
struct Ending {
    run: Option<RunScope>,
    me: Mutator,
    rounds: u8,
    /// The thread's registration with the sampler (sample/register.rs), given back at its end
    /// before its `Mutator` says it ended.
    sampled: Option<crate::sample::register::Entered>,
}

/// The rounds a thread's end waits through: the program's destructors run in the earlier.
#[cfg(unix)]
pub(crate) const ROUNDS: u8 = 4;

/// Scoped primary-thread adoption handle returned by [`adopt_scoped`]: leaves the sampler
/// strictly before dropping its [`Mutator`] (matching [`ended`]), or keeps both alive until
/// process exit when forgotten via `core::mem::forget` (`End::Exit`).
pub struct AdoptedMain {
    #[cfg(unix)]
    run: Option<RunScope>,
    #[cfg(unix)]
    sampled: Option<crate::sample::register::Entered>,
    mutator: Option<Mutator>,
}

impl AdoptedMain {
    #[cfg(unix)]
    pub(crate) fn with_run(mut self, run: Arc<crate::unwind_reg::RunRegistry>) -> Self {
        self.run = Some(RunScope::enter(run));
        self
    }

    /// Transfers this thread's [`Mutator`] and sampler registration onto `STATE.key`'s
    /// `ROUNDS`-round pthread destructor ([`ended`]) so guest TLS destructors (including the
    /// indexed-TLS `ender` stub) execute while this thread is still an active mutator.
    /// A failed binding must stop before the mutator can retire under live destructors.
    #[cfg(unix)]
    pub fn defer_until_thread_exit(mut self) {
        let Some(me) = self.mutator.take() else { return };
        let sampled = self.sampled.take();
        // alloc: kept through the last destructor round.
        let ending = Box::into_raw(Box::new(Ending { run: self.run.take(), me, rounds: 0, sampled }));
        // SAFETY: this thread owns the new Ending until its destructor runs.
        unsafe { arm_ending(ending) };
    }
}

impl Drop for AdoptedMain {
    fn drop(&mut self) {
        #[cfg(unix)]
        if let Some(entered) = self.sampled.take() {
            crate::sample::register::leave(entered);
        }
        #[cfg(unix)]
        if self.mutator.is_some() {
            drop(LAUNCHER.take());
        }
        drop(self.mutator.take());
    }
}

#[cfg(unix)]
pub(crate) fn ensure_key(
    slot: &AtomicUsize,
    destructor: Option<unsafe extern "C" fn(*mut c_void)>,
) -> Result<thread::pthread_key_t, i32> {
    let existing = slot.load(Ordering::Acquire);
    if existing != 0 {
        return Ok((existing - 1) as thread::pthread_key_t);
    }
    #[cfg(target_os = "macos")]
    let key = thread::key_create(destructor).map_err(|error| i32::from(error.raw()))?;
    #[cfg(not(target_os = "macos"))]
    let key = {
        let mut key: thread::pthread_key_t = 0;
        // SAFETY: `key` is a live local the call fills; `destructor` has the key's signature
        // and lives as long as the process.
        let refused = unsafe { thread::pthread_key_create(&mut key, destructor) };
        if refused != 0 {
            return Err(refused);
        }
        key
    };
    let Some(encoded) = (key as usize).checked_add(1) else {
        crate::stub_wait::Line::new().text("blaze: pthread key exceeds launcher key range\n").stop();
    };
    match slot.compare_exchange(0, encoded, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => Ok(key),
        Err(winner) => {
            #[cfg(target_os = "macos")]
            thread::key_delete(key).map_err(|error| i32::from(error.raw()))?;
            #[cfg(not(target_os = "macos"))]
            {
                // SAFETY: this losing key was never published or bound to any thread.
                let refused = unsafe { thread::pthread_key_delete(key) };
                if refused != 0 {
                    return Err(refused);
                }
            }
            Ok((winner - 1) as thread::pthread_key_t)
        }
    }
}

#[cfg(unix)]
fn adopt_parts(shared: &Arc<Shared>) -> Result<(Mutator, Option<crate::sample::register::Entered>), i32> {
    if LAUNCHER.borrow().is_some() {
        return Err(i32::from(blaze_sys::Errno::Busy.raw()));
    }
    ensure_key(&STATE.key, Some(ended))?;
    // The Linux exit hook can load this pointer even after the entry thread exits.
    #[cfg(target_os = "linux")]
    STATE.shared.store(Arc::into_raw(Arc::clone(shared)).cast_mut(), Ordering::Release);
    let me = shared.birth().begin();
    *LAUNCHER.borrow_mut() = Some(Arc::clone(shared));
    let sampled = crate::sample::register::enter(me.thread().0);
    Ok((me, sampled))
}

/// Like [`adopt`], returning an [`AdoptedMain`] guard that cleanly unregisters the calling thread
/// from the sampler on drop (used when `run_mode` executes guest `main()` on a dedicated 64 MiB
/// stack thread and returns via `End::Return`).
#[cfg(unix)]
pub fn adopt_scoped(shared: &Arc<Shared>) -> Result<AdoptedMain, i32> {
    let (me, sampled) = adopt_parts(shared)?;
    Ok(AdoptedMain { run: None, sampled, mutator: Some(me) })
}

/// Registers the calling thread as an active [`Mutator`] on Windows for the duration of an
/// in-process JIT run, unregistering cleanly on drop.
#[cfg(windows)]
pub fn adopt_scoped(shared: &Arc<Shared>) -> Result<AdoptedMain, i32> {
    let me = shared.birth().begin();
    Ok(AdoptedMain { mutator: Some(me) })
}

/// Makes this thread's launcher the one [`create`] tells of new threads, and gives the
/// calling thread (the program's main thread) its [`Mutator`], which it keeps until the
/// process ends. Called once, before any of the program's code runs.
#[cfg(unix)]
pub fn adopt(shared: &Arc<Shared>) -> Result<Mutator, i32> {
    let (me, sampled) = adopt_parts(shared)?;
    // The main thread is sampled for the life of the process (D100 point 4).
    if let Some(entered) = sampled {
        core::mem::forget(entered);
    }
    Ok(me)
}

/// # Safety
/// The calling thread owns this boxed Ending and transfers it to the key.
#[cfg(unix)]
// SAFETY: callers hand off a unique Box::into_raw value on its owning thread.
unsafe fn arm_ending(ending: *mut Ending) {
    let Some(key) = STATE.key.load(Ordering::Acquire).checked_sub(1) else {
        crate::stub_wait::Line::new().text("blaze: missing guest pthread teardown key\n").stop();
    };
    // SAFETY: adoption published this key with the Ending destructor.
    unsafe { bind_key(key as thread::pthread_key_t, ending.cast()) };
}

/// Returning with an unbound table loses TLS identity. Returning with an unbound
/// Ending can retire guest code while subsequent destructors still execute it.
///
/// # Safety
/// The key is live and its destructor owns the value on success.
#[cfg(unix)]
// SAFETY: the caller transfers a value matching this live key's destructor.
pub(crate) unsafe fn bind_key(key: thread::pthread_key_t, value: *mut c_void) {
    #[cfg(target_os = "macos")]
    // SAFETY: the caller supplies a live key and its matching value.
    let errno = match unsafe { thread::set_specific(key, value) } {
        Ok(()) => 0,
        Err(error) => i32::from(error.raw()),
    };
    #[cfg(not(target_os = "macos"))]
    // SAFETY: the caller supplies a live key and its matching value.
    let errno = unsafe { thread::pthread_setspecific(key, value) };
    require_binding(errno, |error| {
        crate::stub_wait::Line::new()
            .text("blaze: pthread_setspecific failed with errno ")
            .number(error as u64)
            .text("\n")
            .stop()
    });
}

#[cfg(unix)]
fn require_binding(errno: i32, stop: fn(i32) -> !) {
    if errno != 0 {
        stop(errno);
    }
}

/// The key's destructor: `ending` is the ending thread's [`Ending`].
#[cfg(unix)]
// SAFETY: pthread clears the binding before passing its non-null value back
// to this callback on the same thread. Only arm_ending installs this key's value.
unsafe extern "C" fn ended(ending: *mut c_void) {
    let ending = ending.cast::<Ending>();
    // SAFETY: run or defer_until_thread_exit boxed this Ending and transferred
    // exclusive access to this destructor until the key is rearmed.
    let rounds = unsafe { &mut (*ending).rounds };
    *rounds += 1;
    if *rounds < ROUNDS {
        // SAFETY: this thread still owns the Ending, now unbound by pthread.
        unsafe { arm_ending(ending) };
        return;
    }
    // SAFETY: the box came from arm_ending's caller and is never rebound this round.
    let Ending { run: _run, me, rounds: _, sampled } = *unsafe { Box::from_raw(ending) };
    // The sampler stops stopping this thread before the core is told it ended.
    if let Some(entered) = sampled {
        crate::sample::register::leave(entered);
    }
    crate::telemetry::emit_lossy(crate::telemetry::Event::thread_lifecycle(
        crate::telemetry::current_thread_id(),
        false,
        crate::telemetry::now_ns(),
    ));
    drop(LAUNCHER.take());
    drop(me);
}

/// What a new thread is started with.
#[cfg(unix)]
struct Born {
    registry: Option<Arc<crate::unwind_reg::RunRegistry>>,
    birth: Birth,
    start: extern "C" fn(*mut c_void) -> *mut c_void,
    arg: *mut c_void,
    parent_tid: u32,
    spawn_frames: [u64; 3],
}

/// The new thread's first function: begins as a mutator, then runs the program's.
#[cfg(unix)]
extern "C" fn run(born: *mut c_void) -> *mut c_void {
    // SAFETY: `born` is the `Born` `create` boxed for exactly this thread.
    let Born { registry, birth, start, arg, parent_tid, spawn_frames } = *unsafe { Box::from_raw(born.cast::<Born>()) };
    let me = birth.begin();
    *LAUNCHER.borrow_mut() = Some(Arc::clone(me.shared()));
    // Registered with the sampler (its port or CPU timer, its stack bounds) before a byte of the
    // program runs on this thread.
    let sampled = crate::sample::register::enter(me.thread().0);
    crate::telemetry::emit_lossy(crate::telemetry::Event::thread_birth(
        crate::telemetry::current_thread_id(),
        crate::telemetry::now_ns(),
        parent_tid,
        spawn_frames,
    ));
    // alloc: one `Ending` a thread, freed by the key's destructor as the thread ends.
    let ending = Box::into_raw(Box::new(Ending { run: registry.map(RunScope::enter), me, rounds: 0, sampled }));
    // SAFETY: this thread owns the new Ending until its destructor runs.
    unsafe { arm_ending(ending) };
    start(arg)
}

/// `pthread_create`, as the program's code calls it under the launcher: the same, with the
/// thread's birth announced first.
///
/// # Safety
///
/// As `pthread_create`'s: `thread` and `attr` as it takes them, `start` a function the new
/// thread may run with `arg` without unwinding across the C boundary. The caller
/// is an adopted guest thread. Guest destructors must finish before the final
/// launcher teardown round, including uses of pointers to guest TLS storage.
#[cfg(unix)]
// SAFETY: the guest provides pthread_create's output, attributes and callback
// lifetimes, including ownership of arg on the new thread after success.
pub unsafe extern "C" fn create(
    thread: *mut thread::pthread_t,
    attr: *const thread::pthread_attr_t,
    start: extern "C" fn(*mut c_void) -> *mut c_void,
    arg: *mut c_void,
) -> core::ffi::c_int {
    let Some(shared) = LAUNCHER.borrow().clone() else {
        crate::stub_wait::Line::new().text("blaze: pthread_create outside an adopted guest thread\n").stop();
    };
    // alloc: what the new thread begins with, freed by it.
    let parent_tid = crate::telemetry::current_thread_id();
    let spawn_frames = crate::telemetry::capture_caller_frames(1);
    let registry = RunScope::inherit();
    let born = Box::into_raw(Box::new(Born { registry, birth: shared.birth(), start, arg, parent_tid, spawn_frames }));
    // SAFETY: `thread` is writable and `attr` is null or initialized per the caller's contract;
    // `run` takes ownership of `born`.
    let refused = unsafe { thread::pthread_create(thread, attr, run, born.cast()) };
    if refused != 0 {
        // No thread took the box: dropped, its `Birth` says the thread ended.
        // SAFETY: boxed above and handed to no thread.
        drop(unsafe { Box::from_raw(born) });
    }
    refused
}

#[cfg(all(test, unix))]
#[test]
fn inherited_run_outlives_parent_until_child_teardown() {
    let run = crate::unwind_reg::RunRegistry::install(1, blaze_own::SharedAlloc::global()).expect("run");
    let weak = Arc::downgrade(&run);
    let parent = RunScope::enter(run);
    // The child has been announced but has not begun when the parent returns.
    let pending = RunScope::inherit().expect("child inherits the run");
    drop(parent);
    assert!(RunScope::inherit().is_none());
    std::thread::scope(|scope| {
        scope.spawn(move || {
            let child = RunScope::enter(pending);
            assert!(RunScope::inherit().is_some());
            drop(child);
            assert!(RunScope::inherit().is_none());
        }).join().expect("child");
    });
    assert!(weak.upgrade().is_none());
}

#[cfg(all(test, unix))]
#[test]
fn refused_binding_cannot_return_to_guest_or_finish_retirement() {
    fn refused(errno: i32) -> ! {
        std::panic::panic_any(errno)
    }
    require_binding(0, refused);
    let error = std::panic::catch_unwind(|| require_binding(12, refused)).expect_err("must stop");
    assert_eq!(error.downcast_ref::<i32>(), Some(&12));
}

#[cfg(all(test, unix))]
#[test]
fn concurrent_launchers_share_one_tls_key() {
    let slot = AtomicUsize::new(0);
    let barrier = std::sync::Barrier::new(2);
    let acquire = || {
        barrier.wait();
        ensure_key(&slot, None).expect("create key")
    };
    let key = std::thread::scope(|scope| {
        let other = scope.spawn(&acquire);
        let key = acquire();
        assert_eq!(other.join().expect("concurrent launcher"), key);
        key
    });
    assert_eq!(slot.load(Ordering::Acquire), key as usize + 1);
    #[cfg(target_os = "macos")]
    thread::key_delete(key).expect("delete test key");
    #[cfg(not(target_os = "macos"))]
    // SAFETY: neither caller bound this test-only key and both have finished.
    assert_eq!(unsafe { thread::pthread_key_delete(key) }, 0);
}
