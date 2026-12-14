//! What a program thread shares with the control thread: the slot words, the published
//! epoch, and the one queue everything a thread says goes into.
//!
//! A program thread does three things and no other. It **loads a word** and jumps to it
//! (every call; in machine code, [`Shared::target`] for a caller written in Rust). It **fires a
//! stub** ([`resolve`]): asks the control thread for code in a parent-driven run, or reports an
//! unbundled symbol in a hot bundle. It **reports**
//! at a safepoint ([`Mutator::safepoint`]): the epoch it loaded, then the frames of its own
//! stack that lie in the code area. It never writes a word, the epoch or code.
//!
//! A thread is known from before it runs: its parent calls [`Shared::birth`], which loads the
//! epoch and announces the birth, and only then starts it; the thread turns the [`Birth`]
//! into its [`Mutator`], whose drop says the thread ended. This is the order the core asks
//! of its driver (`blaze_launch::launch`, "The driver's part").

use core::cell::Cell;
#[cfg(target_os = "macos")]
use core::ffi::c_char;
#[cfg(unix)]
use core::ffi::c_int;
use core::ffi::c_void;
use core::marker::PhantomData;
use core::ops::Range;
#[cfg(target_os = "macos")]
use core::sync::atomic::AtomicI32;
#[cfg(any(target_os = "macos", target_os = "linux"))]
use core::sync::atomic::AtomicPtr;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use blaze_launch::{Frame, FrameKind, Slot, Thread};
use blaze_own::SharedAlloc;
use blaze_own::blaze_int::Cast;
use blaze_queue::SegQueue;

use blaze_core::wait::{Clock, Deadline, Monotonic, Waited};

#[cfg(unix)]
use crate::run_mode::RunModeError;
use crate::stub_wait::{self, Answer, Waiters};
use crate::{arch, sys};

/// What a thread tells the core.
#[derive(Debug)]
pub enum Told {
    /// A thread will begin, its parent having loaded `epoch`.
    Began { thread: Thread, epoch: u64 },
    Ended { thread: Thread },
    /// A thread's stack as it was after the thread loaded `epoch`.
    Report { thread: Thread, epoch: u64, frames: SharedBuffer<Frame>, complete: bool },
}

/// What the control thread's queue holds.
#[derive(Debug)]
pub enum Event {
    Thread(Told),
    /// A stub fired: `thread` waits in row `row` of the stub waiters for `slot`'s code, and
    /// is answered once, through `Waiters::answer` (stub_wait.rs).
    Need { slot: Slot, thread: Thread, row: u32 },
    /// One frame's item from the daemon.
    Frame(Box<[u8]>),
    /// The daemon's socket ended, and why.
    Closed(String),
    /// Main returned and requests a synchronous flush of hot counters & real call-count heat
    /// before process exit.
    Flush,
    /// The control thread is to return.
    Stop,
}

type Storage<'a, T> = (blaze_own::cap::Vec<T>, SharedAlloc<'a>);

/// An owning guard for a capability vector crossing the control-thread queue.
/// The shared provider outlives producers, consumers and queued messages.
pub struct SharedBuffer<T>(blaze_own::LinearGuard<Storage<'static, T>, for<'a> fn(Storage<'a, T>)>);

impl<T> SharedBuffer<T> {
    pub(crate) fn new(alloc: SharedAlloc<'static>) -> Self {
        fn release<T>(#[blaze::consumes] (items, alloc): Storage<'_, T>) {
            with alloc = alloc.local() { items.free() };
        }
        let cleanup: for<'a> fn(Storage<'a, T>) = release::<T>;
        Self(blaze_own::LinearGuard::new((blaze_own::cap::Vec::new(), alloc), cleanup))
    }

    pub fn as_slice(&self) -> &[T] {
        self.0.0.as_slice()
    }

    pub(crate) fn get_mut(&mut self) -> &mut blaze_own::cap::Vec<T> {
        &mut self.0.0
    }

    pub(crate) fn alloc(&self) -> blaze_own::Alloc<'static> {
        self.0.1.local()
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for SharedBuffer<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_slice(), f)
    }
}

/// The words, the epoch and the queue of one launcher.
pub struct Shared {
    /// Readers pin the driver's code and slot mapping through the final Arc drop.
    pub(crate) deferred_code: std::sync::Mutex<Option<crate::drive::DeferredCode>>,
    /// The address of slot 0's word, in the launcher's mapping: word `n` is 8 bytes times `n`
    /// further. Stored only by the control thread (`sys::Code::store`), and only for a
    /// declared slot; the word of a slot not yet declared is zero.
    table: usize,
    /// How many words the table has.
    slots: u32,
    /// The epoch last published. Stored only by the control thread.
    pub(crate) epoch: AtomicU64,
    /// How many batches wait to be cleared: a safepoint reports only while this is not zero.
    pub(crate) waiting: AtomicU64,
    /// The last thread id given out. 0 is no thread's.
    threads: AtomicU64,
    /// The addresses of the code area.
    area: Range<usize>,
    /// The address of the stub region.
    stubs: usize,
    /// Bundle-only cold slots in slot order, written during loading before the resolver
    /// context is installed. Parent-driven stubs instead ask the control thread for code.
    #[cfg(unix)]
    bundle_cold: Option<SharedBuffer<(Slot, [u8; 32])>>,
    /// The address of slot 0's entry thunk.
    thunks: usize,
    /// What threads say to the control thread, in the order they said it. A queue, not a
    /// channel: a program thread says things here at any point of its life, its end included
    /// (`sys::Handoff` says why that rules a channel out). A stub's need is not here: it is a
    /// row of `waiters`, which allocates nothing.
    /// Its segments are made in the allocator [`Shared::new`] was handed: one that crosses
    /// threads and lives for the process, as the `Shared` does.
    queue: SegQueue<Event, SharedAlloc<'static>>,
    report_alloc: SharedAlloc<'static>,
    /// The control thread's bell: a counter each [`Shared::ring`] adds one to and wakes
    /// (`blaze_core::wait::wake_shared`), which the control thread sleeps on in
    /// [`Shared::wait`]. One word for the queue and the waiters' ring alike, so a stub (which
    /// may run in a signal handler) rings it with an atomic add and a kernel wake: no lock,
    /// no allocation.
    bell: AtomicU64,
    /// The rows stubs wait in, reserved at the start (stub_wait.rs, THREADS.md D6).
    pub(crate) waiters: Waiters,
    /// The process the launcher was made in: a forked child of it has these words and no
    /// control thread.
    #[cfg(unix)]
    pid: u32,
    /// Darwin argument cells shared by the guest's accessors and lazy initializers.
    #[cfg(target_os = "macos")]
    guest_argc: AtomicI32,
    #[cfg(target_os = "macos")]
    guest_argv: AtomicPtr<*const c_char>,
    /// Pending lazy native library initializers published by the control thread and run once
    /// by the waking mutator thread in [`resolve`] before entering the newly bound foreign code.
    native_inits: OnceLock<crate::native_lib::Loaded>,
    native_init_state: AtomicU64,
    /// Generation counter incremented + woken by the control thread after completing [`Event::Flush`].
    flush_done: AtomicU64,
    /// Set once teardown begins so the control thread and socket reader stop accepting new work
    /// immediately (before `_dl_fini` tears down `libgcc_s` unwind btrees on Linux).
    stopping: AtomicBool,
    /// Generation counter incremented + woken when the control thread finishes exiting.
    stopped: AtomicU64,
    /// `true` while [`ExitQuiesceGuard`] is armed for this launcher on Linux.
    #[cfg(target_os = "linux")]
    quiesce_armed: AtomicBool,
}

/// The id of the thread, once it began as a [`Mutator`]; else 0, or [`CONTROL_THREAD_ID`] while
/// running a launcher control loop. The language's thread-local (no destructor): one word of the
/// thread's static TLS block, readable to the thread's last instruction, so a stub firing as the
/// thread ends still reads it (no `try_with` needed).
#[thread_local]
static CURRENT: Cell<u64> = Cell::new(0);

// The low bits are also visible to wait_word's 32-bit kernel comparison.
// Running carries the owner in the same CAS, so even a reentrant signal
// handler can never observe a running initializer without an owner.
const INIT_PENDING: u64 = 0;
const INIT_RUNNING: u64 = 1;
const INIT_DONE: u64 = 2;
const INIT_FAILED: u64 = 3;

struct NativeInitGuard<'a> {
    state: &'a AtomicU64,
    outcome: u64,
}

impl Drop for NativeInitGuard<'_> {
    fn drop(&mut self) {
        self.state.store(self.outcome, Ordering::Release);
        stub_wait::wake_word(self.state);
    }
}

/// Sentinel value stored in [`CURRENT`] while running a launcher control loop.
const CONTROL_THREAD_ID: u64 = u64::MAX;

/// An exit on a control thread must still quiesce the other launches.
#[cfg(any(target_os = "linux", test))]
#[thread_local]
static CONTROL: Cell<*const Shared> = Cell::new(core::ptr::null());

/// Load a live, 8-aligned slot or body word through the read-only execution view.
/// AtomicUsize::from_ptr requires write access even for a load.
// SAFETY: callers guarantee the mapping and alignment and only atomic stores race this load.
#[inline]
pub(crate) unsafe fn load_run_word(word: usize) -> usize {
    let target: usize;
    // SAFETY: the caller provides a live aligned word. Both instructions load one
    // atomic word matching Code::store. x86 MOV is acquire under TSO. The default
    // asm memory clobber keeps subsequent accesses after the load on both targets.
    unsafe {
        #[cfg(target_arch = "aarch64")]
        core::arch::asm!("ldar {}, [{}]", out(reg) target, in(reg) word, options(nostack, preserves_flags));
        #[cfg(target_arch = "x86_64")]
        core::arch::asm!("mov {}, qword ptr [{}]", out(reg) target, in(reg) word, options(nostack, preserves_flags));
    }
    target
}

impl Shared {
    /// `table` is the address of `slots` words, `stubs` that of the stub region's head and
    /// `thunks` that of slot 0's entry thunk, all in a `sys::Code` mapping kept live
    /// until every user has quiesced; `area` is the code area's addresses.
    /// `waiters` are the rows a stub waits in (`Waiters::reserve`); `alloc` is what the queue's
    /// segments are made in.
    pub(crate) fn new(
        slots: u32,
        table: usize,
        stubs: usize,
        thunks: usize,
        area: Range<usize>,
        waiters: Waiters,
        alloc: SharedAlloc<'static>,
    ) -> Shared {
        Shared {
            deferred_code: std::sync::Mutex::new(None),
            table,
            slots,
            epoch: AtomicU64::new(0),
            waiting: AtomicU64::new(0),
            threads: AtomicU64::new(0),
            area,
            stubs,
            #[cfg(unix)]
            bundle_cold: None,
            thunks,
            queue: SegQueue::new_in(alloc),
            report_alloc: alloc,
            bell: AtomicU64::new(0),
            waiters,
            #[cfg(unix)]
            pid: blaze_sys::posix::thread::getpid().cast_unsigned(),
            #[cfg(target_os = "macos")]
            guest_argc: AtomicI32::new(0),
            #[cfg(target_os = "macos")]
            guest_argv: AtomicPtr::new(core::ptr::null_mut()),
            native_inits: OnceLock::new(),
            native_init_state: AtomicU64::new(INIT_PENDING),
            flush_done: AtomicU64::new(0),
            stopping: AtomicBool::new(false),
            stopped: AtomicU64::new(0),
            #[cfg(target_os = "linux")]
            quiesce_armed: AtomicBool::new(false),
        }
    }

    #[cfg(unix)]
    pub(crate) fn for_bundle(mut self, alloc: SharedAlloc<'static>) -> Self {
        self.bundle_cold = Some(SharedBuffer::new(alloc));
        self
    }

    #[cfg(unix)]
    pub(crate) fn add_bundle_cold(&mut self, slot: Slot, symbol: [u8; 32]) -> Result<(), RunModeError> {
        let cold = self.bundle_cold.as_mut().ok_or(RunModeError::BootImage { why: "missing bundle resolver context" })?;
        with alloc = cold.alloc() { cold.get_mut().try_push((slot, symbol)) }
            .map_err(|failure| RunModeError::BootImage {
                why: match failure.why {
                    blaze_own::AllocFailure::CapacityOverflow { .. } => "bundle cold symbol table capacity overflow",
                    blaze_own::AllocFailure::Refused { .. } => "allocator refused the bundle cold symbol table",
                },
            })
    }

    #[cfg(unix)]
    pub(crate) fn bundle_cold_symbol(&self, slot: Slot) -> Option<&[u8; 32]> {
        let cold = self.bundle_cold.as_ref()?.as_slice();
        let index = cold.binary_search_by_key(&slot.0, |(slot, _)| slot.0).ok()?;
        cold.get(index).map(|(_, symbol)| symbol)
    }

    /// Called once after placing `Shared` in its Arc and before starting the guest.
    /// The returned addresses stay valid for the same lifetime as the resolver context.
    #[cfg(target_os = "macos")]
    pub(crate) fn install_guest_args(&self, argc: i32, argv: *const *const c_char) -> [usize; 2] {
        self.guest_argc.store(argc, Ordering::Relaxed);
        self.guest_argv.store(argv.cast_mut(), Ordering::Release);
        [self.guest_argc.as_ptr().expose_provenance(), self.guest_argv.as_ptr().expose_provenance()]
    }

    /// Publishes a lazily loaded native library's initializer list so the waking mutator thread
    /// runs it once before executing the newly bound foreign function.
    pub(crate) fn publish_lazy_inits(
        &self,
        loaded: crate::native_lib::Loaded,
    ) -> Result<(), crate::native_lib::NativeError> {
        if loaded.inits == 0 {
            return Ok(());
        }
        // The launch protocol names one native library. Never mix a previous
        // list's count with a new address or lose the loader's record identity.
        self.native_inits.set(loaded).map_err(|duplicate| crate::native_lib::NativeError::Twice {
            record: duplicate.record,
        })
    }

    /// Only the initializer itself may resolve another stub before completion.
    /// Use the aligned TLS cell's address as a live thread identity since its
    /// contents can be zero on multiple unregistered threads.
    fn ensure_native_inits(&self, slot: Slot, loaded: crate::native_lib::Loaded) {
        let state = &self.native_init_state;
        if state.load(Ordering::Acquire) == INIT_DONE {
            return;
        }
        let owner = crate::wide(CURRENT.as_ptr().addr()) | INIT_RUNNING;
        let mut observed = match state.compare_exchange(INIT_PENDING, owner, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => {
                // Unwinding publishes failure too. Never retry a partially run list.
                let mut guard = NativeInitGuard { state, outcome: INIT_FAILED };
                #[cfg(target_os = "macos")]
                let result = {
                    let argv = self.guest_argv.load(Ordering::Acquire);
                    crate::native_lib::run_inits_with(loaded, self.guest_argc.load(Ordering::Relaxed), argv)
                };
                #[cfg(not(target_os = "macos"))]
                let result = crate::native_lib::run_inits(loaded);
                if result.is_err() {
                    drop(guard);
                    stop(slot, "a lazily loaded native library initializer failed");
                }
                guard.outcome = INIT_DONE;
                return;
            }
            Err(value) => value,
        };
        if observed == owner || observed == INIT_DONE {
            return;
        }
        let clock = Monotonic::new();
        let deadline = Deadline::after(clock.now(), stub_wait::STUB_BOUND);
        while observed != INIT_DONE {
            if observed == INIT_FAILED {
                stop(slot, "a lazily loaded native library initializer failed");
            }
            match stub_wait::wait_word("lazy native initializers", state, observed, deadline, &clock) {
                Ok(Waited::Ready(())) => {}
                Ok(Waited::Deadline) => {
                    if state.load(Ordering::Acquire) == observed {
                        stop(slot, "timed out waiting for lazy native initializers");
                    }
                }
                Err(why) => {
                    let mut line = stub_wait::Line::new();
                    line.text("blaze: kernel wait for lazy native initializers failed at slot ")
                        .number(u64::from(slot.0));
                    if let Some(code) = why.raw_os_error() {
                        line.text(" with OS error ").number(u64::from(code.cast_unsigned()));
                    }
                    line.text("\n").stop()
                }
            }
            observed = state.load(Ordering::Acquire);
        }
    }

    /// The address of `slot`'s word, which is the slot's for the life of the process: what
    /// a call's instructions name. `None` past the table's end.
    pub fn word(&self, slot: Slot) -> Option<usize> {
        (slot.0 < self.slots).then(|| self.table + Cast::<u32, usize>::widen(slot.0) * 8)
    }

    /// What a call of `slot` loads from its word: the address it jumps to. Zero for a slot
    /// not yet declared, which nothing calls. `None` past the table's end.
    pub fn target(&self, slot: Slot) -> Option<usize> {
        let word = self.word(slot)?;
        // SAFETY: word() selects a live, 8-aligned slot updated only by Code::store.
        Some(unsafe { load_run_word(word) })
    }

    /// The address of `slot`'s entry thunk: the function's address, as a `fn` pointer holds
    /// it. Code is there once the slot is declared. `None` past the table's end.
    pub fn thunk(&self, slot: Slot) -> Option<usize> {
        (slot.0 < self.slots).then(|| self.thunks + Cast::<u32, usize>::widen(slot.0) * arch::THUNK)
    }

    /// The address of `slot`'s stub.
    pub(crate) fn stub(&self, slot: Slot) -> usize {
        self.stubs + arch::STUB_HEAD + Cast::<u32, usize>::widen(slot.0) * arch::STUB
    }

    /// Only exact stub entry addresses identify slots. `word` checks the table bound.
    fn stub_word(&self, stub: usize) -> Result<(Slot, usize), &'static str> {
        let offset = stub
            .checked_sub(self.stubs)
            .and_then(|delta| delta.checked_sub(arch::STUB_HEAD))
            .ok_or("before the first stub")?;
        if !offset.is_multiple_of(arch::STUB) {
            return Err("not aligned to a stub entry");
        }
        let slot = Slot(u32::try_from(offset / arch::STUB).map_err(|_| "slot index exceeds u32")?);
        let word = self.word(slot).ok_or("slot index outside the table")?;
        Ok((slot, word))
    }

    /// The epoch last published.
    pub fn epoch(&self) -> u64 {
        self.epoch.load(Ordering::SeqCst)
    }

    /// Puts `event` on the control thread's queue and rings its bell.
    pub(crate) fn send(&self, event: Event) {
        self.queue.push(event);
        self.ring();
    }

    /// Puts `event` on the queue without ringing: for a run of events one [`Shared::ring`]
    /// follows (the frames of one read of the daemon's socket: a launcher's start is some
    /// two hundred frames, and a wake of the control thread for each was most of its time).
    pub(crate) fn push(&self, event: Event) {
        self.queue.push(event);
    }

    /// Rings the control thread's bell: for what [`Shared::push`] queued, and for a row a stub
    /// pushed onto the waiters' ring. An atomic add and a kernel wake: what a stub in a signal
    /// handler may call.
    pub(crate) fn ring(&self) {
        // Release: what was pushed before is seen by the control thread's acquire of the bell.
        self.bell.fetch_add(1, Ordering::Release);
        stub_wait::wake_word(&self.bell);
    }

    /// The next event, when one is there: the queue first (a thread's birth before its need),
    /// then a row a stub pushed onto the waiters' ring.
    pub(crate) fn next(&self) -> Option<Event> {
        if let Some(event) = self.queue.pop() {
            return Some(event);
        }
        self.waiters.popped().map(|it| Event::Need { slot: Slot(it.slot), thread: Thread(it.thread), row: it.row })
    }

    /// How long the control thread sleeps before it looks again with nothing rung: a look,
    /// not a retry (an idle launcher waits as long as its program runs).
    const IDLE_LOOK: core::time::Duration = core::time::Duration::from_secs(60);

    /// Waits for the next event: the control thread's one wait while it has nothing to do.
    pub(crate) fn wait(&self) -> Event {
        let clock = Monotonic::new();
        loop {
            // The bell is read before the look: a ring after this load changes the word, so
            // the kernel's wait below returns at once rather than sleep past it.
            let rung = self.bell.load(Ordering::Acquire);
            if let Some(event) = self.next() {
                return event;
            }
            // The wait: for a thread to say something (a report, a stub's row, a frame of the
            // daemon's, the word to stop), to a look every `IDLE_LOOK`. The kernel compares
            // the bell's low half with `rung` as it blocks.
            let deadline = Deadline::after(clock.now(), Self::IDLE_LOOK);
            let waited = stub_wait::wait_word(
                "the launcher's control thread: its next event (table::Shared::wait)",
                &self.bell,
                rung,
                deadline,
                &clock,
            );
            if let Err(why) = waited {
                stop_control(&why);
            }
        }
    }

    /// Waits up to `timeout` for the next event, returning `None` if `timeout` elapses with no
    /// event queued (used by the zero-socket 1-process control loop in place of a socket reader
    /// thread's periodic tick).
    pub(crate) fn wait_timeout(&self, timeout: core::time::Duration) -> Option<Event> {
        let clock = Monotonic::new();
        let deadline = Deadline::after(clock.now(), timeout);
        loop {
            let rung = self.bell.load(Ordering::Acquire);
            if let Some(event) = self.next() {
                return Some(event);
            }
            match stub_wait::wait_word(
                "the launcher's in-process control thread: its next event (table::Shared::wait_timeout)",
                &self.bell,
                rung,
                deadline,
                &clock,
            ) {
                Ok(Waited::Ready(())) => {}
                Ok(Waited::Deadline) => return self.next(),
                Err(why) => stop_control(&why),
            }
        }
    }

    /// Tells the control thread (and socket reader) to stop and return from its loop.
    pub fn stop(&self) {
        self.stopping.store(true, Ordering::Release);
        self.send(Event::Stop);
    }

    /// Whether [`Shared::stop`] has been requested for this launcher.
    pub(crate) fn is_stopping(&self) -> bool {
        self.stopping.load(Ordering::Acquire)
    }

    /// Marks the calling thread as this launcher's control thread and returns an RAII guard that
    /// signals [`Shared::mark_stopped`] as the very last step of control-thread teardown.
    ///
    /// The guard owns a count so it may drop after the control loop's local Arc.
    pub(crate) fn enter_control_thread(self: &Arc<Self>) -> ControlExitGuard {
        CURRENT.set(CONTROL_THREAD_ID);
        #[cfg(any(target_os = "linux", test))]
        CONTROL.set(Arc::as_ptr(self));
        ControlExitGuard {
            shared: Arc::clone(self),
            #[cfg(target_os = "linux")]
            slot: CONTROLS.claim(self),
            here: PhantomData,
        }
    }

    /// Signals completion of control-thread teardown (called by [`ControlExitGuard::drop`]).
    pub(crate) fn mark_stopped(&self) {
        self.stopped.fetch_add(1, Ordering::Release);
        stub_wait::wake_word(&self.stopped);
    }

    /// Bounded kernel wait on `word` until its value differs from `before` or `timeout` elapses
    /// (Rule 18 bounded; shared by teardown flush and control-thread quiesce).
    fn wait_until_changed(&self, what: &'static str, word: &AtomicU64, before: u64, timeout: core::time::Duration) -> bool {
        let clock = Monotonic::new();
        let deadline = Deadline::after(clock.now(), timeout);
        while word.load(Ordering::Acquire) == before {
            match stub_wait::wait_word(what, word, before, deadline, &clock) {
                Ok(Waited::Ready(())) => {}
                Ok(Waited::Deadline) => return word.load(Ordering::Acquire) != before,
                Err(err) => {
                    // Teardown wait is bounded fail-open so exit/flush never hangs `_dl_fini`.
                    drop(err);
                    return word.load(Ordering::Acquire) != before;
                }
            }
        }
        true
    }

    /// Request shutdown of another control thread. A control exiting on
    /// its own stack cannot join itself.
    #[cfg(any(target_os = "linux", test))]
    fn request_control_stop(&self) {
        if core::ptr::eq(CONTROL.get(), self) {
            self.stopping.store(true, Ordering::Release);
        } else {
            self.stop();
        }
    }

    #[cfg(any(target_os = "linux", test))]
    fn wait_for_stop(&self, timeout: core::time::Duration) -> bool {
        if core::ptr::eq(CONTROL.get(), self) {
            return true;
        }
        self.wait_until_changed(
            "run mode: quiesce control thread before exit (table::Shared::wait_for_stop)",
            &self.stopped,
            0,
            timeout,
        )
    }

    /// Arms the Linux `atexit` teardown barrier so this launcher's control thread is stopped and
    /// joined strictly AFTER all guest `atexit` handlers and strictly BEFORE glibc `_dl_fini()`
    /// destroys `libgcc_s`'s unwind btrees (`release_registered_frames` -> `btree_destroy`).
    ///
    /// Dropping the returned [`ExitQuiesceGuard`] disarms the barrier (for `End::Return` / early
    /// error paths); when `exit(status)` runs, the stack does not unwind so the barrier stays armed.
    pub fn arm_exit_quiesce(&self) -> ExitQuiesceGuard<'_> {
        register_exit_quiesce();
        #[cfg(target_os = "linux")]
        {
            self.quiesce_armed.store(true, Ordering::Release);
            ExitQuiesceGuard { shared: self }
        }
        #[cfg(not(target_os = "linux"))]
        {
            ExitQuiesceGuard { _marker: PhantomData }
        }
    }

    /// Signals completion of an [`Event::Flush`] request from the control thread.
    pub(crate) fn mark_flushed(&self) {
        self.flush_done.fetch_add(1, Ordering::Release);
        stub_wait::wake_word(&self.flush_done);
    }

    /// Asks the control thread to flush hot counters & call-count heat to the parent socket and
    /// waits up to `timeout` (Rule 18 bounded) for the flush write to finish before `exit`.
    pub(crate) fn flush_and_wait(&self, timeout: core::time::Duration) {
        let before = self.flush_done.load(Ordering::Acquire);
        self.send(Event::Flush);
        self.wait_until_changed(
            "run mode: flush hot counters before exit (table::Shared::flush_and_wait)",
            &self.flush_done,
            before,
            timeout,
        );
    }

    /// A thread that is about to be started: loads the epoch, announces the birth, and gives
    /// what the new thread begins with. The caller starts the thread only after this returns.
    pub fn birth(self: &Arc<Self>) -> Birth {
        let epoch = self.epoch();
        let thread = Thread(self.threads.fetch_add(1, Ordering::Relaxed) + 1);
        self.send(Event::Thread(Told::Began { thread, epoch }));
        Birth { shared: Arc::clone(self), thread }
    }
}

/// RAII guard held as the outermost local of a launcher control thread: clears
/// [`CONTROL_THREAD_ID`] from [`CURRENT`] and wakes teardown waiters only after every
/// control-thread resource (including the socket reader and unwind writer) has been torn down.
pub(crate) struct ControlExitGuard {
    shared: Arc<Shared>,
    #[cfg(target_os = "linux")]
    slot: &'static ControlSlot,
    here: PhantomData<*const ()>,
}

impl Drop for ControlExitGuard {
    fn drop(&mut self) {
        CURRENT.set(0);
        #[cfg(any(target_os = "linux", test))]
        CONTROL.set(core::ptr::null());
        self.shared.mark_stopped();
        #[cfg(target_os = "linux")]
        if let Ok(raw) = self.slot.shared.compare_exchange(
            Arc::as_ptr(&self.shared).cast_mut(),
            core::ptr::null_mut(),
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            // SAFETY: the successful removal takes back claim's one Arc count.
            // If exit took it first, this guard still pins the allocation, so
            // a different launch reusing this slot cannot compare equal.
            drop(unsafe { Arc::from_raw(raw) });
        }
    }
}

/// One reusable link per concurrent control thread. The exit hook can take
/// ownership without locking, even while another run is starting or finishing.
#[cfg(target_os = "linux")]
struct ControlSlot {
    shared: AtomicPtr<Shared>,
    exiting: OnceLock<Arc<Shared>>,
    next: OnceLock<Box<ControlSlot>>,
}

#[cfg(target_os = "linux")]
static CONTROLS: ControlSlot = ControlSlot::EMPTY;

#[cfg(target_os = "linux")]
impl ControlSlot {
    const EMPTY: Self = Self {
        shared: AtomicPtr::new(core::ptr::null_mut()),
        exiting: OnceLock::new(),
        next: OnceLock::new(),
    };

    fn claim(&'static self, shared: &Arc<Shared>) -> &'static Self {
        let raw = Arc::into_raw(Arc::clone(shared)).cast_mut();
        let mut slot = self;
        while slot.shared
            .compare_exchange(core::ptr::null_mut(), raw, Ordering::Release, Ordering::Relaxed)
            .is_err()
        {
            slot = slot.next.get_or_init(|| Box::new(Self::EMPTY));
        }
        slot
    }
}

/// Maximum time the Linux `atexit` quiesce hook waits for the control thread to exit before
/// yielding to `_dl_fini` (Rule 18 bounded; normal teardown finishes in < 1 ms).
#[cfg(target_os = "linux")]
const EXIT_QUIESCE_BOUND: core::time::Duration = core::time::Duration::from_secs(2);

/// Registers the Linux `atexit` teardown hook (idempotent, once per process).
///
/// Must be called BEFORE guest `dlopen`, initializers, and `main` so that in glibc's LIFO
/// `__exit_funcs` stack, [`quiesce_control_before_dl_fini`] sits strictly AFTER all guest
/// `atexit` / `__cxa_atexit` handlers (preserving lazy JIT compilation inside guest `atexit`
/// handlers) and strictly BEFORE `_dl_fini()` (preventing `blaze-run-control`'s
/// `__register_frame` calls from racing with `libgcc_s.so.1::release_registered_frames()` ->
/// `btree_destroy()`).
pub fn register_exit_quiesce() {
    #[cfg(target_os = "linux")]
    {
        static INSTALLED: std::sync::Once = std::sync::Once::new();
        INSTALLED.call_once(|| {
            // SAFETY: the callback has process lifetime. A null dso_handle
            // excludes it from guest-specific __cxa_finalize calls.
            let rc = unsafe {
                crate::libc_interpose::__cxa_atexit(
                    Some(quiesce_control_before_dl_fini),
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                )
            };
            if rc != 0 {
                stub_wait::Line::new().text("blaze: __cxa_atexit refused the control teardown hook\n").stop();
            }
        });
    }
}

/// Runs inside glibc `exit(status)` after all guest `atexit` handlers and strictly before
/// `_dl_fini()` invokes `libgcc_s`'s `.fini_array` (`release_registered_frames`).
#[cfg(target_os = "linux")]
// SAFETY: registered with __cxa_atexit for process shutdown before loader
// teardown. The opaque argument is ignored and may be null.
unsafe extern "C" fn quiesce_control_before_dl_fini(_arg: *mut c_void) {
    let pid = blaze_sys::posix::thread::getpid().cast_unsigned();
    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), EXIT_QUIESCE_BOUND);
    // Wake all controls before waiting so one slow launch cannot consume
    // the entire process-wide bound before its peers even see Stop.
    let mut next = Some(&CONTROLS);
    while let Some(slot) = next {
        let raw = slot.shared.swap(core::ptr::null_mut(), Ordering::AcqRel);
        if !raw.is_null() {
            // SAFETY: the swap took claim's Arc count before control teardown
            // could reclaim it. Retain it through process exit so the hook
            // never runs a last-owner destructor during loader shutdown.
            let shared = unsafe { &*raw };
            if shared.pid == pid && shared.quiesce_armed.swap(false, Ordering::AcqRel) {
                // SAFETY: this process registers a single exit callback.
                // Only this callback owns the count taken by the swap.
                let shared = slot.exiting.get_or_init(|| unsafe { Arc::from_raw(raw) });
                shared.request_control_stop();
            }
        }
        next = slot.next.get().map(Box::as_ref);
    }
    let mut next = Some(&CONTROLS);
    while let Some(slot) = next {
        if let Some(shared) = slot.exiting.get() {
            if shared.pid == pid {
                shared.wait_for_stop(deadline.left(clock.now()));
            }
        }
        next = slot.next.get().map(Box::as_ref);
    }
}

/// RAII guard keeping [`Shared::quiesce_armed`] armed across `exit(status)` and disarming it
/// cleanly when a launcher run returns normally (`End::Return` or early startup error).
#[must_use = "dropping ExitQuiesceGuard disarms the Linux exit teardown barrier"]
pub struct ExitQuiesceGuard<'a> {
    #[cfg(target_os = "linux")]
    shared: &'a Shared,
    #[cfg(not(target_os = "linux"))]
    _marker: PhantomData<&'a Shared>,
}

#[cfg(target_os = "linux")]
impl Drop for ExitQuiesceGuard<'_> {
    fn drop(&mut self) {
        self.shared.quiesce_armed.store(false, Ordering::Release);
    }
}

/// A thread announced and not yet running. Dropped unused, it says the thread ended.
pub struct Birth {
    shared: Arc<Shared>,
    thread: Thread,
}

impl Birth {
    /// An adopted Windows child can still call a lazy stub during OS thread
    /// teardown. Its parent owns the birth through that final call.
    ///
    /// # Safety
    /// Called once on this newly created child. The parent must retain this
    /// unconsumed birth until the kernel thread handle is signaled.
    #[cfg(all(windows, target_arch = "aarch64"))]
    pub(crate) unsafe fn enter_until_join(&self) {
        CURRENT.set(self.thread.0);
    }

    /// Called on the new thread, first thing.
    pub fn begin(self) -> Mutator {
        let thread = self.thread;
        CURRENT.set(thread.0);
        Mutator { birth: self, clear: Cell::new(None), here: PhantomData }
    }
}

impl Drop for Birth {
    fn drop(&mut self) {
        self.shared.send(Event::Thread(Told::Ended { thread: self.thread }));
    }
}

/// A running program thread's side of the launcher. Not `Send`: a report is of the stack of
/// the thread that makes it.
pub struct Mutator {
    // Keep the announcement alive until after CURRENT is cleared.
    birth: Birth,
    /// The epoch of the last report that was complete and had no frame in the area: until the
    /// epoch moves, another report could clear nothing more.
    clear: Cell<Option<u64>>,
    here: PhantomData<*const ()>,
}

impl Mutator {
    pub fn thread(&self) -> Thread {
        self.birth.thread
    }

    pub fn shared(&self) -> &Arc<Shared> {
        &self.birth.shared
    }

    /// A safepoint: when a batch waits, loads the epoch, walks this thread's stack and
    /// reports the frames in the code area. One load and a branch when nothing waits.
    pub fn safepoint(&self) {
        if self.birth.shared.waiting.load(Ordering::Relaxed) == 0 {
            return;
        }
        // The epoch first, the walk after: the report is of a stack as it was once every
        // store that unlinked what the epoch stamps was done.
        let epoch = self.birth.shared.epoch();
        if self.clear.get() == Some(epoch) {
            return;
        }
        // alloc: the frames found in the area, handed to the control thread; few, and only
        // while a batch waits.
        let mut frames = SharedBuffer::new(self.birth.shared.report_alloc);
        let complete = with alloc = frames.alloc() { walk(&self.birth.shared.area, frames.get_mut()) };
        if complete && frames.as_slice().is_empty() {
            self.clear.set(Some(epoch));
        }
        let thread = self.birth.thread;
        self.birth.shared.send(Event::Thread(Told::Report { thread, epoch, frames, complete }));
    }
}

impl Drop for Mutator {
    fn drop(&mut self) {
        // This may run in a destructor of the dying thread, after its thread-locals are
        // gone: nothing here may need one (`sys::Handoff`).
        CURRENT.set(0);
    }
}

/// The most frames a walk follows before it gives up (and so holds everything).
const DEEPEST: usize = 1 << 16;

#[cfg(unix)]
use crate::sample::read_word;

#[cfg(windows)]
fn read_word<const N: usize>(at: u64) -> Option<[u8; N]> {
    use blaze_sys::windows::{diagnostics::ReadProcessMemory, threading::get_current_process};

    let mut bytes = [0u8; N];
    let mut copied = 0;
    let source = core::ptr::without_provenance::<c_void>(usize::try_from(at).ok()?);
    // SAFETY: the OS validates the source address. Both output buffers
    // are live, exclusive and correctly sized for this synchronous copy.
    let success = unsafe {
        ReadProcessMemory(get_current_process(), source, bytes.as_mut_ptr().cast(), N, &mut copied)
    };
    (success.is_true() && copied == N).then_some(bytes)
}

/// Walks the calling thread's stack by its frame records and pushes each return address that
/// lies in `area`, as an offset in it. Gives whether the walk reached the stack's outermost
/// frame; a walk that did not holds everything, by the core's rule.
///
/// On Unix, walks frame-pointer records (`[fp]` = caller fp, `[fp + 8]` = return address).
/// On Windows x86-64 MSVC, `rbp` is a general-purpose register rather than a frame-pointer
/// chain, so the walk uses the ABI's `.pdata` unwind tables via `RtlCaptureContext` +
/// `RtlLookupFunctionEntry` + `RtlVirtualUnwind`.
#[inline(never)]
pub(crate) fn walk(area: &Range<usize>, frames: &mut blaze_own::cap::Vec<Frame>) -> bool using alloc: blaze_own::Alloc<'_> {
    let Ok((low, high)) = sys::stack() else {
        return false;
    };
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        use blaze_sys::windows::diagnostics::{
            CONTEXT, RtlCaptureContext, RtlLookupFunctionEntry, RtlVirtualUnwind,
            UNW_FLAG_NHANDLER, UNWIND_HISTORY_TABLE,
        };

        /// `RtlCaptureContext` stores XMM registers with aligned 16-byte moves; `CONTEXT` itself
        /// is only 8-byte aligned in the raw binding.
        #[repr(C, align(16))]
        struct AlignedContext(CONTEXT);

        // SAFETY: `CONTEXT` and `UNWIND_HISTORY_TABLE` are plain C POD structs valid when zeroed.
        let mut ctx = AlignedContext(unsafe { core::mem::zeroed() });
        // SAFETY: `ctx.0` is 16-byte aligned and writable for the full size of `CONTEXT`.
        unsafe { RtlCaptureContext(&raw mut ctx.0) };
        // SAFETY: `UNWIND_HISTORY_TABLE` is a POD cache struct initialized to all zeroes.
        let mut history: UNWIND_HISTORY_TABLE = unsafe { core::mem::zeroed() };

        for _ in 0..DEEPEST {
            let rip = ctx.0.Rip;
            let rsp = ctx.0.Rsp;
            if rip == 0 {
                return true;
            }
            let Ok(rip_usize) = usize::try_from(rip) else {
                return false;
            };
            if area.start < rip_usize && rip_usize <= area.end {
                let Ok(at) = u64::try_from(rip_usize - area.start) else {
                    return false;
                };
                // Losing even one frame must keep the batch pinned.
                if frames.try_push(Frame { at, kind: FrameKind::Return }).is_err() {
                    return false;
                }
            }
            let mut image_base: u64 = 0;
            // SAFETY: `image_base` and `history` are valid writable stack outputs.
            let func = unsafe { RtlLookupFunctionEntry(rip, &raw mut image_base, &raw mut history) };
            if func.is_null() {
                // Leaf function (no `.pdata` entry): return address sits at `[rsp]`.
                let Ok(rsp_usize) = usize::try_from(rsp) else {
                    return false;
                };
                let aligned = rsp_usize % core::mem::align_of::<usize>() == 0;
                if !aligned || rsp_usize < low || rsp_usize > high.saturating_sub(size_of::<usize>()) {
                    return false;
                }
                let Some(ret) = read_word(rsp) else {
                    return false;
                };
                ctx.0.Rip = u64::from_ne_bytes(ret);
                ctx.0.Rsp = rsp.saturating_add(8);
            } else {
                let mut handler_data: *mut c_void = core::ptr::null_mut();
                let mut establisher_frame: u64 = 0;
                // SAFETY: `func` was returned by `RtlLookupFunctionEntry` for `(image_base, rip)`
                // and `ctx.0` is a valid 16-byte aligned `CONTEXT`.
                let _handler = unsafe {
                    RtlVirtualUnwind(
                        UNW_FLAG_NHANDLER,
                        image_base,
                        rip,
                        func,
                        &raw mut ctx.0,
                        &raw mut handler_data,
                        &raw mut establisher_frame,
                        core::ptr::null_mut(),
                    )
                };
            }
            // `RtlVirtualUnwind` terminates with `Rip == 0` at `ntdll!RtlUserThreadStart`.
            if ctx.0.Rip == 0 {
                return true;
            }
            if ctx.0.Rsp < rsp || (ctx.0.Rsp == rsp && ctx.0.Rip == rip) {
                return false;
            }
            let Ok(next_rsp) = usize::try_from(ctx.0.Rsp) else {
                return false;
            };
            if next_rsp < low || next_rsp > high {
                return false;
            }
        }
        false
    }
    #[cfg(not(all(target_os = "windows", target_arch = "x86_64")))]
    {
        let mut record = sys::frame_pointer();
        for _ in 0..DEEPEST {
            // The thread's first frame has no caller: its record's frame pointer is zero.
            if record == 0 {
                return true;
            }
            let aligned = record % core::mem::align_of::<usize>() == 0;
            if !aligned || record < low || record > high.saturating_sub(16) {
                return false;
            }
            // A stack reservation may contain guard pages, and an omitted
            // frame pointer can be arbitrary. Only a complete OS copy may
            // supply a record; failure must never look like a zero caller.
            let Some(pair) = read_word::<16>(crate::wide(record)) else {
                return false;
            };
            let [caller, saved_pc] = pair.as_chunks::<8>().0 else {
                return false;
            };
            let next = usize::from_ne_bytes(*caller);
            let returns = usize::from_ne_bytes(*saved_pc);
            if area.start < returns && returns <= area.end {
                let Ok(at) = u64::try_from(returns - area.start) else {
                    return false;
                };
                // Losing even one frame must keep the batch pinned.
                if frames.try_push(Frame { at, kind: FrameKind::Return }).is_err() {
                    return false;
                }
            }
            // A caller's record is above its callee's: anything else is not a chain of records.
            if next != 0 && next <= record {
                return false;
            }
            record = next;
        }
        false
    }
}

/// Saves the calling thread's `errno` (or Win32 last-error on Windows) on entry to [`resolve`]
/// and restores it on exit so lazy stub resolution is invisible to a caller checking OS error
/// state after a failed FFI call.
///
/// Async-signal-safe and allocation-free: reads and writes only the thread-local error slot.
struct ErrnoGuard {
    #[cfg(unix)]
    ptr: *mut c_int,
    #[cfg(unix)]
    saved: c_int,
    #[cfg(windows)]
    saved: u32,
}

impl ErrnoGuard {
    #[inline]
    fn save() -> Self {
        #[cfg(unix)]
        {
            #[cfg(target_os = "macos")]
            let ptr = blaze_sys::posix::signal::errno_ptr();
            #[cfg(target_os = "linux")]
            // SAFETY: `__errno_location()` returns a valid, aligned pointer to the calling thread's
            // `errno` slot for the lifetime of the thread and is async-signal-safe.
            let ptr = unsafe { blaze_sys::posix::signal::__errno_location() };
            // SAFETY: `ptr` is the calling thread's live `errno` slot returned above.
            let saved = unsafe { *ptr };
            Self { ptr, saved }
        }
        #[cfg(windows)]
        {
            Self { saved: blaze_sys::windows::WinError::last().code() }
        }
    }
}

impl Drop for ErrnoGuard {
    #[inline]
    fn drop(&mut self) {
        #[cfg(unix)]
        // SAFETY: `self.ptr` is the calling thread's live `errno` slot captured in `save()`, and
        // `ErrnoGuard` is `!Send` on `resolve`'s stack so it always drops on the same thread.
        unsafe {
            *self.ptr = self.saved;
        }
        #[cfg(windows)]
        blaze_sys::windows::foundation::set_last_error(self.saved);
    }
}

/// Resolves a stub through `arch::resolver`. Returns the slot's word after parent-driven
/// publication, or ends the process with a diagnostic when the code is unavailable.
///
/// # Safety
/// SAFETY: the resolver trampoline must pass its live Arc-backed Shared context.
pub(crate) unsafe extern "C" fn resolve(stub: usize, context: *const c_void) -> *const usize {
    // SAFETY: the trampoline forwards the stub head's context. Its owning Arc
    // remains live through this call as required by the entry contract.
    let shared = unsafe { &*context.cast::<Shared>() };
    let (slot, word) = match shared.stub_word(stub) {
        Ok(pair) => pair,
        Err(why) => stub_wait::Line::new()
            .text("blaze: invalid resolver stub address ")
            .number(crate::wide(stub))
            .text(": ")
            .text(why)
            .text("\n")
            .stop(),
    };
    #[cfg(unix)]
    if shared.bundle_cold.is_some() {
        let Some(symbol) = shared.bundle_cold_symbol(slot) else {
            stop(slot, "its stub is missing from the bundle's cold-slot table");
        };
        let mut hex = [0; 64];
        let mut line = stub_wait::Line::new();
        line.text("blaze: hot bundle called unbundled function ")
            .text(blaze_hex::encode_array_str(symbol, &mut hex))
            .text("; rebuild with --bundle=all\n")
            .say();
        blaze_sys::posix::signal::exit_now(127);
    }
    let _errno = ErrnoGuard::save();
    // A forked child of the program has the parent's words and stubs and none of its
    // threads: no control thread would ever answer. It stops and says so, where it would
    // otherwise wait for ever (a `fork` without an `exec` that reaches a function the parent
    // never called; binding in the child is not built).
    // `getpid` is one system call (Linux) or a cold-table call already bound when `Shared::new`
    // read it (macOS; a fork keeps the table): no lock, no allocation.
    #[cfg(unix)]
    if blaze_sys::posix::thread::getpid().cast_unsigned() != shared.pid {
        const WHY: &[u8] = b"blaze: a function was first called in a forked child of the program, \
            which has no control thread to ask the daemon for its code (the launcher does not \
            serve a fork yet): the child stops\n";
        // A forked child of a threaded process may hold any lock another thread held at the
        // fork, so it says this with one `write` and ends with `_exit`, as a signal handler
        // would. A failed diagnostic cannot delay the mandatory child exit.
        let _ = blaze_sys::posix::io::write(blaze_sys::Fd::STDERR, WHY);
        blaze_sys::posix::signal::exit_now(127)
    }
    // Nothing below may need a thread-local of the launcher's: a stub can fire while its
    // thread is ending, after they are gone (`sys::Handoff`). And nothing below allocates
    // or takes a lock but the safepoint's report: a stub can fire inside a signal handler
    // (THREADS.md D6, stub_wait.rs).
    let thread = Thread(CURRENT.get());
    // A signal can call another unresolved stub. If it interrupts Ring::push
    // between reserving the tail and publishing the cell, the control thread
    // cannot reach that nested request until the handler itself returns.
    // Defer delivery only through publication, never across the wait.
    #[cfg(unix)]
    use blaze_sys::posix::signal::{SIG_BLOCK, SIG_SETMASK, full_set, set_mask};
    #[cfg(unix)]
    let before = match set_mask(SIG_BLOCK, &full_set()) {
        Ok(mask) => mask,
        Err(_) => stop(slot, "could not block signals while publishing the stub request"),
    };
    let row = match shared.waiters.claim(slot.0, thread.0) {
        Ok(row) => row,
        Err(full) => full.stop(),
    };
    shared.ring();
    #[cfg(unix)]
    if set_mask(SIG_SETMASK, &before).is_err() {
        stop(slot, "could not restore the signal mask after publishing the stub request");
    }
    // The wait: this thread, for the control thread's answer about `slot`, to the stub bound
    // (rule 18): the control thread answers every row it pops, with code, a refusal or why
    // none can come; past the bound the process stops, naming the slot.
    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), stub_wait::STUB_BOUND);
    let answer = match shared.waiters.wait(row, deadline, &clock) {
        Ok(answer) => answer,
        Err(overran) => overran.stop(),
    };
    shared.waiters.release(row);
    match answer {
        Answer::Bound => {
            // If the control thread lazily loaded the program's native library while answering
            // this stub, run its C initializers once here on the mutator thread before entering
            // the newly bound function (the control thread is free to serve any Rust word stubs
            // the initializers call).
            if let Some(&loaded) = shared.native_inits.get() {
                shared.ensure_native_inits(slot, loaded);
            }
            // The resolver's exit is a safepoint (launcher.md, section 1): a thread that
            // began as a mutator reports its stack here while a batch waits.
            if thread.0 != 0 && shared.waiting.load(Ordering::Relaxed) != 0 {
                let epoch = shared.epoch();
                // alloc: the frames found in the area; few, and only while a batch waits.
                let mut frames = SharedBuffer::new(shared.report_alloc);
                let complete = with alloc = frames.alloc() { walk(&shared.area, frames.get_mut()) };
                shared.send(Event::Thread(Told::Report { thread, epoch, frames, complete }));
            }
            core::ptr::with_exposed_provenance(word)
        }
        // The control thread said why (`stub_wait::say_no_code`) before it answered.
        Answer::Refused | Answer::Lost => stub_wait::stop_said(),
    }
}

/// Stops the process: slot `slot` was called and has no code, for `why`. One `write` and
/// `_exit`, as a stub in a signal handler may (`stub_wait::Line`).
fn stop(slot: Slot, why: &str) -> ! {
    stub_wait::Line::new()
        .text("blaze: the function of slot ")
        .number(u64::from(slot.0))
        .text(" was called and has no code: ")
        .text(why)
        .text("\n")
        .stop()
}

/// The control thread's kernel wait failed: no stub could be answered any more, so the
/// process stops, naming the wait (rule 18). The control thread is no signal handler.
fn stop_control(why: &stub_wait::WordWaitError) -> ! {
    use core::fmt::Write as _;

    let mut line = stub_wait::Line::new();
    line.text("blaze: the launcher's control thread could not wait for its next event: ");
    // `Line`'s `write_str` never fails; text past its end is cut.
    drop(write!(line, "{why}"));
    line.text("\n");
    // The process ends whether or not its last words could be written.
    line.stop()
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::time::Duration;

    fn test_shared(alloc: SharedAlloc<'static>) -> Shared {
        #[cfg(not(blaze_check))]
        crate::stub_wait::tests::direct();
        let waiters = Waiters::reserve(core::num::NonZeroU32::new(8).expect("non-zero")).expect("reserve waiters");
        Shared::new(0, 0, 0, 0, 0..0, waiters, alloc)
    }

    #[test]
    fn resolver_accepts_only_exact_in_range_stub_entries() {
        let heap = blaze_own::testing::heap();
        let mut shared = test_shared(heap.shared());
        shared.stubs = 0x1000;
        shared.slots = 2;
        let first = shared.stub(Slot(0));
        assert_eq!(shared.stub_word(first), Ok((Slot(0), shared.table)));
        assert_eq!(shared.stub_word(shared.stub(Slot(1))), Ok((Slot(1), shared.table + 8)));
        assert!(shared.stub_word(shared.stubs - 1).is_err());
        assert!(shared.stub_word(first - 1).is_err());
        assert!(shared.stub_word(first + 1).is_err());
        assert!(shared.stub_word(shared.stub(Slot(2))).is_err());
        assert!(shared.stub_word(first + (1_usize << 32) * arch::STUB).is_err());
    }

    #[test]
    fn control_loop_observes_stop_even_at_an_expired_deadline() {
        let heap = blaze_own::testing::heap();
        let shared = test_shared(heap.shared());
        assert!(shared.wait_timeout(Duration::ZERO).is_none());
        shared.stop();
        assert!(shared.is_stopping());
        assert!(matches!(shared.wait_timeout(Duration::ZERO), Some(Event::Stop)));
    }

    #[test]
    fn stop_and_wait_wakes_on_control_exit_guard_and_avoids_self_deadlock() {
        let heap = blaze_own::testing::heap();
        let shared = Arc::new(test_shared(heap.shared()));
        crate::stub_wait::tests::in_scope(|scope| {
            let control = scope.spawn(|| {
                let _guard = shared.enter_control_thread();
                shared.request_control_stop();
                assert!(shared.wait_for_stop(Duration::from_millis(50)));
                assert!(shared.is_stopping());
                loop {
                    match shared.wait() {
                        Event::Stop => break,
                        Event::Thread(_) | Event::Need { .. } | Event::Frame(_) | Event::Closed(_) | Event::Flush => {}
                    }
                }
            });
            shared.request_control_stop();
            assert!(shared.wait_for_stop(Duration::from_secs(2)));
            control.join().expect("control thread exits cleanly");
        });
    }

    #[test]
    fn stop_and_wait_is_bounded_when_control_never_exits() {
        let heap = blaze_own::testing::heap();
        let shared = test_shared(heap.shared());
        shared.request_control_stop();
        assert!(!shared.wait_for_stop(Duration::from_millis(5)));
        assert!(shared.is_stopping());
    }

    /// Causal regression (Rule 23): when `run_in_process` finishes guest `main()` on its
    /// dedicated entry thread and calls `AdoptedMain::defer_until_thread_exit()`, guest
    /// `pthread_key` destructors (like the indexed-TLS `ender` stub) execute while the thread
    /// still holds its live `Mutator` (`CURRENT != 0`), and `Told::Ended` is queued only after
    /// `ROUNDS` destructor passes finish before `join()` returns.
    #[cfg(all(unix, not(blaze_check)))]
    #[test]
    fn adopted_main_deferred_keeps_mutator_alive_across_pthread_dtors() {
        use blaze_core::wait::Clock as _;
        use blaze_sys::posix::thread;
        use core::ffi::c_void;

        struct DtorProbe {
            seen_current: AtomicU64,
            wait_ok: AtomicBool,
            word: AtomicU64,
        }

        // SAFETY: the key must hold a pointer to a live, aligned DtorProbe
        // whose lifetime includes the entire destructor callback.
        unsafe extern "C" fn guest_tls_dtor(raw: *mut c_void) {
            // SAFETY: `raw` points to `DtorProbe` on the parent stack, outliving `thread::scope`.
            let probe = unsafe { &*raw.cast::<DtorProbe>() };
            probe.seen_current.store(CURRENT.get(), Ordering::Release);
            let clock = blaze_core::wait::Monotonic::new();
            let deadline = blaze_core::wait::Deadline::after(clock.now(), Duration::from_millis(20));
            let ok = matches!(
                crate::stub_wait::wait_word("deferred-mutator-dtor-wait", &probe.word, 0, deadline, &clock),
                Ok(blaze_core::wait::Waited::Ready(()))
            );
            probe.wait_ok.store(ok, Ordering::Release);
        }

        let heap = blaze_own::testing::heap();
        let shared = Arc::new(test_shared(heap.shared()));
        let probe = DtorProbe {
            seen_current: AtomicU64::new(0),
            wait_ok: AtomicBool::new(false),
            word: AtomicU64::new(1),
        };

        #[cfg(target_os = "macos")]
        let key = thread::key_create(Some(guest_tls_dtor)).expect("key_create");
        #[cfg(not(target_os = "macos"))]
        let key = {
            let mut key: thread::pthread_key_t = 0;
            // SAFETY: `key` is a live local; `guest_tls_dtor` is a static `extern "C"` fn.
            assert_eq!(unsafe { thread::pthread_key_create(&mut key, Some(guest_tls_dtor)) }, 0);
            key
        };

        std::thread::scope(|scope| {
            let shared_ref = &shared;
            let probe_ref = &probe;
            let handle = scope.spawn(move || {
                let adopted = crate::threads::adopt_scoped(shared_ref).expect("adopt_scoped");
                let probe_addr = core::ptr::from_ref(probe_ref).cast::<c_void>();
                #[cfg(target_os = "macos")]
                // SAFETY: the key stays live until join and the parent owns the
                // probe through the child's TLS destructor and thread exit.
                unsafe { thread::set_specific(key, probe_addr) }.expect("set_specific");
                #[cfg(not(target_os = "macos"))]
                // SAFETY: the key and the shared probe both outlive the child.
                assert_eq!(unsafe { thread::pthread_setspecific(key, probe_addr) }, 0);
                adopted.defer_until_thread_exit();
            });
            handle.join().expect("entry thread joins cleanly");
        });

        #[cfg(target_os = "macos")]
        let _ = thread::key_delete(key);
        #[cfg(not(target_os = "macos"))]
        // SAFETY: no thread holds a value under `key` after `join()`.
        unsafe { thread::pthread_key_delete(key) };

        let seen = probe.seen_current.load(Ordering::Acquire);
        assert_ne!(seen, 0, "guest pthread destructor must run while Mutator is still active");
        assert!(probe.wait_ok.load(Ordering::Acquire), "wait_word during pthread destructor must succeed");

        let mut saw_ended = false;
        while let Some(ev) = shared.next() {
            if matches!(ev, Event::Thread(Told::Ended { thread }) if thread.0 == seen) {
                saw_ended = true;
            }
        }
        assert!(saw_ended, "deferred Mutator must queue Told::Ended before entry thread join returns");
    }
}
