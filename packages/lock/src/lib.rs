//! blaze's one lock home (rule `standard-structures`, docs/plan/design/named-locks.md): a
//! mutex [`Lock`], a reader-writer lock [`ReadLock`] and a condition [`Signal`], each named at
//! construction (`Lock::new("store.packs", ..)`) and built on blaze's own word locks
//! ([`raw`]: a futex word on Linux, `os_sync_wait_on_address` on macOS, `WaitOnAddress` on Windows).
//!
//! An uncontended acquire uses the raw lock's compare-and-swap. Exclusive acquires also read
//! the thread mark and publish it, and exclusive releases publish zero. Each publication uses
//! a SeqCst owner store and a SeqCst waiter load. Every release also checks the waiter count
//! with a relaxed load for profiling. Clocks and probes are used only on the slow path:
//!
//! - the wait opens the profiler's `wait` span naming the lock (`every-wait-says-what`);
//! - the waiter's start and end come from the [`Probe`]'s clock (the profiler's, or a
//!   simulation's virtual one), with its span, thread and call site;
//! - the holder, seeing at its release that someone waits, leaves its span, thread, site and
//!   how long it held the lock in the lock's contention slot, and the waiter that takes the
//!   lock next reads it;
//! - the waiter hands one [`LockWait`] to [`Probe::record`].
//!
//! **Every contended acquire is metered, with or without a probe** (D171, D179; docs/plan/
//! design/lock-policy.md, "A lock earns its place"): on its way out the waiter hands its lock's
//! name, how it waited (a reader behind a writer, a writer behind readers), its wait and the
//! holder it waited behind (the holder's task, [`blaze_meter::doing`], and its hold) to
//! [`blaze_meter::lock_waited`], into the thread's lock table, which a task's `Used` and the
//! profile's `locks:` section read. Without a probe the clock is the lock's own monotonic
//! nanosecond counter, read only on a slow path. Uncontended locks need no contention slot.

#![no_std]
#![deny(unsafe_code)]
#![deny(blaze::std_use)]
#![feature(allocator_api, thread_local, cfg_target_thread_local, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![cfg_attr(not(any(target_os = "linux", target_os = "macos", windows)), feature(core_intrinsics))]
#![cfg_attr(
    not(any(target_os = "linux", target_os = "macos", windows)),
    expect(internal_features, reason = "targets without a process API require an abort trap")
)]

#[cfg(test)]
extern crate std;

use blaze_own::LinearGuard;
use core::{
    any::type_name,
    fmt,
    ops::{Deref, DerefMut},
    panic::Location,
    ptr,
    sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering},
    time::Duration,
};

pub mod graph;
mod pool;
pub mod raw;
pub mod stall;

pub use self::graph::{set_thread_mark, thread_mark};

/// A failed kernel operation or broken lock invariant cannot unwind through a
/// partially released lock. Avoid the heap and the runtime's own stream locks.
#[cold]
fn fatal(args: fmt::Arguments<'_>) -> ! {
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    {
        use core::fmt::Write;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        use blaze_sys::posix::signal::abort;
        #[cfg(windows)]
        use blaze_sys::windows::{console::{StdStream, std_handle}, threading::abort};

        struct Stderr {
            #[cfg(windows)]
            handle: blaze_sys::windows::Handle,
        }
        impl Write for Stderr {
            fn write_str(&mut self, text: &str) -> fmt::Result {
                let mut bytes = text.as_bytes();
                while !bytes.is_empty() {
                    #[cfg(windows)]
                    let written = blaze_sys::windows::fs::write_file_sync(self.handle, bytes);
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    let written = {
                        // Retry one interrupted write without allowing a signal storm to delay abort.
                        let write = || blaze_sys::posix::io::write(blaze_sys::Fd::STDERR, bytes);
                        match write() {
                            Err(blaze_sys::Errno::Intr) => write(),
                            result => result,
                        }
                    };
                    match written {
                        Ok(0) | Err(_) => return Err(fmt::Error),
                        Ok(n) => bytes = bytes.get(n..).ok_or(fmt::Error)?,
                    }
                }
                Ok(())
            }
        }
        // A detached or broken stderr must not prevent termination or recurse into fatal.
        let mut stderr = Stderr {
            #[cfg(windows)]
            handle: match std_handle(StdStream::Error) {
                Ok(Some(handle)) => handle,
                Ok(None) | Err(_) => abort(),
            },
        };
        match writeln!(stderr, "{args}") {
            Ok(()) | Err(fmt::Error) => abort(),
        }
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        let _ = args;
        core::intrinsics::abort()
    }
}

/// How a lock was asked for or held.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// A [`Lock`]'s.
    Lock,
    /// A [`ReadLock`]'s shared read.
    Read,
    /// A [`ReadLock`]'s exclusive write.
    Write,
}

impl Mode {
    pub const fn name(self) -> &'static str {
        match self {
            Mode::Lock => "lock",
            Mode::Read => "read",
            Mode::Write => "write",
        }
    }
}

/// What a wait span names: a lock's acquire, or a [`Signal`]'s wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Awaits {
    Lock(&'static str, Mode),
    Signal(&'static str),
}

/// The holder a waiter waited behind, as it left itself at its release.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
    pub site: &'static Location<'static>,
    pub mode: Mode,
    /// Its span ([`Probe::span`]), 0 for none.
    pub span: u64,
    /// Its thread ([`Probe::thread`]).
    pub thread: u64,
    /// How long it held the lock, to its release.
    pub hold_ns: u64,
    /// Whether `hold_ns` is from its acquire (it waited for the lock itself) or only from when
    /// the first of the current waiters began (it took the lock without waiting).
    pub whole: bool,
    /// The task its thread ran ([`blaze_meter::doing`]): `""` for a thread that runs none.
    pub doing: &'static str,
    /// How long it had held the lock when the first of the current waiters began: known only
    /// for a whole hold (`None` otherwise, as its acquire time was never read).
    pub before_ns: Option<u64>,
}

/// One acquire that had to wait: what the profile's `lock_waits` table holds a row of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockWait {
    /// The lock's name, as its construction gave it.
    pub lock: &'static str,
    /// The type it guards (`core::any::type_name`), which `blaze debug locks` reads its
    /// recommendation from (a map, an integer, a queue).
    pub value_type: &'static str,
    pub mode: Mode,
    /// Where the waiter asked for it.
    pub site: &'static Location<'static>,
    /// The waiter's span, 0 for none.
    pub span: u64,
    pub thread: u64,
    /// When the wait began, on the probe's clock.
    pub start_ns: u64,
    pub wait_ns: u64,
    /// The holder it waited behind, when the holder saw it waiting before it let go.
    pub holder: Option<Held>,
}

/// Where locks record their waits: a profiler the process installs, or a simulation. Every
/// method is called only on a slow path, never while an uncontended lock is taken or let go.
pub trait Probe: Sync {
    /// Hosted probes should report whether the calling thread is unwinding so
    /// lock cleanup can skip other callbacks. This query must never panic.
    fn unwinding(&self) -> bool {
        false
    }
    /// Now, in nanoseconds on the probe's clock (the injected clock: the profiler's monotonic
    /// one, or a simulation's virtual one).
    fn now_ns(&self) -> u64;
    /// The current span of the calling thread, 0 for none.
    fn span(&self) -> u64;
    /// The calling thread, as the probe numbers threads.
    fn thread(&self) -> u64;
    /// Opens the span of a wait on `awaits`; normal completion returns its token to
    /// [`Probe::wait_end`], including cancellation. Unwind skips probe callbacks.
    fn wait_begin(&self, awaits: Awaits) -> u64;
    fn wait_end(&self, token: u64);
    /// Takes one wait. Called while the waiter holds the lock it waited for, so it must not
    /// take that lock: a lock on the recording path itself is [`Lock::unrecorded`].
    fn record(&self, wait: &LockWait);
    /// Opens the span of a file call that may wait for a device, made on a driver's thread
    /// off its loop ([`io_wait`]): `op` is what the call does (`clone`, `write back`) and
    /// `file` the file it is made on. Normal completion returns its token to [`Probe::wait_end`]; `None`
    /// from a probe that names no such call (a test's), which is the default.
    fn io_begin(&self, op: &'static str, file: &str) -> Option<u64> {
        let _ = (op, file);
        None
    }
}

struct Span(&'static dyn Probe, u64);
impl Span {
    // Consume the token before calling the probe, even if it panics.
    fn finish(span: Option<Self>) {
        if let Some(span) = span {
            span.0.wait_end(span.1);
        }
    }
}

#[cfg(all(test, panic = "unwind", any(target_os = "linux", target_os = "macos", windows)))]
fn unwinding(probe: Option<&'static dyn Probe>) -> bool {
    probe.is_some_and(Probe::unwinding) || std::thread::panicking()
}

#[cfg(not(all(test, panic = "unwind", any(target_os = "linux", target_os = "macos", windows))))]
fn unwinding(probe: Option<&'static dyn Probe>) -> bool {
    probe.is_some_and(Probe::unwinding)
}

/// Runs `call`, a file call that may wait for a device (a clone, a write-back, a listing),
/// under a span of the process's probe that names `op` and `file` (rule
/// every-wait-says-what): where a driver's thread off its loop spends its time is then in the
/// profile by file, where before the loop's own wait was all that showed. With no probe
/// installed the call runs as it is.
pub fn io_wait<R>(op: &'static str, file: &str, call: impl FnOnce() -> R) -> R {
    let probe = installed();
    let span = probe.and_then(|it| it.io_begin(op, file).map(|token| Span(it, token)));
    let result = call();
    Span::finish(span);
    result
}

/// The process's probe; null for none.
static PROBE: AtomicPtr<&'static dyn Probe> = AtomicPtr::new(ptr::null_mut());

/// Makes `probe` the process's: every lock without its own records into it from now on. A
/// later install replaces it (a test's, then the profiler's).
pub fn install(probe: &'static &'static dyn Probe) {
    PROBE.store(ptr::from_ref(probe).cast_mut(), Ordering::Release);
}

/// The process's probe, if one is installed.
#[expect(unsafe_code, reason = "reads the static reference published by install")]
pub fn installed() -> Option<&'static dyn Probe> {
    let probe = PROBE.load(Ordering::Acquire);
    // SAFETY: Acquire observes null or install's Release of a shared static
    // reference. Replacing the pointer never mutates or frees its referent.
    unsafe { probe.as_ref() }.copied()
}

/// What a lock keeps of its contention: made the first time an acquire of it waits (or when
/// it is made with its own probe), and only ever touched on a slow path.
pub(crate) struct Contention {
    /// The lock's own probe; `None` records into the process's.
    probe: Option<&'static dyn Probe>,
    /// A new group of waiters resets the clock and the holder together.
    group: raw::Mutex<WaitGroup>,
    /// The lock's own clock origin when it has no probe: monotonic nanoseconds taken when the
    /// slot was made (its first contended acquire), read only on a slow path.
    base_ns: u64,
    /// The control's planted bug ([`Lock::probed_planted`]); `None` in shipped code.
    plant: LockPlant,
}

struct WaitGroup {
    since_ns: u64,
    held: Option<Held>,
}

impl Contention {
    fn new(probe: Option<&'static dyn Probe>, plant: LockPlant) -> Contention {
        Contention {
            probe,
            group: raw::Mutex::new(WaitGroup { since_ns: 0, held: None }),
            base_ns: raw::monotonic_ns(),
            plant,
        }
    }
}

/// How a waiter in `mode` waited behind a holder in `holder`, for the meter.
fn behind(mode: Mode, holder: Option<Mode>) -> blaze_meter::Behind {
    match mode {
        Mode::Lock => blaze_meter::Behind::Holder,
        Mode::Read => blaze_meter::Behind::ReadBehindWrite,
        Mode::Write => match holder {
            Some(Mode::Read) => blaze_meter::Behind::WriteBehindRead,
            None | Some(Mode::Lock | Mode::Write) => blaze_meter::Behind::Holder,
        },
    }
}

/// What every lock carries besides its [`raw`] lock: its name, how many wait for it now,
/// and its contention slot.
struct Meta {
    name: &'static str,
    /// Outstanding waits. MAX conservatively means occupied until retirement.
    waiting: AtomicU32,
    /// Its contention slot, null until the first wait (or set at construction).
    contention: AtomicPtr<Contention>,
    /// A lock on the recording path itself: it never records (it would record into itself).
    unrecorded: bool,
    /// The thread mark of its exclusive holder ([`thread_mark`]), 0 when free or held shared:
    /// the wait-for graph's edge from a waiter to who it waits behind. One stamp on
    /// acquire and one on release, to the cache line the acquire's CAS already owns.
    owner: AtomicU64,
    graph: graph::Owner,
}

impl Meta {
    const fn new(name: &'static str, unrecorded: bool) -> Meta {
        Meta {
            name,
            waiting: AtomicU32::new(0),
            contention: AtomicPtr::new(ptr::null_mut()),
            unrecorded,
            owner: AtomicU64::new(0),
            graph: graph::Owner::new(),
        }
    }

    #[expect(unsafe_code, reason = "borrows the slot published by this lock")]
    fn slot(&self) -> Option<&Contention> {
        let it = self.contention.load(Ordering::Acquire);
        // SAFETY: Acquire sees null or a fully initialized slot published by
        // Release store or AcqRel CAS. Only exclusive Meta::drop can recycle it.
        unsafe { it.as_ref() }
    }

    fn end_wait(&self) {
        // Forgotten Queued values can accumulate without consuming memory.
        // Once saturated, keep reporting waiters until retirement so the graph
        // never reuses a holder slot with forgotten rows still pointing at it.
        let result = self.waiting.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| {
            if n == u32::MAX { None } else { n.checked_sub(1) }
        });
        match result {
            Ok(_) | Err(u32::MAX) => {}
            Err(count) => fatal(format_args!("blaze-lock: {} ended a wait with count {count}", self.name)),
        }
    }

    /// Stamps the calling thread as the exclusive holder.
    #[inline]
    fn stamp(&self) {
        self.graph.publish(self, thread_mark());
    }

    #[inline]
    fn clear_owner(&self) {
        self.graph.publish(self, 0);
    }

    /// The probe this lock records into, if any.
    fn probe(&self) -> Option<&'static dyn Probe> {
        if self.unrecorded {
            return None;
        }
        match self.slot().and_then(|it| it.probe) {
            Some(own) => Some(own),
            None => installed(),
        }
    }

    /// The contention slot, made on the first wait.
    #[expect(unsafe_code, reason = "publishes one pool slot and recycles only the loser")]
    fn slot_or_make(&self) -> &Contention {
        if let Some(it) = self.slot() {
            return it;
        }
        let made = pool::alloc_contention(Contention::new(None, LockPlant::None));
        let published = match self.contention.compare_exchange(
            ptr::null_mut(),
            made,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => made,
            Err(theirs) => {
                // SAFETY: the failed CAS never published made. We still own
                // this initialized pool allocation and have lent no references.
                unsafe { pool::free_contention(made) };
                theirs
            }
        };
        // SAFETY: either we initialized the slot or the failed strong CAS
        // acquired the non-null winner. It stays published throughout &self.
        unsafe { &*published }
    }

    /// Now on this lock's clock: the probe's, else the slot's own monotonic clock (at least 1,
    /// since 0 means "taken without waiting" to a guard).
    fn now_ns(probe: Option<&'static dyn Probe>, slot: &Contention) -> u64 {
        match probe {
            Some(probe) => probe.now_ns(),
            None => raw::monotonic_ns().saturating_sub(slot.base_ns).max(1),
        }
    }

    /// The release of a guard taken at `site` in `mode` (`acquired_ns` 0: without waiting),
    /// when someone waits: leaves the holder in the slot for the next waiter, with or without a
    /// probe (the meter takes it).
    #[cold]
    #[inline(never)]
    fn released(&self, site: &'static Location<'static>, mode: Mode, acquired_ns: u64) {
        let probe = self.probe();
        if unwinding(probe) {
            return;
        }
        let slot = self.slot_or_make();
        let now = Meta::now_ns(probe, slot);
        let span = probe.map_or(0, |probe| probe.span());
        let thread = probe.map_or(0, |probe| probe.thread());
        let doing = blaze_meter::doing();
        let mut group = slot.group.lock();
        if self.waiting.load(Ordering::SeqCst) == 0 {
            return;
        }
        let since = group.since_ns;
        let (from, whole) = match acquired_ns {
            0 => (since, false),
            at => (at, true),
        };
        group.held = Some(Held {
            site,
            mode,
            span,
            thread,
            hold_ns: now.saturating_sub(from),
            whole,
            doing,
            before_ns: whole.then(|| since.saturating_sub(acquired_ns)),
        });
    }
}

impl Drop for Meta {
    #[expect(unsafe_code, reason = "returns the published pool slot exactly once")]
    fn drop(&mut self) {
        self.graph.retire(*self.waiting.get_mut() != 0);
        let it = *self.contention.get_mut();
        if !it.is_null() {
            // SAFETY: exclusive drop ends all slot borrows. This is the sole
            // published alloc_contention result, never the losing candidate.
            unsafe { pool::free_contention(it) };
        }
    }
}

/// A wait in progress: begun by [`Lock::enqueue`] (or a slow path), ended by taking the lock.
/// While it lives it counts as waiting, so the holder's release leaves itself for it.
struct Waiting<'a> {
    meta: &'a Meta,
    probe: Option<&'static dyn Probe>,
    site: &'static Location<'static>,
    mode: Mode,
    value_type: &'static str,
    start_ns: u64,
    span: u64,
    token: Option<Span>,
    registered: Option<graph::Registered>,
    ended: bool,
}

/// A planted bug for the lock record's control (rule 53): set on a probed lock's slot only.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LockPlant {
    None,
    /// A contended acquire is charged to the meter under another lock's name.
    ChargesAnotherName,
}

impl blaze_own::planted::Plants for LockPlant {}

/// The name a [`LockPlant::ChargesAnotherName`] lock charges its waits under.
pub const PLANTED_OTHER_NAME: &str = "lock.planted.another";

impl<'a> Waiting<'a> {
    fn begin(
        meta: &'a Meta,
        site: &'static Location<'static>,
        mode: Mode,
        value_type: &'static str,
        limit: Option<Duration>,
    ) -> Waiting<'a> {
        let probe = meta.probe();
        // The slot and the waiting count, with or without a probe: the holder's release leaves
        // itself for the meter too.
        let slot = meta.slot_or_make();
        let start_ns = Meta::now_ns(probe, slot);
        // A probe may notify the holder from wait_begin. Publish before
        // that callback and roll back if registration or the probe unwinds.
        {
            let mut group = slot.group.lock();
            if meta.waiting.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_add(1)) == Ok(0) {
                // The previous group's last waiter may have cancelled after release.
                *group = WaitGroup { since_ns: start_ns, held: None };
            }
        }
        let starting = LinearGuard::new(meta, Meta::end_wait);
        let (span, token) = match probe {
            None => (0, None),
            Some(probe) => (probe.span(), Some(Span(probe, probe.wait_begin(Awaits::Lock(meta.name, mode))))),
        };
        // With no probe there is no clock to age a wait by, so the graph does not see it: the
        // daemon, whose watchdog reads the graph, always has the profiler's probe installed.
        let registered = probe.map(|_| {
            graph::register_lock(meta, stall::WaitRow {
                thread: thread_mark(),
                span,
                since_ns: start_ns,
                deadline_ns: deadline(start_ns, limit),
                on: graph::lock(meta.name, mode, ptr::from_ref(meta).addr()),
                holder: None,
                site: Some(site),
            })
        });
        Waiting {
            meta: LinearGuard::dismiss(starting),
            probe,
            site,
            mode,
            value_type,
            start_ns,
            span,
            token,
            registered,
            ended: false,
        }
    }

    /// The wait ended at `now` (taken, or given up), behind `holder`: its record in the
    /// thread's lock table and meter ([`blaze_meter::lock_waited`]), under the lock's name.
    fn charge(&self, slot: &Contention, now: u64, holder: Option<Held>) {
        let name = match slot.plant {
            LockPlant::None => self.meta.name,
            LockPlant::ChargesAnotherName => PLANTED_OTHER_NAME,
        };
        let metered = holder.map(|it| blaze_meter::LockHolder {
            doing: it.doing,
            hold_ns: it.hold_ns,
            whole: it.whole,
        });
        blaze_meter::lock_waited(
            name,
            behind(self.mode, holder.map(|it| it.mode)),
            now.saturating_sub(self.start_ns),
            metered,
        );
    }

    fn unregister(&mut self) {
        self.registered = None;
        self.meta.end_wait();
        self.ended = true;
    }

    fn finish_cancelled(&mut self) {
        self.unregister();
        Span::finish(self.token.take());
    }

    fn timed_out(mut self) {
        self.finish_cancelled();
        let slot = self.meta.slot_or_make();
        self.charge(slot, Meta::now_ns(self.probe, slot), None);
    }

    /// The caller holds the raw guard throughout. On a probe panic, clear
    /// the stamp here before that guard unlocks, without running release probes.
    fn taken(mut self) -> u64 {
        // Consume this group's holder before unregistering can end the group.
        let slot = self.meta.slot_or_make();
        let holder = slot.group.lock().held.take();
        // Remove our wait edge before the graph can see us as the owner.
        self.unregister();
        let rollback = match self.mode {
            Mode::Read => None,
            Mode::Lock | Mode::Write => {
                self.meta.stamp();
                Some(LinearGuard::new(self.meta, Meta::clear_owner))
            }
        };
        Span::finish(self.token.take());
        let now = Meta::now_ns(self.probe, slot);
        self.charge(slot, now, holder);
        if let Some(probe) = self.probe {
            probe.record(&LockWait {
                lock: self.meta.name,
                value_type: self.value_type,
                mode: self.mode,
                site: self.site,
                span: self.span,
                thread: probe.thread(),
                start_ns: self.start_ns,
                wait_ns: now.saturating_sub(self.start_ns),
                holder,
            });
        }
        if let Some(rollback) = rollback {
            let _ = LinearGuard::dismiss(rollback);
        }
        // 0 means "took it without waiting" to a release.
        now.max(1)
    }
}

impl Drop for Waiting<'_> {
    fn drop(&mut self) {
        if self.ended {
            return;
        }
        if unwinding(self.probe) {
            self.unregister();
        } else {
            self.finish_cancelled();
        }
    }
}

// --- Lock -------------------------------------------------------------------------------------

/// A named mutex: a [`raw::Mutex`] whose waits the profile sees.
pub struct Lock<T: ?Sized> {
    meta: Meta,
    raw: raw::Mutex<T>,
}

/// The guard of a [`Lock`].
#[must_use = "a lock is let go when its guard drops"]
pub struct LockGuard<'a, T: ?Sized> {
    meta: &'a Meta,
    site: &'static Location<'static>,
    /// When it was taken, on the probe's clock; 0 when it was taken without waiting.
    /// None disarms release recording while a signal splits the hold.
    acquired_ns: Option<u64>,
    inner: raw::MutexGuard<'a, T>,
}

impl<T> Lock<T> {
    /// A lock named `name` (what the profile and `blaze debug locks` call it: say what it
    /// guards, `"store.packs"`, `"sched.ready"`) holding `value`.
    pub const fn new(name: &'static str, value: T) -> Lock<T> {
        let raw = raw::Mutex::new(value);
        Lock { meta: Meta::new(name, false), raw }
    }

    /// A lock on the recording path itself (the profiler's), which never records its waits:
    /// recording them would take it again.
    pub const fn unrecorded(name: &'static str, value: T) -> Lock<T> {
        let raw = raw::Mutex::new(value);
        Lock { meta: Meta::new(name, true), raw }
    }

    /// A lock that records into `probe` rather than the process's: a simulation's.
    pub fn probed(name: &'static str, value: T, probe: &'static dyn Probe) -> Lock<T> {
        Lock::probed_planted(name, value, probe, LockPlant::None)
    }

    /// [`Lock::probed`] with a planted bug in its record: the lock record's control.
    pub fn probed_planted(
        name: &'static str,
        value: T,
        probe: &'static dyn Probe,
        plant: LockPlant,
    ) -> Lock<T> {
        let lock = Lock::new(name, value);
        let slot = pool::alloc_contention(Contention::new(Some(probe), plant));
        lock.meta.contention.store(slot, Ordering::Release);
        lock
    }

    pub fn into_inner(self) -> T {
        self.raw.into_inner()
    }
}

impl<T: ?Sized> Lock<T> {
    pub fn name(&self) -> &'static str {
        self.meta.name
    }

    /// Allocate the contention slot up front so the first contended acquire on a hot path makes
    /// no pool allocation.
    pub fn prewarm_contention(&self) {
        let _ = self.meta.slot_or_make();
    }

    /// Whether this lock has allocated a contention slot.
    pub fn has_contention_slot(&self) -> bool {
        !self.meta.contention.load(Ordering::Relaxed).is_null()
    }

    /// The lock, waiting for it if another holds it; a wait is recorded.
    #[inline]
    #[track_caller]
    pub fn lock(&self) -> LockGuard<'_, T> {
        let site = Location::caller();
        match self.raw.try_lock() {
            Some(inner) => {
                self.meta.stamp();
                LockGuard { meta: &self.meta, site, acquired_ns: Some(0), inner }
            }
            None => self.lock_slow(site),
        }
    }

    #[cold]
    #[inline(never)]
    fn lock_slow(&self, site: &'static Location<'static>) -> LockGuard<'_, T> {
        let waiting = Waiting::begin(&self.meta, site, Mode::Lock, type_name::<T>(), None);
        let inner = self.raw.lock();
        let acquired_ns = waiting.taken();
        LockGuard { meta: &self.meta, site, acquired_ns: Some(acquired_ns), inner }
    }

    /// The lock if no one holds it, without waiting (and so without a record).
    #[inline]
    #[track_caller]
    pub fn try_lock(&self) -> Option<LockGuard<'_, T>> {
        let site = Location::caller();
        self.raw.try_lock().map(|inner| {
            self.meta.stamp();
            LockGuard { meta: &self.meta, site, acquired_ns: Some(0), inner }
        })
    }

    /// The lock, waiting at most `most` for it; a wait that ends with the lock is recorded (one
    /// that times out opens and closes its span, and is charged to the meter with no holder).
    #[track_caller]
    pub fn try_lock_for(&self, most: Duration) -> Option<LockGuard<'_, T>> {
        let site = Location::caller();
        if let Some(inner) = self.raw.try_lock() {
            self.meta.stamp();
            return Some(LockGuard { meta: &self.meta, site, acquired_ns: Some(0), inner });
        }
        let waiting = Waiting::begin(&self.meta, site, Mode::Lock, type_name::<T>(), Some(most));
        let Some(inner) = self.raw.try_lock_for(most) else {
            waiting.timed_out();
            return None;
        };
        let acquired_ns = waiting.taken();
        Some(LockGuard { meta: &self.meta, site, acquired_ns: Some(acquired_ns), inner })
    }

    /// Begins a wait for the lock without blocking: the slow path's first half, for a
    /// simulation to drive (it steps the holder, then [`Queued::take`]s). The wait counts as
    /// waiting from now, as a blocked acquire's does.
    #[track_caller]
    pub fn enqueue(&self) -> Queued<'_, T> {
        let waiting = Waiting::begin(&self.meta, Location::caller(), Mode::Lock, type_name::<T>(), None);
        Queued { lock: self, waiting }
    }

    pub fn is_locked(&self) -> bool {
        self.raw.is_locked()
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.raw.get_mut()
    }

    pub fn data_ptr(&self) -> *mut T {
        self.raw.data_ptr()
    }
}

/// A wait for a [`Lock`] begun by [`Lock::enqueue`]. Dropping it without taking
/// the lock normally closes the span without recording an acquisition or charging the meter.
pub struct Queued<'a, T: ?Sized> {
    lock: &'a Lock<T>,
    waiting: Waiting<'a>,
}

impl<'a, T: ?Sized> Queued<'a, T> {
    /// The lock if it is free now, ending the wait and recording it; else the wait goes on.
    pub fn take(self) -> Result<LockGuard<'a, T>, Queued<'a, T>> {
        match self.lock.raw.try_lock() {
            None => Err(self),
            Some(inner) => {
                let Queued { lock, waiting } = self;
                let site = waiting.site;
                let acquired_ns = waiting.taken();
                Ok(LockGuard { meta: &lock.meta, site, acquired_ns: Some(acquired_ns), inner })
            }
        }
    }
}

impl<T: ?Sized> Drop for LockGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.meta.clear_owner();
        if self.meta.waiting.load(Ordering::Relaxed) != 0 {
            if let Some(at) = self.acquired_ns {
                self.meta.released(self.site, Mode::Lock, at);
            }
        }
    }
}

impl<T: ?Sized> Deref for LockGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<T: ?Sized> DerefMut for LockGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.inner
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for LockGuard<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for Lock<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut it = f.debug_struct("Lock");
        it.field("name", &self.meta.name);
        match self.raw.try_lock() {
            Some(held) => it.field("value", &&*held),
            None => it.field("value", &format_args!("<locked>")),
        };
        it.finish()
    }
}

// --- ReadLock ---------------------------------------------------------------------------------

/// A named reader-writer lock: a [`raw::RwLock`] whose waits the profile sees. Reach for it
/// only where reads hold the lock long; a value read often and written rarely is an arc-swap
/// or RCU, never a `ReadLock` (`blaze debug locks` says which).
pub struct ReadLock<T: ?Sized> {
    meta: Meta,
    raw: raw::RwLock<T>,
}

/// A shared read of a [`ReadLock`].
#[must_use = "a lock is let go when its guard drops"]
pub struct ReadGuard<'a, T: ?Sized> {
    meta: &'a Meta,
    site: &'static Location<'static>,
    acquired_ns: u64,
    inner: raw::RwLockReadGuard<'a, T>,
}

/// The exclusive write of a [`ReadLock`].
#[must_use = "a lock is let go when its guard drops"]
pub struct WriteGuard<'a, T: ?Sized> {
    meta: &'a Meta,
    site: &'static Location<'static>,
    acquired_ns: u64,
    inner: raw::RwLockWriteGuard<'a, T>,
}

impl<T> ReadLock<T> {
    /// A lock named `name` holding `value`; see [`Lock::new`].
    pub const fn new(name: &'static str, value: T) -> ReadLock<T> {
        let raw = raw::RwLock::new(value);
        ReadLock { meta: Meta::new(name, false), raw }
    }

    /// A lock on the recording path itself; see [`Lock::unrecorded`].
    pub const fn unrecorded(name: &'static str, value: T) -> ReadLock<T> {
        let raw = raw::RwLock::new(value);
        ReadLock { meta: Meta::new(name, true), raw }
    }

    pub fn into_inner(self) -> T {
        self.raw.into_inner()
    }
}

impl<T: ?Sized> ReadLock<T> {
    pub fn name(&self) -> &'static str {
        self.meta.name
    }

    /// Whether this read-write lock has allocated a contention slot.
    pub fn has_contention_slot(&self) -> bool {
        !self.meta.contention.load(Ordering::Relaxed).is_null()
    }

    #[inline]
    #[track_caller]
    pub fn read(&self) -> ReadGuard<'_, T> {
        let site = Location::caller();
        match self.raw.try_read() {
            Some(inner) => ReadGuard { meta: &self.meta, site, acquired_ns: 0, inner },
            None => self.read_slow(site),
        }
    }

    #[cold]
    #[inline(never)]
    fn read_slow(&self, site: &'static Location<'static>) -> ReadGuard<'_, T> {
        let waiting = Waiting::begin(&self.meta, site, Mode::Read, type_name::<T>(), None);
        let inner = self.raw.read();
        let acquired_ns = waiting.taken();
        ReadGuard { meta: &self.meta, site, acquired_ns, inner }
    }

    #[inline]
    #[track_caller]
    pub fn write(&self) -> WriteGuard<'_, T> {
        let site = Location::caller();
        match self.raw.try_write() {
            Some(inner) => {
                self.meta.stamp();
                WriteGuard { meta: &self.meta, site, acquired_ns: 0, inner }
            }
            None => self.write_slow(site),
        }
    }

    #[cold]
    #[inline(never)]
    fn write_slow(&self, site: &'static Location<'static>) -> WriteGuard<'_, T> {
        let waiting = Waiting::begin(&self.meta, site, Mode::Write, type_name::<T>(), None);
        let inner = self.raw.write();
        let acquired_ns = waiting.taken();
        WriteGuard { meta: &self.meta, site, acquired_ns, inner }
    }

    #[inline]
    #[track_caller]
    pub fn try_read(&self) -> Option<ReadGuard<'_, T>> {
        let site = Location::caller();
        self.raw.try_read().map(|inner| ReadGuard { meta: &self.meta, site, acquired_ns: 0, inner })
    }

    #[inline]
    #[track_caller]
    pub fn try_write(&self) -> Option<WriteGuard<'_, T>> {
        let site = Location::caller();
        self.raw.try_write().map(|inner| {
            self.meta.stamp();
            WriteGuard { meta: &self.meta, site, acquired_ns: 0, inner }
        })
    }

    #[inline]
    #[track_caller]
    pub fn try_read_for(&self, timeout: Duration) -> Option<ReadGuard<'_, T>> {
        let site = Location::caller();
        if let Some(inner) = self.raw.try_read_for(Duration::ZERO) {
            return Some(ReadGuard { meta: &self.meta, site, acquired_ns: 0, inner });
        }
        let started = raw::Clock::start(timeout);
        let waiting = Waiting::begin(&self.meta, site, Mode::Read, type_name::<T>(), Some(timeout));
        // Registration and probe callbacks count against the retry budget.
        let remaining = timeout.saturating_sub(started.spent());
        if remaining.is_zero() {
            waiting.timed_out();
            return None;
        }
        let Some(inner) = self.raw.try_read_for(remaining) else {
            waiting.timed_out();
            return None;
        };
        let acquired_ns = waiting.taken();
        Some(ReadGuard { meta: &self.meta, site, acquired_ns, inner })
    }

    #[inline]
    #[track_caller]
    pub fn try_write_for(&self, timeout: Duration) -> Option<WriteGuard<'_, T>> {
        let site = Location::caller();
        if let Some(inner) = self.raw.try_write_for(Duration::ZERO) {
            self.meta.stamp();
            return Some(WriteGuard { meta: &self.meta, site, acquired_ns: 0, inner });
        }
        let started = raw::Clock::start(timeout);
        let waiting = Waiting::begin(&self.meta, site, Mode::Write, type_name::<T>(), Some(timeout));
        let remaining = timeout.saturating_sub(started.spent());
        if remaining.is_zero() {
            waiting.timed_out();
            return None;
        }
        let Some(inner) = self.raw.try_write_for(remaining) else {
            waiting.timed_out();
            return None;
        };
        let acquired_ns = waiting.taken();
        Some(WriteGuard { meta: &self.meta, site, acquired_ns, inner })
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.raw.get_mut()
    }

    pub fn is_locked(&self) -> bool {
        self.raw.is_locked()
    }
}

impl<T: ?Sized> Drop for ReadGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        if self.meta.waiting.load(Ordering::Relaxed) != 0 {
            self.meta.released(self.site, Mode::Read, self.acquired_ns);
        }
    }
}

impl<T: ?Sized> Drop for WriteGuard<'_, T> {
    #[inline]
    fn drop(&mut self) {
        self.meta.clear_owner();
        if self.meta.waiting.load(Ordering::Relaxed) != 0 {
            self.meta.released(self.site, Mode::Write, self.acquired_ns);
        }
    }
}

impl<T: ?Sized> Deref for ReadGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        self.inner.get()
    }
}

impl<T: ?Sized> Deref for WriteGuard<'_, T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        self.inner.get()
    }
}

impl<T: ?Sized> DerefMut for WriteGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        self.inner.get_mut()
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for ReadLock<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut it = f.debug_struct("ReadLock");
        it.field("name", &self.meta.name);
        match self.raw.try_read() {
            Some(held) => it.field("value", &held.get()),
            None => it.field("value", &format_args!("<locked>")),
        };
        it.finish()
    }
}

// --- Signal -----------------------------------------------------------------------------------

fn deadline(start: u64, limit: Option<Duration>) -> Option<u64> {
    limit.map(|it| start.saturating_add(u64::try_from(it.as_nanos()).unwrap_or(u64::MAX)))
}

/// Runs `wait`, a wait for a notify of the signal `name` (a [`Signal`]'s or a channel's), inside
/// its span and wait-graph row; `left` is the time from now to its deadline (`None`: it has
/// none), which the row says on the probe's clock.
pub fn signal_span<R>(
    name: &'static str,
    left: Option<Duration>,
    wait: impl FnOnce() -> R,
) -> R {
    let probe = installed();
    let span = probe.map(|it| Span(it, it.wait_begin(Awaits::Signal(name))));
    let registered = probe.map(|probe| {
        let now_ns = probe.now_ns();
        let deadline_ns = deadline(now_ns, left);
        graph::register(stall::Blocked::Signal(name), probe.span(), now_ns, deadline_ns, None, None)
    });
    let result = wait();
    drop(registered);
    Span::finish(span);
    result
}

/// A named condition on a [`Lock`]: a [`raw::Cond`], each wait inside a span naming it. Only
/// a driver thread or the pool's idle park waits on one (`deadline-waits`): a fiber parks on
/// the scheduler instead. A wait may end with no notify, as any condition's: wait in a loop on
/// what it is for ([`Signal::wait_while`]).
pub struct Signal {
    name: &'static str,
    raw: raw::Cond,
}

impl Signal {
    pub const fn new(name: &'static str) -> Signal {
        let raw = raw::Cond::new();
        Signal { name, raw }
    }

    pub fn name(&self) -> &'static str {
        self.name
    }

    /// A condition wait splits a guard into two distinct holds. Keep the
    /// predicate out of the wait graph: it can itself block on another lock.
    fn park<T: ?Sized>(&self, guard: &mut LockGuard<'_, T>, left: Option<Duration>) -> bool {
        struct Restamp<'a>(&'a Meta);

        impl Drop for Restamp<'_> {
            fn drop(&mut self) {
                self.0.stamp();
            }
        }

        // A probe can unwind before we let go or after we reacquire. Drop
        // still clears the owner and unlocks, but must not retry the probe.
        let acquired = guard.acquired_ns.take();
        let result = signal_span(self.name, left, || {
            let meta = guard.meta;
            if meta.waiting.load(Ordering::Relaxed) != 0 {
                if let Some(at) = acquired {
                    meta.released(guard.site, Mode::Lock, at);
                }
            }
            meta.clear_owner();
            // The raw guard restores ownership even on unwind.
            let _restamp = Restamp(meta);
            self.raw.wait(&mut guard.inner, left)
        });
        guard.acquired_ns = Some(0);
        result
    }

    /// Waits for a notify, letting `guard`'s lock go meanwhile.
    pub fn wait<T: ?Sized>(&self, guard: &mut LockGuard<'_, T>) {
        self.park(guard, None);
    }

    /// Waits while `condition` holds.
    pub fn wait_while<T: ?Sized>(
        &self,
        guard: &mut LockGuard<'_, T>,
        mut condition: impl FnMut(&mut T) -> bool,
    ) {
        while condition(&mut *guard.inner) {
            self.wait(guard);
        }
    }

    /// Waits for a notify for at most `most`: whether it passed first.
    pub fn wait_for<T: ?Sized>(&self, guard: &mut LockGuard<'_, T>, most: Duration) -> bool {
        self.park(guard, Some(most))
    }

    /// Waits while `condition` holds, for at most `most`: whether it passed first (with
    /// `condition` still holding).
    pub fn wait_while_for<T: ?Sized>(
        &self,
        guard: &mut LockGuard<'_, T>,
        mut condition: impl FnMut(&mut T) -> bool,
        most: Duration,
    ) -> bool {
        let start_ns = raw::monotonic_ns();
        while condition(&mut *guard.inner) {
            let elapsed = Duration::from_nanos(raw::monotonic_ns().saturating_sub(start_ns));
            let left = most.saturating_sub(elapsed);
            if left.is_zero() {
                return true;
            }
            if self.wait_for(guard, left) {
                return condition(&mut *guard.inner);
            }
        }
        false
    }

    pub fn notify_one(&self) {
        self.raw.notify(false);
    }

    pub fn notify_all(&self) {
        self.raw.notify(true);
    }
}

impl fmt::Debug for Signal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signal").field("name", &self.name).finish()
    }
}

// --- The shared map's lock (decision D64) -----------------------------------------------------

/// The lock blaze-hash's shared map takes for a shard's writers: this crate's [`Lock`], so a
/// writer's wait is a named, recorded deadline wait. blaze-hash sits below this crate and cannot
/// name it, so its map takes the lock as a type parameter and this is the one instantiation.
pub enum MapLock {}

// SAFETY: Lock stores the supplied T in one raw mutex. Only its Acquire
// holder lends that cell until Release unlock. For T: Send the mutex is
// Send + Sync and Meta owns only atomic state and a thread-safe pool slot,
// so moving, sharing and dropping the shard across threads are sound.
#[expect(unsafe_code, reason = "the shared map's lock contract (D64): `Lock` is a mutex")]
unsafe impl blaze_hash::shared::ShardLock for MapLock {
    type Lock<T> = Lock<T>;
    type Guard<'a, T: 'a> = LockGuard<'a, T>;

    fn new<T>(name: &'static str, value: T) -> Lock<T> {
        Lock::new(name, value)
    }

    #[track_caller]
    fn lock<T>(lock: &Lock<T>) -> LockGuard<'_, T> {
        lock.lock()
    }
}

/// A map of ordinary keys shared between threads (rule standard-structures): read with no lock,
/// written under a shard's [`MapLock`]; made by `SharedMap::new_in(name, alloc)`, `name` saying
/// what it holds.
#[expect(clippy::disallowed_types, reason = "the one instantiation of the shared map (D64)")]
pub type SharedMap<K, V, A> = blaze_hash::SharedMap<K, V, A, MapLock>;

/// A set shared between threads, as [`SharedMap`].
#[expect(clippy::disallowed_types, reason = "the one instantiation of the shared set (D64)")]
pub type SharedSet<K, A> = blaze_hash::SharedSet<K, A, MapLock>;

/// A map on hashes shared between threads, indexed by the hash itself, as [`SharedMap`].
#[expect(clippy::disallowed_types, reason = "the one instantiation of the shared map (D64)")]
pub type SharedByHash<K, V, A> = blaze_hash::SharedByHash<K, V, A, MapLock>;

/// [`SharedMap`] on a named hasher `S`: for digest keys, `blaze_hash::DigestState`, which takes
/// a key's digest word as its hash (blaze-hash digest.rs) where `SharedMap`'s `FixedState` runs
/// `Hash` over every byte.
#[expect(clippy::disallowed_types, reason = "the one instantiation of the shared map (D64)")]
pub type SharedMapBy<K, V, S, A> = blaze_hash::shared::Map<K, V, S, A, MapLock>;

/// [`SharedSet`] on a named hasher `S`, as [`SharedMapBy`].
#[expect(clippy::disallowed_types, reason = "the one instantiation of the shared set (D64)")]
pub type SharedSetBy<K, S, A> = blaze_hash::shared::Set<K, S, A, MapLock>;

#[cfg(all(test, not(blaze_check)))]
mod tests {
    #![forbid(unsafe_code)]

    use super::{Duration, deadline};
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    use super::{AtomicU64, Awaits, Lock, LockWait, Ordering, Probe, Signal, std, thread_mark};

    #[test]
    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    fn saturated_wait_count_cannot_lose_forgotten_rows() {
        let lock = Lock::unrecorded("saturated", ());
        lock.meta.waiting.store(u32::MAX - 1, Ordering::SeqCst);
        let first = lock.enqueue();
        let second = lock.enqueue();
        drop((first, second));
        assert_eq!(lock.meta.waiting.load(Ordering::SeqCst), u32::MAX);
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn signal_reacquire_restores_owner_after_another_holder() {
        let lock = Lock::new("signal.owner", false);
        let signal = Signal::new("ready");
        std::thread::scope(|scope| {
            let mut guard = lock.lock();
            scope.spawn(|| {
                *lock.lock() = true;
                signal.notify_one();
            });
            signal.wait_while(&mut guard, |ready| !*ready);
            assert_eq!(lock.meta.owner.load(Ordering::Relaxed), thread_mark());
            assert_eq!(guard.acquired_ns, Some(0));
        });
    }

    #[test]
    fn timed_wait_deadline_never_becomes_unbounded() {
        assert_eq!(deadline(42, None), None);
        assert_eq!(deadline(42, Some(Duration::ZERO)), Some(42));
        assert_eq!(deadline(42, Some(Duration::from_nanos(5))), Some(47));
        assert_eq!(deadline(42, Some(Duration::MAX)), Some(u64::MAX));
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn cancelled_wait_does_not_pass_its_holder_to_a_new_group() {
        struct Fresh;
        impl Probe for Fresh {
            fn now_ns(&self) -> u64 { 1 }
            fn span(&self) -> u64 { 0 }
            fn thread(&self) -> u64 { thread_mark() }
            fn wait_begin(&self, _: Awaits) -> u64 { 1 }
            fn wait_end(&self, _: u64) {}
            fn record(&self, wait: &LockWait) { assert!(wait.holder.is_none()); }
        }
        let lock = Lock::probed("cancel.holder", (), &Fresh);
        let guard = lock.lock();
        let cancelled = lock.enqueue();
        drop(guard);
        drop(cancelled);
        assert!(lock.enqueue().take().is_ok());
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn queued_cancellation_closes_only_the_wait_span() {
        struct Counting(AtomicU64);
        impl Probe for Counting {
            fn now_ns(&self) -> u64 { 1 }
            fn span(&self) -> u64 { 0 }
            fn thread(&self) -> u64 { thread_mark() }
            fn wait_begin(&self, _: Awaits) -> u64 { 42 }
            fn wait_end(&self, token: u64) {
                assert_eq!(token, 42);
                self.0.fetch_add(1, Ordering::Relaxed);
            }
            fn record(&self, _: &LockWait) { panic!("cancelled wait acquired the lock"); }
        }
        static PROBE: Counting = Counting(AtomicU64::new(0));
        let lock = Lock::probed("cancel", (), &PROBE);
        let _held = lock.lock();
        drop(lock.enqueue().take());
        assert_eq!(lock.meta.waiting.load(Ordering::Relaxed), 0);
        assert_eq!(PROBE.0.load(Ordering::Relaxed), 1);
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn unwinding_probe_skips_wait_end_without_std_panicking() {
        struct Unwinding;
        impl Probe for Unwinding {
            fn unwinding(&self) -> bool { true }
            fn now_ns(&self) -> u64 { 1 }
            fn span(&self) -> u64 { 0 }
            fn thread(&self) -> u64 { thread_mark() }
            fn wait_begin(&self, _: Awaits) -> u64 { 1 }
            fn wait_end(&self, _: u64) {
                panic!("must be skipped when Probe::unwinding is true");
            }
            fn record(&self, _: &LockWait) { panic!("cancelled wait acquired the lock"); }
        }
        let lock = Lock::probed("cancel.unwinding", (), &Unwinding);
        let queued = lock.enqueue();
        assert_eq!(lock.meta.waiting.load(Ordering::Relaxed), 1);
        drop(queued);
        assert_eq!(lock.meta.waiting.load(Ordering::Relaxed), 0);
    }

    #[cfg(all(panic = "unwind", any(target_os = "linux", target_os = "macos", windows)))]
    #[test]
    fn failed_park_release_is_not_retried_when_guard_drops() {
        struct FailingRelease;
        impl Probe for FailingRelease {
            fn now_ns(&self) -> u64 { 1 }
            fn span(&self) -> u64 { 0 }
            fn thread(&self) -> u64 { panic!("release failed"); }
            fn wait_begin(&self, _: Awaits) -> u64 { 1 }
            fn wait_end(&self, _: u64) {}
            fn record(&self, _: &LockWait) {}
        }
        let lock = Lock::probed("park.release", (), &FailingRelease);
        let mut guard = lock.lock();
        let _queued = lock.enqueue();
        let signal = Signal::new("ready");
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            signal.wait_for(&mut guard, Duration::ZERO);
        }));
        assert!(failed.is_err());
        assert_eq!(lock.meta.owner.load(Ordering::Relaxed), thread_mark());
        drop(guard);
        assert_eq!(lock.meta.owner.load(Ordering::Relaxed), 0);
        assert!(!lock.is_locked());
    }

    #[cfg(all(panic = "unwind", any(target_os = "linux", target_os = "macos", windows)))]
    #[test]
    fn failed_probe_does_not_leave_waiter_or_owner() {
        static OBSERVED: AtomicU64 = AtomicU64::new(0);
        fn probed_lock() -> &'static Lock<()> {
            static LOCK: std::sync::OnceLock<Lock<()>> = std::sync::OnceLock::new();
            LOCK.get_or_init(|| Lock::probed("probe.failure", (), &Failing))
        }

        struct Failing;
        impl Probe for Failing {
            fn now_ns(&self) -> u64 { 1 }
            fn span(&self) -> u64 { 1 }
            fn thread(&self) -> u64 { thread_mark() }
            fn wait_begin(&self, _: Awaits) -> u64 { 1 }
            fn wait_end(&self, _: u64) {
                let owner = probed_lock().meta.owner.load(Ordering::Relaxed);
                OBSERVED.store(owner, Ordering::Relaxed);
                panic!("probe failure");
            }
            fn record(&self, _: &LockWait) {}
        }
        let lock = probed_lock();
        let abandoned = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _queued = lock.enqueue();
            panic!("operation failure");
        }));
        assert!(abandoned.is_err());
        assert_eq!(lock.meta.waiting.load(Ordering::Relaxed), 0);
        let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _result = lock.enqueue().take();
        }));
        assert!(failure.is_err());
        assert_eq!(OBSERVED.load(Ordering::Relaxed), thread_mark());
        assert_eq!(lock.meta.waiting.load(Ordering::Relaxed), 0);
        assert_eq!(lock.meta.owner.load(Ordering::Relaxed), 0);
        assert!(!lock.is_locked());
    }
}
