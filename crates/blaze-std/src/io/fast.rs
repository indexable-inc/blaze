//! What a world reads and does without its lock (docs/plan/design/std.md, "End state:
//! efficiency", pieces 6, 7 and 11): the native driver's clock, and the file calls the native
//! driver lets its asker make on the asker's own thread ([`blaze_core::threads::inline`]).
//!
//! One seam, two instantiations (rule strategy-is-a-type-parameter), chosen once as the world
//! is made ([`Beside::of`]):
//! - a native world reads its clock from a [`Monotonic`] held here, on the instant its driver
//!   began, so a read takes no lock; and makes the blocking file calls of blaze-core's table
//!   inline, its `Done` the one the queue would have delivered;
//! - a simulated world (and a guest's escape) keeps everything under its lock: its virtual
//!   clock moves only inside the driver's own calls (a poll, `idle_until`, `Sim::advance`),
//!   and every effect keeps its queue, so the simulation still reorders, fails and crashes
//!   each one. Its behaviour is the one it had before this file.
//!
//! What still waits, and its bound: a queued effect is waited for by `Cx::wait`, with its
//! deadline and its span, as before. An inline call is not cancellable: the context's deadline
//! is looked at before it, and it is one the kernel answers without waiting for another
//! process or an event (blaze-core's table says each, and its one unbounded case, a FIFO), its
//! span opened by `blaze_core::lock::io_wait`.

use alloc::sync::Arc;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use core::time::Duration;

use blaze_core::{
    Done, Driver, Effect, FileName, Tag,
    lock::LockGuard,
    threads::inline::{Inline, Lent, LentRead, Now, inline_op},
    wait::Monotonic,
};
use blaze_own::Share as _;

/// What [`Io::read_all_lent`] read: the bytes added, or a length that moved, or the driver's
/// failure (an allocator's refusal is the call's `Stopped`).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an outcome with an error's text
pub(crate) enum ReadAllLent {
    /// This many bytes added to `into`: the whole file.
    Read(usize),
    /// The file's length moved between its `fstat` and its read (blaze-core `LentRead::Moved`).
    Moved { stated: u64, read: u64 },
    /// The file did not exist on a confined read (`blaze_core::threads::inline::LentRead::NotFound`).
    NotFound,
    Failed(blaze_core::IoError),
}

use super::{Backend, Ends, Io, Reach, World, change, touch};
use crate::{Stopped, cx::Cx};

/// Where a world's clock is read.
#[derive(Clone, Copy, Debug)]
pub(super) enum Time {
    /// The native driver's clock, held here: a read is the system's monotonic clock, no lock.
    Native(Monotonic),
    /// Under the world's lock: the simulation's virtual clock, which moves only inside the
    /// driver's own calls, and a guest's escape's.
    Locked,
}

/// Lock-free gate beside the world's lock for [`crate::trace::Trace`]: once `most` is reached
/// (or 0), `Cx::span` and `Cx::event` never contend on the world's lock. Also co-locates the
/// native cross-thread [`PollWake`] handoff state in the same single per-world allocation.
pub(super) struct TraceGate {
    open: AtomicBool,
    dropped: AtomicU64,
    pub(super) poll_wake: Option<PollWake>,
}

impl TraceGate {
    fn new(most: usize, poll_wake: Option<PollWake>) -> TraceGate {
        TraceGate { open: AtomicBool::new(most > 0), dropped: AtomicU64::new(0), poll_wake }
    }

    #[inline]
    pub(super) fn is_open(&self) -> bool {
        self.open.load(Ordering::Relaxed)
    }

    #[inline]
    pub(super) fn close(&self) {
        self.open.store(false, Ordering::Release);
    }

    #[inline]
    pub(super) fn drop_one(&self) {
        self.dropped.fetch_add(1, Ordering::Relaxed);
    }

    #[inline]
    pub(super) fn take_dropped(&self) -> u64 {
        self.dropped.swap(0, Ordering::AcqRel)
    }
}

/// Refcounted Linux root directory descriptor wrapper implementing `Clone` via `Share::share`
/// so [`Beside`] can keep `#[derive(Clone)]` with zero extra `.clone()` calls.
#[cfg(target_os = "linux")]
struct SharedLinuxRoot(blaze_own::Arc<crate::rt::NativeRootDir, blaze_own::SharedAlloc<'static>>);

#[cfg(target_os = "linux")]
impl Clone for SharedLinuxRoot {
    fn clone(&self) -> Self {
        Self(self.0.share())
    }
}

/// Cross-thread handoff state beside a native world's `Lock<World>`: when one thread holds the
/// world lock inside a blocking `driver.poll(..., until)`, another thread that needs the lock
/// to `submit` / `take` / `forget` (or to poll with an earlier deadline) signals the driver's
/// waker instead of waiting behind the poller's timeout, preventing multi-thread futex-barging
/// convoys on shared native `Io` handles.
pub(super) struct PollWake {
    waker: Option<blaze_core::Waker>,
    /// Non-polling threads (`submit`, `take`, `forget`, `fresh`) waiting on `world`.
    pub(super) urgent_waiters: AtomicU32,
    /// Polling threads waiting on `world`.
    pub(super) poll_waiters: AtomicU32,
    /// Whether a thread is currently inside `driver.poll`.
    pub(super) polling: AtomicBool,
    /// Current poller's deadline in nanoseconds (`u64::MAX` for `Deadline::NEVER`).
    pub(super) poll_until_ns: AtomicU64,
    /// Earliest deadline (nanos) of any waiting poller, reset when a poller enters `driver.poll`.
    pub(super) min_waiter_ns: AtomicU64,
    /// Monotonic counter bumped on every world-lock acquisition so a poller yielding to waiting
    /// threads does not immediately barge back into `try_lock()` before a woken waiter runs.
    pub(super) acquires: AtomicU64,
    /// Pollers currently parked in `handoff_to_waiters` waiting for a woken waiter to acquire
    /// `world` (`0` on the uncontended fast path so `note_acquire` makes zero syscalls).
    pub(super) handoff_waiters: AtomicU32,
}

impl PollWake {
    fn new(waker: Option<blaze_core::Waker>) -> PollWake {
        PollWake {
            waker,
            urgent_waiters: AtomicU32::new(0),
            poll_waiters: AtomicU32::new(0),
            polling: AtomicBool::new(false),
            poll_until_ns: AtomicU64::new(u64::MAX),
            min_waiter_ns: AtomicU64::new(u64::MAX),
            acquires: AtomicU64::new(0),
            handoff_waiters: AtomicU32::new(0),
        }
    }

    #[inline]
    pub(super) fn note_acquire(&self) {
        self.acquires.fetch_add(1, Ordering::Release);
        #[cfg(any(target_os = "linux", target_os = "macos", windows))]
        if self.handoff_waiters.load(Ordering::Acquire) > 0 {
            blaze_core::wait::wake_shared(&self.acquires);
        }
    }

    #[inline]
    pub(super) fn wake(&self) {
        if let Some(waker) = &self.waker {
            waker.wake();
        }
    }
}

/// What a shared world keeps beside its lock: what is read or done with none.
#[derive(Clone)]
pub(super) struct Beside {
    pub(super) time: Time,
    /// The native driver's inline file calls; `None` where every effect keeps its queue.
    files: Option<Inline>,
    /// On Linux native worlds, the already-pinned root directory descriptor kept beside the
    /// world lock so read-only `Stat`, `Lstat`, and `Stamp` execute lock-free via direct
    /// `openat(O_PATH)` + `statx` on the calling worker thread.
    #[cfg(target_os = "linux")]
    linux_root: Option<SharedLinuxRoot>,
    /// Whether this world has a simulated disk ledger (`false` on native worlds so
    /// `waited_for_device` / `names_synced` take no lock).
    pub(super) has_disk: bool,
    /// Lock-free gate for trace recording (and native `PollWake`) so full/disabled traces and
    /// cross-thread poll handoffs share one per-world allocation and never lock the world.
    pub(super) trace: Arc<TraceGate>,
    /// Whether a test called `Io::record()` (always `false` outside tests, letting read-only
    /// inline file calls bypass the global `world` lock completely).
    #[cfg(test)]
    pub(super) recording: Arc<AtomicBool>,
    /// The tests' view of this world (counts and the switch), shared by its clones.
    #[cfg(test)]
    pub(super) seen: Arc<Seen>,
}

/// What the tests count of one world, and their switch between the two native routes.
#[cfg(test)]
#[derive(Default)]
pub(crate) struct Seen {
    /// Every reach of the world's lock through `Io::world`.
    pub(crate) locks: AtomicU64,
    /// Every lent write's bytes copied into an effect the queue carries.
    pub(super) copies: AtomicU64,
    /// Every effect made inline.
    pub(crate) inline: AtomicU64,
    /// Every effect handed to the driver's queue (`Io::hand_over`), both routes.
    pub(super) handoffs: AtomicU64,
    /// The test-only switch: every effect of a native world through its queue, as before
    /// piece 7, so the two routes can be compared on one machine.
    pub(super) queued_only: AtomicBool,
}

impl Beside {
    /// What `driver` lets a world read and do without its lock.
    pub(super) fn of(
        driver: &Backend,
        trace_most: usize,
        #[cfg(target_os = "linux")] linux_root: Option<blaze_own::Arc<crate::rt::NativeRootDir, blaze_own::SharedAlloc<'static>>>,
    ) -> Beside {
        let (time, files, poll_wake, has_disk) = match driver {
            #[cfg(any(target_os = "linux", target_os = "macos", windows))]
            Backend::Native(native) => (
                Time::Native(native.clock()),
                native.inline_files(),
                Some(PollWake::new(native.waker())),
                false,
            ),
            Backend::Sim(_) => (Time::Locked, None, None, true),
            Backend::Guest(_) => (Time::Locked, None, None, false),
        };
        #[cfg(target_os = "linux")]
        let linux_root = match driver {
            Backend::Native(_) => linux_root.map(SharedLinuxRoot),
            Backend::Sim(_) | Backend::Guest(_) => None,
        };
        Beside {
            time,
            files,
            #[cfg(target_os = "linux")]
            linux_root,
            has_disk,
            // alloc: once per world, the lock-free trace gate and native poll-wake state.
            trace: Arc::new(TraceGate::new(trace_most, poll_wake)),
            #[cfg(test)]
            // alloc: once per world, test recording flag.
            recording: Arc::new(AtomicBool::new(false)),
            #[cfg(test)]
            // alloc: once per world, a test's counts.
            seen: Arc::new(Seen::default()),
        }
    }

    /// The native clock's reading, or `None` for a clock under the lock.
    pub(super) fn now(&self) -> Option<Duration> {
        match self.time {
            Time::Native(clock) => Some(blaze_core::wait::Clock::now(&clock)),
            Time::Locked => None,
        }
    }
}

/// `effect` given the world's next tag, and recorded as `Io::submit` records it: the files it
/// touched and what was asked while a test records, and the generation of each file it
/// changes. Under the world's lock; the one home of this bookkeeping for both routes.
pub(super) fn stamp(world: &mut World, effect: impl FnOnce(Tag) -> Effect) -> Effect {
    let tag = Tag(world.next);
    world.next += 1;
    let effect = effect(tag);
    // The meter (D169): every effect, on its asker's thread, by kind (its time: `Io::call`).
    blaze_meter::call(effect.metered());
    if world.record {
        touch(&mut world.touched, &effect);
        // clone: a test's record of what was asked.
        world.asked.push(effect.clone());
    }
    change(&mut world.changed, &effect, tag.0 + 1);
    effect
}

/// Pure read-only inline effects that neither mutate `world.changed` nor require a driver tag
/// when test recording is off: executed completely lock-free on the calling thread.
#[inline]
fn is_readonly_inline(effect: &Effect) -> bool {
    matches!(
        effect,
        Effect::Stat { .. }
            | Effect::Lstat { .. }
            | Effect::Stamp { .. }
            | Effect::Entries { .. }
            | Effect::ReadLink { .. }
            | Effect::Read { .. }
            | Effect::ReadAll { .. }
            | Effect::ReadAdvise { .. }
    )
}

impl Io {
    /// Whether a test enabled effect recording (`Io::record()`); always `false` in production.
    #[inline]
    pub(super) fn is_recording(&self) -> bool {
        #[cfg(test)]
        {
            self.kept_beside().is_some_and(|b| b.recording.load(Ordering::Relaxed))
        }
        #[cfg(not(test))]
        {
            false
        }
    }

    /// Whether this world maintains a simulated disk ledger (`false` on native worlds).
    #[inline]
    pub(super) fn has_disk(&self) -> bool {
        self.kept_beside().is_some_and(|b| b.has_disk)
    }

    /// What this world keeps beside its lock; `None` for a hosted run, which keeps none.
    fn kept_beside(&self) -> Option<&Beside> {
        match &self.reach {
            Reach::Shared { beside, .. } => Some(beside),
            Reach::Hosted => None,
        }
    }

    /// The native driver's inline file calls, unless the tests' switch sends everything
    /// through the queue.
    pub(super) fn inline_files(&self) -> Option<&Inline> {
        let beside = self.kept_beside()?;
        #[cfg(test)]
        if beside.seen.queued_only.load(Ordering::Relaxed) {
            return None;
        }
        beside.files.as_ref()
    }

    /// On Linux native worlds (when not recording and not forced through the queue), returns the
    /// already-opened root directory descriptor for lock-free inline `Stat` / `Lstat` / `Stamp`.
    #[cfg(target_os = "linux")]
    pub(super) fn linux_root_fd(&self) -> Option<blaze_sys::Fd> {
        if self.is_recording() {
            return None;
        }
        let beside = self.kept_beside()?;
        #[cfg(test)]
        if beside.seen.queued_only.load(Ordering::Relaxed) {
            return None;
        }
        beside.linux_root.as_ref()?.0.opened_fd()
    }

    /// Lock-free Linux batched `statx` directly into a caller-provided sink (zero `Arc<Names>`,
    /// zero intermediate heap `Vec`, zero `bstd.io.world` lock). Returns `None` on non-Linux,
    /// simulated/guest/recording worlds, or batches over `STAMP_MOST`.
    #[cfg(target_os = "linux")]
    pub(crate) fn linux_stamp_each(
        &self,
        cx: &Cx,
        names: &blaze_core::Names,
        put: impl FnMut(usize, blaze_core::Stamp),
    ) -> Option<Result<(), Stopped>> {
        if names.len() > blaze_core::STAMP_MOST {
            return None;
        }
        let root_fd = self.linux_root_fd()?;
        if let Err(stopped) = cx.stopped_by(self.now()) {
            return Some(Err(stopped));
        }
        blaze_meter::call(blaze_meter::Call::Stat);
        linux_stamp_into(root_fd, names, put);
        #[cfg(test)]
        self.counted(|seen| &seen.inline);
        Some(Ok(()))
    }

    /// Non-Linux stub returning `None` so callers use platform-native `Inline` or queued paths.
    #[cfg(not(target_os = "linux"))]
    pub(crate) fn linux_stamp_each(
        &self,
        _cx: &Cx,
        _names: &blaze_core::Names,
        _put: impl FnMut(usize, blaze_core::Stamp),
    ) -> Option<Result<(), Stopped>> {
        None
    }

    /// Whether read-only `Effect::Stamp` (and inline `Effect::Entries` where the platform uses
    /// bulk listings) can run directly on the calling worker thread without taking `bstd.io.world`.
    pub(crate) fn has_inline_stamp(&self) -> bool {
        if self.is_recording() {
            return false;
        }
        if self.inline_files().is_some() {
            return true;
        }
        #[cfg(target_os = "linux")]
        {
            self.linux_root_fd().is_some()
        }
        #[cfg(not(target_os = "linux"))]
        {
            false
        }
    }

    /// Lock-free Linux inline execution of `Effect::Stat` and `Effect::Lstat` directly against
    /// the pinned root directory descriptor using `statx`, avoiding `bstd.io.world` lock
    /// contention across parallel workers.
    #[cfg(target_os = "linux")]
    pub(super) fn call_linux_inline(
        &self,
        cx: &Cx,
        root_fd: blaze_sys::Fd,
        effect: impl FnOnce(Tag) -> Effect,
    ) -> Result<Done, Stopped> {
        let built = effect(Tag(0));
        match built {
            Effect::Stat { ref file, .. } => {
                blaze_meter::call(blaze_meter::Call::Stat);
                let done = linux_stat(root_fd, file, true);
                #[cfg(test)]
                self.counted(|seen| &seen.inline);
                Ok(done)
            }
            Effect::Lstat { ref file, .. } => {
                blaze_meter::call(blaze_meter::Call::Stat);
                let done = linux_stat(root_fd, file, false);
                #[cfg(test)]
                self.counted(|seen| &seen.inline);
                Ok(done)
            }
            other => {
                let mut world = self.lock_urgent();
                let stamped = stamp(&mut world, |tag| {
                    let mut e = other;
                    *e.tag_mut() = tag;
                    e
                });
                let tag = stamped.tag();
                self.hand_over(world, stamped);
                cx.wait(self, tag, Ends::Once)
            }
        }
    }

    /// The tests' view of this world; `None` for a hosted run.
    #[cfg(test)]
    pub(crate) fn seen(&self) -> Option<&Seen> {
        self.kept_beside().map(|beside| &*beside.seen)
    }

    /// [`Io::call`] on a native world with inline calls: read-only inline effects bypass the
    /// global `world` lock completely when not recording; mutating or non-inline effects stamp
    /// under one short lock hold as before.
    pub(super) fn call_inline(&self, cx: &Cx, files: &Inline, effect: impl FnOnce(Tag) -> Effect) -> Result<Done, Stopped> {
        if !self.is_recording() {
            let built = effect(Tag(0));
            if is_readonly_inline(&built) {
                blaze_meter::call(built.metered());
                return match files.perform_now(built) {
                    Now::Done(done) => {
                        #[cfg(test)]
                        self.counted(|seen| &seen.inline);
                        Ok(done)
                    }
                    Now::Queue(mut queued) => {
                        let mut world = self.lock_urgent();
                        let tag = Tag(world.next);
                        world.next += 1;
                        *queued.tag_mut() = tag;
                        self.hand_over(world, queued);
                        cx.wait(self, tag, Ends::Once)
                    }
                };
            }
            let mut world = self.lock_urgent();
            let stamped = stamp(&mut world, |tag| {
                let mut e = built;
                *e.tag_mut() = tag;
                e
            });
            if inline_op(&stamped).is_none() {
                let tag = stamped.tag();
                self.hand_over(world, stamped);
                return cx.wait(self, tag, Ends::Once);
            }
            drop(world);
            return match files.perform_now(stamped) {
                Now::Done(done) => {
                    #[cfg(test)]
                    self.counted(|seen| &seen.inline);
                    Ok(done)
                }
                Now::Queue(queued) => {
                    let tag = queued.tag();
                    self.hand_over(self.lock_urgent(), queued);
                    cx.wait(self, tag, Ends::Once)
                }
            };
        }
        let mut world = self.lock_urgent();
        let effect = stamp(&mut world, effect);
        if inline_op(&effect).is_none() {
            let tag = effect.tag();
            self.hand_over(world, effect);
            return cx.wait(self, tag, Ends::Once);
        }
        drop(world);
        match files.perform_now(effect) {
            Now::Done(done) => {
                #[cfg(test)]
                self.counted(|seen| &seen.inline);
                Ok(done)
            }
            Now::Queue(effect) => {
                let tag = effect.tag();
                self.hand_over(self.lock_urgent(), effect);
                cx.wait(self, tag, Ends::Once)
            }
        }
    }

    /// `effect`, stamped already, handed to the driver under `world`, which this lets go: the
    /// second half of [`Io::submit`] (the simulated disk's ledger, the driver, and the power
    /// cut a `bstd::test` arms).
    pub(super) fn hand_over(&self, mut world: LockGuard<'_, World>, effect: Effect) {
        #[cfg(test)]
        self.counted(|seen| &seen.handoffs);
        let World { driver, effects, disk, .. } = &mut *world;
        // A machine whose power `bstd::test` cut takes nothing: its ledger is told nothing.
        if let (Some(disk), Some(_)) = (disk.as_deref_mut(), driver.sim().filter(|sim| !sim.is_off())) {
            disk.submitted(&effect);
        }
        effects.push(effect);
        driver.submit(effects);
        // Under `bstd::test` the armed simulation cuts the power at an effect of its seed's: the
        // world crashes and the program's start ends here, unwound, with the lock let go first.
        let cut = driver.sim().is_some_and(blaze_core::sim::Sim::cut_due);
        drop(world);
        if cut {
            crate::simtest::power_lost(self);
        }
    }

    /// `bytes` written to `file` at `place` (its end, making it, or an offset of a file that
    /// is there), lent for the call: on a native world with inline calls, from `bytes`
    /// themselves, with no copy, the call ending once the system holds them; otherwise copied
    /// into the [`Effect::Append`] or [`Effect::WriteAt`] the queue carries, which is what the
    /// simulation reorders, fails and tears at a crash. Either way the `Done` is the effect's
    /// (`Done::Appended` or `Done::Written`), and the file's generation moves as for it.
    ///
    /// Why not a `Pending` whose op outlives the call (blaze-core's `WriteFrom` over a
    /// registered span): a wait that stops at its deadline returns while the driver's thread
    /// may still be reading the bytes, and the borrow would end under it. A lent write ends
    /// inside the call, so the borrow checker's `&[u8]` is the whole proof.
    pub(crate) fn write_lent(&self, cx: &Cx, file: &FileName, place: Lent, bytes: &[u8]) -> Result<Done, Stopped> {
        cx.stopped_by(self.now())?;
        // `bytes`: the effect's own, a `Vec<u8>` (inferred from the effect's field).
        let as_effect = |bytes, tag: Tag| {
            // clone: the effect's name, a refcount.
            let file = file.clone();
            match place {
                Lent::End => Effect::Append { file, bytes, tag },
                Lent::At(at) => Effect::WriteAt { file, at, bytes, tag },
            }
        };
        let Some(files) = self.inline_files() else {
            #[cfg(test)]
            self.counted(|seen| &seen.copies);
            // alloc: the effect's bytes, which blaze-core's `Effect` owns: the queue's route,
            // the simulation's, which keeps them to reorder and tear.
            let owned = bytes.to_vec();
            let tag = self.submit(|tag| as_effect(owned, tag));
            return cx.wait(self, tag, Ends::Once);
        };
        {
            let mut world = self.lock_urgent();
            // The effect this write stands for, for the generation and a test's record: its
            // bytes are copied only while a test records what was asked.
            // alloc: none unless a test records (an empty `Vec`, the `Default`, allocates nothing).
            let kept = if world.record { bytes.to_vec() } else { Default::default() };
            stamp(&mut world, |tag| as_effect(kept, tag));
        }
        let done = files.write_lent(file, place, bytes);
        #[cfg(test)]
        self.counted(|seen| &seen.inline);
        Ok(done)
    }

    /// The whole of `file` read straight into `into`'s uninitialized spare capacity (zero
    /// `memset(0)`, zero intermediate `Vec`, zero copy, zero global `world` lock when not
    /// recording). On every outcome but `Read`, `into` is untouched.
    pub(crate) fn read_all_lent(&self, cx: &Cx, file: &FileName, into: &mut crate::mem::Bytes<'_>) -> Option<Result<ReadAllLent, Stopped>> {
        self.read_all_inline(cx, file, into, false)
    }

    /// Kernel-confined, zero-memset whole-file read: opens `file` strictly beneath this world's
    /// root `dirfd` via `openat`/`O_NOFOLLOW` (Linux: `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)`),
    /// rejecting any symlink at any component with `ELOOP`.
    pub(crate) fn read_all_confined(&self, cx: &Cx, file: &FileName, into: &mut crate::mem::Bytes<'_>) -> Option<Result<ReadAllLent, Stopped>> {
        self.read_all_inline(cx, file, into, true)
    }

    /// Kernel-confined, zero-memset positional range read strictly beneath this world's root `dirfd`.
    pub(crate) fn read_range_confined(
        &self,
        cx: &Cx,
        file: &FileName,
        at: u64,
        len: usize,
        into: &mut crate::mem::Bytes<'_>,
    ) -> Option<Result<ReadAllLent, Stopped>> {
        let files = self.inline_files()?;
        let began = self.now();
        if let Err(stopped) = cx.stopped_by(began) {
            return Some(Err(stopped));
        }
        let kind = if self.is_recording() {
            let mut world = self.lock_urgent();
            let named = file.share();
            stamp(&mut world, |tag| Effect::Read { file: named, at, len, tag }).metered()
        } else {
            blaze_meter::call(blaze_meter::Call::Read);
            blaze_meter::Call::Read
        };
        let arena = into.arena();
        let read = files.read_confined_into_vec(file, Some((at, len)), into.as_vec_mut());
        #[cfg(test)]
        self.counted(|seen| &seen.inline);
        let ns = u64::try_from(self.now().saturating_sub(began).as_nanos()).unwrap_or(u64::MAX);
        cx.on_worker(|w| w.meter().call_took(kind, ns));
        Some(Ok(match read {
            LentRead::Read { len } => ReadAllLent::Read(usize::try_from(len).unwrap_or(usize::MAX)),
            LentRead::NoRoom { len } => {
                let asked = usize::try_from(len).unwrap_or(usize::MAX);
                return Some(Err(Stopped::OutOfMemory { arena, asked }));
            }
            LentRead::Moved { stated, read } => ReadAllLent::Moved { stated, read },
            LentRead::NotFound => ReadAllLent::NotFound,
            LentRead::Failed(error) => ReadAllLent::Failed(error),
        }))
    }

    /// Kernel-confined directory listing strictly beneath this world's root `dirfd`.
    pub(crate) fn entries_confined(
        &self,
        cx: &Cx,
        rel: &FileName,
        name: &blaze_core::DirName,
    ) -> Option<Result<Result<Option<blaze_core::Listing>, blaze_core::IoError>, Stopped>> {
        let files = self.inline_files()?;
        let began = self.now();
        if let Err(stopped) = cx.stopped_by(began) {
            return Some(Err(stopped));
        }
        let kind = if self.is_recording() {
            let mut world = self.lock_urgent();
            let asked = name.share();
            stamp(&mut world, |tag| Effect::Entries { dir: asked, tag }).metered()
        } else {
            blaze_meter::call(blaze_meter::Call::Read);
            blaze_meter::Call::Read
        };
        let listed = files.entries_confined(rel, name);
        #[cfg(test)]
        self.counted(|seen| &seen.inline);
        let ns = u64::try_from(self.now().saturating_sub(began).as_nanos()).unwrap_or(u64::MAX);
        cx.on_worker(|w| w.meter().call_took(kind, ns));
        match listed {
            blaze_core::threads::inline::ConfinedEntries::Listed(listing) => Some(Ok(Ok(Some(listing)))),
            blaze_core::threads::inline::ConfinedEntries::NotFound => Some(Ok(Ok(None))),
            blaze_core::threads::inline::ConfinedEntries::OutOfMemory => {
                Some(Err(Stopped::OutOfMemory { arena: "bstd::fs entries_confined", asked: 0 }))
            }
            blaze_core::threads::inline::ConfinedEntries::Failed(err) => Some(Ok(Err(err))),
        }
    }

    /// Streaming O(1)-memory `.part-<tag>` sweep over `rel` (or this driver's root when `None`)
    /// on native inline drivers. Returns `None` on simulated worlds.
    pub(crate) fn sweep_parts_confined(
        &self,
        cx: &Cx,
        rel: Option<&FileName>,
        should_remove: impl FnMut(&str, u64) -> bool,
    ) -> Option<Result<Result<u32, blaze_core::IoError>, Stopped>> {
        let files = self.inline_files()?;
        let began = self.now();
        if let Err(stopped) = cx.stopped_by(began) {
            return Some(Err(stopped));
        }
        let swept = files.sweep_parts_confined(rel, should_remove);
        let ns = u64::try_from(self.now().saturating_sub(began).as_nanos()).unwrap_or(u64::MAX);
        cx.on_worker(|w| w.meter().call_took(blaze_meter::Call::Attributes, ns));
        Some(Ok(swept))
    }

    fn read_all_inline(
        &self,
        cx: &Cx,
        file: &FileName,
        into: &mut crate::mem::Bytes<'_>,
        confined: bool,
    ) -> Option<Result<ReadAllLent, Stopped>> {
        let files = self.inline_files()?;
        let began = self.now();
        if let Err(stopped) = cx.stopped_by(began) {
            return Some(Err(stopped));
        }
        let kind = if self.is_recording() {
            let mut world = self.lock_urgent();
            // clone: the effect's name, a refcount.
            let named = file.clone();
            stamp(&mut world, |tag| Effect::ReadAll { file: named, tag }).metered()
        } else {
            blaze_meter::call(blaze_meter::Call::Read);
            blaze_meter::Call::Read
        };
        let arena = into.arena();
        let read = if confined {
            files.read_confined_into_vec(file, None, into.as_vec_mut())
        } else {
            files.read_all_into_vec(file, into.as_vec_mut())
        };
        #[cfg(test)]
        self.counted(|seen| &seen.inline);
        // The meter (D169): the call's time by its kind, as `Io::call` takes it.
        let ns = u64::try_from(self.now().saturating_sub(began).as_nanos()).unwrap_or(u64::MAX);
        cx.on_worker(|w| w.meter().call_took(kind, ns));
        Some(Ok(match read {
            LentRead::Read { len } => match usize::try_from(len) {
                Ok(len) => ReadAllLent::Read(len),
                Err(_) => return Some(Err(Stopped::OutOfMemory { arena, asked: usize::MAX })),
            },
            LentRead::NoRoom { len } => {
                let asked = usize::try_from(len).unwrap_or(usize::MAX);
                return Some(Err(Stopped::OutOfMemory { arena, asked }));
            }
            LentRead::Moved { stated, read } => ReadAllLent::Moved { stated, read },
            LentRead::NotFound => ReadAllLent::NotFound,
            LentRead::Failed(error) => ReadAllLent::Failed(error),
        }))
    }

    /// One more of what `which` names, in this world's tests' counts.
    #[cfg(test)]
    pub(super) fn counted(&self, which: impl FnOnce(&Seen) -> &AtomicU64) {
        if let Some(seen) = self.seen() {
            which(seen).fetch_add(1, Ordering::Relaxed);
        }
    }

    /// The tests' switch: `true` sends every effect of a native world through its queue.
    #[cfg(test)]
    pub(crate) fn queued_only(&self, on: bool) {
        if let Some(seen) = self.seen() {
            seen.queued_only.store(on, Ordering::Relaxed);
        }
    }
}

/// Mask of `statx` fields needed by `Stamp` and `Meta` (`TYPE | MODE | MTIME | CTIME | INO | SIZE`),
/// matching `crates/blaze-core/src/uring.rs::STATX_STAMP`.
#[cfg(target_os = "linux")]
const LINUX_STATX_MTIME: u32 = 0x0040;
#[cfg(target_os = "linux")]
const LINUX_STATX_CTIME: u32 = 0x0080;
#[cfg(target_os = "linux")]
const LINUX_STATX_INO: u32 = 0x0100;
#[cfg(target_os = "linux")]
const LINUX_STATX_STAMP: u32 = 0x0001 | 0x0002 | LINUX_STATX_MTIME | LINUX_STATX_CTIME | LINUX_STATX_INO | 0x0200;
/// `AT_STATX_DONT_SYNC`: read cached kernel inode attributes without triggering a network sync.
#[cfg(target_os = "linux")]
const LINUX_AT_STATX_DONT_SYNC: u32 = 0x4000;

#[cfg(target_os = "linux")]
fn linux_stamp_of_errno(errno: blaze_sys::Errno) -> blaze_core::Stamp {
    if errno == blaze_sys::Errno::NoEnt || errno == blaze_sys::Errno::NotDir {
        blaze_core::Stamp::GONE
    } else {
        blaze_core::Stamp::UNKNOWN
    }
}

#[cfg(target_os = "linux")]
fn linux_statx_at(dir: blaze_sys::Fd, leaf_with_nul: &[u8]) -> blaze_core::Stamp {
    use blaze_sys::linux;
    let Ok(leaf) = core::ffi::CStr::from_bytes_until_nul(leaf_with_nul) else {
        return blaze_core::Stamp::UNKNOWN;
    };
    let flags = linux::AtFlags::NO_FOLLOW | linux::AtFlags::from_bits(LINUX_AT_STATX_DONT_SYNC);
    let stat = match linux::statx(
        dir,
        blaze_sys::Path::new(leaf),
        flags,
        linux::StatxMask::from_bits(LINUX_STATX_STAMP),
    ) {
        Ok(stat) => stat,
        Err(errno) => return linux_stamp_of_errno(errno),
    };
    if stat.mask & LINUX_STATX_STAMP != LINUX_STATX_STAMP {
        return blaze_core::Stamp::UNKNOWN;
    }
    let ns = |t: &linux::StatxTime| {
        u64::from_ne_bytes(t.sec.to_ne_bytes())
            .wrapping_mul(1_000_000_000)
            .wrapping_add(u64::from(t.nsec))
    };
    blaze_core::Stamp {
        ino: stat.ino,
        size: stat.size,
        mtime_ns: ns(&stat.mtime),
        ctime_ns: ns(&stat.ctime),
        dev: blaze_sys::posix::proc::makedev(stat.dev_major, stat.dev_minor),
        mode: u32::from(stat.mode),
    }
}

/// Lock-free Linux batched `statx` over `names` relative to the pinned root descriptor `root`,
/// opening each parent directory once per contiguous directory run via `openat(O_PATH)` and
/// delivering each stamp directly to `put` (zero heap allocation, zero global lock).
#[cfg(target_os = "linux")]
fn linux_stamp_into(root: blaze_sys::Fd, names: &blaze_core::Names, mut put: impl FnMut(usize, blaze_core::Stamp)) {
    use blaze_sys::linux;
    let count = names.len();
    let mut parent_buf = [0u8; 4096];
    let mut parent_len: usize = 0;
    let mut has_parent = false;
    let mut dir: Result<Option<blaze_sys::posix::io::OwnedFd>, blaze_core::Stamp> = Ok(None);
    for at in 0..count {
        let name = names.with_nul(at);
        let (up, leaf) = match name.iter().rposition(|&b| b == b'/') {
            Some(slash) => match name.split_at_checked(slash) {
                Some((head, tail)) => match tail.get(1..) {
                    Some(rest) => (head, rest),
                    None => (head, tail),
                },
                None => (&[][..], name),
            },
            None => (&[][..], name),
        };
        let same_parent = has_parent && parent_buf.get(..parent_len) == Some(up);
        if !same_parent {
            has_parent = true;
            if up.is_empty() {
                parent_len = 0;
                dir = Ok(None);
            } else if let Some((nul, head)) = parent_buf.get_mut(..=up.len()).and_then(|buf| buf.split_last_mut())
            {
                head.copy_from_slice(up);
                *nul = 0;
                parent_len = up.len();
                let opened = match parent_buf.get(..=up.len()) {
                    Some(slice) => match core::ffi::CStr::from_bytes_with_nul(slice) {
                        Ok(cstr) => linux::openat(
                            root,
                            blaze_sys::Path::new(cstr),
                            linux::OpenFlags::PATH | linux::OpenFlags::DIRECTORY | linux::OpenFlags::CLOSE_ON_EXEC,
                            0,
                        )
                        .map(Some)
                        .map_err(linux_stamp_of_errno),
                        Err(_) => Err(blaze_core::Stamp::UNKNOWN),
                    },
                    None => Err(blaze_core::Stamp::UNKNOWN),
                };
                dir = opened;
            } else {
                parent_len = 0;
                has_parent = false;
                dir = Err(blaze_core::Stamp::UNKNOWN);
            }
        }
        let stamp = match &dir {
            Ok(None) => linux_statx_at(root, leaf),
            Ok(Some(fd)) => linux_statx_at(fd.fd(), leaf),
            Err(stamp) => *stamp,
        };
        put(at, stamp);
    }
}

/// Lock-free Linux single-path `statx` (`Effect::Stat` when `follow`, `Effect::Lstat` otherwise),
/// matching `crates/blaze-core/src/uring/files.rs::statted`.
#[cfg(target_os = "linux")]
fn linux_stat(root: blaze_sys::Fd, file: &FileName, follow: bool) -> Done {
    use blaze_sys::linux;
    let op = if follow { blaze_core::EffectKind::Stat } else { blaze_core::EffectKind::Lstat };
    let raw = file.as_str().as_bytes();
    let mut stack = [0u8; 4096];
    let Some((head, tail)) = stack.split_at_mut_checked(raw.len()) else {
        return Done::Failed(blaze_core::IoError::from(blaze_core::IoFault {
            op,
            code: Some(blaze_core::OsCode(i32::from(blaze_sys::Errno::NameTooLong.raw()))),
            path: Some(file.share()),
        }));
    };
    let Some((nul, _)) = tail.split_first_mut() else {
        return Done::Failed(blaze_core::IoError::from(blaze_core::IoFault {
            op,
            code: Some(blaze_core::OsCode(i32::from(blaze_sys::Errno::NameTooLong.raw()))),
            path: Some(file.share()),
        }));
    };
    head.copy_from_slice(raw);
    *nul = 0;
    let Some(slice) = stack.get(..=raw.len()) else {
        return Done::Failed(blaze_core::IoError::from(blaze_core::IoFault {
            op,
            code: Some(blaze_core::OsCode(i32::from(blaze_sys::Errno::NameTooLong.raw()))),
            path: Some(file.share()),
        }));
    };
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(slice) else {
        return Done::Failed(blaze_core::IoError::from(blaze_core::IoFault {
            op,
            code: Some(blaze_core::OsCode(i32::from(blaze_sys::Errno::Inval.raw()))),
            path: Some(file.share()),
        }));
    };
    let flags = if follow {
        linux::AtFlags::from_bits(LINUX_AT_STATX_DONT_SYNC)
    } else {
        linux::AtFlags::NO_FOLLOW | linux::AtFlags::from_bits(LINUX_AT_STATX_DONT_SYNC)
    };
    let stat = match linux::statx(
        root,
        blaze_sys::Path::new(cstr),
        flags,
        linux::StatxMask::from_bits(LINUX_STATX_STAMP),
    ) {
        Ok(stat) => stat,
        Err(blaze_sys::Errno::NoEnt) => return Done::Stat(None),
        Err(errno) => {
            return Done::Failed(blaze_core::IoError::from(blaze_core::IoFault {
                op,
                code: Some(blaze_core::OsCode(i32::from(errno.raw()))),
                path: Some(file.share()),
            }));
        }
    };
    let time = |t: &linux::StatxTime, bit: u32| -> u64 {
        match (stat.mask & bit != 0, u64::try_from(t.sec)) {
            (true, Ok(seconds)) => seconds.saturating_mul(1_000_000_000).saturating_add(u64::from(t.nsec)),
            (false, _) | (true, Err(_)) => 0,
        }
    };
    let modified_ns = time(&stat.mtime, LINUX_STATX_MTIME);
    let changed_ns = time(&stat.ctime, LINUX_STATX_CTIME);
    let ino = if stat.mask & LINUX_STATX_INO != 0 { stat.ino } else { 0 };
    let dev = blaze_sys::posix::proc::makedev(stat.dev_major, stat.dev_minor);
    Done::Stat(Some(blaze_core::Meta {
        len: stat.size,
        dir: stat.is_dir(),
        modified_ns,
        changed_ns,
        ino,
        dev,
    }))
}
