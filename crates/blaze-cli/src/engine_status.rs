//! A stopped or asked `blaze engine-check` says where it stands (rules 15, 16, 18): SIGTERM or
//! SIGINT stops it, its status written to the profile and to stderr and the process ended with
//! a typed status within [`STOP_BOUND`]; SIGINFO (macOS's Ctrl-T) or SIGUSR1 writes the status
//! and the check goes on; `--status-every <seconds>` writes one compact line each interval.
//!
//! The parts:
//!
//! - [`Board`]: what the workers and the driver say as they go, in atomics and small locks
//!   only: each stage's tasks known, started and done, its wall and its tasks' summed time, its
//!   memory at its end (engine_memory.rs `AtEnd`), and each running task in a slot (label,
//!   start, its frame's bytes when it began). A task starts through [`Board::start`], the
//!   workers' scheduling point: once a stop is asked it starts no more.
//! - [`write_status`]: the one printer of the status, the stop and the end profile's rows.
//! - [`Watch`]: the watcher's sans-IO core (rule 14), a function of the time and the requests.
//! - [`watched`]: its thin shell, a scoped thread that wakes every [`TICK`] (rule 18), runs
//!   only when a signal can ask or a line is due. When the workers reach no scheduling point
//!   in [`STOP_BOUND`], it writes the stop from the counters, names each task that did not
//!   stop, and ends the process with `Exit::StopStalled`.
//!
//! The signals' handlers only store into [`Requests`] (blaze-core run_signals.rs `Asked`),
//! handed to the driver by its edge (rule 75); no core reads a global.

use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use core::time::Duration;

use blaze_core::lock::{Lock, Signal};
use blaze_engine::{STAGES, Stage};
use blaze_own::FixedString;
use bstd::clock::Clock;
use bstd::fs::{Dir, ReadWrite};
use bstd::host::Host;
use bstd::out::Out;
use bstd::path::Path;
use bstd::procs::{By, Requests};
use bstd::sync::CachePadded;
use bstd::Cx;

use crate::engine_memory::AtEnd;

/// Why engine_status.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// The status file not written: a status is asked by a signal and answered on the watcher's
    /// thread, which has no caller to return to; the failure is said on stderr by name.
    SaidOnStderr,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SaidOnStderr => "said-on-stderr: a status asked by signal is answered on the watcher's thread with no caller to return to; the failure is said on stderr by name and the check goes on",
        }
    }
}

/// Running tasks the board names at once: past it a task is counted, never named.
pub(crate) const SLOTS: usize = 256;
/// The bytes of a task's label kept (cut at a character).
const LABEL: usize = 96;
/// How many running tasks the status names, the longest first.
pub(crate) const LONGEST: usize = 10;
/// Maximum completed slow items kept on [`Board`] for the dashboard's bottom strip.
pub(crate) const TOP_SLOWEST: usize = blaze_screen::MAX_SLOWEST;
/// Minimum completed task duration (200 ms, in ns) before updating the cold-path slowest ring.
pub(crate) const SLOW_ITEM_MIN_NS: u64 = 200_000_000;
/// From a stop asked to the process ended, at most (the brief's 2 s).
pub(crate) const STOP_BOUND: Duration = Duration::from_secs(2);
/// The watcher's wake: responsive enough for live TUI updates and prompt signal observation.
const TICK: Duration = Duration::from_millis(25);
/// The status text's most bytes, on the watcher's stack.
const TEXT: usize = 32 << 10;
/// The watcher's context's scratch.
const WATCH_SCRATCH: usize = 1 << 20;

/// A task's label as the status prints it: inline, so a slot allocates nothing.
#[derive(Clone, Copy)]
pub(crate) struct Label {
    bytes: [u8; LABEL],
    len: u8,
}

impl Label {
    pub(crate) const EMPTY: Label = Label { bytes: [0; LABEL], len: 0 };

    /// `text`, cut at the last character that fits.
    pub(crate) fn of(text: &str) -> Label {
        let mut label = Label::EMPTY;
        let _ = label.write_str(text);
        label
    }

    /// `value` as `{:?}` prints it, cut as [`Label::of`].
    pub(crate) fn debug(value: &impl fmt::Debug) -> Label {
        let mut label = Label::EMPTY;
        let _ = write!(label, "{value:?}");
        label
    }

    pub(crate) fn as_str(&self) -> &str {
        // Whole characters alone are written (`write_str`): the bytes are UTF-8.
        self.bytes.get(..usize::from(self.len)).and_then(|bytes| core::str::from_utf8(bytes).ok()).unwrap_or("")
    }
}

impl fmt::Write for Label {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let at = usize::from(self.len);
        let room = LABEL.checked_sub(at).ok_or(fmt::Error)?;
        let prefix = bstd::safety::truncate_utf8(text, room);
        let end = at + prefix.len();
        let len = u8::try_from(end).map_err(|_| fmt::Error)?;
        self.bytes.get_mut(at..end).ok_or(fmt::Error)?.copy_from_slice(prefix.as_bytes());
        self.len = len;
        if prefix.len() < text.len() { Err(fmt::Error) } else { Ok(()) }
    }
}

/// A test's plant (rule 23): a request made by the board itself when `stage` has done `done`
/// tasks, deterministic on one worker.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    StopAfter { stage: Stage, done: u64, by: By },
    StatusAfter { stage: Stage, done: u64, by: By },
}

/// What may ask the command, given by its edge: the process's signals, a line's interval, a
/// test's plant.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Asking<'r> {
    pub(crate) requests: Option<&'r Requests>,
    pub(crate) every: Option<Duration>,
    pub(crate) plant: Plant,
}

impl Asking<'_> {
    /// Nothing asks: a test's run, or `why`.
    pub(crate) const NONE: Asking<'static> = Asking { requests: None, every: None, plant: Plant::None };
}

/// One stage's counts. Hot per-task atomics (`started`, `done`, `cpu_ns`, `refused`, `known`)
/// are isolated onto separate 128-byte cache lines ([`CachePadded`], rule 86) so 128 workers
/// starting and ending tasks never false-share with each other or with adjacent stages.
#[derive(Default)]
struct Counts {
    known: CachePadded<AtomicU64>,
    started: CachePadded<AtomicU64>,
    done: CachePadded<AtomicU64>,
    /// Completed items satisfied from the cache/store.
    cached: CachePadded<AtomicU64>,
    /// Starts refused by a stop.
    refused: CachePadded<AtomicU64>,
    /// Its tasks' time summed (ns).
    cpu_ns: CachePadded<AtomicU64>,
    /// Its phases' wall summed (ns), and when its running phase began plus 1 (0: none runs).
    wall_ns: AtomicU64,
    phase_from: AtomicU64,
}

/// A running task or live sub-activity. 128-byte aligned so `[Lock<Option<Slot>>; SLOTS]`
/// isolates every worker's slot lock onto its own cache line (rule 86).
#[repr(align(128))]
#[derive(Clone, Copy)]
struct Slot {
    stage: Option<Stage>,
    kind: blaze_screen::WorkKind,
    label: Label,
    from_ns: u64,
    /// Its frame's bytes used when it began (a worker's frame is not read from another thread).
    frame: u64,
    /// Optional structured sub-task progress (`done / total`, e.g. compiled native closure items).
    done: u32,
    total: u32,
    /// Unique claim ticket from `Board::cursor` so a stale [`SlotHandle`] cannot overwrite a
    /// reused slot.
    ticket: usize,
}

/// Default [`blaze_screen::WorkKind`] for an engine [`Stage`].
const fn default_work_kind(stage: Stage) -> blaze_screen::WorkKind {
    match stage {
        Stage::Scripts => blaze_screen::WorkKind::BuildScript,
        Stage::Units | Stage::Outlines | Stage::Names | Stage::Heads | Stage::Bodies | Stage::Lints => {
            blaze_screen::WorkKind::Blaze
        }
    }
}

/// Concise lowercase name for a Blaze checking stage in the live TUI hint.
const fn stage_hint_name(stage: Stage) -> &'static str {
    match stage {
        Stage::Units => "units",
        Stage::Scripts => "scripts",
        Stage::Outlines => "outlines",
        Stage::Names => "names",
        Stage::Heads => "heads",
        Stage::Bodies => "bodies",
        Stage::Lints => "lints",
    }
}

/// Snapshot of active tasks grouped by [`blaze_screen::WorkKind`], slowest-first per group
/// (used by periodic `--status-every` plain log lines).
struct Grouped {
    top: [[Option<Slot>; blaze_screen::MAX_GROUP_ITEMS]; blaze_screen::WORK_KINDS],
    counts: [u32; blaze_screen::WORK_KINDS],
}

/// Fixed-capacity top-[`TOP_SLOWEST`] completed slow items (descending by `elapsed_ms`),
/// updated only on the cold path when a watched task finishes with `elapsed_ns >= SLOW_ITEM_MIN_NS`.
#[derive(Clone, Copy)]
struct SlowestRing {
    items: [blaze_screen::SlowItem; TOP_SLOWEST],
    len: u8,
}

impl SlowestRing {
    const EMPTY: Self = Self { items: [blaze_screen::SlowItem::EMPTY; TOP_SLOWEST], len: 0 };

    fn record(&mut self, kind: blaze_screen::WorkKind, label: &str, elapsed_ms: u64) {
        if label.is_empty() {
            return;
        }
        let count = usize::from(self.len).min(TOP_SLOWEST);
        if count == TOP_SLOWEST && elapsed_ms <= self.items[TOP_SLOWEST - 1].elapsed_ms {
            return;
        }
        let mut pos = count;
        for (i, existing) in self.items.iter().take(count).enumerate() {
            if elapsed_ms > existing.elapsed_ms {
                pos = i;
                break;
            }
        }
        if pos >= TOP_SLOWEST {
            return;
        }
        if count < TOP_SLOWEST {
            self.items.copy_within(pos..count, pos + 1);
            self.len = u8::try_from(count + 1).unwrap_or(u8::MAX);
        } else {
            self.items.copy_within(pos..TOP_SLOWEST - 1, pos + 1);
        }
        self.items[pos] = blaze_screen::SlowItem::new(kind, label, elapsed_ms);
    }

    fn as_slice(&self) -> &[blaze_screen::SlowItem] {
        let len = usize::from(self.len).min(TOP_SLOWEST);
        &self.items[..len]
    }
}

/// Who writes the stopped status: the first to claim it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum Claim {
    Driver = 1,
    Watcher = 2,
}

/// Work on the coordinator thread, including gaps between worker phases and post-drive commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum CoordinatorOp {
    Idle = 0,
    Planning,
    AdmitPipeline,
    Dispatch,
    CollectWait,
    Merge,
    PutPhase,
    FlushStore,
    ServeFound,
    NextPhase,
    PhaseArena,
    Finish,
    MakeLines,
    PrintAnswer,
    SaveAnswer,
    CommitStore,
}

impl CoordinatorOp {
    /// Four low bits hold the operation (`0..=15`); the remaining bits hold exact nanoseconds for
    /// commands lasting up to ~36 years. Saturate rather than wrap beyond that range.
    fn pack(self, now_ns: u64) -> u64 {
        let tag = match self {
            Self::Idle => 0,
            Self::Planning => 1,
            Self::AdmitPipeline => 2,
            Self::Dispatch => 3,
            Self::CollectWait => 4,
            Self::Merge => 5,
            Self::PutPhase => 6,
            Self::FlushStore => 7,
            Self::ServeFound => 8,
            Self::NextPhase => 9,
            Self::PhaseArena => 10,
            Self::Finish => 11,
            Self::MakeLines => 12,
            Self::PrintAnswer => 13,
            Self::SaveAnswer => 14,
            Self::CommitStore => 15,
        };
        (now_ns.min(u64::MAX >> 4) << 4) | tag
    }

    fn unpack(packed: u64) -> (Self, u64) {
        let op = match packed & 15 {
            0 => Self::Idle,
            1 => Self::Planning,
            2 => Self::AdmitPipeline,
            3 => Self::Dispatch,
            4 => Self::CollectWait,
            5 => Self::Merge,
            6 => Self::PutPhase,
            7 => Self::FlushStore,
            8 => Self::ServeFound,
            9 => Self::NextPhase,
            10 => Self::PhaseArena,
            11 => Self::Finish,
            12 => Self::MakeLines,
            13 => Self::PrintAnswer,
            14 => Self::SaveAnswer,
            15 => Self::CommitStore,
            _ => Self::Idle,
        };
        (op, packed >> 4)
    }

    /// Concise lowercase label for the live dashboard hint when no worker slots are active.
    const fn hint_label(self) -> &'static str {
        match self {
            Self::Idle => "",
            Self::Planning => "planning",
            Self::AdmitPipeline => "admitting pipeline",
            Self::Dispatch => "dispatching",
            Self::CollectWait => "waiting on scripts",
            Self::Merge => "merging phase",
            Self::PutPhase => "writing phase records",
            Self::FlushStore => "flushing store",
            Self::ServeFound => "serving discovered files",
            Self::NextPhase => "next phase",
            Self::PhaseArena => "reclaiming phase arena",
            Self::Finish => "finishing engine",
            Self::MakeLines => "rendering diagnostics",
            Self::PrintAnswer => "printing answer",
            Self::SaveAnswer => "saving answer",
            Self::CommitStore => "committing store",
        }
    }
}

/// Stage-end memory and phase-arena recordings kept under one lock on [`Board`].
#[derive(Clone, Copy)]
struct StageStats {
    at_end: [AtEnd; STAGES],
    phase_mem: [crate::engine_phase_mem::StageMem; STAGES],
}

/// Cold-path sliding-window worker-slot duty cycle state held on [`Board`].
#[derive(Clone, Copy)]
struct WorkerDutyState {
    tracker: blaze_screen::WorkerDutyTracker,
    last_sample_ms: u64,
    initialized: bool,
}

impl WorkerDutyState {
    const EMPTY: Self = Self {
        tracker: blaze_screen::WorkerDutyTracker::EMPTY,
        last_sample_ms: 0,
        initialized: false,
    };
}

/// Minimum interval (ms) between sliding-window shifts in [`WorkerDutyState`].
const WORKER_DUTY_SAMPLE_MS: u64 = 200;

/// What the workers and the driver say as they go (the module's doc). Times are ns since the
/// command's start, as [`Board::now`] reads them.
pub(crate) struct Board<'r> {
    asked: Option<&'r Requests>,
    /// The plant's requests.
    own: Requests,
    plant: Plant,
    began: Duration,
    /// Total worker pool size / core count (`0` when unset).
    workers: AtomicU16,
    counts: [Counts; STAGES],
    /// Diagnostic error count emitted so far.
    errors: CachePadded<AtomicU32>,
    /// Diagnostic warning count emitted so far.
    warnings: CachePadded<AtomicU32>,
    /// Top-[`TOP_SLOWEST`] completed slow items (`>= SLOW_ITEM_MIN_NS`, cold path only).
    slowest: Lock<SlowestRing>,
    /// Sliding-window per-worker-slot busy percentage (cold path only, updated on snapshot ticks).
    worker_duty: Lock<WorkerDutyState>,
    /// Each stage's end-of-stage memory (`at_end`) and ended phases' arenas (`phase_mem`,
    /// engine_phase_mem.rs).
    stage_stats: Lock<StageStats>,
    /// What each checked body left past its task and what it took in its scratch, summed and
    /// at its most (engine_bodies.rs `BodyMemLive`, lane BD3): the `bodies memory:` line.
    pub(crate) bodies_mem: crate::engine_bodies::BodyMemLive,
    /// Whether a live watcher (`--status-every`, TTY TUI sink, or direct status test) is observing
    /// individual running-task slots. When `false`, `show*`/`start`/`Drop` skip `cursor` and
    /// `slots` locking completely (zero lock acquisitions on the hot path).
    slots_active: CachePadded<AtomicBool>,
    slots: [Lock<Option<Slot>>; SLOTS],
    cursor: CachePadded<AtomicUsize>,
    unslotted: CachePadded<AtomicU64>,
    /// The stage whose phase began last, plus 1 (0: none yet).
    stage: AtomicU8,
    /// Coordinator start time and operation in one atomic word (see `CoordinatorOp::pack`).
    coordinator: AtomicU64,
    claimed: AtomicU8,
    /// The work is over: the watcher ends.
    over: AtomicBool,
}

/// Cheap `Copy + Send + Sync` handle for updating an active [`Board`] slot's label in place
/// without altering its `from_ns` start time. Zero-alloc and zero-lock when unwatched
/// (`SlotHandle::NONE` or a task started while `slots_active` is false).
#[derive(Clone, Copy)]
pub(crate) struct SlotHandle<'b> {
    board: Option<&'b Board<'b>>,
    slot: Option<usize>,
    ticket: usize,
}

impl<'b> SlotHandle<'b> {
    /// Inert handle: `is_watched()` is `false` and `set_label` is a zero-cost no-op.
    pub(crate) const NONE: SlotHandle<'static> = SlotHandle { board: None, slot: None, ticket: 0 };

    /// Whether this handle points to a live watched slot.
    #[inline]
    pub(crate) fn is_watched(self) -> bool {
        self.slot.is_some()
    }

    /// Zero-alloc, zero-lock no-op when unwatched (`self.slot.is_none()`).
    /// Formats into a stack [`Label`] before locking the 128B-padded slot for a 96-byte copy.
    #[inline]
    pub(crate) fn set_label(self, make: impl FnOnce(&mut Label)) {
        self.set_label_and_progress(make, 0, 0);
    }

    /// Updates both this slot's label and its structured `(done, total)` sub-task progress in one
    /// lock acquisition so the live dashboard's `CRATES & FRONTIER` row shows real completion `%`.
    #[inline]
    pub(crate) fn set_label_and_progress(self, make: impl FnOnce(&mut Label), done: u32, total: u32) {
        let (Some(board), Some(at)) = (self.board, self.slot) else {
            return;
        };
        let Some(slot) = board.slots.get(at) else {
            return;
        };
        let mut label = Label::EMPTY;
        make(&mut label);
        let mut held = slot.lock();
        if let Some(entry) = held.as_mut().filter(|entry| entry.ticket == self.ticket) {
            entry.label = label;
            entry.done = done;
            entry.total = total;
        }
    }
}

/// A task started on the board: [`Running::end`] when it ends; dropped without it (a panic),
/// it only frees its slot.
pub(crate) struct Running<'b> {
    board: &'b Board<'b>,
    stage: Stage,
    slot: Option<usize>,
    ticket: usize,
    from_ns: u64,
}

/// A live sub-activity on the board (such as a proc-macro expansion running inside a
/// `Names` or `Bodies` task): frees its slot on drop without altering stage task counts.
pub(crate) struct ActivityGuard<'b> {
    board: &'b Board<'b>,
    slot: Option<usize>,
    ticket: usize,
}

/// A lexically nested operation on the single coordinator thread. Restores both the outer
/// operation and its original start time, so inner work does not reset its elapsed time.
#[must_use = "keep the guard alive while the coordinator operation runs"]
pub(crate) struct CoordinatorGuard<'b> {
    state: &'b AtomicU64,
    previous: u64,
}

impl Drop for CoordinatorGuard<'_> {
    fn drop(&mut self) {
        self.state.store(self.previous, Ordering::Release);
    }
}

impl<'b> ActivityGuard<'b> {
    /// Handle for updating this live sub-activity's label in place while it runs.
    #[inline]
    pub(crate) fn handle(&self) -> SlotHandle<'b> {
        match self.slot {
            Some(at) => SlotHandle { board: Some(self.board), slot: Some(at), ticket: self.ticket },
            None => SlotHandle::NONE,
        }
    }

    /// Updates this live sub-activity's label in place without altering its start time.
    /// Zero-alloc, zero-lock no-op when unwatched.
    #[inline]
    pub(crate) fn set_label(&self, make: impl FnOnce(&mut Label)) {
        self.handle().set_label(make);
    }
}

impl Drop for ActivityGuard<'_> {
    fn drop(&mut self) {
        if let Some(slot) = self.slot.and_then(|at| self.board.slots.get(at)) {
            *slot.lock() = None;
        }
    }
}

/// A phase begun: what [`Board::phase_ended`] tops up from.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PhaseMark {
    stage: Stage,
    started: u64,
    done: u64,
    refused: u64,
}

impl<'r> Board<'r> {
    /// A board for a command that began at `began` on its clock.
    pub(crate) fn new(asking: &Asking<'r>, began: Duration) -> Board<'r> {
        Board {
            asked: asking.requests,
            own: Requests::new(),
            plant: asking.plant,
            began,
            workers: AtomicU16::new(0),
            counts: core::array::from_fn(|_| Counts::default()),
            errors: CachePadded::new(AtomicU32::new(0)),
            warnings: CachePadded::new(AtomicU32::new(0)),
            slowest: Lock::new("engine.status.slowest", SlowestRing::EMPTY),
            worker_duty: Lock::new("engine.status.worker_duty", WorkerDutyState::EMPTY),
            stage_stats: Lock::new(
                "engine.status.stage_stats",
                StageStats {
                    at_end: [AtEnd::default(); STAGES],
                    phase_mem: [crate::engine_phase_mem::StageMem::default(); STAGES],
                },
            ),
            bodies_mem: crate::engine_bodies::BodyMemLive::new(),
            slots_active: CachePadded::new(AtomicBool::new(true)),
            slots: [const { Lock::new("engine.status.slot", None) }; SLOTS],
            cursor: CachePadded::new(AtomicUsize::new(0)),
            unslotted: CachePadded::new(AtomicU64::new(0)),
            stage: AtomicU8::new(0),
            coordinator: AtomicU64::new(0),
            claimed: AtomicU8::new(0),
            over: AtomicBool::new(false),
        }
    }

    /// Sets the total worker pool size / core count reported in [`blaze_screen::DashboardSnapshot`].
    pub(crate) fn set_workers(&self, workers: u16) {
        self.workers.store(workers, Ordering::Relaxed);
    }

    /// Total worker pool size / core count (`0` when unset).
    pub(crate) fn workers(&self) -> u16 {
        self.workers.load(Ordering::Relaxed)
    }

    /// Enters an operation on the single coordinator thread; drop guards in nesting order.
    pub(crate) fn enter_coordinator(&self, op: CoordinatorOp, now_ns: u64) -> CoordinatorGuard<'_> {
        let previous = self.coordinator.swap(op.pack(now_ns), Ordering::AcqRel);
        CoordinatorGuard { state: &self.coordinator, previous }
    }

    /// One bounded atomic load: a watcher cannot see a mixed operation and timestamp or
    /// spin waiting for a stalled coordinator to finish publishing its status.
    fn coordinator(&self) -> (CoordinatorOp, u64) {
        CoordinatorOp::unpack(self.coordinator.load(Ordering::Acquire))
    }

    /// Records `count` completed items satisfied from cache/store for `stage`.
    #[cfg_attr(not(test), expect(dead_code, reason = "wired by engine stages in follow-up lane; read by fill_dashboard_snapshot"))]
    pub(crate) fn record_cached(&self, stage: Stage, count: u64) {
        if let Some(counts) = self.counts.get(stage.index()) {
            counts.cached.fetch_add(count, Ordering::Relaxed);
        }
    }

    /// Records `count` diagnostic errors emitted so far.
    #[cfg_attr(not(test), expect(dead_code, reason = "wired by engine stages in follow-up lane; read by fill_dashboard_snapshot"))]
    pub(crate) fn record_errors(&self, count: u32) {
        self.errors.fetch_add(count, Ordering::Relaxed);
    }

    /// Records `count` diagnostic warnings emitted so far.
    #[cfg_attr(not(test), expect(dead_code, reason = "wired by engine stages in follow-up lane; read by fill_dashboard_snapshot"))]
    pub(crate) fn record_warnings(&self, count: u32) {
        self.warnings.fetch_add(count, Ordering::Relaxed);
    }

    /// Sets whether live task slots are tracked on `show*`/`start` calls, returning the prior value.
    pub(crate) fn set_watched(&self, active: bool) -> bool {
        self.slots_active.swap(active, Ordering::AcqRel)
    }

    /// Whether live task slots are currently being tracked.
    pub(crate) fn is_watched(&self) -> bool {
        self.slots_active.load(Ordering::Relaxed)
    }

    /// Now on `clock`, in ns since the command began.
    pub(crate) fn now(&self, clock: &Clock) -> u64 {
        ns(clock.now().since_start().saturating_sub(self.began))
    }

    /// The stop asked, if one was.
    pub(crate) fn stopping(&self) -> Option<By> {
        self.asked.and_then(Requests::stop).or_else(|| self.own.stop())
    }

    /// The status asked since the last take, taken.
    pub(crate) fn take_status(&self) -> Option<By> {
        self.asked.and_then(Requests::take_status).or_else(|| self.own.take_status())
    }

    /// The stage whose phase began last.
    pub(crate) fn stage(&self) -> Option<Stage> {
        Stage::ALL.get(usize::from(self.stage.load(Ordering::Acquire)).checked_sub(1)?).copied()
    }

    /// `who` writes the stopped status, unless the other claimed it first.
    pub(crate) fn claim(&self, who: Claim) -> bool {
        let tag = match who { Claim::Driver => 1, Claim::Watcher => 2 };
        self.claimed.compare_exchange(0, tag, Ordering::AcqRel, Ordering::Acquire).is_ok()
    }

    /// A phase of `stage` begins now with `known` tasks.
    pub(crate) fn phase_began(&self, stage: Stage, known: u64, now: u64) -> PhaseMark {
        let counts = &self.counts[stage.index()];
        counts.known.fetch_add(known, Ordering::AcqRel);
        counts.phase_from.store(now.saturating_add(1), Ordering::Release);
        const { assert!(STAGES <= 255) };
        let index = bstd::int::Cast::<usize, u8>::truncate(stage.index());
        self.stage.store(index + 1, Ordering::Release);
        PhaseMark { stage, started: counts.started.load(Ordering::Acquire), done: counts.done.load(Ordering::Acquire), refused: counts.refused.load(Ordering::Acquire) }
    }

    /// The phase of `mark` ended now, having entered `entered` tasks: its wall added, and the
    /// tasks no scheduling point counted (a stage that starts none on the board) counted done,
    /// unless a stop refused one of its starts (the rest were then not run).
    pub(crate) fn phase_ended(&self, mark: PhaseMark, entered: u64, now: u64) {
        let counts = &self.counts[mark.stage.index()];
        let from = counts.phase_from.swap(0, Ordering::AcqRel);
        counts.wall_ns.fetch_add(now.saturating_sub(from.saturating_sub(1)), Ordering::AcqRel);
        if counts.refused.load(Ordering::Acquire) != mark.refused {
            return;
        }
        let started = counts.started.load(Ordering::Acquire) - mark.started;
        let done = counts.done.load(Ordering::Acquire) - mark.done;
        counts.started.fetch_add(entered.saturating_sub(started), Ordering::AcqRel);
        counts.done.fetch_add(entered.saturating_sub(done), Ordering::AcqRel);
    }

    /// A stage's memory at its end (engine_memory.rs `Memory::merged`'s row), for the status.
    pub(crate) fn merged(&self, stage: Stage, at: AtEnd) {
        self.stage_stats.lock().at_end[stage.index()] = at;
    }

    /// A stage's phases' memory after one of its phases ended (engine_phase_mem.rs
    /// `PhaseLedger::add`), for the status.
    pub(crate) fn phase_mem(&self, stage: Stage, at: crate::engine_phase_mem::StageMem) {
        self.stage_stats.lock().phase_mem[stage.index()] = at;
    }

    /// A task of `stage` starts now, its frame at `frame` bytes: the workers' scheduling
    /// point. `None` once a stop is asked: the task is not run.
    pub(crate) fn start(&self, stage: Stage, label: impl FnOnce() -> Label, frame: u64, now: u64) -> Option<Running<'_>> {
        if self.stopping().is_some() {
            self.refused(stage, 1);
            return None;
        }
        Some(self.show_lazy(stage, label, frame, now))
    }

    /// `tasks` of `stage` not begun, refused by a stop.
    pub(crate) fn refused(&self, stage: Stage, tasks: u64) {
        if let Some(counts) = self.counts.get(stage.index()) {
            counts.refused.fetch_add(tasks, Ordering::AcqRel);
        }
    }

    /// Fast path when no watcher observes live slots: records the start in the stage's padded
    /// counter without touching `cursor`, `unslotted`, or any slot mutex.
    #[inline]
    fn show_unslotted(&self, stage: Stage, now: u64) -> Running<'_> {
        if let Some(counts) = self.counts.get(stage.index()) {
            counts.started.fetch_add(1, Ordering::AcqRel);
        }
        Running { board: self, stage, slot: None, ticket: 0, from_ns: now }
    }

    /// A task of `stage` starts now, deferring `label` construction so unwatched runs skip both
    /// formatting and slot locking.
    pub(crate) fn show_lazy(&self, stage: Stage, label: impl FnOnce() -> Label, frame: u64, now: u64) -> Running<'_> {
        if !self.slots_active.load(Ordering::Relaxed) {
            return self.show_unslotted(stage, now);
        }
        self.show(stage, label(), frame, now)
    }

    /// A task of `stage` starts now and runs whatever is asked (a stage whose tasks are begun
    /// all at once: its stop is the driver's, after them).
    pub(crate) fn show(&self, stage: Stage, label: Label, frame: u64, now: u64) -> Running<'_> {
        self.show_kind(stage, default_work_kind(stage), label, frame, now)
    }

    /// A task of `stage` with explicit [`blaze_screen::WorkKind`] attribution starts now.
    pub(crate) fn show_kind(
        &self,
        stage: Stage,
        kind: blaze_screen::WorkKind,
        label: Label,
        frame: u64,
        now: u64,
    ) -> Running<'_> {
        if !self.slots_active.load(Ordering::Relaxed) {
            return self.show_unslotted(stage, now);
        }
        if let Some(counts) = self.counts.get(stage.index()) {
            counts.started.fetch_add(1, Ordering::AcqRel);
        }
        let claimed = self.claim_slot(Slot { stage: Some(stage), kind, label, from_ns: now, frame, done: 0, total: 0, ticket: 0 });
        let (slot, ticket) = match claimed {
            Some((at, ticket)) => (Some(at), ticket),
            None => {
                self.unslotted.fetch_add(1, Ordering::AcqRel);
                (None, 0)
            }
        };
        Running { board: self, stage, slot, ticket, from_ns: now }
    }

    /// A live sub-activity (e.g. proc-macro expansion) starts now: shown in the live TUI
    /// and status dumps without modifying stage task counters.
    pub(crate) fn show_activity(
        &self,
        kind: blaze_screen::WorkKind,
        label: Label,
        now: u64,
    ) -> ActivityGuard<'_> {
        let claimed = if self.slots_active.load(Ordering::Relaxed) {
            self.claim_slot(Slot { stage: None, kind, label, from_ns: now, frame: 0, done: 0, total: 0, ticket: 0 })
        } else {
            None
        };
        let (slot, ticket) = match claimed {
            Some((at, ticket)) => (Some(at), ticket),
            None => (None, 0),
        };
        ActivityGuard { board: self, slot, ticket }
    }

    fn claim_slot(&self, mut entry: Slot) -> Option<(usize, usize)> {
        let first = self.cursor.fetch_add(1, Ordering::Relaxed);
        entry.ticket = first;
        for step in 0..SLOTS {
            let at = (first + step) % SLOTS;
            let Some(slot) = self.slots.get(at) else { continue };
            let mut held = slot.lock();
            if held.is_none() {
                *held = Some(entry);
                return Some((at, first));
            }
        }
        None
    }

    /// Active tasks grouped by [`blaze_screen::WorkKind`], slowest-first (up to
    /// [`blaze_screen::MAX_GROUP_ITEMS`] per category), for `--status-every` plain log lines.
    fn grouped(&self) -> Grouped {
        let mut top: [[Option<Slot>; blaze_screen::MAX_GROUP_ITEMS]; blaze_screen::WORK_KINDS] =
            [[None; blaze_screen::MAX_GROUP_ITEMS]; blaze_screen::WORK_KINDS];
        let mut counts = [0u32; blaze_screen::WORK_KINDS];
        for slot in self.slots.iter() {
            let Some(one) = slot.try_lock().and_then(|slot| *slot) else { continue };
            let k = one.kind.index();
            if let Some(count) = counts.get_mut(k) {
                *count = count.saturating_add(1);
            }
            if let Some(row) = top.get_mut(k) {
                if let Some(at) = row.iter().position(|existing| existing.map_or(true, |e| one.from_ns < e.from_ns)) {
                    row.copy_within(at..blaze_screen::MAX_GROUP_ITEMS - 1, at + 1);
                    if let Some(cell) = row.get_mut(at) {
                        *cell = Some(one);
                    }
                }
            }
        }
        Grouped { top, counts }
    }

    /// Each running task, the longest first (ties by slot), at most [`LONGEST`]; and how many
    /// run, named or not. A busy slot is reported separately so status never waits for it.
    fn longest(&self) -> ([Option<Slot>; LONGEST], u64, usize) {
        const { assert!(LONGEST <= 64); }
        let mut kept: [Option<Slot>; LONGEST] = [None; LONGEST];
        let mut running = self.unslotted.load(Ordering::Acquire);
        let mut busy = 0;
        for slot in self.slots.iter() {
            let Some(slot) = slot.try_lock() else {
                busy += 1;
                continue;
            };
            let Some(one) = *slot else { continue };
            running += 1;
            let Some(at) = kept.iter().position(|k| k.map_or(true, |k| one.from_ns < k.from_ns)) else { continue };
            kept.copy_within(at..LONGEST - 1, at + 1);
            kept[at] = Some(one);
        }
        (kept, running, busy)
    }

    /// The work is over: the watcher ends at its next wake.
    fn finish(&self) {
        self.over.store(true, Ordering::Release);
    }
}

impl<'b> Running<'b> {
    /// Handle for updating this task's live status label in place while it runs.
    #[inline]
    pub(crate) fn handle(&self) -> SlotHandle<'b> {
        match self.slot {
            Some(at) => SlotHandle { board: Some(self.board), slot: Some(at), ticket: self.ticket },
            None => SlotHandle::NONE,
        }
    }

    /// Updates this task's live status label in place without altering its start time.
    /// Zero-alloc, zero-lock no-op when unwatched.
    #[inline]
    pub(crate) fn set_label(&self, make: impl FnOnce(&mut Label)) {
        self.handle().set_label(make);
    }

    /// The task ended now.
    pub(crate) fn end(mut self, now: u64) {
        let board = self.board;
        let elapsed_ns = now.saturating_sub(self.from_ns);
        if let Some(counts) = board.counts.get(self.stage.index()) {
            counts.cpu_ns.fetch_add(elapsed_ns, Ordering::AcqRel);
            let done = counts.done.fetch_add(1, Ordering::AcqRel) + 1;
            match board.plant {
                Plant::StopAfter { stage, done: at, by } if stage == self.stage && done == at => board.own.ask_stop(by),
                Plant::StatusAfter { stage, done: at, by } if stage == self.stage && done == at => board.own.ask_status(by),
                Plant::None | Plant::StopAfter { .. } | Plant::StatusAfter { .. } => {}
            }
        }
        // Cold path only: when a watched task finishes in >= SLOW_ITEM_MIN_NS (200 ms), pop its
        // slot once (so `Drop` skips a second lock) and record it in the `TOP_SLOWEST` ring.
        if elapsed_ns >= SLOW_ITEM_MIN_NS {
            if let Some(slot) = self.slot.take().and_then(|idx| board.slots.get(idx)) {
                let popped = slot.lock().take();
                if let Some(one) = popped.filter(|one| one.ticket == self.ticket) {
                    let label = one.label.as_str();
                    if !label.is_empty() {
                        board.slowest.lock().record(one.kind, label, elapsed_ns / 1_000_000);
                    }
                }
            }
        }
    }
}

impl Drop for Running<'_> {
    fn drop(&mut self) {
        if let Some(slot) = self.slot.and_then(|at| self.board.slots.get(at)) {
            *slot.lock() = None;
        }
    }
}

/// What the status text says first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Heading {
    /// Asked by a signal, the check going on.
    Asked { by: By },
    /// Stopped by a signal; `stuck`: written by the watcher, the workers not stopped in time.
    Stopped { by: By, stuck: bool },
    /// The end profile's rows.
    End,
}

/// The status, the stop's text or the end profile's rows, at `now`: the one printer.
pub(crate) fn write_status(board: &Board<'_>, heading: Heading, now: u64, into: &mut impl fmt::Write) -> fmt::Result {
    let at = Secs(now);
    match heading {
        Heading::Asked { by } => writeln!(into, "status at {at} s (asked by {})", by.name())?,
        Heading::Stopped { by, .. } => match board.stage() {
            Some(stage) => writeln!(into, "stopped at {at} s by {} in stage {stage:?}", by.name())?,
            None => writeln!(into, "stopped at {at} s by {} before the first stage", by.name())?,
        },
        Heading::End => writeln!(into, "stages at the end, {at} s:")?,
    }
    // Diagnose the coordinator before taking any board locks: it may be stalled holding
    // stage_stats or a worker slot, even after the last stage ended with no running tasks.
    let (op, since_ns) = board.coordinator();
    if op != CoordinatorOp::Idle {
        writeln!(into, "coordinator: {op:?} ({} s)", Secs(now.saturating_sub(since_ns)))?;
    }
    let running = board.stage();
    for stage in Stage::ALL {
        let c = &board.counts[stage.index()];
        let from = c.phase_from.load(Ordering::Acquire);
        let wall = c.wall_ns.load(Ordering::Acquire) + if from > 0 { now.saturating_sub(from - 1) } else { 0 };
        let mark = if from > 0 && running == Some(stage) { " (running)" } else { "" };
        writeln!(
            into,
            "stage {stage:?}{mark}: tasks {} done / {} started / {} known · wall {} s · cpu {} s",
            c.done.load(Ordering::Acquire),
            c.started.load(Ordering::Acquire),
            c.known.load(Ordering::Acquire),
            Secs(wall),
            Secs(c.cpu_ns.load(Ordering::Acquire))
        )?;
    }
    if let Some(stats) = board.stage_stats.try_lock().map(|stats| *stats) {
        for stage in Stage::ALL {
            if stats.at_end[stage.index()].seen {
                crate::engine_memory::at_end_row(stage, &stats.at_end[stage.index()], into)?;
                writeln!(into)?;
            }
        }
        for stage in Stage::ALL {
            if stats.phase_mem[stage.index()].phases > 0 {
                crate::engine_phase_mem::row(stage, &stats.phase_mem[stage.index()], into)?;
                writeln!(into)?;
            }
        }
    } else {
        writeln!(into, "stage memory: snapshot busy")?;
    }
    // What a checked body leaves past its task, by part, and its scratch (engine_bodies.rs
    // `BodyMemLive`): nothing when no body was checked.
    board.bodies_mem.line(into)?;
    let s = blaze_mem::tag::snapshot();
    write!(into, "memory now (bytes): regions {} frames {} heap {}", s.resident_committed(), s.get(blaze_mem::Tag::Frames).live, s.heap_outside.saturating_add(s.heap()))?;
    match blaze_core::own_footprint() {
        Some((now_bytes, most)) => writeln!(into, " · footprint {now_bytes} (most {most})")?,
        None => writeln!(into, " · footprint unknown (the system did not answer)")?,
    }
    // Each tag's share (blaze-mem tag.rs `Counters`), which the totals above do not name
    // (tempo, 2026-11-18, tree 2c98ace5cf: the Bodies stage took 11 GB of regions in 21 s and
    // the line said only "regions"; rule 16). Every tag holding 64 MiB or more, largest first.
    let mut tags: [(blaze_mem::Tag, u64); blaze_mem::Tag::COUNT] = blaze_mem::Tag::ALL.map(|tag| (tag, s.get(tag).live));
    tags.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    write!(into, "memory by tag (bytes):")?;
    for (tag, live) in tags.iter().filter(|(_, live)| *live >= 64 << 20) {
        let c = s.get(*tag);
        write!(into, " · {tag:?} live {live} (most {}, reserved {}, regions {}, heap {})", c.high_water, c.reserved, c.regions, c.heap)?;
    }
    writeln!(into)?;
    let (longest, count, busy) = board.longest();
    write!(into, "running: {count} task(s)")?;
    if busy > 0 {
        write!(into, " · {busy} worker slot(s) busy during snapshot")?;
    }
    for one in longest.iter().flatten() {
        match one.stage {
            Some(stage) => write!(into, " · `{}` ({stage:?}) {} s, frame {} bytes", one.label.as_str(), Secs(now.saturating_sub(one.from_ns)), one.frame)?,
            None => write!(into, " · `{}` ({}) {} s", one.label.as_str(), one.kind.label("blaze"), Secs(now.saturating_sub(one.from_ns)))?,
        }
    }
    writeln!(into)?;
    if let Heading::Stopped { stuck: true, .. } = heading {
        for one in longest.iter().flatten() {
            writeln!(into, "did not stop: `{}` (running {} s)", one.label.as_str(), Secs(now.saturating_sub(one.from_ns)))?;
        }
        let unnamed = count.saturating_sub(bstd::int::Cast::<usize, u64>::widen(longest.iter().flatten().count()));
        if unnamed > 0 {
            writeln!(into, "did not stop: {unnamed} more task(s) not named (past the {LONGEST} longest)")?;
        }
    }
    Ok(())
}

/// The periodic line: `t 120 s · Bodies 4180/9120 tasks · footprint 9.8 GB (most 10.1) · frames
/// 6.2 GB · heap 0.9 GB · longest: tempo_node::run 41 s`.
pub(crate) fn line(board: &Board<'_>, now: u64, into: &mut impl fmt::Write) -> fmt::Result {
    write!(into, "t {} s", now / 1_000_000_000)?;
    if let Some(stage) = board.stage() {
        let c = &board.counts[stage.index()];
        write!(into, " · {stage:?} {}/{} tasks", c.done.load(Ordering::Acquire), c.known.load(Ordering::Acquire))?;
    }
    let (op, since_ns) = board.coordinator();
    if op != CoordinatorOp::Idle {
        write!(into, " · coordinator: {op:?} ({} s)", Secs(now.saturating_sub(since_ns)))?;
    }
    match blaze_core::own_footprint() {
        Some((now_bytes, most)) => write!(into, " · footprint {} GB (most {})", Gb(now_bytes), Gb(most))?,
        None => write!(into, " · footprint unknown")?,
    }
    let s = blaze_mem::tag::snapshot();
    write!(into, " · frames {} GB · heap {} GB", Gb(s.get(blaze_mem::Tag::Frames).live), Gb(s.heap_outside.saturating_add(s.heap())))?;
    // The stage whose ended phases kept the most on the heap (engine_phase_mem.rs): the debt
    // named as it grows; the whole row a stage is the status's.
    if let Some(phase_mem) = board.stage_stats.try_lock().map(|stats| stats.phase_mem) {
        let most = Stage::ALL.into_iter().filter(|stage| phase_mem[stage.index()].phases > 0).max_by_key(|stage| phase_mem[stage.index()].kept_on_heap);
        if let Some(stage) = most {
            let kept = u64::try_from(phase_mem[stage.index()].kept_on_heap.max(0)).unwrap_or(0);
            write!(into, " · kept past its phases: {stage:?} {} GB", Gb(kept))?;
        }
    }
    let grouped = board.grouped();
    // Explicitly attribute slow external work (`build.rs`, `fetch`, `proc-macro`) on periodic
    // plain log lines so scripted / piped runs separate external script time from Blaze time.
    for kind in [blaze_screen::WorkKind::BuildScript, blaze_screen::WorkKind::Fetch, blaze_screen::WorkKind::ProcMacro] {
        let k = kind.index();
        let total = grouped.counts.get(k).copied().unwrap_or(0);
        if total == 0 {
            continue;
        }
        match kind {
            blaze_screen::WorkKind::BuildScript => write!(into, " · build.rs [external]: ")?,
            blaze_screen::WorkKind::Fetch => write!(into, " · fetch: ")?,
            blaze_screen::WorkKind::ProcMacro => write!(into, " · proc-macro: ")?,
            blaze_screen::WorkKind::Blaze => {}
        }
        let mut shown = 0u32;
        if let Some(row) = grouped.top.get(k) {
            for one in row.iter().flatten() {
                if shown > 0 {
                    write!(into, ", ")?;
                }
                write!(into, "{} {} s", one.label.as_str(), now.saturating_sub(one.from_ns) / 1_000_000_000)?;
                shown += 1;
            }
        }
        let extra = total.saturating_sub(shown);
        if extra > 0 {
            write!(into, " +{extra}")?;
        }
    }
    let (longest, _, _) = board.longest();
    if let Some(one) = longest[0] {
        write!(into, " · longest: {} {} s", one.label.as_str(), now.saturating_sub(one.from_ns) / 1_000_000_000)?;
    }
    writeln!(into)
}

/// What the watcher does at a look.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Act {
    Nothing,
    Status(By),
    Line,
    /// The workers did not stop within [`STOP_BOUND`]: the stop is the watcher's.
    Stopped(By),
}

/// The watcher's core (rule 14): a function of the time and what is asked.
#[derive(Debug)]
pub(crate) struct Watch {
    every: Option<u64>,
    next_line: u64,
    stop_from: Option<(By, u64)>,
    done: bool,
}

impl Watch {
    pub(crate) fn new(every: Option<Duration>) -> Watch {
        let every = every.map(ns).filter(|every| *every > 0);
        Watch { every, next_line: every.unwrap_or(0), stop_from: None, done: false }
    }

    /// At `now`: the stop asked, the status asked (taken), whether the driver claimed the stop.
    pub(crate) fn look(&mut self, now: u64, stop: Option<By>, status: Option<By>, claimed: bool) -> Act {
        if self.done {
            return Act::Nothing;
        }
        if let Some(by) = stop {
            let (by, from) = *self.stop_from.get_or_insert((by, now));
            if claimed {
                self.done = true;
            } else if now.saturating_sub(from) >= ns(STOP_BOUND) {
                self.done = true;
                return Act::Stopped(by);
            }
            return Act::Nothing;
        }
        if let Some(by) = status {
            return Act::Status(by);
        }
        match self.every {
            Some(every) if now >= self.next_line => {
                self.next_line = now.saturating_add(every);
                Act::Line
            }
            Some(_) | None => Act::Nothing,
        }
    }
}

/// Why the watcher could not watch.
#[derive(Debug)]
pub(crate) enum StatusError {
    /// Its thread was not started.
    Watcher { kind: std::io::ErrorKind },
    /// Its context was not made.
    Context(bstd::Stopped),
}

impl fmt::Display for StatusError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StatusError::Watcher { kind } => write!(f, "the status watcher's thread did not start: {kind:?} (engine_status.rs `watched`)"),
            StatusError::Context(why) => write!(f, "the status watcher's context: {why:?} (engine_status.rs `watched`)"),
        }
    }
}

impl core::error::Error for StatusError {}

/// `text` to stderr and to the profile, replaced whole by a rename (bstd `Dir::publish`).
pub(crate) fn put(cx: &Cx, root: &Dir<ReadWrite>, err: &Out, text: &[u8]) -> Result<(), crate::CliError> {
    crate::print::ensure_checkout_ignore(cx, root)?;
    err.write_all(cx, text)?;
    err.flush(cx)?;
    root.publish(cx, &Path::new(crate::print::PROFILE)?, bstd::fs::Content::bytes(text), bstd::fs::Durable::No)?;
    Ok(())
}

/// Computes the phase-aware upper bound (`0..=10` bar segments) for `blaze check` so the live
/// progress bar never prematurely hits `[██████████]` (100%) before `Bodies` and `Lints` are
/// planned.
fn check_progress_cap(board: &Board<'_>) -> u8 {
    let bodies_known = board.counts.get(Stage::Bodies.index()).map_or(0, |c| c.known.load(Ordering::Acquire));
    let lints_known = board.counts.get(Stage::Lints.index()).map_or(0, |c| c.known.load(Ordering::Acquire));
    if bodies_known == 0 {
        let mut highest = board.stage().map_or(0, Stage::index);
        for stage in Stage::ALL {
            if board.counts.get(stage.index()).map_or(false, |c| c.known.load(Ordering::Acquire) > 0) {
                highest = highest.max(stage.index());
            }
        }
        return match highest {
            0 => 1, // Units
            1 => 3, // Scripts
            2 => 5, // Outlines
            3 => 6, // Names
            _ => 7, // Heads (before Bodies is planned)
        };
    }
    if lints_known == 0 {
        return 9; // Bodies planned/running; Lints not yet planned
    }
    10
}

/// Extracts the leading crate/package name from a slot label (`"foo · bar"` -> `"foo"`,
/// `"foo::bar"` -> `"foo"`).
fn crate_prefix(label: &str) -> &str {
    let head = label.split(" · ").next().unwrap_or(label);
    let head = head.split("::").next().unwrap_or(head);
    head.trim()
}

/// Fills `out` with a complete [`blaze_screen::DashboardSnapshot`] from `board` at `now` (ns
/// since `board.began`): up to [`blaze_screen::MAX_WORKERS`] (64) active worker lanes, all 7
/// [`Stage`] [`blaze_screen::PhaseProgress`] entries, active crate summary rows, completed
/// slowest items (`>= 200 ms`), `blaze_core::own_footprint()` `(rss_bytes, peak_rss_bytes)`, and
/// diagnostic error/warning counts.
///
/// Returns `false` when the board has nothing known, nothing active, and no stage begun yet.
pub(crate) fn fill_dashboard_snapshot(
    board: &Board<'_>,
    now: u64,
    out: &mut blaze_screen::DashboardSnapshot,
) -> bool {
    *out = blaze_screen::DashboardSnapshot::EMPTY;
    out.verb = "checking";
    out.elapsed_ms = now / 1_000_000;

    let mut done_sum = 0u64;
    let mut known_sum = 0u64;
    let mut cached_sum = 0u64;
    for counts in board.counts.iter() {
        let done = counts.done.load(Ordering::Acquire);
        let known = counts.known.load(Ordering::Acquire).max(done);
        let cached = counts.cached.load(Ordering::Acquire).min(done);
        done_sum = done_sum.saturating_add(done);
        known_sum = known_sum.saturating_add(known);
        cached_sum = cached_sum.saturating_add(cached);
    }

    let mut total_active = u32::try_from(board.unslotted.load(Ordering::Acquire)).unwrap_or(u32::MAX);
    let mut blaze_stages = 0u8;
    let mut stage_active_slots = [0u16; STAGES];
    let mut worker_len = 0usize;

    for slot in board.slots.iter() {
        let Some(one) = slot.try_lock().and_then(|slot| *slot) else { continue };
        total_active = total_active.saturating_add(1);
        if let Some(stage) = one.stage {
            if let Some(cnt) = stage_active_slots.get_mut(stage.index()) {
                *cnt = cnt.saturating_add(1);
            }
            if one.kind == blaze_screen::WorkKind::Blaze {
                let bit = u8::try_from(stage.index()).unwrap_or(7);
                if bit < 8 {
                    blaze_stages |= 1u8 << bit;
                }
            }
        }
        let label = one.label.as_str();
        if label.is_empty() {
            continue;
        }
        let elapsed_ms = now.saturating_sub(one.from_ns) / 1_000_000;
        let lane = blaze_screen::WorkerLane::new(one.kind, "", label, elapsed_ms);
        // Capture up to MAX_WORKERS (64) active workers ordered external-work-first, slowest-first
        // within each WorkKind.
        let pos = out.workers[..worker_len].iter().position(|existing| {
            let k_new = lane.kind.index();
            let k_old = existing.kind.index();
            k_new < k_old || (k_new == k_old && lane.elapsed_ms > existing.elapsed_ms)
        });
        match pos {
            Some(at) => {
                if worker_len < blaze_screen::MAX_WORKERS {
                    out.workers.copy_within(at..worker_len, at + 1);
                    out.workers[at] = lane;
                    worker_len += 1;
                } else {
                    out.workers.copy_within(at..blaze_screen::MAX_WORKERS - 1, at + 1);
                    out.workers[at] = lane;
                }
            }
            None if worker_len < blaze_screen::MAX_WORKERS => {
                out.workers[worker_len] = lane;
                worker_len += 1;
            }
            None => {}
        }

        // Aggregate active crate progress rows (up to MAX_CRATES = 24).
        let cname = crate_prefix(label);
        if !cname.is_empty() {
            let crate_len = usize::from(out.crate_count).min(blaze_screen::MAX_CRATES);
            if let Some(existing) = out.crates[..crate_len].iter_mut().find(|c| c.name.as_str() == cname) {
                existing.active_workers = existing.active_workers.saturating_add(1);
                existing.done = existing.done.saturating_add(one.done);
                existing.total = existing.total.saturating_add(one.total);
                if elapsed_ms > existing.elapsed_ms {
                    existing.elapsed_ms = elapsed_ms;
                }
            } else {
                _ = out.push_crate(blaze_screen::CrateProgress::active(
                    cname,
                    one.done,
                    one.total,
                    elapsed_ms,
                    1,
                ));
            }
        }
    }
    out.worker_count = u8::try_from(worker_len).unwrap_or(u8::MAX);

    if known_sum == 0 && total_active == 0 && board.stage().is_none() {
        *out = blaze_screen::DashboardSnapshot::EMPTY;
        return false;
    }

    out.done = u32::try_from(done_sum).unwrap_or(u32::MAX);
    out.total = u32::try_from(known_sum).unwrap_or(u32::MAX);
    out.cached_count = u32::try_from(cached_sum).unwrap_or(u32::MAX);
    out.progress_cap = check_progress_cap(board).min(10).saturating_mul(10);
    out.active_workers = u16::try_from(total_active).unwrap_or(u16::MAX);
    out.total_workers = board.workers();
    // Update Blaze's own per-worker-slot sliding-window busy % on the cold snapshot path so
    // live saturation is always tracked even when OS CPU sampling is unavailable.
    let pool_slots = usize::from(out.total_workers.max(out.active_workers)).min(blaze_screen::MAX_WORKERS);
    if pool_slots > 0 {
        if let Some(mut duty) = board.worker_duty.try_lock() {
            if !duty.initialized || out.elapsed_ms.saturating_sub(duty.last_sample_ms) >= WORKER_DUTY_SAMPLE_MS {
                duty.tracker.record_active_count(usize::from(out.active_workers), pool_slots);
                duty.last_sample_ms = out.elapsed_ms;
                duty.initialized = true;
            }
            let mut wpcts = [0u8; blaze_screen::MAX_WORKERS];
            let wn = usize::from(duty.tracker.write_pct(&mut wpcts)).min(blaze_screen::MAX_WORKERS);
            if wn > 0 {
                out.core_util.set_worker_busy_pct(&wpcts[..wn]);
            }
        }
    }
    if let Some((rss, peak)) = blaze_core::own_footprint() {
        out.rss_bytes = rss;
        out.peak_rss_bytes = peak;
    }
    out.errors = board.errors.load(Ordering::Relaxed);
    out.warnings = board.warnings.load(Ordering::Relaxed);

    // Populate all 7 engine stages in canonical pipeline order.
    for stage in Stage::ALL {
        let c = &board.counts[stage.index()];
        let done = c.done.load(Ordering::Acquire);
        let started = c.started.load(Ordering::Acquire);
        let known = c.known.load(Ordering::Acquire).max(done);
        let from = c.phase_from.load(Ordering::Acquire);
        let wall_ns = c.wall_ns.load(Ordering::Acquire).saturating_add(if from > 0 {
            now.saturating_sub(from.saturating_sub(1))
        } else {
            0
        });
        let has_active = stage_active_slots.get(stage.index()).copied().unwrap_or(0) > 0;
        let state = if from > 0 || has_active {
            blaze_screen::PhaseState::Active
        } else if known > 0 || done > 0 || started > 0 || wall_ns > 0 {
            blaze_screen::PhaseState::Done
        } else {
            blaze_screen::PhaseState::Pending
        };
        _ = out.push_phase(blaze_screen::PhaseProgress::new(
            stage_hint_name(stage),
            state,
            u32::try_from(done).unwrap_or(u32::MAX),
            u32::try_from(known).unwrap_or(u32::MAX),
            wall_ns / 1_000_000,
        ));
    }

    // Copy completed slow items (>= 200 ms) from the cold-path TOP_SLOWEST ring.
    if let Some(slowest) = board.slowest.try_lock().map(|slowest| *slowest) {
        for item in slowest.as_slice() {
            _ = out.push_slowest(*item);
        }
    }

    // Build concise Blaze sub-stage hint (e.g. `names / bodies`), falling back to the latest
    // phase's stage name between phases so transitions before `Bodies`/`Lints` stay informative.
    let mut hint_buf = FixedString::<{ blaze_screen::HINT_BYTES }>::new();
    let mut hint_parts = 0u8;
    for stage in Stage::ALL {
        let bit = u8::try_from(stage.index()).unwrap_or(7);
        if bit < 8 && (blaze_stages & (1u8 << bit)) != 0 {
            if hint_parts > 0 {
                _ = hint_buf.write_str(" / ");
            }
            _ = hint_buf.write_str(stage_hint_name(stage));
            hint_parts += 1;
        }
    }
    if hint_parts == 0 {
        let (op, _) = board.coordinator();
        if op != CoordinatorOp::Idle {
            _ = hint_buf.write_str(op.hint_label());
        } else if let Some(stage) = board.stage() {
            _ = hint_buf.write_str(stage_hint_name(stage));
        }
    }
    if !hint_buf.as_str().is_empty() {
        out.set_top_root_cause(hint_buf.as_str());
    }
    true
}

/// Publish the board's live full-screen adaptive [`blaze_screen::DashboardSnapshot`] (all 7
/// phases, up to 64 active worker lanes, active crates, slowest completed items, process
/// footprint, and diagnostic counts) to `live`.
pub(crate) fn report_live(board: &Board<'_>, now: u64, live: &(dyn blaze_screen::Watch + Sync)) {
    let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
    if !fill_dashboard_snapshot(board, now, &mut snap) {
        return;
    }
    let progress_cap = check_progress_cap(board);
    live.see(blaze_screen::Step::ProgressCap(progress_cap));
    if snap.total_workers > 0 {
        live.see(blaze_screen::Step::Workers(snap.total_workers));
    }
    live.see(blaze_screen::Step::Dashboard(&snap));
}

/// Restores `Board::slots_active` on scope exit (including unwinds).
struct SlotsActiveGuard<'b, 'r> {
    board: &'b Board<'r>,
    prev: bool,
}

impl<'b, 'r> SlotsActiveGuard<'b, 'r> {
    fn new(board: &'b Board<'r>, active: bool) -> Self {
        let prev = board.set_watched(active);
        Self { board, prev }
    }
}

impl Drop for SlotsActiveGuard<'_, '_> {
    fn drop(&mut self) {
        let _ = self.board.set_watched(self.prev);
    }
}

/// `work` with the watcher beside it when a periodic line is due (`every.is_some()`) or a live
/// progress sink is attached (`live.is_some()`); the watcher ends and is joined on every path, an
/// unwind too. When neither is active, `work` runs directly with zero OS thread spawn, zero
/// `WATCH_SCRATCH` mapping, and slot tracking disabled so hot `show*`/`Drop` paths acquire zero
/// locks (fast certificate and ready-edit paths check `board.stopping()` at scheduling points,
/// while long multi-phase drives wrap themselves in [`watch_signals`] when process signals are
/// held). A plant starts no watcher: its requests are the driver's at its scheduling points, so a
/// planted run stays one deterministic thread on one worker.
#[expect(clippy::too_many_arguments, reason = "the watcher's edge: each argument one specific capability or sink")]
pub(crate) fn watched<R>(
    cx: &Cx,
    host: Option<&Host>,
    root: &Dir<ReadWrite>,
    err: &Out,
    clock: &Clock,
    board: &Board<'_>,
    every: Option<Duration>,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    work: impl FnOnce() -> R,
) -> Result<R, StatusError> {
    if every.is_none() && live.is_none() {
        let _guard = SlotsActiveGuard::new(board, false);
        return Ok(work());
    }
    let _guard = SlotsActiveGuard::new(board, true);
    run_watched(cx, host, root, err, clock, board, every, live, work)
}

/// Watches held process signals (`SIGINFO`/`SIGUSR1` mid-phase and [`STOP_BOUND`] on stuck
/// workers) during a long multi-phase drive when [`watched`] did not already spawn a watcher for
/// `every` or `live`. Disables per-task slot locking while no live TTY/periodic watcher is
/// attached so workers never contend on slot mutexes. No watcher thread is spawned when
/// `board.asked` is `None`.
#[expect(clippy::too_many_arguments, reason = "the watcher's edge: each argument one specific capability")]
pub(crate) fn watch_signals<R>(
    cx: &Cx,
    host: Option<&Host>,
    root: &Dir<ReadWrite>,
    err: &Out,
    clock: &Clock,
    board: &Board<'_>,
    work: impl FnOnce() -> R,
) -> Result<R, StatusError> {
    let _guard = SlotsActiveGuard::new(board, false);
    if board.asked.is_none() {
        return Ok(work());
    }
    run_watched(cx, host, root, err, clock, board, None, None, work)
}

#[expect(clippy::too_many_arguments, reason = "the watcher's edge: each argument one specific capability or sink")]
fn run_watched<R>(
    cx: &Cx,
    host: Option<&Host>,
    root: &Dir<ReadWrite>,
    err: &Out,
    clock: &Clock,
    board: &Board<'_>,
    every: Option<Duration>,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    work: impl FnOnce() -> R,
) -> Result<R, StatusError> {
    let spawner = cx.spawner();
    let woken = Signal::new("engine.status.tick");
    let parked = Lock::new("engine.status.park", ());
    // The watcher's context is made on its thread (as run_line.rs's ticker's); its failure is
    // the command's after the work (rule 3: never a quiet missing watcher).
    let failed: Lock<Option<bstd::Stopped>> = Lock::new("engine.status.failed", None);
    let got = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .spawn_scoped(scope, || {
                let cx = match spawner.cx(Duration::MAX, WATCH_SCRATCH) {
                    Ok(cx) => cx,
                    Err(why) => {
                        *failed.lock() = Some(why);
                        return;
                    }
                };
                let mut watch = Watch::new(every);
                let mut guard = parked.lock();
                while !board.over.load(Ordering::Acquire) {
                    let now = board.now(clock);
                    if let Some(sink) = live {
                        report_live(board, now, sink);
                    }
                    let act = watch.look(now, board.stopping(), board.take_status(), board.claimed.load(Ordering::Acquire) != 0);
                    act_on(&cx, host, root, err, board, act, now);
                    // A bounded wait (rule 15, 18): the next look in a tick, or at the work's end.
                    let _span = cx.span("engine status: the next look");
                    woken.wait_for(&mut guard, TICK);
                }
            })
            .map_err(|why| StatusError::Watcher { kind: why.kind() })?;
        let over = bstd::safety::ScopeGuard::new(board, |board| {
            board.finish();
            woken.notify_all();
        });
        let got = work();
        drop(over);
        Ok(got)
    })?;
    match failed.lock().take() {
        Some(why) => Err(StatusError::Context(why)),
        None => Ok(got),
    }
}

/// One act's writes. A write that fails is said on stderr once and the check goes on (the
/// status is a report; the check's own result is the command's).
fn act_on(cx: &Cx, host: Option<&Host>, root: &Dir<ReadWrite>, err: &Out, board: &Board<'_>, act: Act, now: u64) {
    let mut text = FixedString::<TEXT>::new();
    let heading = match act {
        Act::Nothing => return,
        Act::Line => {
            let _ = line(board, now, &mut text);
            let _ = err.write_all(cx, text.as_str().as_bytes()).and_then(|()| err.flush(cx));
            return;
        }
        Act::Status(by) => Heading::Asked { by },
        Act::Stopped(by) => {
            if !board.claim(Claim::Watcher) {
                return;
            }
            Heading::Stopped { by, stuck: true }
        }
    };
    let _ = write_status(board, heading, now, &mut text);
    if text.is_refused() {
        let _ = writeln!(text, "(the status passed {TEXT} bytes: cut here)");
    }
    if matches!(heading, Heading::Stopped { .. }) && err.is_terminal() {
        // Leave alternate screen before writing the stopped status so the report lands on the
        // primary screen and remains visible after exit.
        _ = err.write_all(cx, blaze_screen::LEAVE_ALT_EMERGENCY).and_then(|()| err.flush(cx));
    }
    if let Err(why) = put(cx, root, err, text.as_str().as_bytes()) {
        let mut said = FixedString::<512>::new();
        let _ = writeln!(said, "engine-check: the status was not written: {why}");
        bstd::error::ignored(why, Ignore::SaidOnStderr);
        let _ = err.write_all(cx, said.as_str().as_bytes());
    }
    if let Heading::Stopped { .. } = heading {
        // Emergency restore immediately before StopStalled exit so the terminal is NEVER left
        // stuck in alt-screen even if the ticker raced between `put` and `host.exit`.
        _ = err.write_all(cx, blaze_screen::LEAVE_ALT_EMERGENCY).and_then(|()| err.flush(cx));
        match host {
            Some(host) => host.exit(blaze_core::exit::Exit::StopStalled.code()),
            None => {
                let mut said = FixedString::<512>::new();
                let _ = writeln!(said, "engine-check: stopped, and the process could not be ended: missing host capability");
                let _ = err.write_all(cx, said.as_str().as_bytes());
            }
        }
    }
}

/// `d` in ns.
fn ns(d: Duration) -> u64 {
    u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}

/// Seconds to a tenth, from ns.
struct Secs(u64);

impl fmt::Display for Secs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 / 100_000_000;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

/// Gigabytes (10^9) to a tenth.
struct Gb(u64);

impl fmt::Display for Gb {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 / 100_000_000;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

#[cfg(test)]
mod board_fast_path_tests {
    use core::fmt::Write as _;

    use super::{
        Asking, Board, By, CoordinatorOp, Counts, Duration, FixedString, Heading, Label, Lock,
        Ordering, SLOTS, Slot, SlotHandle, SlotsActiveGuard, Stage, TEXT, check_progress_cap,
        fill_dashboard_snapshot, write_status,
    };

    #[test]
    fn coordinator_status_after_names_ended_restores_nested_operation_and_timestamp() {
        let board = Board::new(&Asking::NONE, Duration::ZERO);
        let names = board.phase_began(Stage::Names, 1, 0);
        board.phase_ended(names, 1, 1_000_000_000);
        assert_eq!(board.stage(), Some(Stage::Names));
        assert_eq!(board.counts[Stage::Names.index()].phase_from.load(Ordering::Acquire), 0);
        assert_eq!(board.longest().1, 0);
        assert_eq!(board.coordinator(), (CoordinatorOp::Idle, 0));

        // Nonzero low timestamp bits must survive packing and restoration exactly.
        let outer_since = 2_000_000_003;
        let outer = board.enter_coordinator(CoordinatorOp::NextPhase, outer_since);
        let inner_since = 3_000_000_007;
        let inner = board.enter_coordinator(CoordinatorOp::FlushStore, inner_since);
        assert_eq!(board.coordinator(), (CoordinatorOp::FlushStore, inner_since));

        let now = inner_since + 12_300_000_000;
        let mut text = FixedString::<TEXT>::new();
        write_status(&board, Heading::Asked { by: By::Info }, now, &mut text).expect("it fits");
        assert!(text.as_str().contains("coordinator: FlushStore (12.3 s)\n"), "{}", text.as_str());
        assert!(text.as_str().contains("stage Names: tasks 1 done / 1 started / 1 known"), "{}", text.as_str());
        assert!(text.as_str().contains("running: 0 task(s)\n"), "{}", text.as_str());

        drop(inner);
        assert_eq!(board.coordinator(), (CoordinatorOp::NextPhase, outer_since));
        let mut restored = FixedString::<TEXT>::new();
        let held = board.stage_stats.lock();
        write_status(&board, Heading::Stopped { by: By::Terminate, stuck: true }, now, &mut restored).expect("it fits");
        drop(held);
        assert!(restored.as_str().contains("coordinator: NextPhase (13.3 s)\n"), "{}", restored.as_str());
        assert!(restored.as_str().contains("stage memory: snapshot busy\n"), "{}", restored.as_str());

        drop(outer);
        assert_eq!(board.coordinator(), (CoordinatorOp::Idle, 0));
        let mut idle = FixedString::<TEXT>::new();
        write_status(&board, Heading::Asked { by: By::Info }, now, &mut idle).expect("it fits");
        assert!(!idle.as_str().contains("coordinator:"), "{}", idle.as_str());
    }

    #[test]
    fn board_counters_and_slots_are_128_byte_cache_padded() {
        assert!(core::mem::align_of::<Counts>() >= 128, "stage Counts must be 128B aligned");
        assert!(
            core::mem::align_of::<Lock<Option<Slot>>>() >= 128,
            "per-worker status slots must be 128B aligned"
        );
        assert!(core::mem::align_of::<Board<'static>>() >= 128, "Board must be 128B aligned");
    }

    #[test]
    fn board_fast_path_skips_slot_locks_when_unwatched_and_preserves_counts() {
        let board = Board::new(&Asking::NONE, Duration::ZERO);
        assert!(board.is_watched(), "Board starts watched for direct status tests");

        // Hold locks on the first 8 slots (including slot 0 where cursor starts): any slot lock
        // acquisition by show*/start/Drop on this same thread would immediately deadlock.
        let _held0 = board.slots.first().expect("slot 0").lock();
        let _held1 = board.slots.get(1).expect("slot 1").lock();
        let _held2 = board.slots.get(2).expect("slot 2").lock();
        let _held3 = board.slots.get(3).expect("slot 3").lock();

        {
            let _unwatched = SlotsActiveGuard::new(&board, false);
            assert!(!board.is_watched());

            let r1 = board.show(Stage::Bodies, Label::of("body_a"), 128, 100);
            assert!(r1.slot.is_none(), "unwatched show must not claim a slot");
            r1.end(250);

            let mut lazy_called = false;
            let r2 = board.show_lazy(
                Stage::Bodies,
                || {
                    lazy_called = true;
                    Label::of("body_b")
                },
                256,
                300,
            );
            assert!(!lazy_called, "unwatched show_lazy must skip building Label");
            assert!(r2.slot.is_none(), "unwatched show_lazy must not claim a slot");
            r2.end(500);

            let mut start_called = false;
            let r3 = board
                .start(
                    Stage::Bodies,
                    || {
                        start_called = true;
                        Label::of("body_c")
                    },
                    512,
                    600,
                )
                .expect("not stopped");
            assert!(!start_called, "unwatched start must skip building Label");
            assert!(r3.slot.is_none(), "unwatched start must not claim a slot");
            r3.end(900);

            let r4 = board.show_kind(Stage::Bodies, blaze_screen::WorkKind::Blaze, Label::of("body_d"), 0, 1000);
            assert!(r4.slot.is_none(), "unwatched show_kind must not claim a slot");
            r4.end(1050);

            let activity = board.show_activity(blaze_screen::WorkKind::ProcMacro, Label::of("derive"), 1100);
            assert!(activity.slot.is_none(), "unwatched show_activity must not claim a slot");
            drop(activity);
        }

        drop(_held3);
        drop(_held2);
        drop(_held1);
        drop(_held0);

        assert!(board.is_watched(), "SlotsActiveGuard restores prior watched state");
        assert_eq!(board.cursor.load(Ordering::Relaxed), 0, "unwatched path must not touch shared cursor");
        assert_eq!(board.unslotted.load(Ordering::Relaxed), 0, "unwatched path must not increment unslotted");

        let counts = board.counts.get(Stage::Bodies.index()).expect("Bodies counts");
        assert_eq!(counts.started.load(Ordering::Acquire), 4);
        assert_eq!(counts.done.load(Ordering::Acquire), 4);
        assert_eq!(counts.cpu_ns.load(Ordering::Acquire), 150 + 200 + 300 + 50);

        // Control: when watched is active, show_lazy evaluates the label and claims + releases a slot.
        let mut called = false;
        let active = board.show_lazy(
            Stage::Bodies,
            || {
                called = true;
                Label::of("watched_body")
            },
            64,
            2000,
        );
        assert!(called, "watched show_lazy must evaluate label");
        let slot_idx = active.slot.expect("watched show_lazy must claim a slot");
        assert_eq!(board.cursor.load(Ordering::Relaxed), 1);
        assert!(board.slots.get(slot_idx).expect("slot").lock().is_some());
        active.end(2100);
        assert!(board.slots.get(slot_idx).expect("slot").lock().is_none(), "Drop frees claimed slot");
    }

    #[test]
    fn slot_handle_updates_live_label_preserving_from_ns_and_is_noop_when_unwatched_or_stale() {
        fn assert_copy_send_sync<T: Copy + Send + Sync>() {}
        assert_copy_send_sync::<SlotHandle<'_>>();

        // 1. SlotHandle::NONE is unwatched and never invokes the formatting closure.
        let mut called = false;
        assert!(!SlotHandle::NONE.is_watched());
        SlotHandle::NONE.set_label(|label| {
            called = true;
            let _ = label.write_str("never");
        });
        assert!(!called, "SlotHandle::NONE must skip label formatting");

        let board = Board::new(&Asking::NONE, Duration::ZERO);

        // 2. Unwatched Running and ActivityGuard produce unwatched handles that skip both
        //    formatting and slot locks.
        {
            let _unwatched = SlotsActiveGuard::new(&board, false);
            let run = board.show(Stage::Scripts, Label::of("serde_derive"), 0, 1_000);
            let act = board.show_activity(blaze_screen::WorkKind::ProcMacro, Label::of("quote"), 2_000);
            assert!(!run.handle().is_watched());
            assert!(!act.handle().is_watched());
            let mut ran_closure = false;
            run.set_label(|_| ran_closure = true);
            act.set_label(|_| ran_closure = true);
            assert!(!ran_closure, "unwatched guards must skip label formatting");
            run.end(1_500);
            drop(act);
        }

        // 3. Watched Running updates label in place while preserving from_ns, stage, kind, frame.
        let run = board.show_kind(
            Stage::Scripts,
            blaze_screen::WorkKind::ProcMacro,
            Label::of("serde_derive"),
            4096,
            5_000_000_000,
        );
        let handle = run.handle();
        assert!(handle.is_watched());
        let slot_idx = run.slot.expect("watched Running claims a slot");
        handle.set_label(|label| {
            let _ = write!(label, "serde_derive · compiling 42/318 · deserialize_struct");
        });
        {
            let entry = board.slots.get(slot_idx).expect("slot").lock().expect("occupied");
            assert_eq!(entry.label.as_str(), "serde_derive · compiling 42/318 · deserialize_struct");
            assert_eq!(entry.from_ns, 5_000_000_000, "set_label must preserve from_ns");
            assert_eq!(entry.stage, Some(Stage::Scripts));
            assert_eq!(entry.kind, blaze_screen::WorkKind::ProcMacro);
            assert_eq!(entry.frame, 4096);
        }

        // Direct `Running::set_label` also updates the same live slot.
        run.set_label(|label| {
            let _ = label.write_str("serde_derive · linking");
        });
        assert_eq!(
            board.slots.get(slot_idx).expect("slot").lock().expect("occupied").label.as_str(),
            "serde_derive · linking"
        );

        // 4. Stale SlotHandle after guard drop is a no-op (both when empty and if slot is reused).
        run.end(6_000_000_000);
        handle.set_label(|label| {
            let _ = label.write_str("stale_after_drop");
        });
        assert!(board.slots.get(slot_idx).expect("slot").lock().is_none(), "stale handle must not re-populate empty slot");

        // Force slot reuse at the same index after wrap-around (`SLOTS`), giving a distinct ticket.
        board.cursor.store(slot_idx + SLOTS, Ordering::Relaxed);
        let reused = board.show_activity(
            blaze_screen::WorkKind::ProcMacro,
            Label::of("tokio_macros"),
            7_000_000_000,
        );
        assert_eq!(reused.slot, Some(slot_idx));
        handle.set_label(|label| {
            let _ = label.write_str("stale_clobber");
        });
        assert_eq!(
            board.slots.get(slot_idx).expect("slot").lock().expect("occupied").label.as_str(),
            "tokio_macros",
            "stale SlotHandle must not clobber a reused slot"
        );

        // 5. Watched ActivityGuard::handle() and ActivityGuard::set_label() update cleanly.
        let act_handle = reused.handle();
        assert!(act_handle.is_watched());
        act_handle.set_label(|label| {
            let _ = write!(label, "tokio_macros · compiling 7/19 · expand_main");
        });
        {
            let entry = board.slots.get(slot_idx).expect("slot").lock().expect("occupied");
            assert_eq!(entry.label.as_str(), "tokio_macros · compiling 7/19 · expand_main");
            assert_eq!(entry.from_ns, 7_000_000_000);
            assert_eq!(entry.stage, None);
        }
        reused.set_label(|label| {
            let _ = label.write_str("tokio_macros · linking");
        });
        assert_eq!(
            board.slots.get(slot_idx).expect("slot").lock().expect("occupied").label.as_str(),
            "tokio_macros · linking"
        );
        drop(reused);
    }

    #[test]
    fn check_progress_cap_stays_below_full_until_bodies_and_lints_are_planned() {
        let board = Board::new(&Asking::NONE, Duration::ZERO);

        // Units + Scripts + Outlines + Names + Heads all finish (`174332/174332`),
        // while `Bodies` and `Lints` are still unplanned (`known == 0`).
        let heads_mark = board.phase_began(Stage::Heads, 174_332, 1_000_000_000);
        board.phase_ended(heads_mark, 174_332, 2_000_000_000);
        assert!(
            check_progress_cap(&board) < 10,
            "bar cap must stay below 100% before Bodies/Lints are planned, got {}",
            check_progress_cap(&board)
        );
        assert_eq!(check_progress_cap(&board), 7);

        // Once Bodies is planned (even if all bodies finish), Lints is still unplanned -> cap at 9.
        let bodies_mark = board.phase_began(Stage::Bodies, 500, 3_000_000_000);
        board.phase_ended(bodies_mark, 500, 4_000_000_000);
        assert_eq!(check_progress_cap(&board), 9);

        // Once Lints is planned too, cap lifts to 10 (100% allowed when finished).
        let lints_mark = board.phase_began(Stage::Lints, 100, 5_000_000_000);
        assert_eq!(check_progress_cap(&board), 10);
        board.phase_ended(lints_mark, 100, 6_000_000_000);
        assert_eq!(check_progress_cap(&board), 10);
    }

    #[test]
    fn slot_progress_flows_into_dashboard_crate_row_and_workers_count() {
        let board = Board::new(&Asking::NONE, Duration::ZERO);
        board.set_workers(18);
        let running = board.show_kind(
            Stage::Scripts,
            blaze_screen::WorkKind::ProcMacro,
            Label::of("serde_derive"),
            0,
            1_000_000_000,
        );
        running.handle().set_label_and_progress(
            |label| {
                let _ = write!(label, "serde_derive · compiling 1200/2400");
            },
            1200,
            2400,
        );
        let mut snap = blaze_screen::DashboardSnapshot::EMPTY;
        assert!(fill_dashboard_snapshot(&board, 3_000_000_000, &mut snap));
        assert_eq!(snap.total_workers, 18);
        assert_eq!(snap.active_workers, 1);
        assert_eq!(snap.crate_count, 1);
        assert_eq!(snap.crates[0].name.as_str(), "serde_derive");
        assert_eq!(snap.crates[0].done, 1200);
        assert_eq!(snap.crates[0].total, 2400);

        // Plain `set_label` (phase transition to linking) clears stale `(done, total)`.
        running.set_label(|label| {
            let _ = write!(label, "serde_derive · linking");
        });
        assert!(fill_dashboard_snapshot(&board, 4_000_000_000, &mut snap));
        assert_eq!(snap.crates[0].done, 0);
        assert_eq!(snap.crates[0].total, 0);
        drop(running);
    }
}
