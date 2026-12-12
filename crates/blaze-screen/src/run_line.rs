//! What a command does while it works, as events ([`Step`]) to one sink ([`Watch`]), and the one
//! live status line drawn from them (docs/terminal.md, "While `run` works"). The command
//! emits events and never draws: the sink is handed in from the command's edge (`blaze run`'s
//! main.rs), so the run's parent, its loop and the front end say what happens and a driver
//! decides what a terminal shows. Off a terminal the sink is [`Unwatched`], which keeps
//! nothing.
//!
//! The events are shaped for any command that works before it answers (`run` today; `check`
//! and `engine-check` later): a stage begun, the item being worked on, how a first call was
//! answered, and the three moments a program's own output may start (it was started, a need
//! is about to be answered, the command is about to write a line itself).
//!
//! [`RunStatus`] is the line's sans-IO core: it takes the events and the injected clock's
//! milliseconds and answers with the frame to write now ([`StatusFrame`]: the line drawn, or
//! erased) and the time it may next have one ([`RunStatus::next_ms`]). Once a program runs, the
//! cursor is the program's: it may have left it in the middle of a line, and a line feed would
//! move its text. So the line is drawn at the cursor with the cursor saved and restored and
//! autowrap off ([`crate::encode_status`]), and erased in place, so nothing the program wrote
//! moves and no partial line is left.

use core::fmt;

use crate::caps::Caps;
use crate::command::Command;
use crate::core_meter::CoreUtilization;
use crate::dashboard::{DashboardFrame, DashboardSnapshot, FixedStr, LayoutMode, ThroughputRing};
use crate::test_tui::{TestTuiFrame, TestTuiLayout, TestTuiSnapshot, compact_inline_rows};

/// Nothing is drawn before the work has gone on this long: a fast command (< 150 ms,
/// such as warm `blaze check` or warm `blaze run hello-world`) prints nothing at all,
/// and once a program runs, a need answered quicker than this shows nothing.
pub const RUN_QUIET_MS: u64 = 150;
/// Nothing is drawn on the alternate screen before the work has gone on this long: prevents
/// flashing the full-screen TUI on fast (< 200 ms) runs.
pub const ALT_SCREEN_QUIET_MS: u64 = 200;
/// Emergency raw escape sequence restoring the primary screen, cursor visibility, autowrap,
/// and clearing OSC 9;4 progress (for signal handlers and panic hooks without a `Terminal`).
pub const LEAVE_ALT_EMERGENCY: &[u8] = b"\x1b[?25h\x1b[?7h\x1b[?1049l\x1b]9;4;0\x07";
/// Recover after a partial remote update left SGR, autowrap or synchronized output active.
pub const ERASE_REMOTE_EMERGENCY: &[u8] = b"\x1b[0m\x1b[?7h\r\x1b[2K\x1b[?2026l";
/// The live status is redrawn at most this often.
pub const RUN_EVERY_MS: u64 = 50;
/// The bytes of an item's path the single-line status keeps: its end, the part that names the item.
pub const PATH_BYTES: usize = 192;
/// Maximum active items rendered per category row (longest-running first).
pub const MAX_GROUP_ITEMS: usize = 3;
/// Maximum UTF-8 bytes kept for one active item's label.
pub const ITEM_LABEL_BYTES: usize = 96;
/// Maximum UTF-8 bytes kept for the concise stage hint (e.g. `names / bodies`).
pub const HINT_BYTES: usize = 48;
/// Maximum UTF-8 bytes kept for the persistent target/profile header (e.g. `rg (release)`).
pub const TARGET_BYTES: usize = 64;
/// Number of distinct work categories in [`WorkKind`].
pub const WORK_KINDS: usize = 4;
/// A terminal narrower than this gets no status: the glyph and a word would not fit.
const MIN_COLS: u16 = 10;

/// What kind of work an active task belongs to: separates slow external work
/// (`build.rs` / C/C++ compiles, crate `fetch`, `proc-macro`) from Blaze itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum WorkKind {
    /// External build script (`build.rs`) and its native C/C++ compiles (`cc`/`c++`/`make`).
    BuildScript = 0,
    /// Downloading or adopting crate sources (`fetch`).
    Fetch = 1,
    /// Proc-macro module lookup or native in-process expansion (`proc-macro`).
    ProcMacro = 2,
    /// Blaze's own compiler/runner work (checking, building, linking, testing).
    Blaze = 3,
}

impl WorkKind {
    /// All categories in display order (external work first so slow `build.rs` stands out).
    pub const ALL: [WorkKind; WORK_KINDS] = [
        WorkKind::BuildScript,
        WorkKind::Fetch,
        WorkKind::ProcMacro,
        WorkKind::Blaze,
    ];

    /// Fixed index in `0..WORK_KINDS`.
    pub const fn index(self) -> usize {
        match self {
            WorkKind::BuildScript => 0,
            WorkKind::Fetch => 1,
            WorkKind::ProcMacro => 2,
            WorkKind::Blaze => 3,
        }
    }

    /// Short display label for this category; `Blaze` takes the current command verb.
    pub const fn label(self, verb: &'static str) -> &'static str {
        match self {
            WorkKind::BuildScript => "build.rs",
            WorkKind::Fetch => "fetch",
            WorkKind::ProcMacro => "proc-macro",
            WorkKind::Blaze => verb,
        }
    }
}

/// One active task item passed into [`Step::Activity`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ActiveItemRef<'a> {
    pub label: &'a str,
    pub elapsed_ms: u64,
}

/// One category's active tasks (at most [`MAX_GROUP_ITEMS`], slowest first, plus `extra`
/// additional active tasks in this category not listed).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ActiveGroupRef<'a> {
    pub kind: WorkKind,
    pub items: &'a [ActiveItemRef<'a>],
    pub extra: u16,
}

/// Live snapshot of active build work passed through [`Step::Activity`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Activity<'a> {
    /// Concise verb for Blaze's own work (`"checking"`, `"building"`, `"linking"`, `"testing"`).
    pub verb: &'static str,
    /// Overall `(done, total)` progress bar counts, when known.
    pub progress: Option<(u32, u32)>,
    /// Total currently active tasks across all categories.
    pub active: u32,
    /// Optional concise sub-stage hint for Blaze's row (e.g. `"names / bodies"`).
    pub hint: Option<&'a str>,
    /// Non-empty groups (up to [`WORK_KINDS`]), ordered by [`WorkKind`].
    pub groups: &'a [ActiveGroupRef<'a>],
}

/// A stretch of a command's work before its items: what the status line names while no item
/// is being worked on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    /// The workspace checked (the gate: a body that is not clean is never built).
    Checking,
    /// The crates of the program found (`run_names::found_answered`).
    Crates,
    /// The body ids read (the check's proofs, by item).
    BodyIds,
    /// The names records opened (the front end's tables of the program's crates).
    Names,
    /// The program's root instances found (`main`, the runtime's start, the specials).
    Roots,
    /// Linking the native image for `blaze run` / `blaze test`.
    Linking,
    /// Whole-program ThinLTO optimization (`blaze build --release`).
    Lto,
    /// Assembling compiled records and datums before linking (`blaze build --release`).
    Assembling,
    /// Running test suites (`blaze test`).
    Testing,
}

impl Stage {
    /// The stage as the status line says it.
    pub const fn word(self) -> &'static str {
        match self {
            Stage::Checking => "checking",
            Stage::Crates => "finding crates",
            Stage::BodyIds => "reading body ids",
            Stage::Names => "opening names",
            Stage::Roots => "finding roots",
            Stage::Linking => "linking",
            Stage::Lto => "lto",
            Stage::Assembling => "assembling",
            Stage::Testing => "testing",
        }
    }
}

/// How a function's first call was answered.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answered {
    /// Its code record was in the store under its key.
    Found,
    /// It was built now and put under its key.
    Made,
    /// It was built now and has no key (a body read no record keys).
    Unkeyed,
}

/// One thing a command did, as it happens. `path` borrows the caller's words for the event's
/// moment only: a sink that keeps it copies it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step<'a> {
    /// A stage begun.
    Began(Stage),
    /// `rows` functions placed ahead from today's start list: answered before they are asked.
    Placed { rows: u32 },
    /// A function's first call being answered: its item path when the sink wants paths
    /// ([`Watch::paths`]) and the front end names it, else `None`.
    Resolving { path: Option<&'a str> },
    /// That first call answered.
    Answered(Answered),
    /// The program is about to start: from now on it may write to the terminal.
    Started,
    /// The program asked (it is blocked on a need) and the command is answering it.
    Waits,
    /// The answer is about to be sent: the program may write again once it reads it.
    Answers,
    /// A check/build stage making live progress (`done` of `total` tasks), with an optional
    /// active item label (`detail`, e.g. crate or file path).
    Progress { stage: &'static str, done: u32, total: u32, detail: Option<&'a str> },
    /// Structured live activity snapshot grouped by [`WorkKind`] (`build.rs`, `fetch`,
    /// `proc-macro`, Blaze).
    Activity(Activity<'a>),
    /// Persistent target/profile label shown on line 0 of [`StatusBlock`] (e.g. `"rg (release)"`,
    /// `"rg (dev)"`). Preserved across stage transitions and [`Step::Activity`] snapshots.
    Target(&'a str),
    /// Upper bound (`0..=10` bar segments) on the rendered progress bar while downstream stages
    /// remain unplanned (e.g. `blaze check` before `Bodies`/`Lints` are planned). `10` removes the
    /// cap.
    ProgressCap(u8),
    /// Full-screen adaptive dashboard snapshot (fixed-capacity, zero-allocation).
    Dashboard(&'a DashboardSnapshot),
    /// Live `blaze test` TUI snapshot (fixed-capacity, zero-allocation).
    TestTui(&'a TestTuiSnapshot),
    /// Total worker pool size / core count for the current build.
    Workers(u16),
    /// The command is about to write a line of its own: nothing live until the next event.
    Says,
}

/// The one sink a command's events go to. It is told each event as it happens, on the thread
/// that does the work; what it does with one must be quick, and a sink that draws must have
/// erased what it drew by the time it returns from [`Step::Started`], [`Step::Answers`] and
/// [`Step::Says`] (the terminal is the program's, or the command's own line's, after them).
pub trait Watch {
    /// One event.
    fn see(&self, step: Step<'_>);
    /// Whether [`Step::Resolving`] should carry the item's path (naming it costs a lookup in
    /// the names records: a sink that shows nothing asks for none).
    fn paths(&self) -> bool;
}

/// The sink that keeps nothing: a command off a terminal, and every caller with no sink.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Unwatched;

impl Watch for Unwatched {
    fn see(&self, _step: Step<'_>) {}

    fn paths(&self) -> bool {
        false
    }
}

/// What the single live line says at one moment, as data: [`crate::encode_status`] lays it out in
/// `cols - 1` columns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatusLine<'a> {
    /// What is being done: a stage's word, `compiling` while a function is being answered.
    pub word: &'static str,
    /// The function's path, when there is one to show; `cut` when its start was dropped
    /// ([`PATH_BYTES`]).
    pub path: Option<&'a str>,
    pub cut: bool,
    /// Functions found in the store and made (built now, keyed or not), so far.
    pub found: u32,
    pub made: u32,
    /// Stage progress `(done, total)` when reporting check/build stage progress.
    pub progress: Option<(u32, u32)>,
    /// The time since the command began, by the injected clock.
    pub elapsed_ms: u64,
    pub cols: u16,
    /// Glyphs outside ASCII are drawn.
    pub unicode: bool,
}

/// One active task item ready to render in [`StatusGroup`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatusItem<'a> {
    pub label: &'a str,
    pub elapsed_ms: u64,
}

/// One category row ready to render in [`StatusBlock`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatusGroup<'a> {
    pub kind: WorkKind,
    pub items: [Option<StatusItem<'a>>; MAX_GROUP_ITEMS],
    pub count: u8,
    pub extra: u16,
}

/// Multi-line inline TUI block rendered by [`crate::encode_status`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatusBlock<'a> {
    /// Command word shown on the summary line (`"check"`, `"run"`, `"test"`, `"build"`).
    pub command: &'static str,
    /// Optional persistent target/profile header (e.g. `"rg (release)"`, `"rg (dev)"`).
    pub target: Option<&'a str>,
    /// Concise verb for Blaze's own work (`"checking"`, `"building"`, `"lto"`, `"assembling"`, `"linking"`, `"testing"`).
    pub verb: &'static str,
    /// Overall `(done, total)` progress bar counts, when known.
    pub progress: Option<(u32, u32)>,
    /// Maximum filled segments out of 10 (`10` = uncapped; `< 10` caps bar below 100% while
    /// downstream stages are still unplanned).
    pub progress_cap: u8,
    /// Total currently active tasks across all categories.
    pub active: u32,
    /// Optional concise sub-stage hint for Blaze's category row (e.g. `"names / bodies"`).
    pub hint: Option<&'a str>,
    /// Non-empty category rows (0..=[`WORK_KINDS`]), ordered `BuildScript`, `Fetch`, `ProcMacro`, `Blaze`.
    pub groups: [Option<StatusGroup<'a>>; WORK_KINDS],
    /// How many category rows are rendered (clamped to terminal height).
    pub group_count: u8,
    /// How many terminal rows were drawn on the previous frame (0 if none), so stale rows
    /// below the new block are erased cleanly.
    pub prev_rows: u16,
    /// Elapsed command time in ms.
    pub elapsed_ms: u64,
    pub cols: u16,
    pub unicode: bool,
}

impl StatusBlock<'_> {
    /// Total rows this block occupies on the terminal (1 summary line + category rows).
    pub fn rows(&self) -> u16 {
        1u16.saturating_add(u16::from(self.group_count))
    }
}

/// What to write now.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatusFrame<'a> {
    /// Single line drawn at the cursor (over what was drawn before).
    Draw(StatusLine<'a>),
    /// Remote runs own one full row until the executable starts.
    Remote { label: &'a str, cols: u16, unicode: bool },
    /// Clear the full remote row and place the cursor in column one.
    EraseRemote,
    /// Multi-line inline TUI block drawn in-place over `prev_rows`, leaving the cursor at row 0.
    DrawBlock(StatusBlock<'a>),
    /// Enters the alternate screen, renders the adaptive full-screen dashboard, and updates
    /// OSC 9;4 progress.
    EnterAltScreen(DashboardFrame<'a>),
    /// Redraws the adaptive full-screen dashboard in place on the alternate screen and updates
    /// OSC 9;4 progress.
    DrawDashboard(DashboardFrame<'a>),
    /// Enters the alternate screen, renders the live `blaze test` split-pane TUI, and updates
    /// OSC 9;4 progress.
    EnterTestTui(TestTuiFrame<'a>),
    /// Redraws the live `blaze test` split-pane TUI in place on the alternate screen and updates
    /// OSC 9;4 progress.
    DrawTestTui(TestTuiFrame<'a>),
    /// Compact inline multi-line `blaze test` TUI block for narrow terminals or `BLAZE_UI=inline`.
    DrawTestInline { frame: TestTuiFrame<'a>, prev_rows: u16 },
    /// Leaves the alternate screen, restores cursor/autowrap, and clears OSC 9;4 progress.
    LeaveAltScreen,
    /// Single-line erase (`\x1b[K`), preserving any text before the cursor.
    Erase,
    /// Multi-line erase (`rows >= 2` rows cleared with EL and cursor returned to row 0).
    EraseLines(u16),
}

/// How [`RunStatus`] is made: what the terminal can do ([`Caps`]: off a terminal, `live` is
/// false and nothing is ever drawn) and which command is running.
#[derive(Clone, Copy, Debug)]
pub struct RunStatusOpts {
    pub caps: Caps,
    pub command: Command,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StoredItem {
    bytes: [u8; ITEM_LABEL_BYTES],
    len: u8,
    elapsed_ms: u64,
}

impl StoredItem {
    const EMPTY: StoredItem = StoredItem { bytes: [0; ITEM_LABEL_BYTES], len: 0, elapsed_ms: 0 };

    fn from_ref(item: ActiveItemRef<'_>) -> StoredItem {
        let mut out = StoredItem { bytes: [0; ITEM_LABEL_BYTES], len: 0, elapsed_ms: item.elapsed_ms };
        let take = copy_prefix(item.label, &mut out.bytes);
        out.len = u8::try_from(take).unwrap_or(0);
        out
    }

    fn as_str(&self) -> &str {
        self.bytes.get(..usize::from(self.len)).and_then(|slice| core::str::from_utf8(slice).ok()).unwrap_or("")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StoredGroup {
    kind: WorkKind,
    items: [StoredItem; MAX_GROUP_ITEMS],
    count: u8,
    extra: u16,
}

impl StoredGroup {
    const EMPTY: StoredGroup = StoredGroup {
        kind: WorkKind::Blaze,
        items: [StoredItem::EMPTY; MAX_GROUP_ITEMS],
        count: 0,
        extra: 0,
    };

    fn from_ref(group: ActiveGroupRef<'_>) -> StoredGroup {
        let mut stored = StoredGroup {
            kind: group.kind,
            items: [StoredItem::EMPTY; MAX_GROUP_ITEMS],
            count: 0,
            extra: group.extra,
        };
        let mut count = 0usize;
        for (dst, src) in stored.items.iter_mut().zip(group.items.iter()) {
            *dst = StoredItem::from_ref(*src);
            count += 1;
        }
        stored.count = u8::try_from(count).unwrap_or(0);
        stored
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StoredActivity {
    verb: &'static str,
    progress: Option<(u32, u32)>,
    active: u32,
    hint: [u8; HINT_BYTES],
    hint_len: u8,
    groups: [StoredGroup; WORK_KINDS],
    group_count: u8,
    recorded_at_ms: u64,
}

impl StoredActivity {
    fn from_ref(activity: Activity<'_>, now_ms: u64) -> StoredActivity {
        let mut hint = [0u8; HINT_BYTES];
        let hint_len = match activity.hint {
            Some(text) => u8::try_from(copy_prefix(text, &mut hint)).unwrap_or(0),
            None => 0,
        };
        let mut groups = [StoredGroup::EMPTY; WORK_KINDS];
        let mut count = 0usize;
        // Store non-empty groups in canonical WorkKind order (external work first).
        for kind in WorkKind::ALL {
            for group in activity.groups {
                if group.kind == kind && !group.items.is_empty()
                    && let Some(slot) = groups.get_mut(count)
                {
                    *slot = StoredGroup::from_ref(*group);
                    count += 1;
                    break;
                }
            }
        }
        StoredActivity {
            verb: activity.verb,
            progress: activity.progress,
            active: activity.active,
            hint,
            hint_len,
            groups,
            group_count: u8::try_from(count).unwrap_or(0),
            recorded_at_ms: now_ms,
        }
    }

    fn hint_str(&self) -> Option<&str> {
        let len = usize::from(self.hint_len);
        if len == 0 {
            return None;
        }
        self.hint.get(..len).and_then(|slice| core::str::from_utf8(slice).ok()).filter(|s| !s.is_empty())
    }
}

/// Copies the longest UTF-8 prefix of `src` that fits into `dst`, returning bytes copied.
fn copy_prefix(src: &str, dst: &mut [u8]) -> usize {
    let mut take = src.len().min(dst.len());
    while take > 0 && !src.is_char_boundary(take) {
        take -= 1;
    }
    if let (Some(out), Some(input)) = (dst.get_mut(..take), src.as_bytes().get(..take)) {
        out.copy_from_slice(input);
        take
    } else {
        0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StoredDashboard {
    snapshot: DashboardSnapshot,
    recorded_at_ms: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StoredTestTui {
    snapshot: TestTuiSnapshot,
    recorded_at_ms: u64,
}

/// Active and total worker slot counts currently observed by [`RunStatus`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerCounts {
    pub active: u16,
    pub total: u16,
}

/// The live status's core (the module's doc). Times are the injected clock's milliseconds since
/// the command began; a time earlier than one already seen is taken as that one.
#[derive(Clone, Debug)]
pub struct RunStatus {
    caps: Caps,
    command: Command,
    now: u64,
    stage: Option<Stage>,
    remote: bool,
    /// Live stage progress verb and `(done, total)` counts when inside a checking/building phase.
    progress: Option<(&'static str, u32, u32)>,
    /// Structured grouped activity snapshot when reporting live build tasks.
    activity: Option<StoredActivity>,
    /// Full-screen adaptive dashboard snapshot when reporting rich telemetry.
    dashboard: Option<StoredDashboard>,
    /// Live `blaze test` TUI snapshot when running tests.
    test_tui: Option<StoredTestTui>,
    /// Latest live per-core CPU and per-worker-slot utilization telemetry.
    core_util: CoreUtilization,
    /// 24-bucket throughput ring tracking recent items/s and sparkline history.
    throughput: ThroughputRing,
    /// Total worker pool size / cores from [`Step::Workers`] or [`DashboardSnapshot`].
    total_workers: u16,
    /// Persistent target/profile label (e.g. `rg (release)`), preserved across stages.
    target: [u8; TARGET_BYTES],
    target_len: u8,
    /// Maximum filled bar segments out of 10 (`10` = uncapped).
    progress_cap: u8,
    /// A function is being answered (since the last stage began).
    item: bool,
    path: [u8; PATH_BYTES],
    path_len: usize,
    path_cut: bool,
    found: u32,
    made: u32,
    /// The program has been started: from now on the line shows only while it waits.
    started: bool,
    /// Since when the program has been blocked on a need being answered.
    waiting_since: Option<u64>,
    /// The command is writing a line of its own: nothing until the next event.
    held: bool,
    /// The command is over: nothing more is drawn.
    over: bool,
    /// How many inline terminal rows are currently drawn (`0` when nothing is on the primary screen).
    drawn_rows: u16,
    /// Whether the alternate screen is currently active.
    in_alt_screen: bool,
    last_draw: Option<u64>,
    /// Something to say has changed since the last draw.
    changed: bool,
    /// The tenth of a second the last draw showed.
    tenth: u64,
}

impl RunStatus {
    pub fn new(opts: RunStatusOpts) -> RunStatus {
        RunStatus {
            caps: opts.caps,
            command: opts.command,
            now: 0,
            stage: None,
            remote: false,
            progress: None,
            activity: None,
            dashboard: None,
            test_tui: None,
            core_util: CoreUtilization::EMPTY,
            throughput: ThroughputRing::EMPTY,
            total_workers: 0,
            target: [0; TARGET_BYTES],
            target_len: 0,
            progress_cap: 10,
            item: false,
            path: [0; PATH_BYTES],
            path_len: 0,
            path_cut: false,
            found: 0,
            made: 0,
            started: false,
            waiting_since: None,
            held: false,
            over: false,
            drawn_rows: 0,
            in_alt_screen: false,
            last_draw: None,
            changed: false,
            tenth: 0,
        }
    }

    /// Stay dormant until a network request or a source build actually starts.
    pub fn remote(caps: Caps) -> Self {
        let mut line = Self::new(RunStatusOpts { caps, command: Command::Run });
        line.remote = true;
        line.held = true;
        line
    }

    /// A cached checkout may still need compilation. Keep its label ready until a build
    /// starts, without painting anything on a warm image hit (even if the disk is slow).
    pub fn remote_phase(&mut self, now_ms: u64, label: &str, active: bool) {
        self.at(now_ms);
        if self.started || (self.target_str() == Some(label) && self.held != active) {
            return;
        }
        self.target_len = u8::try_from(copy_prefix(label, &mut self.target)).expect("target length fits");
        self.held = !active || self.target_len == 0;
        self.changed = true;
    }

    /// Time has passed: it is `now_ms`.
    pub fn at(&mut self, now_ms: u64) {
        self.now = self.now.max(now_ms);
        if self.dashboard.is_some() {
            self.throughput.advance(self.now);
        }
    }

    /// The terminal is now `cols` wide.
    pub fn resize(&mut self, cols: u16) {
        if cols != self.caps.cols {
            self.caps.cols = cols;
            self.changed = true;
        }
    }

    /// The terminal is now `cols` wide and `rows` tall.
    pub fn resize_size(&mut self, cols: u16, rows: u16) {
        if cols != self.caps.cols || rows != self.caps.rows {
            self.caps.cols = cols;
            self.caps.rows = rows;
            self.changed = true;
        }
    }

    /// Whether any live status rows or the alternate-screen dashboard are currently drawn.
    pub fn is_drawn(&self) -> bool {
        self.drawn_rows > 0 || self.in_alt_screen
    }

    /// Whether the alternate screen is currently active.
    pub fn in_alt_screen(&self) -> bool {
        self.in_alt_screen
    }

    /// The 24-bucket throughput ring accumulated from [`Step::Dashboard`] snapshots.
    pub fn throughput(&self) -> &ThroughputRing {
        &self.throughput
    }

    /// Updates live per-core CPU / worker-slot utilization telemetry and merges it into any
    /// active dashboard or Test TUI snapshot.
    pub fn set_core_utilization(&mut self, util: CoreUtilization) {
        let mut merged = self.core_util;
        merged.merge_from(&util);
        if merged != self.core_util {
            self.core_util = merged;
            self.changed = true;
        }
        if let Some(stored) = &mut self.dashboard {
            let mut next = stored.snapshot.core_util;
            next.merge_from(&self.core_util);
            if next != stored.snapshot.core_util {
                stored.snapshot.core_util = next;
                self.changed = true;
            }
        }
        if let Some(stored) = &mut self.test_tui {
            let mut next = stored.snapshot.core_util;
            next.merge_from(&self.core_util);
            if next != stored.snapshot.core_util {
                stored.snapshot.core_util = next;
                self.changed = true;
            }
        }
    }

    /// Returns active and total worker slot counts when a dashboard or Test TUI is live.
    pub fn worker_counts(&self) -> Option<WorkerCounts> {
        if let Some(stored) = &self.dashboard {
            let total = if stored.snapshot.total_workers > 0 {
                stored.snapshot.total_workers
            } else {
                self.total_workers.max(stored.snapshot.active_workers)
            };
            return Some(WorkerCounts { active: stored.snapshot.active_workers, total });
        }
        if let Some(stored) = &self.test_tui {
            let total = stored.snapshot.worker_slots.max(stored.snapshot.running_count);
            return Some(WorkerCounts { active: stored.snapshot.running_count, total });
        }
        None
    }

    /// One event, at `now_ms`.
    pub fn see(&mut self, now_ms: u64, step: Step<'_>) {
        self.at(now_ms);
        if self.remote {
            // Never redraw over a running child, including during lazy JIT requests.
            if !self.started {
                match step {
                    Step::Started => self.started = true,
                    Step::Says => self.held = true,
                    Step::Began(Stage::BodyIds | Stage::Linking) if self.held && self.target_len > 0 => {
                        self.held = false;
                        self.changed = true;
                    }
                    _ => {}
                }
            }
            return;
        }
        self.held = false;
        self.changed = true;
        match step {
            Step::Began(stage) => {
                self.stage = Some(stage);
                self.progress = None;
                self.activity = None;
                self.dashboard = None;
                self.test_tui = None;
                self.progress_cap = 10;
                self.item = false;
                self.path_len = 0;
            }
            Step::Placed { rows } => {
                self.found = self.found.saturating_add(rows);
                if let Some(stored) = &mut self.test_tui {
                    stored.snapshot.jit_found = stored.snapshot.jit_found.saturating_add(rows).max(self.found);
                }
            }
            Step::Resolving { path } => {
                if let Some(stored) = &mut self.test_tui {
                    stored.snapshot.jit_active = true;
                    if let Some(sym) = path {
                        stored.snapshot.jit_symbol = FixedStr::new(sym);
                    }
                } else {
                    self.progress = None;
                    self.activity = None;
                    self.dashboard = None;
                    self.item = true;
                    self.keep_path(path.unwrap_or(""));
                }
            }
            Step::Answered(Answered::Found) => {
                self.found = self.found.saturating_add(1);
                if let Some(stored) = &mut self.test_tui {
                    stored.snapshot.jit_found = stored.snapshot.jit_found.saturating_add(1).max(self.found);
                }
            }
            Step::Answered(Answered::Made | Answered::Unkeyed) => {
                self.made = self.made.saturating_add(1);
                if let Some(stored) = &mut self.test_tui {
                    stored.snapshot.jit_made = stored.snapshot.jit_made.saturating_add(1).max(self.made);
                }
            }
            Step::Started => {
                self.progress = None;
                self.activity = None;
                self.dashboard = None;
                self.test_tui = None;
                self.started = true;
                self.waiting_since = None;
            }
            Step::Waits => self.waiting_since = Some(self.now),
            Step::Answers => self.waiting_since = None,
            Step::Progress { stage, done, total, detail } => {
                self.progress = Some((stage, done, total));
                self.activity = None;
                self.dashboard = None;
                self.test_tui = None;
                self.item = false;
                self.keep_path(detail.unwrap_or(""));
            }
            Step::Activity(activity) => {
                self.activity = Some(StoredActivity::from_ref(activity, self.now));
                self.dashboard = None;
                self.test_tui = None;
                self.progress = None;
                self.item = false;
            }
            Step::Target(label) => {
                self.target_len = u8::try_from(copy_prefix(label, &mut self.target)).unwrap_or(0);
            }
            Step::ProgressCap(cap) => {
                self.progress_cap = cap.min(10);
            }
            Step::Dashboard(snapshot) => {
                if snapshot.total_workers > 0 {
                    self.total_workers = snapshot.total_workers;
                }
                let mut snap = *snapshot;
                if !snap.core_util.is_empty() {
                    self.core_util.merge_from(&snap.core_util);
                }
                if !self.core_util.is_empty() {
                    let mut merged = self.core_util;
                    merged.merge_from(&snap.core_util);
                    snap.core_util = merged;
                }
                self.throughput.record(self.now, snap.done);
                self.dashboard = Some(StoredDashboard { snapshot: snap, recorded_at_ms: self.now });
                self.test_tui = None;
                self.activity = None;
                self.progress = None;
                self.item = false;
            }
            Step::TestTui(snapshot) => {
                let mut snap = *snapshot;
                snap.jit_made = snap.jit_made.max(self.made);
                snap.jit_found = snap.jit_found.max(self.found);
                if !snap.core_util.is_empty() {
                    self.core_util.merge_from(&snap.core_util);
                }
                if !self.core_util.is_empty() {
                    let mut merged = self.core_util;
                    merged.merge_from(&snap.core_util);
                    snap.core_util = merged;
                }
                if let Some(prev) = &self.test_tui {
                    if !snap.jit_active {
                        snap.jit_active = prev.snapshot.jit_active;
                    }
                    if snap.jit_symbol.is_empty() {
                        snap.jit_symbol = prev.snapshot.jit_symbol;
                    }
                }
                self.test_tui = Some(StoredTestTui { snapshot: snap, recorded_at_ms: self.now });
                self.dashboard = None;
                self.activity = None;
                self.progress = None;
                self.item = false;
            }
            Step::Workers(count) => {
                self.total_workers = count;
            }
            Step::Says => self.held = true,
        }
    }

    fn target_str(&self) -> Option<&str> {
        let len = usize::from(self.target_len);
        if len == 0 {
            return None;
        }
        self.target.get(..len).and_then(|slice| core::str::from_utf8(slice).ok()).filter(|s| !s.is_empty())
    }

    /// The end of `path` that fits [`PATH_BYTES`], cut at a character's start.
    fn keep_path(&mut self, path: &str) {
        let mut from = path.len().saturating_sub(PATH_BYTES);
        while !path.is_char_boundary(from) {
            from += 1;
        }
        let kept = &path.as_bytes()[from..];
        self.path[..kept.len()].copy_from_slice(kept);
        self.path_len = kept.len();
        self.path_cut = from > 0;
    }

    /// Whether the current state wants the full-screen alt-screen dashboard or Test TUI.
    fn wants_alt_screen(&self) -> bool {
        if self.started {
            return false;
        }
        if self.test_tui.is_some() {
            return TestTuiLayout::for_size(self.caps.cols, self.caps.rows).uses_alt_screen();
        }
        self.dashboard.is_some() && LayoutMode::for_size(self.caps.cols, self.caps.rows).uses_alt_screen()
    }

    fn quiet_ms(&self) -> u64 {
        if self.test_tui.is_some() {
            RUN_QUIET_MS
        } else if self.wants_alt_screen() {
            ALT_SCREEN_QUIET_MS
        } else {
            RUN_QUIET_MS
        }
    }

    fn effective_progress_cap(&self, snap: &DashboardSnapshot) -> u8 {
        snap.progress_cap.min(100).min(self.progress_cap.saturating_mul(10))
    }

    /// Whether the status may be on the terminal now.
    fn visible(&self) -> bool {
        let quiet = self.quiet_ms();
        let quiet_over = match (self.started, self.waiting_since) {
            (false, _) => self.now >= quiet,
            (true, Some(since)) => self.now.saturating_sub(since) >= RUN_QUIET_MS,
            (true, None) => false,
        };
        self.caps.live && self.caps.cols >= MIN_COLS && !self.held && !self.over && quiet_over
    }

    /// Erase frame matching the currently drawn row count.
    fn erase_frame(&self, rows: u16) -> StatusFrame<'static> {
        if self.remote {
            StatusFrame::EraseRemote
        } else if rows > 1 {
            StatusFrame::EraseLines(rows)
        } else {
            StatusFrame::Erase
        }
    }

    /// Maximum category rows allowed by the terminal's height (0 when terminal is 1 row tall).
    fn max_group_rows(&self) -> usize {
        if self.caps.rows == 0 {
            return WORK_KINDS;
        }
        usize::from(self.caps.rows.saturating_sub(2)).min(WORK_KINDS)
    }

    fn dashboard_group_count(&self, stored: &StoredDashboard) -> usize {
        let workers = stored.snapshot.workers();
        let mut count = 0usize;
        for kind in WorkKind::ALL {
            if workers.iter().any(|w| w.kind == kind) {
                count += 1;
            }
        }
        count.min(self.max_group_rows())
    }

    /// The live `blaze test` TUI frame as it would be drawn now, when a [`Step::TestTui`]
    /// snapshot is active.
    pub fn test_tui_frame(&self, prev_inline_rows: u16) -> Option<TestTuiFrame<'_>> {
        let stored = self.test_tui.as_ref()?;
        let drift_ms = self.now.saturating_sub(stored.recorded_at_ms);
        Some(TestTuiFrame {
            snapshot: &stored.snapshot,
            elapsed_ms: self.now.max(stored.snapshot.elapsed_ms),
            drift_ms,
            prev_inline_rows,
            cols: self.caps.cols,
            rows: self.caps.rows,
            unicode: self.caps.unicode,
        })
    }

    /// The full-screen dashboard frame as it would be drawn now, when a [`Step::Dashboard`]
    /// snapshot is active.
    pub fn dashboard_frame(&self, prev_inline_rows: u16) -> Option<DashboardFrame<'_>> {
        let stored = self.dashboard.as_ref()?;
        let drift_ms = self.now.saturating_sub(stored.recorded_at_ms);
        let progress_cap = self.effective_progress_cap(&stored.snapshot);
        Some(DashboardFrame {
            command: self.command.word(),
            target: self.target_str(),
            snapshot: &stored.snapshot,
            throughput: &self.throughput,
            elapsed_ms: self.now.max(stored.snapshot.elapsed_ms),
            drift_ms,
            progress_cap,
            total_workers: self.total_workers,
            prev_inline_rows,
            cols: self.caps.cols,
            rows: self.caps.rows,
            unicode: self.caps.unicode,
        })
    }

    /// What to write now, if anything: erased the moment it may no longer show (the
    /// program started, a need's answer about to be sent, the command about to write), drawn
    /// when it may show and was not, or redrawn when what it says changed, at most once a
    /// [`RUN_EVERY_MS`].
    pub fn frame(&mut self) -> Option<StatusFrame<'_>> {
        if !self.visible() {
            if self.in_alt_screen {
                self.in_alt_screen = false;
                self.drawn_rows = 0;
                self.changed = true;
                self.last_draw = None;
                return Some(StatusFrame::LeaveAltScreen);
            }
            let prev = core::mem::replace(&mut self.drawn_rows, 0);
            if prev == 0 {
                return None;
            }
            self.changed = true;
            return Some(self.erase_frame(prev));
        }
        if self.remote {
            if !self.changed && self.drawn_rows > 0 {
                return None;
            }
            self.drawn_rows = 1;
            self.changed = false;
            return Some(StatusFrame::Remote {
                label: self.target_str().expect("remote phase has a label"),
                cols: self.caps.cols,
                unicode: self.caps.unicode,
            });
        }
        if self.in_alt_screen && !self.wants_alt_screen() {
            self.in_alt_screen = false;
            self.drawn_rows = 0;
            self.changed = true;
            self.last_draw = None;
            return Some(StatusFrame::LeaveAltScreen);
        }
        let tenth = self.now / 100;
        let entering_alt = self.wants_alt_screen() && !self.in_alt_screen;
        let rested = entering_alt || self.last_draw.is_none_or(|at| self.now.saturating_sub(at) >= RUN_EVERY_MS);
        let on_screen = self.drawn_rows > 0 || self.in_alt_screen;
        if !rested || (on_screen && !self.changed && tenth == self.tenth) {
            return None;
        }
        self.last_draw = Some(self.now);
        self.changed = false;
        self.tenth = tenth;

        if self.wants_alt_screen() {
            let entering = !self.in_alt_screen;
            let prev_inline_rows = core::mem::replace(&mut self.drawn_rows, 0);
            self.in_alt_screen = true;
            let inline_to_erase = if entering { prev_inline_rows } else { 0 };
            if let Some(tui) = self.test_tui_frame(inline_to_erase) {
                return Some(if entering {
                    StatusFrame::EnterTestTui(tui)
                } else {
                    StatusFrame::DrawTestTui(tui)
                });
            }
            if let Some(dash) = self.dashboard_frame(inline_to_erase) {
                return Some(if entering {
                    StatusFrame::EnterAltScreen(dash)
                } else {
                    StatusFrame::DrawDashboard(dash)
                });
            }
        }

        let prev_rows = self.drawn_rows;
        // Use structured inline TUI block when activity is present (or Compact fallback of
        // `Step::Dashboard` / `Step::TestTui`) and no child owns the terminal.
        if !self.started {
            if let Some(stored) = &self.test_tui {
                let new_rows = compact_inline_rows(&stored.snapshot, self.caps.rows);
                self.drawn_rows = new_rows;
                if let Some(frame) = self.test_tui_frame(prev_rows) {
                    return Some(StatusFrame::DrawTestInline { frame, prev_rows });
                }
            }
            if let Some(act) = &self.activity {
                let kept = usize::from(act.group_count).min(self.max_group_rows());
                self.drawn_rows = 1u16.saturating_add(u16::try_from(kept).unwrap_or(0));
                return Some(StatusFrame::DrawBlock(self.block(prev_rows)));
            }
            if let Some(stored) = &self.dashboard {
                let kept = self.dashboard_group_count(stored);
                self.drawn_rows = 1u16.saturating_add(u16::try_from(kept).unwrap_or(0));
                return Some(StatusFrame::DrawBlock(self.block(prev_rows)));
            }
        }
        // If transitioning from a multi-line block back to single-line without an intervening erase,
        // emit a 1-row StatusBlock so stale bottom lines are cleared atomically in the same frame.
        if prev_rows > 1 {
            self.drawn_rows = 1;
            let line = self.line();
            let block = StatusBlock {
                command: self.command.word(),
                target: self.target_str(),
                verb: line.word,
                progress: line.progress,
                progress_cap: self.progress_cap,
                active: 0,
                hint: line.path,
                groups: [None; WORK_KINDS],
                group_count: 0,
                prev_rows,
                elapsed_ms: self.now,
                cols: self.caps.cols,
                unicode: self.caps.unicode,
            };
            return Some(StatusFrame::DrawBlock(block));
        }
        self.drawn_rows = 1;
        Some(StatusFrame::Draw(self.line()))
    }

    /// Synthesizes a compact inline [`StatusBlock`] from a [`StoredDashboard`] snapshot when
    /// the terminal is too small (`cols < 60 || rows < 14`) for alt-screen mode.
    fn dashboard_block<'a>(&'a self, stored: &'a StoredDashboard, prev_rows: u16) -> StatusBlock<'a> {
        let snap = &stored.snapshot;
        let drift = self.now.saturating_sub(stored.recorded_at_ms);
        let workers = snap.workers();
        let limit = self.max_group_rows();
        let mut groups: [Option<StatusGroup<'_>>; WORK_KINDS] = [None; WORK_KINDS];
        let mut group_count = 0usize;

        for kind in WorkKind::ALL {
            if group_count >= limit {
                break;
            }
            // Pick up to `MAX_GROUP_ITEMS` slowest workers of this `WorkKind`.
            let mut top_idx: [Option<usize>; MAX_GROUP_ITEMS] = [None; MAX_GROUP_ITEMS];
            let mut matching = 0usize;
            for (idx, worker) in workers.iter().enumerate() {
                if worker.kind != kind {
                    continue;
                }
                matching += 1;
                let mut pos = MAX_GROUP_ITEMS;
                for (slot, existing) in top_idx.iter().enumerate() {
                    let beats = match *existing {
                        None => true,
                        Some(existing_idx) => worker.elapsed_ms > workers[existing_idx].elapsed_ms,
                    };
                    if beats {
                        pos = slot;
                        break;
                    }
                }
                if pos < MAX_GROUP_ITEMS {
                    top_idx[pos..].rotate_right(1);
                    top_idx[pos] = Some(idx);
                }
            }
            if matching == 0 {
                continue;
            }
            let mut items: [Option<StatusItem<'_>>; MAX_GROUP_ITEMS] = [None; MAX_GROUP_ITEMS];
            let mut item_count = 0usize;
            for maybe_idx in top_idx {
                if let Some(idx) = maybe_idx
                    && let Some(worker) = workers.get(idx)
                {
                    let label = if !worker.label.is_empty() {
                        worker.label.as_str()
                    } else {
                        worker.crate_name.as_str()
                    };
                    items[item_count] = Some(StatusItem {
                        label,
                        elapsed_ms: worker.elapsed_ms.saturating_add(drift),
                    });
                    item_count += 1;
                }
            }
            let extra = u16::try_from(matching.saturating_sub(item_count)).unwrap_or(u16::MAX);
            groups[group_count] = Some(StatusGroup {
                kind,
                items,
                count: u8::try_from(item_count).unwrap_or(0),
                extra,
            });
            group_count += 1;
        }

        let progress = if snap.total > 0 { Some((snap.done, snap.total)) } else { None };
        let cap_segs = (self.effective_progress_cap(snap) / 10).min(10);
        StatusBlock {
            command: self.command.word(),
            target: self.target_str(),
            verb: snap.verb,
            progress,
            progress_cap: cap_segs,
            active: u32::from(snap.active_workers),
            hint: snap.top_root_cause(),
            groups,
            group_count: u8::try_from(group_count).unwrap_or(0),
            prev_rows,
            elapsed_ms: self.now.max(snap.elapsed_ms),
            cols: self.caps.cols,
            unicode: self.caps.unicode,
        }
    }

    /// The structured block as it would be drawn now (given `prev_rows` on screen).
    pub fn block(&self, prev_rows: u16) -> StatusBlock<'_> {
        let Some(act) = &self.activity else {
            if let Some(stored) = &self.dashboard {
                return self.dashboard_block(stored, prev_rows);
            }
            let line = self.line();
            return StatusBlock {
                command: self.command.word(),
                target: self.target_str(),
                verb: line.word,
                progress: line.progress,
                progress_cap: self.progress_cap,
                active: 0,
                hint: line.path,
                groups: [None; WORK_KINDS],
                group_count: 0,
                prev_rows,
                elapsed_ms: self.now,
                cols: self.caps.cols,
                unicode: self.caps.unicode,
            };
        };
        let drift = self.now.saturating_sub(act.recorded_at_ms);
        let limit = self.max_group_rows();
        let kept = usize::from(act.group_count).min(limit);
        let mut groups: [Option<StatusGroup<'_>>; WORK_KINDS] = [None; WORK_KINDS];
        for (dst_group, src) in groups.iter_mut().zip(act.groups.iter().take(kept)) {
            let mut items: [Option<StatusItem<'_>>; MAX_GROUP_ITEMS] = [None; MAX_GROUP_ITEMS];
            let item_count = usize::from(src.count).min(MAX_GROUP_ITEMS);
            for (dst_item, src_item) in items.iter_mut().zip(src.items.iter().take(item_count)) {
                *dst_item = Some(StatusItem {
                    label: src_item.as_str(),
                    elapsed_ms: src_item.elapsed_ms.saturating_add(drift),
                });
            }
            *dst_group = Some(StatusGroup {
                kind: src.kind,
                items,
                count: u8::try_from(item_count).unwrap_or(0),
                extra: src.extra,
            });
        }
        StatusBlock {
            command: self.command.word(),
            target: self.target_str(),
            verb: act.verb,
            progress: act.progress,
            progress_cap: self.progress_cap,
            active: act.active,
            hint: act.hint_str(),
            groups,
            group_count: u8::try_from(kept).unwrap_or(0),
            prev_rows,
            elapsed_ms: self.now,
            cols: self.caps.cols,
            unicode: self.caps.unicode,
        }
    }

    /// The single line as it would be drawn now.
    pub fn line(&self) -> StatusLine<'_> {
        let has_path = self.item || self.progress.is_some();
        let path = core::str::from_utf8(&self.path[..self.path_len]).ok().filter(|path| has_path && !path.is_empty());
        let (word, progress) = match (self.item, self.progress, self.stage) {
            (true, _, _) => (if self.made == 0 && self.found > 0 { "loading cached" } else { "compiling" }, None),
            (false, Some((stage, done, total)), _) => (stage, Some((done, total))),
            (false, None, Some(stage)) => (stage.word(), None),
            (false, None, None) => ("starting", None),
        };
        StatusLine { word, path, cut: self.path_cut, found: self.found, made: self.made, progress, elapsed_ms: self.now, cols: self.caps.cols, unicode: self.caps.unicode }
    }

    /// When [`RunStatus::frame`] may next have something with no event in between: `None`
    /// when only an event can change what it answers (off a terminal, held, over, or a
    /// program running that asks for nothing).
    pub fn next_ms(&self) -> Option<u64> {
        if self.over || self.held || !self.caps.live || self.caps.cols < MIN_COLS {
            return None;
        }
        if self.in_alt_screen && !self.wants_alt_screen() {
            return Some(self.now);
        }
        if self.remote && self.drawn_rows > 0 && !self.changed {
            return None;
        }
        let shows_at = match (self.started, self.waiting_since) {
            (false, _) => self.quiet_ms(),
            (true, Some(since)) => since.saturating_add(RUN_QUIET_MS),
            (true, None) => return None,
        };
        let mut at = shows_at.max(self.now);
        if let Some(last) = self.last_draw {
            at = at.max(last.saturating_add(RUN_EVERY_MS));
        }
        if (self.drawn_rows > 0 || self.in_alt_screen) && !self.changed {
            // The timer's next tenth.
            at = at.max((self.now / 100 + 1) * 100);
        }
        Some(at)
    }

    /// The command is over: every drawn row erased (or alternate screen left) if on the
    /// terminal, and nothing drawn again.
    pub fn finish(&mut self) -> Option<StatusFrame<'static>> {
        self.over = true;
        if core::mem::replace(&mut self.in_alt_screen, false) {
            self.drawn_rows = 0;
            return Some(StatusFrame::LeaveAltScreen);
        }
        let prev = core::mem::replace(&mut self.drawn_rows, 0);
        if prev > 0 {
            Some(self.erase_frame(prev))
        } else {
            None
        }
    }

    /// Whether [`RunStatus::finish`] was called.
    pub fn is_over(&self) -> bool {
        self.over
    }
}

/// A few bytes of text written with `core::fmt`, on the stack: a number or a frame's bytes.
/// A write past its end fails ([`fmt::Error`]) and keeps what fit.
#[derive(Clone, Debug)]
pub struct LineBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
}

/// Column width of right-aligned Cargo-style status verbs (`    Checking`, `    Finished`,
/// `     Running`).
pub const STATUS_VERB_WIDTH: usize = 12;

/// Persistent Cargo-style status verb for `blaze run` progress lines on stderr.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatusVerb {
    Checking,
    Compiling,
    Linking,
    Finished,
    Running,
}

impl StatusVerb {
    /// Display word for this status verb.
    pub const fn word(self) -> &'static str {
        match self {
            StatusVerb::Checking => "Checking",
            StatusVerb::Compiling => "Compiling",
            StatusVerb::Linking => "Linking",
            StatusVerb::Finished => "Finished",
            StatusVerb::Running => "Running",
        }
    }

    /// Semantic palette token for this verb (`Success` green for all five Cargo-style verbs,
    /// matching Cargo's `HEADER` style: `Checking`, `Compiling`, `Linking`, `Finished`,
    /// `Running`).
    pub const fn token(self) -> blaze_report::palette::Token {
        match self {
            StatusVerb::Checking
            | StatusVerb::Compiling
            | StatusVerb::Linking
            | StatusVerb::Finished
            | StatusVerb::Running => blaze_report::palette::Token::Success,
        }
    }
}

/// Formats one Cargo-style persistent status line onto `out`: right-aligned 12-column verb
/// (standard ANSI 16 bold green `\x1b[1;32m` when `terminal` enables color so it matches
/// Cargo's `HEADER` style and follows the user's terminal theme, plain otherwise), one space,
/// `detail`, and a trailing newline.
pub fn write_status_line(
    out: &mut dyn fmt::Write,
    terminal: &blaze_report::terminal::Terminal,
    verb: StatusVerb,
    detail: fmt::Arguments<'_>,
) -> fmt::Result {
    let word = verb.word();
    for _ in 0..STATUS_VERB_WIDTH.saturating_sub(word.len()) {
        out.write_char(' ')?;
    }
    // Cargo styles status verbs with standard ANSI 16 bold green (`\x1b[1;32m`), never hardcoded
    // truecolor RGB, so the green follows the user's terminal color scheme.
    let depth = match terminal.depth() {
        blaze_report::palette::Depth::None => blaze_report::palette::Depth::None,
        _ => blaze_report::palette::Depth::Ansi16,
    };
    match blaze_report::palette::sgr(verb.token(), depth, terminal.ground) {
        "" => out.write_str(word)?,
        code if code.starts_with("1;") => write!(out, "\x1b[{code}m{word}\x1b[0m")?,
        code => write!(out, "\x1b[1;{code}m{word}\x1b[0m")?,
    }
    out.write_char(' ')?;
    out.write_fmt(detail)?;
    out.write_char('\n')
}

/// Formats `elapsed_ms` as a concise Cargo-style duration (`0.14s`, `12.34s`, `1m 05.20s`).
pub fn write_elapsed_secs(out: &mut dyn fmt::Write, elapsed_ms: u64) -> fmt::Result {
    if elapsed_ms < 60_000 {
        let secs = elapsed_ms / 1000;
        let hundredths = (elapsed_ms % 1000) / 10;
        write!(out, "{secs}.{hundredths:02}s")
    } else {
        let mins = elapsed_ms / 60_000;
        let rem = elapsed_ms % 60_000;
        let secs = rem / 1000;
        let hundredths = (rem % 1000) / 10;
        write!(out, "{mins}m {secs:02}.{hundredths:02}s")
    }
}

/// Formats the command payload. The report pen supplies code styling or plain delimiters.
pub fn write_command_line(out: &mut dyn fmt::Write, bin: &str, args: &[&str]) -> fmt::Result {
    out.write_str(bin)?;
    for arg in args {
        out.write_char(' ')?;
        let needs_quote = arg.is_empty() || arg.bytes().any(|b| b.is_ascii_whitespace() || b == b'`' || b == b'"');
        if needs_quote {
            out.write_char('"')?;
            for ch in arg.chars() {
                if ch == '"' || ch == '\\' {
                    out.write_char('\\')?;
                }
                out.write_char(ch)?;
            }
            out.write_char('"')?;
        } else {
            out.write_str(arg)?;
        }
    }
    Ok(())
}

impl<const N: usize> LineBuf<N> {
    pub const fn new() -> LineBuf<N> {
        LineBuf { bytes: [0; N], len: 0 }
    }

    pub fn as_str(&self) -> &str {
        // Only whole `str`s are written in.
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or("")
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }
}

impl<const N: usize> Default for LineBuf<N> {
    fn default() -> LineBuf<N> {
        LineBuf::new()
    }
}

impl<const N: usize> fmt::Write for LineBuf<N> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let end = self.len + s.len();
        let Some(room) = self.bytes.get_mut(self.len..end) else { return Err(fmt::Error) };
        room.copy_from_slice(s.as_bytes());
        self.len = end;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    //! The line's promises (docs/terminal.md, "While `run` works"): nothing in the first
    //! [`RUN_QUIET_MS`]; at most one draw a [`RUN_EVERY_MS`]; the line fits the terminal's
    //! width less one column and never wraps; it is erased before the program starts, before
    //! each answer, before the command's own line, and at the end; off a terminal, nothing.

    use blaze_report::terminal::Terminal;

    use super::*;
    use crate::encode_status;

    fn caps(cols: u16) -> Caps {
        Caps { live: true, cols, rows: 24, unicode: true }
    }

    fn status(cols: u16) -> RunStatus {
        RunStatus::new(RunStatusOpts { caps: caps(cols), command: Command::Run })
    }

    #[test]
    fn remote_run_replaces_one_line_and_gives_the_child_the_terminal() {
        let mut line = RunStatus::remote(caps(80));
        line.remote_phase(0, "Fetching ripgrep", true);
        line.at(RUN_QUIET_MS - 1);
        assert_eq!(line.frame(), None);
        line.at(RUN_QUIET_MS);
        let mut raw = LineBuf::<256>::new();
        encode_status(&line.frame().expect("fetch"), &Terminal::PIPE, &mut raw).expect("fits");
        assert_eq!(raw.as_str(), "\x1b[?2026h\x1b[?7l\r\x1b[2KFetching ripgrep…\x1b[?7h\x1b[?2026l");
        line.remote_phase(300, "Building ripgrep (3e85c6c) from source", true);
        raw.clear();
        encode_status(&line.frame().expect("source build"), &Terminal::PIPE, &mut raw).expect("fits");
        assert!(raw.as_str().contains("\r\x1b[2KBuilding ripgrep (3e85c6c) from source…"));
        assert!(!raw.as_str().contains('\n'));
        line.see(500, Step::Began(Stage::Checking));
        assert_eq!(line.frame(), None);
        line.see(600, Step::Started);
        raw.clear();
        encode_status(&line.frame().expect("erase"), &Terminal::PIPE, &mut raw).expect("fits");
        assert_eq!(raw.as_str(), "\r\x1b[2K");
        line.see(700, Step::Waits);
        line.at(5_000);
        assert_eq!(line.frame(), None);
        assert_eq!(line.finish(), None);
    }

    #[test]
    fn remote_width_is_bounded_even_for_wide_targets() {
        for cols in 10..80 {
            let mut line = RunStatus::remote(caps(cols));
            line.remote_phase(500, "Building 界界界界界界界界界界界界界界界界 (3e85c6c) from source", true);
            let mut raw = LineBuf::<256>::new();
            encode_status(&line.frame().expect("build"), &Terminal::PIPE, &mut raw).expect("fits");
            let text = raw.as_str().strip_prefix("\x1b[?2026h\x1b[?7l\r\x1b[2K").expect("redraw")
                .strip_suffix("\x1b[?7h\x1b[?2026l").expect("end sync");
            assert!(blaze_unicode::str_width(text) < usize::from(cols));
            assert!(text.ends_with('…'));
        }
    }

    #[test]
    fn remote_label_preserves_whole_graphemes_and_erases_before_diagnostics() {
        let mut line = RunStatus::remote(caps(10));
        line.remote_phase(500, "1234567❤️", true);
        let mut raw = LineBuf::<128>::new();
        encode_status(&line.frame().expect("draw"), &Terminal::PIPE, &mut raw).expect("fits");
        assert!(raw.as_str().contains("1234567…"));
        assert_eq!(line.next_ms(), None);
        line.see(501, Step::Says);
        assert_eq!(line.frame(), Some(StatusFrame::EraseRemote));
        assert_eq!(line.finish(), None);
    }

    #[test]
    fn remote_cache_hit_pipe_and_error_paths() {
        let mut warm = RunStatus::remote(caps(80));
        warm.remote_phase(500, "Building ripgrep", false);
        warm.see(1_000, Step::Began(Stage::Checking));
        assert_eq!(warm.frame(), None);
        let mut miss = warm.clone();
        warm.see(2_000, Step::Started);
        assert_eq!(warm.frame(), None);
        assert_eq!(warm.finish(), None);
        miss.see(2_000, Step::Began(Stage::BodyIds));
        assert!(matches!(miss.frame(), Some(StatusFrame::Remote { .. })));
        assert_eq!(miss.finish(), Some(StatusFrame::EraseRemote));
        let mut pipe = RunStatus::remote(Caps::PIPE);
        pipe.remote_phase(10_000, "Building ripgrep", true);
        assert_eq!(pipe.frame(), None);
        assert_eq!(pipe.finish(), None);
    }

    fn check_status(cols: u16, rows: u16) -> RunStatus {
        RunStatus::new(RunStatusOpts { caps: Caps { live: true, cols, rows, unicode: true }, command: Command::Check })
    }

    /// Strips SGR color escapes from `raw` into a plain stack buffer.
    fn strip_sgr(raw: &str) -> LineBuf<2048> {
        let mut text = LineBuf::<2048>::new();
        let mut rest = raw;
        while let Some(at) = rest.find("\x1b[") {
            fmt::Write::write_str(&mut text, &rest[..at]).expect("fits");
            let after = &rest[at + 2..];
            let end = after.find(|c: char| c.is_ascii_alphabetic()).expect("CSI terminator");
            rest = &after[end + 1..];
        }
        fmt::Write::write_str(&mut text, rest).expect("fits");
        text
    }

    /// Encodes a `StatusBlock` and extracts its visible plain lines onto the stack.
    fn shown_block(block: StatusBlock<'_>, terminal: &Terminal) -> ([LineBuf<256>; 5], usize) {
        let mut bytes = LineBuf::<4096>::new();
        encode_status(&StatusFrame::DrawBlock(block), terminal, &mut bytes).expect("block fits");
        let plain = strip_sgr(bytes.as_str());
        let mut rows = [const { LineBuf::<256>::new() }; 5];
        let mut count = 0usize;
        for row in plain.as_str().split("\r\n") {
            let Some(slot) = rows.get_mut(count) else { break };
            fmt::Write::write_str(slot, row.trim_matches('\r')).expect("row fits");
            count += 1;
        }
        (rows, count)
    }

    fn is_draw(frame: Option<StatusFrame<'_>>) -> bool {
        matches!(frame, Some(StatusFrame::Draw(_)))
    }

    /// Nothing to write now, and nothing to wake for before the next event.
    fn still(line: &mut RunStatus) -> bool {
        line.frame().is_none() && line.next_ms().is_none()
    }

    /// The text a draw puts on the terminal: its bytes between the autowrap's off and the
    /// erase to the line's end, colour taken out.
    fn shown(line: StatusLine<'_>, terminal: &Terminal) -> LineBuf<512> {
        let mut bytes = LineBuf::<1024>::new();
        encode_status(&StatusFrame::Draw(line), terminal, &mut bytes).expect("a line fits the buffer");
        let all = bytes.as_str();
        let from = all.find("\x1b[?7l").expect("autowrap off") + "\x1b[?7l".len();
        let to = all.rfind("\x1b[K").expect("the line's end erased");
        let mut text = LineBuf::<512>::new();
        let mut rest = &all[from..to];
        while let Some(at) = rest.find('\x1b') {
            fmt::Write::write_str(&mut text, &rest[..at]).expect("fits");
            let end = rest[at..].find('m').expect("only SGR inside the line");
            rest = &rest[at + end + 1..];
        }
        fmt::Write::write_str(&mut text, rest).expect("fits");
        text
    }

    /// Nothing before 100 ms, the first draw at 100 ms. A core that drew at the first event
    /// fails.
    #[test]
    fn nothing_is_drawn_in_the_first_100_ms() {
        let mut line = status(80);
        line.see(0, Step::Began(Stage::Checking));
        for now in 0..RUN_QUIET_MS {
            line.at(now);
            assert_eq!(line.frame(), None, "drawn at {now} ms");
            assert_eq!(line.next_ms(), Some(RUN_QUIET_MS), "at {now} ms");
        }
        line.at(RUN_QUIET_MS);
        assert!(is_draw(line.frame()), "nothing drawn at {RUN_QUIET_MS} ms");
    }

    /// An event a millisecond for two seconds, each followed by a look at the frame: the draws are at
    /// least [`RUN_EVERY_MS`] apart, and there are many (the line keeps up). Control: a core
    /// asked at the times `next_ms` names draws at each.
    #[test]
    fn at_most_one_draw_a_50_ms() {
        let mut line = status(80);
        let (mut draws, mut last) = (0u32, None::<u64>);
        for now in 0..2000u64 {
            let step = match now % 3 {
                0 => Step::Resolving { path: Some("core::fmt::write") },
                1 => Step::Answered(Answered::Made),
                _ => Step::Answered(Answered::Found),
            };
            line.see(now, step);
            if is_draw(line.frame()) {
                if let Some(last) = last {
                    assert!(now - last >= RUN_EVERY_MS, "a draw at {now} ms, {} ms after the last", now - last);
                }
                (draws, last) = (draws + 1, Some(now));
            }
        }
        assert!(draws >= 30, "the line fell behind: {draws} draws");
        let mut quiet = status(80);
        quiet.see(0, Step::Began(Stage::Names));
        let mut asked = 0;
        while let Some(next) = quiet.next_ms().filter(|next| *next < 2000) {
            quiet.at(next);
            assert!(is_draw(quiet.frame()), "nothing to draw at the {next} ms `next_ms` named");
            asked += 1;
        }
        assert!(asked >= 19, "the timer stopped: {asked} draws");
    }

    /// The three states' text: the words, path, counts and time, in that order; the
    /// path cut in its middle when it does not fit, and dropped when even a cut one would not.
    #[test]
    fn the_line_says_the_stage_the_function_and_the_counts() {
        let plain = Terminal::PIPE;
        let mut line = status(80);
        line.see(0, Step::Began(Stage::Checking));
        line.at(300);
        let checking = shown(line.line(), &plain);
        assert_eq!(checking.as_str(), "▶ checking · 0.3s");
        line.see(1200, Step::Began(Stage::Names));
        let names = shown(line.line(), &plain);
        assert_eq!(names.as_str(), "▶ opening names · 1.2s");
        line.see(1300, Step::Placed { rows: 11 });
        for _ in 0..37 {
            line.see(1300, Step::Answered(Answered::Made));
        }
        line.see(1300, Step::Answered(Answered::Found));
        line.see(2400, Step::Resolving { path: Some("std::io::stdio::_print") });
        let compiling = shown(line.line(), &plain);
        assert_eq!(compiling.as_str(), "▶ compiling std::io::stdio::_print · 37 made, 12 found · 2.4s");
        line.resize(60);
        assert_eq!(shown(line.line(), &plain).as_str(), "▶ compiling std::…stdio::_print · 37 made, 12 found · 2.4s");
        line.resize(40);
        assert_eq!(shown(line.line(), &plain).as_str(), "▶ compiling · 37 made, 12 found · 2.4s");
        let mut ascii = line.clone();
        ascii.caps.unicode = false;
        ascii.resize(80);
        assert_eq!(shown(ascii.line(), &plain).as_str(), "> compiling std::io::stdio::_print - 37 made, 12 found - 2.4s");
    }

    /// For each width from 1 to 200 columns, a long path
    /// and large counts, plain and in colour: the text is at most `cols - 1` columns, so the
    /// cursor never reaches the last column and nothing wraps.
    #[test]
    fn the_line_fits_the_width() {
        let colour = Terminal { caps: blaze_report::Caps { color: true, links: false, width: Some(80) }, ..Terminal::PIPE };
        let long = "blaze_ladder::front2::program::lazy::walk::Walk::one::<blaze_ladder::run::make_one::Maker>";
        for cols in 1..=200u16 {
            let mut line = status(cols);
            line.see(0, Step::Placed { rows: 4_000_000 });
            line.see(61_000, Step::Resolving { path: Some(long) });
            for terminal in [&Terminal::PIPE, &colour] {
                let text = shown(line.line(), terminal);
                let width = blaze_unicode::str_width(text.as_str());
                assert!(width < usize::from(cols).max(1), "{cols} columns: {width} wide: {:?}", text.as_str());
            }
        }
    }

    /// Drawn, then `Started` erases it at once and nothing is drawn while the program
    /// runs on its own; a need waited on for 100 ms draws it, and `Answers` erases it; `Says`
    /// erases it until the next event; `finish` erases it and nothing is drawn after.
    #[test]
    fn the_line_is_erased_before_the_program_may_write() {
        let mut line = status(80);
        line.see(0, Step::Began(Stage::Roots));
        line.at(200);
        assert!(is_draw(line.frame()));
        line.see(250, Step::Started);
        assert_eq!(line.frame(), Some(StatusFrame::Erase), "the program started under the line");
        line.at(5000);
        assert!(still(&mut line), "drawn while the program runs on its own");
        line.see(6000, Step::Waits);
        line.see(6000, Step::Resolving { path: Some("a::b") });
        line.at(6000 + RUN_QUIET_MS - 1);
        assert_eq!(line.frame(), None, "drawn for a need answered in under {RUN_QUIET_MS} ms");
        assert_eq!(line.next_ms(), Some(6000 + RUN_QUIET_MS));
        line.at(6000 + RUN_QUIET_MS);
        assert!(is_draw(line.frame()), "a slow need shows nothing");
        line.see(6300, Step::Answers);
        assert_eq!(line.frame(), Some(StatusFrame::Erase), "the answer was sent under the line");
        line.see(7000, Step::Waits);
        line.at(7200);
        assert!(is_draw(line.frame()));
        line.see(7250, Step::Says);
        assert_eq!(line.frame(), Some(StatusFrame::Erase), "the command's line written under the live one");
        line.at(9000);
        assert!(still(&mut line), "drawn while held");
        line.see(9000, Step::Answered(Answered::Made));
        assert!(is_draw(line.frame()), "an event after the command's line does not draw again");
        assert_eq!(line.finish(), Some(StatusFrame::Erase));
        line.see(9500, Step::Waits);
        line.at(20_000);
        assert!(still(&mut line), "drawn after the end");
        let mut quiet = status(80);
        assert_eq!(quiet.finish(), None, "an end erased a line never drawn");
    }

    /// A core whose terminal is not live never
    /// draws and never asks to be woken.
    #[test]
    fn off_a_terminal_nothing_is_drawn() {
        let mut line = RunStatus::new(RunStatusOpts { caps: Caps { live: false, ..caps(80) }, command: Command::Check });
        for now in (0..10_000).step_by(7) {
            line.see(now, Step::Resolving { path: Some("x::y") });
            assert!(still(&mut line), "drawn off a terminal at {now} ms");
        }
        assert_eq!(line.finish(), None);
    }

    /// The bytes of a draw and an erase: one synchronized update, the cursor saved, autowrap
    /// off, the text, the rest of the line erased, autowrap on, the cursor restored; an erase
    /// is the line's rest erased from the cursor, which a draw left where it was.
    #[test]
    fn a_draw_saves_the_cursor_and_an_erase_is_in_place() {
        let mut line = status(80);
        line.see(300, Step::Began(Stage::Checking));
        let mut bytes = LineBuf::<256>::new();
        encode_status(&StatusFrame::Draw(line.line()), &Terminal::PIPE, &mut bytes).expect("fits");
        assert_eq!(bytes.as_str(), "\x1b[?2026h\x1b7\x1b[?7l▶ checking · 0.3s\x1b[K\x1b[?7h\x1b8\x1b[?2026l");
        bytes.clear();
        encode_status(&StatusFrame::Erase, &Terminal::PIPE, &mut bytes).expect("fits");
        assert_eq!(bytes.as_str(), "\x1b[K");
    }

    /// Simultaneous `build.rs` (including native C/C++), `fetch`, `proc-macro`, and Blaze
    /// `checking` tasks render cleanly with external `build.rs` attribution first, per-task
    /// elapsed times, and live timer drift between snapshots.
    #[test]
    fn inline_tui_separates_build_rs_from_blaze_checking() {
        let mut tui = check_status(100, 24);
        let build_items = [
            ActiveItemRef { label: "librocksdb-sys · cc/c++", elapsed_ms: 42_100 },
            ActiveItemRef { label: "openssl-sys", elapsed_ms: 3_200 },
        ];
        let fetch_items = [ActiveItemRef { label: "tokio", elapsed_ms: 1_800 }];
        let proc_items = [ActiveItemRef { label: "serde_derive", elapsed_ms: 2_400 }];
        let blaze_items = [
            ActiveItemRef { label: "tempo-node", elapsed_ms: 800 },
            ActiveItemRef { label: "reth-db", elapsed_ms: 500 },
        ];
        // Intentionally pass out of order to verify canonical WorkKind ordering (build.rs first).
        let groups = [
            ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 8 },
            ActiveGroupRef { kind: WorkKind::ProcMacro, items: &proc_items, extra: 0 },
            ActiveGroupRef { kind: WorkKind::BuildScript, items: &build_items, extra: 0 },
            ActiveGroupRef { kind: WorkKind::Fetch, items: &fetch_items, extra: 0 },
        ];
        let act = Activity {
            verb: "checking",
            progress: Some((482, 538)),
            active: 14,
            hint: Some("names / bodies"),
            groups: &groups,
        };
        // Under the grace delay, nothing is drawn.
        tui.see(100, Step::Activity(act));
        assert_eq!(tui.frame(), None, "silent under RUN_QUIET_MS");

        // At 14.2s, draw the 5-row inline TUI block.
        tui.see(14_200, Step::Activity(act));
        let Some(StatusFrame::DrawBlock(block)) = tui.frame() else {
            panic!("expected DrawBlock");
        };
        assert_eq!(block.rows(), 5);
        assert_eq!(block.prev_rows, 0);
        let (rows, row_count) = shown_block(block, &Terminal::PIPE);
        assert_eq!(row_count, 5, "rows: {rows:?}");
        assert!(rows[0].as_str().contains("blaze check  [████████░░] 482/538  14.2s  (14 active)"), "summary: {:?}", rows[0].as_str());
        assert_eq!(
            rows[1].as_str(),
            "  build.rs    librocksdb-sys · cc/c++ (42.1s), openssl-sys (3.2s)  [external]"
        );
        assert_eq!(rows[2].as_str(), "  fetch       tokio (1.8s)");
        assert_eq!(rows[3].as_str(), "  proc-macro  serde_derive (2.4s)");
        assert_eq!(rows[4].as_str(), "  checking    tempo-node (0.8s), reth-db (0.5s) +8  · names / bodies");

        // Advance clock 300ms without a new snapshot: per-item elapsed timers tick smoothly.
        tui.at(14_500);
        let Some(StatusFrame::DrawBlock(ticked)) = tui.frame() else {
            panic!("expected ticked DrawBlock");
        };
        assert_eq!(ticked.prev_rows, 5);
        let (rows, _) = shown_block(ticked, &Terminal::PIPE);
        assert!(rows[1].as_str().contains("librocksdb-sys · cc/c++ (42.4s)"), "drifted timer: {:?}", rows[1].as_str());
    }

    /// Multi-line ANSI erase cleanly clears shrinking blocks and restores cursor to row 0 on
    /// `Says`, `Started`, and `finish`.
    #[test]
    fn multiline_tui_erases_cleanly_on_shrink_and_finish() {
        let mut tui = check_status(90, 24);
        let build_items = [ActiveItemRef { label: "librocksdb-sys", elapsed_ms: 5_000 }];
        let blaze_items = [ActiveItemRef { label: "reth-db", elapsed_ms: 400 }];
        let two_groups = [
            ActiveGroupRef { kind: WorkKind::BuildScript, items: &build_items, extra: 0 },
            ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 0 },
        ];
        tui.see(500, Step::Activity(Activity {
            verb: "checking",
            progress: Some((10, 20)),
            active: 2,
            hint: None,
            groups: &two_groups,
        }));
        let Some(StatusFrame::DrawBlock(first)) = tui.frame() else { panic!("expected 3-row draw") };
        assert_eq!(first.rows(), 3);
        let mut encoded = LineBuf::<4096>::new();
        encode_status(&StatusFrame::DrawBlock(first), &Terminal::PIPE, &mut encoded).expect("fits");
        assert!(encoded.as_str().starts_with("\x1b[?2026h\x1b[?7l\r"));
        assert!(encoded.as_str().ends_with("\r\x1b[2A\x1b[?7h\x1b[?2026l"), "raw: {:?}", encoded.as_str());

        // Shrink from 3 rows to 2 rows: stale 3rd row must be cleared with `\x1b[2K` and cursor moved up 2.
        let one_group = [ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 0 }];
        tui.see(600, Step::Activity(Activity {
            verb: "checking",
            progress: Some((15, 20)),
            active: 1,
            hint: None,
            groups: &one_group,
        }));
        let Some(StatusFrame::DrawBlock(shrunk)) = tui.frame() else { panic!("expected 2-row draw") };
        assert_eq!((shrunk.rows(), shrunk.prev_rows), (2, 3));
        encoded.clear();
        encode_status(&StatusFrame::DrawBlock(shrunk), &Terminal::PIPE, &mut encoded).expect("fits");
        assert!(encoded.as_str().contains("\r\n\x1b[2K\r\x1b[2A"), "stale row not erased: {:?}", encoded.as_str());

        // `Says` erases the 2 remaining rows and returns cursor to row 0.
        tui.see(700, Step::Says);
        let Some(erase) = tui.frame() else { panic!("expected EraseLines(2)") };
        assert_eq!(erase, StatusFrame::EraseLines(2));
        encoded.clear();
        encode_status(&erase, &Terminal::PIPE, &mut encoded).expect("fits");
        assert_eq!(encoded.as_str(), "\x1b[?2026h\r\x1b[2K\r\n\x1b[2K\r\x1b[1A\x1b[?2026l");
        assert!(!tui.is_drawn());
        assert_eq!(tui.finish(), None, "already erased");

        // Re-draw 3 rows and verify `finish()` emits `EraseLines(3)`.
        let mut tui2 = check_status(90, 24);
        tui2.see(500, Step::Activity(Activity {
            verb: "checking",
            progress: Some((10, 20)),
            active: 2,
            hint: None,
            groups: &two_groups,
        }));
        assert!(matches!(tui2.frame(), Some(StatusFrame::DrawBlock(_))));
        assert_eq!(tui2.finish(), Some(StatusFrame::EraseLines(3)));
        assert_eq!(tui2.finish(), None);
    }

    /// Every row of a multi-line `StatusBlock` stays strictly `< cols` across widths 1..=200
    /// (both plain and colored) and respects short terminal height (`rows = 3` keeps `build.rs`
    /// prioritized over lower categories).
    #[test]
    fn inline_tui_block_fits_every_width_and_short_height() {
        let colour = Terminal { caps: blaze_report::Caps { color: true, links: false, width: Some(80) }, ..Terminal::PIPE };
        let build_items = [
            ActiveItemRef { label: "librocksdb-sys-very-long-native-crate-name · cc/c++", elapsed_ms: 125_000 },
            ActiveItemRef { label: "tikv-jemalloc-sys", elapsed_ms: 12_300 },
        ];
        let blaze_items = [
            ActiveItemRef { label: "tempo_node::consensus::engine::check_block", elapsed_ms: 1_500 },
        ];
        let groups = [
            ActiveGroupRef { kind: WorkKind::BuildScript, items: &build_items, extra: 4 },
            ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 12 },
        ];
        let act = Activity {
            verb: "checking",
            progress: Some((999, 1000)),
            active: 19,
            hint: Some("names / heads / bodies"),
            groups: &groups,
        };
        for cols in 1..=200u16 {
            let mut tui = check_status(cols, 24);
            tui.see(125_000, Step::Activity(act));
            let block = tui.block(0);
            for terminal in [&Terminal::PIPE, &colour] {
                let (rows, count) = shown_block(block, terminal);
                for row in rows.iter().take(count) {
                    let w = blaze_unicode::str_width(row.as_str());
                    assert!(w < usize::from(cols).max(1), "{cols} cols: row width {w} for {:?}", row.as_str());
                }
            }
        }
        // Short terminal (3 rows -> max 1 category row + 1 summary row = 2 rows, keeping build.rs).
        let mut short = check_status(90, 3);
        short.see(500, Step::Activity(act));
        let block = short.block(0);
        assert_eq!(block.rows(), 2);
        let (rows, _) = shown_block(block, &Terminal::PIPE);
        assert!(rows[1].as_str().contains("build.rs"), "build.rs must stay prioritized on short terminals: {:?}", rows[1].as_str());
    }

    #[test]
    fn cargo_style_status_lines_align_verbs_and_respect_color() {
        let plain = Terminal::PIPE;
        let ansi16 = Terminal {
            caps: blaze_report::Caps { color: true, links: false, width: Some(80) },
            colors: blaze_report::palette::Depth::Ansi16,
            ..Terminal::PIPE
        };
        let truecolor = Terminal {
            caps: blaze_report::Caps { color: true, links: false, width: Some(80) },
            colors: blaze_report::palette::Depth::True,
            ..Terminal::PIPE
        };

        let mut buf = LineBuf::<256>::new();
        write_status_line(&mut buf, &plain, StatusVerb::Checking, format_args!("hello")).expect("fits");
        assert_eq!(buf.as_str(), "    Checking hello\n");
        assert!(!buf.as_str().contains('\x1b'));

        buf.clear();
        write_status_line(&mut buf, &plain, StatusVerb::Compiling, format_args!("hello (src/main.rs)")).expect("fits");
        assert_eq!(buf.as_str(), "   Compiling hello (src/main.rs)\n");

        buf.clear();
        write_status_line(&mut buf, &plain, StatusVerb::Linking, format_args!("hello")).expect("fits");
        assert_eq!(buf.as_str(), "     Linking hello\n");

        buf.clear();
        let mut dur = LineBuf::<32>::new();
        write_elapsed_secs(&mut dur, 145).expect("dur fits");
        assert_eq!(dur.as_str(), "0.14s");
        write_status_line(&mut buf, &plain, StatusVerb::Finished, format_args!("hello in {}", dur.as_str())).expect("fits");
        assert_eq!(buf.as_str(), "    Finished hello in 0.14s\n");

        buf.clear();
        let mut cmd = LineBuf::<128>::new();
        write_command_line(&mut cmd, "hello", &["--port", "8080", "two words", ""]).expect("cmd fits");
        assert_eq!(cmd.as_str(), "hello --port 8080 \"two words\" \"\"");
        write_status_line(&mut buf, &plain, StatusVerb::Running, format_args!("{}", cmd.as_str())).expect("fits");
        assert_eq!(buf.as_str(), "     Running hello --port 8080 \"two words\" \"\"\n");

        // Colored output (both ANSI 16 and truecolor terminals) always emits Cargo's standard
        // ANSI 16 bold green (`\x1b[1;32m`) for every status verb so it matches the terminal theme.
        for terminal in [&ansi16, &truecolor] {
            buf.clear();
            write_status_line(&mut buf, terminal, StatusVerb::Checking, format_args!("hello")).expect("fits");
            assert_eq!(buf.as_str(), "    \x1b[1;32mChecking\x1b[0m hello\n");

            buf.clear();
            write_status_line(&mut buf, terminal, StatusVerb::Compiling, format_args!("hello")).expect("fits");
            assert_eq!(buf.as_str(), "   \x1b[1;32mCompiling\x1b[0m hello\n");

            buf.clear();
            write_status_line(&mut buf, terminal, StatusVerb::Linking, format_args!("hello")).expect("fits");
            assert_eq!(buf.as_str(), "     \x1b[1;32mLinking\x1b[0m hello\n");

            buf.clear();
            write_status_line(&mut buf, terminal, StatusVerb::Finished, format_args!("hello in 0.14s")).expect("fits");
            assert_eq!(buf.as_str(), "    \x1b[1;32mFinished\x1b[0m hello in 0.14s\n");

            buf.clear();
            write_status_line(&mut buf, terminal, StatusVerb::Running, format_args!("hello")).expect("fits");
            assert_eq!(buf.as_str(), "     \x1b[1;32mRunning\x1b[0m hello\n");
        }

        // Long durations format with minutes and hundredths.
        dur.clear();
        write_elapsed_secs(&mut dur, 65_230).expect("dur fits");
        assert_eq!(dur.as_str(), "1m 05.23s");
    }

    /// `ITEM_LABEL_BYTES` (96) preserves long live per-item progress labels (including inner
    /// phase, `(done/total)` counts, and function name) without premature 64-byte truncation,
    /// while cleanly truncating labels exceeding 96 bytes on a UTF-8 character boundary.
    #[test]
    fn active_item_label_keeps_up_to_96_utf8_bytes() {
        assert_eq!(ITEM_LABEL_BYTES, 96);
        let mut tui = check_status(140, 24);
        // 78 UTF-8 bytes (> 64, <= 96): must be retained intact.
        let long_fit = "serde_derive · compiling 412/1240 · serde_derive::de::deserialize_identifier";
        assert!(long_fit.len() > 64 && long_fit.len() <= ITEM_LABEL_BYTES);
        // > 96 UTF-8 bytes with multi-byte `·` crossing the 96-byte boundary: must truncate cleanly.
        let over = concat!(
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "·tail"
        );
        assert_eq!(over.len(), 95 + "·tail".len());
        let items = [
            ActiveItemRef { label: long_fit, elapsed_ms: 4_200 },
            ActiveItemRef { label: over, elapsed_ms: 1_100 },
        ];
        let groups = [ActiveGroupRef { kind: WorkKind::ProcMacro, items: &items, extra: 0 }];
        tui.see(5_000, Step::Activity(Activity {
            verb: "checking",
            progress: Some((10, 20)),
            active: 2,
            hint: None,
            groups: &groups,
        }));
        let block = tui.block(0);
        let group = block.groups[0].expect("proc-macro group");
        assert_eq!(group.items[0].expect("first item").label, long_fit);
        let truncated = group.items[1].expect("second item").label;
        assert_eq!(truncated.len(), 95, "must stop before 2-byte char crossing 96-byte limit");
        assert!(truncated.bytes().all(|b| b == b'a'));
    }

    #[test]
    fn target_header_persists_across_stages_and_fits_every_width() {
        let colour = Terminal { caps: blaze_report::Caps { color: true, links: false, width: Some(100) }, ..Terminal::PIPE };
        let mut tui = RunStatus::new(RunStatusOpts { caps: caps(100), command: Command::Build });
        tui.see(0, Step::Target("rg (release)"));
        tui.see(10, Step::Began(Stage::Checking));
        let blaze_items = [ActiveItemRef { label: "rg::main", elapsed_ms: 1_200 }];
        let groups = [ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 4 }];
        tui.see(500, Step::Activity(Activity {
            verb: "lto",
            progress: Some((400, 1000)),
            active: 5,
            hint: Some("thin-lto"),
            groups: &groups,
        }));
        let block = tui.block(0);
        assert_eq!(block.target, Some("rg (release)"));
        let (rows, count) = shown_block(block, &Terminal::PIPE);
        assert_eq!(count, 2);
        assert!(
            rows[0].as_str().contains("blaze build rg (release)  [████░░░░░░] 400/1000"),
            "line 0 should include target/profile and progress bar, got: {:?}",
            rows[0].as_str()
        );
        assert!(rows[1].as_str().contains("lto") && rows[1].as_str().contains("rg::main"), "row 1: {:?}", rows[1].as_str());

        // Width sweep 1..=200 must strictly stay < cols with target header set.
        for cols in 1..=200u16 {
            let mut narrow = RunStatus::new(RunStatusOpts { caps: caps(cols), command: Command::Build });
            narrow.see(0, Step::Target("ripgrep-very-long-binary-name (release)"));
            narrow.see(500, Step::Activity(Activity {
                verb: "lto",
                progress: Some((14_210, 17_444)),
                active: 15,
                hint: Some("thin-lto"),
                groups: &groups,
            }));
            let b = narrow.block(0);
            for term in [&Terminal::PIPE, &colour] {
                let (r, c) = shown_block(b, term);
                for row in r.iter().take(c) {
                    let w = blaze_unicode::str_width(row.as_str());
                    assert!(w < usize::from(cols).max(1), "{cols} cols: width {w} for {:?}", row.as_str());
                }
            }
        }
    }

    #[test]
    fn progress_cap_prevents_premature_full_bar_while_downstream_unplanned() {
        let mut tui = check_status(100, 24);
        let blaze_items = [ActiveItemRef { label: "core", elapsed_ms: 400 }];
        let groups = [ActiveGroupRef { kind: WorkKind::Blaze, items: &blaze_items, extra: 0 }];
        tui.see(500, Step::ProgressCap(7));
        tui.see(500, Step::Activity(Activity {
            verb: "checking",
            progress: Some((174_332, 174_332)),
            active: 1,
            hint: Some("heads"),
            groups: &groups,
        }));
        let block = tui.block(0);
        let (rows, _) = shown_block(block, &Terminal::PIPE);
        assert!(
            rows[0].as_str().contains("[███████░░░] 174332/174332"),
            "capped check bar must not show 100% full before Bodies/Lints are planned: {:?}",
            rows[0].as_str()
        );
        // Active tasks with cap=10 and done==total also stay below 100% until active==0.
        tui.see(600, Step::ProgressCap(10));
        tui.see(600, Step::Activity(Activity {
            verb: "checking",
            progress: Some((100, 100)),
            active: 2,
            hint: Some("lints"),
            groups: &groups,
        }));
        let (rows2, _) = shown_block(tui.block(0), &Terminal::PIPE);
        assert!(
            rows2[0].as_str().contains("[█████████░] 100/100"),
            "bar must not show 100% while tasks are still active: {:?}",
            rows2[0].as_str()
        );
    }

    #[test]
    fn loading_cached_jit_label_and_test_tui_step_lifecycle() {
        // 1. Single-line StatusLine shows "loading cached" when made == 0 && found > 0, and
        // "compiling" once made > 0.
        let mut line = status(100);
        line.see(200, Step::Answered(Answered::Found));
        line.see(200, Step::Resolving { path: Some("ripgrep::flags::parse") });
        let cached = shown(line.line(), &Terminal::PIPE);
        assert!(cached.as_str().contains("loading cached"), "expected loading cached, got: {:?}", cached.as_str());
        assert!(!cached.as_str().contains("compiling"), "must not say compiling when made == 0: {:?}", cached.as_str());

        line.see(250, Step::Answered(Answered::Made));
        let compiling = shown(line.line(), &Terminal::PIPE);
        assert!(compiling.as_str().contains("compiling"), "expected compiling when made > 0: {:?}", compiling.as_str());

        // 2. Step::TestTui through RunStatus respects < 150 ms zero-flash, enters alt-screen,
        // carries JIT counters, emits OSC 9;4, and leaves cleanly on Step::Says and finish().
        let mut rs = RunStatus::new(RunStatusOpts {
            caps: Caps { live: true, cols: 140, rows: 24, unicode: true },
            command: Command::Test,
        });
        let mut snap = TestTuiSnapshot::EMPTY;
        snap.target = FixedStr::new("ripgrep");
        snap.total_tests = 10;
        snap.worker_slots = 8;
        snap.push_suite(crate::SuiteRow::new("ripgrep/bin/rg", 10));
        rs.see(100, Step::TestTui(&snap));
        assert_eq!(rs.frame(), None, "must stay silent below 150ms");

        rs.see(160, Step::Answered(Answered::Found));
        rs.see(160, Step::Resolving { path: Some("rg::main") });
        let Some(StatusFrame::EnterTestTui(enter)) = rs.frame() else {
            panic!("expected EnterTestTui at 160ms");
        };
        assert_eq!(enter.snapshot.jit_found, 1);
        assert_eq!(enter.snapshot.jit_made, 0);
        assert_eq!(enter.snapshot.jit_phase_label(), "loading cached");

        let ghostty = Terminal {
            caps: blaze_report::Caps { color: true, links: false, width: Some(140) },
            progress: true,
            ..Terminal::PIPE
        };
        let mut raw = LineBuf::<65_536>::new();
        encode_status(&StatusFrame::EnterTestTui(enter), &ghostty, &mut raw).expect("fits");
        assert!(raw.as_str().contains("\x1b[?1049h"));
        assert!(raw.as_str().contains("\x1b]9;4;1;0\x07"));

        rs.see(220, Step::Says);
        let leave = rs.frame().expect("LeaveAltScreen on Says");
        assert_eq!(leave, StatusFrame::LeaveAltScreen);
        let mut leave_raw = LineBuf::<256>::new();
        encode_status(&leave, &ghostty, &mut leave_raw).expect("fits");
        assert_eq!(leave_raw.as_str(), "\x1b[?25h\x1b[?7h\x1b[?1049l\x1b]9;4;0\x07");

        // 3. Narrow terminal (< 60 cols) uses compact inline DrawTestInline without alt-screen.
        let mut narrow = RunStatus::new(RunStatusOpts {
            caps: Caps { live: true, cols: 52, rows: 10, unicode: true },
            command: Command::Test,
        });
        narrow.see(200, Step::TestTui(&snap));
        assert!(matches!(narrow.frame(), Some(StatusFrame::DrawTestInline { .. })));
        assert!(!narrow.in_alt_screen());
        assert!(matches!(narrow.finish(), Some(StatusFrame::Erase | StatusFrame::EraseLines(_))));
    }
}
