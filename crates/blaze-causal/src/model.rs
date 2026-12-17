//! Canonical data model for causal rebuild provenance (`causal.v1`).

use core::alloc::Allocator;
use core::fmt;

use blaze_own::String;

/// Versioned schema identifier stored in Parquet key-value metadata and `blaze-tab` summaries.
pub const CAUSAL_SCHEMA: &str = "causal.v1";

/// Why a build task was scheduled to execute.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CauseKind {
    /// Task had no prior cached record.
    New,
    /// The task's own input key changed.
    KeyMoved,
    /// A cell read by the task moved since the previous run.
    ReadMoved,
    /// Downstream task owed a recheck after an upstream producer ran.
    Owed,
    /// Task executed inline inside a caller rather than as a standalone queued node.
    Inline,
}

impl CauseKind {
    /// All variants in canonical order.
    pub const ALL: [CauseKind; 5] = [
        CauseKind::New,
        CauseKind::KeyMoved,
        CauseKind::ReadMoved,
        CauseKind::Owed,
        CauseKind::Inline,
    ];

    /// Stable lowercase identifier used in Parquet columns and `blaze-tab` output.
    pub const fn as_str(self) -> &'static str {
        match self {
            CauseKind::New => "new",
            CauseKind::KeyMoved => "key_moved",
            CauseKind::ReadMoved => "read_moved",
            CauseKind::Owed => "owed",
            CauseKind::Inline => "inline",
        }
    }

    /// Parses the canonical string form returned by [`CauseKind::as_str`].
    pub fn parse(text: &str) -> Option<CauseKind> {
        match text {
            "new" => Some(CauseKind::New),
            "key_moved" => Some(CauseKind::KeyMoved),
            "read_moved" => Some(CauseKind::ReadMoved),
            "owed" => Some(CauseKind::Owed),
            "inline" => Some(CauseKind::Inline),
            _ => None,
        }
    }
}

impl fmt::Display for CauseKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Pipeline stage that owns a task.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StageKind {
    Units,
    Scripts,
    Outlines,
    Names,
    Heads,
    Bodies,
    Lints,
    Codegen,
    Test,
}

impl StageKind {
    /// Total number of pipeline stages.
    pub const COUNT: usize = 9;

    /// All pipeline stages in canonical execution order.
    pub const ALL: [StageKind; StageKind::COUNT] = [
        StageKind::Units,
        StageKind::Scripts,
        StageKind::Outlines,
        StageKind::Names,
        StageKind::Heads,
        StageKind::Bodies,
        StageKind::Lints,
        StageKind::Codegen,
        StageKind::Test,
    ];

    /// Dense index in `0..StageKind::COUNT`.
    pub const fn index(self) -> usize {
        match self {
            StageKind::Units => 0,
            StageKind::Scripts => 1,
            StageKind::Outlines => 2,
            StageKind::Names => 3,
            StageKind::Heads => 4,
            StageKind::Bodies => 5,
            StageKind::Lints => 6,
            StageKind::Codegen => 7,
            StageKind::Test => 8,
        }
    }

    /// Stable lowercase identifier used in Parquet columns and `blaze-tab` output.
    pub const fn as_str(self) -> &'static str {
        match self {
            StageKind::Units => "units",
            StageKind::Scripts => "scripts",
            StageKind::Outlines => "outlines",
            StageKind::Names => "names",
            StageKind::Heads => "heads",
            StageKind::Bodies => "bodies",
            StageKind::Lints => "lints",
            StageKind::Codegen => "codegen",
            StageKind::Test => "test",
        }
    }

    /// Parses the canonical string form returned by [`StageKind::as_str`].
    pub fn parse(text: &str) -> Option<StageKind> {
        match text {
            "units" => Some(StageKind::Units),
            "scripts" => Some(StageKind::Scripts),
            "outlines" => Some(StageKind::Outlines),
            "names" => Some(StageKind::Names),
            "heads" => Some(StageKind::Heads),
            "bodies" => Some(StageKind::Bodies),
            "lints" => Some(StageKind::Lints),
            "codegen" => Some(StageKind::Codegen),
            "test" => Some(StageKind::Test),
            _ => None,
        }
    }
}

impl fmt::Display for StageKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Borrowed raw observation of one executed task fed into [`crate::attribute_causal_forest`].
///
/// The task's `task_idx` is its dense `0..inputs.len()` index in the input slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TaskInput<'a> {
    /// Logical task identifier. Repeated executions may share it, so edges use the slice index.
    pub task_id: u64,
    pub label: &'a str,
    pub crate_name: &'a str,
    pub stage: StageKind,
    pub wave: u32,
    pub cause_kind: CauseKind,
    /// Causal parent task index in `0..inputs.len()`, or exactly `-1` for a root.
    pub parent_idx: i32,
    /// Human-readable label of the cell/definer that triggered this task (empty if root/none).
    pub definer_label: &'a str,
    /// Kind of cell whose digest moved (empty if root/none).
    pub cell_kind: &'a str,
    /// Previous 64-bit digest prefix (0 if newly created).
    pub was_digest: u64,
    /// Current 64-bit digest prefix.
    pub now_digest: u64,
    /// Whether this task's output was identical to its prior cached value (early cutoff).
    pub identical: bool,
    /// Number of downstream cells this task moved.
    pub cells_moved: u32,
    /// Start timestamp in nanoseconds relative to request start.
    pub start_ns: u64,
    /// Self execution duration in nanoseconds.
    pub dur_ns: u64,
    /// Worker slot/thread identifier.
    pub worker_id: u32,
    /// Whether this task ended in failure.
    pub failed: bool,
}

/// Fully attributed denormalized causal row for a single executed task.
///
/// Mirrors the exact 25-column DuckDB-queryable Parquet schema (`causal.v1`).
pub struct CausalRow<A: Allocator> {
    /// Unique execution index, equal to the row's position in the forest.
    pub task_idx: u32,
    /// Logical task identifier, which may repeat across executions.
    pub task_id: u64,
    pub label: String<A>,
    pub crate_name: String<A>,
    pub stage: StageKind,
    pub wave: u32,
    pub cause_kind: CauseKind,
    pub parent_idx: i32,
    pub definer_label: String<A>,
    pub cell_kind: String<A>,
    pub was_digest: u64,
    pub now_digest: u64,
    pub root_idx: u32,
    pub root_label: String<A>,
    pub depth: u32,
    pub identical: bool,
    pub cells_moved: u32,
    pub fanout_direct: u32,
    pub fanout_total: u32,
    pub wasted_descendants: u32,
    pub start_ns: u64,
    pub dur_ns: u64,
    pub subtree_dur_ns: u64,
    pub worker_id: u32,
    pub failed: bool,
}

impl<A: Allocator + Clone> Clone for CausalRow<A> {
    fn clone(&self) -> Self {
        CausalRow {
            task_idx: self.task_idx,
            task_id: self.task_id,
            label: self.label.clone(),
            crate_name: self.crate_name.clone(),
            stage: self.stage,
            wave: self.wave,
            cause_kind: self.cause_kind,
            parent_idx: self.parent_idx,
            definer_label: self.definer_label.clone(),
            cell_kind: self.cell_kind.clone(),
            was_digest: self.was_digest,
            now_digest: self.now_digest,
            root_idx: self.root_idx,
            root_label: self.root_label.clone(),
            depth: self.depth,
            identical: self.identical,
            cells_moved: self.cells_moved,
            fanout_direct: self.fanout_direct,
            fanout_total: self.fanout_total,
            wasted_descendants: self.wasted_descendants,
            start_ns: self.start_ns,
            dur_ns: self.dur_ns,
            subtree_dur_ns: self.subtree_dur_ns,
            worker_id: self.worker_id,
            failed: self.failed,
        }
    }
}

impl<A: Allocator> PartialEq for CausalRow<A> {
    fn eq(&self, other: &Self) -> bool {
        self.task_idx == other.task_idx
            && self.task_id == other.task_id
            && self.label.as_str() == other.label.as_str()
            && self.crate_name.as_str() == other.crate_name.as_str()
            && self.stage == other.stage
            && self.wave == other.wave
            && self.cause_kind == other.cause_kind
            && self.parent_idx == other.parent_idx
            && self.definer_label.as_str() == other.definer_label.as_str()
            && self.cell_kind.as_str() == other.cell_kind.as_str()
            && self.was_digest == other.was_digest
            && self.now_digest == other.now_digest
            && self.root_idx == other.root_idx
            && self.root_label.as_str() == other.root_label.as_str()
            && self.depth == other.depth
            && self.identical == other.identical
            && self.cells_moved == other.cells_moved
            && self.fanout_direct == other.fanout_direct
            && self.fanout_total == other.fanout_total
            && self.wasted_descendants == other.wasted_descendants
            && self.start_ns == other.start_ns
            && self.dur_ns == other.dur_ns
            && self.subtree_dur_ns == other.subtree_dur_ns
            && self.worker_id == other.worker_id
            && self.failed == other.failed
    }
}

impl<A: Allocator> Eq for CausalRow<A> {}

impl<A: Allocator> fmt::Debug for CausalRow<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CausalRow")
            .field("task_idx", &self.task_idx)
            .field("task_id", &self.task_id)
            .field("label", &self.label.as_str())
            .field("crate_name", &self.crate_name.as_str())
            .field("stage", &self.stage)
            .field("wave", &self.wave)
            .field("cause_kind", &self.cause_kind)
            .field("parent_idx", &self.parent_idx)
            .field("definer_label", &self.definer_label.as_str())
            .field("cell_kind", &self.cell_kind.as_str())
            .field("was_digest", &self.was_digest)
            .field("now_digest", &self.now_digest)
            .field("root_idx", &self.root_idx)
            .field("root_label", &self.root_label.as_str())
            .field("depth", &self.depth)
            .field("identical", &self.identical)
            .field("cells_moved", &self.cells_moved)
            .field("fanout_direct", &self.fanout_direct)
            .field("fanout_total", &self.fanout_total)
            .field("wasted_descendants", &self.wasted_descendants)
            .field("start_ns", &self.start_ns)
            .field("dur_ns", &self.dur_ns)
            .field("subtree_dur_ns", &self.subtree_dur_ns)
            .field("worker_id", &self.worker_id)
            .field("failed", &self.failed)
            .finish()
    }
}

/// Early-cutoff efficiency breakdown for one pipeline stage.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StageCutoffStats {
    pub stage: StageKind,
    pub entered: u32,
    pub identical: u32,
    /// Percentage of entered tasks in this stage that produced an identical output (`0.0..=100.0`).
    pub cutoff_pct: f64,
    /// Total duration spent on tasks with `identical == true` in this stage.
    pub wasted_dur_ns: u64,
    /// Total duration spent on all entered tasks in this stage.
    pub total_dur_ns: u64,
}

/// Attribution summary for one causal root task (a node with `parent_idx == -1`).
pub struct RootAttribution<A: Allocator> {
    pub root_idx: u32,
    pub task_id: u64,
    pub label: String<A>,
    pub crate_name: String<A>,
    pub stage: StageKind,
    pub cause_kind: CauseKind,
    pub dur_ns: u64,
    pub subtree_dur_ns: u64,
    pub fanout_direct: u32,
    pub fanout_total: u32,
    pub wasted_descendants: u32,
    pub failed: bool,
}

impl<A: Allocator + Clone> Clone for RootAttribution<A> {
    fn clone(&self) -> Self {
        RootAttribution {
            root_idx: self.root_idx,
            task_id: self.task_id,
            label: self.label.clone(),
            crate_name: self.crate_name.clone(),
            stage: self.stage,
            cause_kind: self.cause_kind,
            dur_ns: self.dur_ns,
            subtree_dur_ns: self.subtree_dur_ns,
            fanout_direct: self.fanout_direct,
            fanout_total: self.fanout_total,
            wasted_descendants: self.wasted_descendants,
            failed: self.failed,
        }
    }
}

impl<A: Allocator> PartialEq for RootAttribution<A> {
    fn eq(&self, other: &Self) -> bool {
        self.root_idx == other.root_idx
            && self.task_id == other.task_id
            && self.label.as_str() == other.label.as_str()
            && self.crate_name.as_str() == other.crate_name.as_str()
            && self.stage == other.stage
            && self.cause_kind == other.cause_kind
            && self.dur_ns == other.dur_ns
            && self.subtree_dur_ns == other.subtree_dur_ns
            && self.fanout_direct == other.fanout_direct
            && self.fanout_total == other.fanout_total
            && self.wasted_descendants == other.wasted_descendants
            && self.failed == other.failed
    }
}

impl<A: Allocator> Eq for RootAttribution<A> {}

impl<A: Allocator> fmt::Debug for RootAttribution<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RootAttribution")
            .field("root_idx", &self.root_idx)
            .field("task_id", &self.task_id)
            .field("label", &self.label.as_str())
            .field("crate_name", &self.crate_name.as_str())
            .field("stage", &self.stage)
            .field("cause_kind", &self.cause_kind)
            .field("dur_ns", &self.dur_ns)
            .field("subtree_dur_ns", &self.subtree_dur_ns)
            .field("fanout_direct", &self.fanout_direct)
            .field("fanout_total", &self.fanout_total)
            .field("wasted_descendants", &self.wasted_descendants)
            .field("failed", &self.failed)
            .finish()
    }
}

/// A `(definer_label, cell_kind)` pair ranked by wasted (`identical == true`) work it triggered.
pub struct OverbroadCell<A: Allocator> {
    pub definer_label: String<A>,
    pub cell_kind: String<A>,
    pub triggered_total: u32,
    pub identical_triggers: u32,
    pub wasted_dur_ns: u64,
    pub total_dur_ns: u64,
    /// Percentage of triggered tasks that turned out identical (`0.0..=100.0`).
    pub waste_pct: f64,
}

impl<A: Allocator + Clone> Clone for OverbroadCell<A> {
    fn clone(&self) -> Self {
        OverbroadCell {
            definer_label: self.definer_label.clone(),
            cell_kind: self.cell_kind.clone(),
            triggered_total: self.triggered_total,
            identical_triggers: self.identical_triggers,
            wasted_dur_ns: self.wasted_dur_ns,
            total_dur_ns: self.total_dur_ns,
            waste_pct: self.waste_pct,
        }
    }
}

impl<A: Allocator> PartialEq for OverbroadCell<A> {
    fn eq(&self, other: &Self) -> bool {
        self.definer_label.as_str() == other.definer_label.as_str()
            && self.cell_kind.as_str() == other.cell_kind.as_str()
            && self.triggered_total == other.triggered_total
            && self.identical_triggers == other.identical_triggers
            && self.wasted_dur_ns == other.wasted_dur_ns
            && self.total_dur_ns == other.total_dur_ns
            && self.waste_pct.to_bits() == other.waste_pct.to_bits()
    }
}

impl<A: Allocator> fmt::Debug for OverbroadCell<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OverbroadCell")
            .field("definer_label", &self.definer_label.as_str())
            .field("cell_kind", &self.cell_kind.as_str())
            .field("triggered_total", &self.triggered_total)
            .field("identical_triggers", &self.identical_triggers)
            .field("wasted_dur_ns", &self.wasted_dur_ns)
            .field("total_dur_ns", &self.total_dur_ns)
            .field("waste_pct", &self.waste_pct)
            .finish()
    }
}

/// One hop along a root-to-task causal chain returned by [`crate::CausalGraph::shortest_path_to`].
pub struct CausalHop<A: Allocator> {
    pub task_idx: u32,
    pub task_id: u64,
    pub label: String<A>,
    pub crate_name: String<A>,
    pub stage: StageKind,
    pub cause_kind: CauseKind,
    pub definer_label: String<A>,
    pub cell_kind: String<A>,
    pub was_digest: u64,
    pub now_digest: u64,
    pub depth: u32,
    pub dur_ns: u64,
    pub identical: bool,
}

impl<A: Allocator + Clone> Clone for CausalHop<A> {
    fn clone(&self) -> Self {
        CausalHop {
            task_idx: self.task_idx,
            task_id: self.task_id,
            label: self.label.clone(),
            crate_name: self.crate_name.clone(),
            stage: self.stage,
            cause_kind: self.cause_kind,
            definer_label: self.definer_label.clone(),
            cell_kind: self.cell_kind.clone(),
            was_digest: self.was_digest,
            now_digest: self.now_digest,
            depth: self.depth,
            dur_ns: self.dur_ns,
            identical: self.identical,
        }
    }
}

impl<A: Allocator> PartialEq for CausalHop<A> {
    fn eq(&self, other: &Self) -> bool {
        self.task_idx == other.task_idx
            && self.task_id == other.task_id
            && self.label.as_str() == other.label.as_str()
            && self.crate_name.as_str() == other.crate_name.as_str()
            && self.stage == other.stage
            && self.cause_kind == other.cause_kind
            && self.definer_label.as_str() == other.definer_label.as_str()
            && self.cell_kind.as_str() == other.cell_kind.as_str()
            && self.was_digest == other.was_digest
            && self.now_digest == other.now_digest
            && self.depth == other.depth
            && self.dur_ns == other.dur_ns
            && self.identical == other.identical
    }
}

impl<A: Allocator> Eq for CausalHop<A> {}

impl<A: Allocator> fmt::Debug for CausalHop<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CausalHop")
            .field("task_idx", &self.task_idx)
            .field("task_id", &self.task_id)
            .field("label", &self.label.as_str())
            .field("crate_name", &self.crate_name.as_str())
            .field("stage", &self.stage)
            .field("cause_kind", &self.cause_kind)
            .field("definer_label", &self.definer_label.as_str())
            .field("cell_kind", &self.cell_kind.as_str())
            .field("was_digest", &self.was_digest)
            .field("now_digest", &self.now_digest)
            .field("depth", &self.depth)
            .field("dur_ns", &self.dur_ns)
            .field("identical", &self.identical)
            .finish()
    }
}

/// Request-level metadata stored alongside a causal graph in Parquet footer key-value pairs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CausalMeta {
    pub schema: &'static str,
    pub request_gen: u64,
    pub wall_ns: u64,
    pub total_tasks: u32,
    pub certified: bool,
}

impl CausalMeta {
    /// Creates metadata stamped with [`CAUSAL_SCHEMA`] (`"causal.v1"`).
    pub const fn new(request_gen: u64, wall_ns: u64, total_tasks: u32, certified: bool) -> Self {
        CausalMeta {
            schema: CAUSAL_SCHEMA,
            request_gen,
            wall_ns,
            total_tasks,
            certified,
        }
    }
}
