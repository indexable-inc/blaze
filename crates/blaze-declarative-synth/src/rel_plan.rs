//! Declarative `Table<T>` Relational Query & Physical-Plan Synthesizer (`src/rel_plan.rs`).
//!
//! Translates pure declarative relational specifications (`Scan`, `Filter`, `Project`,
//! `HashJoin`, `SortBy`, `GroupAggregate`, `Limit`) plus table statistics and `SpecProp`
//! invariants (`IsSorted`, `Associative`) into optimal physical execution plans
//! (`BinarySearchPointLookup`, `HashJoinBuildProbe`, `MergeJoinSorted`,
//! `SimdColumnarScanSoa`, `ParallelTreeReduce`, `TopKHeap`) using deterministic
//! integer hardware-cost modeling.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts.

use blaze_blake3::Hasher;

use crate::decl::{
    AssocOp, CapacityExceeded, FixedVec, SpecProp, SynthObjective, TargetChip, hash_spec_prop,
};

/// Maximum tables registered in a [`RelQuery`] catalog.
pub const MAX_TABLES: usize = 8;

/// Maximum columns per [`TableDescriptor`].
pub const MAX_COLUMNS: usize = 16;

/// Maximum relational operator nodes in a [`RelQuery`].
pub const MAX_REL_NODES: usize = 16;

/// Maximum alternative physical plans ranked in a [`SynthesizedRelPlan`].
pub const MAX_PLAN_CANDIDATES: usize = 8;

/// Maximum [`SpecProp`] invariants attached to a [`RelQuery`].
pub const MAX_QUERY_INVARIANTS: usize = 8;

/// Index of a [`RelOp`] inside [`RelQuery::nodes`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelNodeId(pub u16);

/// Schema metadata for one column of a declarative `Table<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ColumnSchema {
    pub id: u16,
    pub name: &'static str,
    pub width_bytes: u16,
    pub is_key: bool,
    pub is_nullable: bool,
}

impl ColumnSchema {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn empty() -> Self {
        Self { id: 0, name: "", width_bytes: 8, is_key: false, is_nullable: false }
    }

    /// Constructs a non-nullable column descriptor.
    #[inline]
    pub const fn new(id: u16, name: &'static str, width_bytes: u16, is_key: bool) -> Self {
        Self { id, name, width_bytes, is_key, is_nullable: false }
    }
}

/// Cardinality, layout, and invariant statistics for one declarative `Table<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TableStats {
    pub table_name: &'static str,
    pub row_count: u64,
    pub key_unique: bool,
    pub is_sorted_on_key: bool,
    pub sorted_column_id: Option<u16>,
    pub row_width_bytes: u16,
    pub key_width_bytes: u16,
    pub soa_aligned: bool,
    /// Estimated filter selectivity in basis points (`10_000` = 100%, `1` = 0.01%).
    pub selectivity_bps: u16,
}

impl TableStats {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn empty() -> Self {
        Self {
            table_name: "",
            row_count: 0,
            key_unique: false,
            is_sorted_on_key: false,
            sorted_column_id: None,
            row_width_bytes: 8,
            key_width_bytes: 8,
            soa_aligned: true,
            selectivity_bps: 1_000,
        }
    }
}

/// Complete descriptor of a `Table<T>` in the relational query catalog.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TableDescriptor {
    pub id: u32,
    pub stats: TableStats,
    pub columns: FixedVec<ColumnSchema, MAX_COLUMNS>,
}

impl TableDescriptor {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn empty() -> Self {
        Self {
            id: 0,
            stats: TableStats::empty(),
            columns: FixedVec::new(ColumnSchema::empty()),
        }
    }

    /// Creates a new table descriptor with the given ID and statistics.
    #[inline]
    pub const fn new(id: u32, stats: TableStats) -> Self {
        Self { id, stats, columns: FixedVec::new(ColumnSchema::empty()) }
    }

    /// Registers a column on the table.
    pub fn add_column(&mut self, col: ColumnSchema) -> Result<(), RelPlanError> {
        self.columns.push(col).map_err(RelPlanError::Capacity)
    }

    /// Returns width in bytes for `col_id`, falling back to `key_width_bytes`.
    pub fn column_width(&self, col_id: u16) -> u16 {
        for col in self.columns.iter() {
            if col.id == col_id {
                return col.width_bytes.max(1);
            }
        }
        self.stats.key_width_bytes.max(1)
    }
}

/// Predicate shape on a declarative [`RelOp::Filter`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FilterPred {
    /// Exact equality match (`col == key`).
    Eq,
    /// Point lookup by primary/index key.
    PointLookupKey,
    /// Less-than range predicate.
    Lt,
    /// Less-than-or-equal range predicate.
    Le,
    /// Greater-than range predicate.
    Gt,
    /// Greater-than-or-equal range predicate.
    Ge,
    /// Closed interval predicate (`lo <= col <= hi`).
    Between,
}

impl FilterPred {
    /// True if this predicate tests equality against a single key value.
    #[inline]
    pub const fn is_point_equality(self) -> bool {
        matches!(self, Self::Eq | Self::PointLookupKey)
    }
}

/// Pure declarative relational algebra operator over `Table<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RelOp {
    Scan { table_id: u32 },
    Filter { input: RelNodeId, column_id: u16, pred: FilterPred },
    Project { input: RelNodeId, column_mask: u32, output_width_bytes: u16 },
    HashJoin { left: RelNodeId, right: RelNodeId, left_key_col: u16, right_key_col: u16 },
    SortBy { input: RelNodeId, key_col: u16, ascending: bool },
    GroupAggregate {
        input: RelNodeId,
        group_col: Option<u16>,
        agg_col: u16,
        op: AssocOp,
        is_associative: bool,
    },
    Limit { input: RelNodeId, k: u64 },
}

impl RelOp {
    /// Empty sentinel for zero-allocation stack storage.
    #[inline]
    pub const fn sentinel() -> Self {
        Self::Scan { table_id: 0 }
    }
}

/// Declarative relational query DAG paired with table statistics and `SpecProp` invariants.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelQuery {
    pub tables: FixedVec<TableDescriptor, MAX_TABLES>,
    pub nodes: FixedVec<RelOp, MAX_REL_NODES>,
    pub root: Option<RelNodeId>,
    pub invariants: FixedVec<SpecProp, MAX_QUERY_INVARIANTS>,
}

impl Default for RelQuery {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl RelQuery {
    /// Creates an empty relational query.
    #[inline]
    pub const fn new() -> Self {
        Self {
            tables: FixedVec::new(TableDescriptor::empty()),
            nodes: FixedVec::new(RelOp::sentinel()),
            root: None,
            invariants: FixedVec::new(SpecProp::sentinel()),
        }
    }

    /// Registers a table descriptor in the catalog.
    pub fn add_table(&mut self, table: &TableDescriptor) -> Result<(), RelPlanError> {
        self.tables.push(*table).map_err(RelPlanError::Capacity)
    }

    /// Appends a relational operator node and returns its [`RelNodeId`].
    pub fn add_op(&mut self, op: RelOp) -> Result<RelNodeId, RelPlanError> {
        let idx = self.nodes.len();
        self.nodes.push(op).map_err(RelPlanError::Capacity)?;
        let id = u16::try_from(idx)
            .map_err(|_| RelPlanError::Capacity(CapacityExceeded { capacity: MAX_REL_NODES }))?;
        Ok(RelNodeId(id))
    }

    /// Sets the root operator of the query.
    #[inline]
    pub fn set_root(&mut self, root: RelNodeId) {
        self.root = Some(root);
    }

    /// Attaches a declarative [`SpecProp`] invariant (e.g., `IsSorted` or `Associative`).
    pub fn add_invariant(&mut self, prop: SpecProp) -> Result<(), RelPlanError> {
        self.invariants.push(prop).map_err(RelPlanError::Capacity)
    }

    /// Looks up a table descriptor by `table_id`.
    pub fn table(&self, table_id: u32) -> Option<&TableDescriptor> {
        self.tables.iter().find(|t| t.id == table_id)
    }

    /// Looks up a relational operator node by [`RelNodeId`].
    pub fn node(&self, id: RelNodeId) -> Option<&RelOp> {
        self.nodes.get(usize::from(id.0))
    }

    /// True if any attached invariant declares `SpecProp::IsSorted`.
    pub fn has_sorted_spec_invariant(&self) -> bool {
        self.invariants.iter().any(|p| matches!(p, SpecProp::IsSorted { .. }))
    }

    /// True if any attached invariant declares `SpecProp::Associative` for `op`.
    pub fn has_associative_spec_invariant(&self, op: AssocOp) -> bool {
        self.invariants
            .iter()
            .any(|p| matches!(p, SpecProp::Associative { op: declared, .. } if *declared == op))
    }
}

/// Synthesized physical execution plan over `Table<T>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PhysicalPlan {
    /// `O(log N)` binary search point lookup exploiting `IsSorted`.
    BinarySearchPointLookup { table_id: u32, key_col: u16, max_probes: u32 },
    /// Build hash table on smaller relation and probe from larger relation.
    HashJoinBuildProbe {
        build_table_id: u32,
        probe_table_id: u32,
        build_rows: u64,
        probe_rows: u64,
        ht_bytes: u64,
    },
    /// Zero-allocation streaming merge join when both inputs are sorted on join keys.
    MergeJoinSorted { left_table_id: u32, right_table_id: u32, total_rows: u64 },
    /// Vectorized SIMD scan over Structure-of-Arrays (SoA) columns.
    SimdColumnarScanSoa {
        table_id: u32,
        simd_width_lanes: u16,
        columns_touched: u16,
        prefetch_stride_lines: u16,
    },
    /// Multi-core + SIMD parallel associative tree reduction exploiting `Associative`.
    ParallelTreeReduce {
        table_id: u32,
        input_rows: u64,
        op: AssocOp,
        worker_lanes: u16,
        tree_depth: u32,
    },
    /// Bounded `O(N log K)` top-K heap replacing full `O(N log N)` sort before `Limit(K)`.
    TopKHeap { table_id: u32, input_rows: u64, k: u64, ascending: bool },
}

impl PhysicalPlan {
    /// Stable discriminant tag for content-addressed IR hashing.
    pub const fn tag(&self) -> u8 {
        match self {
            Self::BinarySearchPointLookup { .. } => 1,
            Self::HashJoinBuildProbe { .. } => 2,
            Self::MergeJoinSorted { .. } => 3,
            Self::SimdColumnarScanSoa { .. } => 4,
            Self::ParallelTreeReduce { .. } => 5,
            Self::TopKHeap { .. } => 6,
        }
    }

    /// Canonical plan name for Lean obligations and diagnostics.
    pub const fn name(&self) -> &'static str {
        match self {
            Self::BinarySearchPointLookup { .. } => "BinarySearchPointLookup",
            Self::HashJoinBuildProbe { .. } => "HashJoinBuildProbe",
            Self::MergeJoinSorted { .. } => "MergeJoinSorted",
            Self::SimdColumnarScanSoa { .. } => "SimdColumnarScanSoa",
            Self::ParallelTreeReduce { .. } => "ParallelTreeReduce",
            Self::TopKHeap { .. } => "TopKHeap",
        }
    }
}

/// Deterministic analytical silicon cost estimate for a [`PhysicalPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlanCost {
    pub estimated_cycles: u64,
    pub cache_lines_touched: u64,
    pub branch_mispredict_cycles: u64,
    /// SIMD utilization in basis points (`0..=10_000`).
    pub simd_utilization_bps: u16,
    pub memory_bytes_footprint: u64,
}

impl PlanCost {
    /// Zero sentinel cost.
    #[inline]
    pub const fn zero() -> Self {
        Self {
            estimated_cycles: 0,
            cache_lines_touched: 0,
            branch_mispredict_cycles: 0,
            simd_utilization_bps: 0,
            memory_bytes_footprint: 0,
        }
    }

    /// Computes a single comparable objective score (lower is better).
    pub fn score(&self, objective: SynthObjective) -> u64 {
        match objective {
            SynthObjective::Latency => {
                self.estimated_cycles.saturating_add(self.branch_mispredict_cycles)
            }
            SynthObjective::Throughput => {
                // Penalize low SIMD utilization while prioritizing cycle count.
                let unused_simd = 10_000u64.saturating_sub(u64::from(self.simd_utilization_bps));
                self.estimated_cycles.saturating_add(unused_simd / 100)
            }
            SynthObjective::CodeSize => self
                .memory_bytes_footprint
                .saturating_div(64)
                .saturating_add(self.estimated_cycles),
            SynthObjective::Energy => self
                .cache_lines_touched
                .saturating_mul(8)
                .saturating_add(self.estimated_cycles)
                .saturating_add(self.memory_bytes_footprint.saturating_div(256)),
            SynthObjective::Balanced => self
                .estimated_cycles
                .saturating_add(self.cache_lines_touched.saturating_mul(2))
                .saturating_add(self.branch_mispredict_cycles)
                .saturating_add(self.memory_bytes_footprint.saturating_div(1024)),
        }
    }
}

/// One candidate physical plan paired with its analytical cost and objective score.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EvaluatedPlan {
    pub plan: PhysicalPlan,
    pub cost: PlanCost,
    pub score: u64,
}

impl EvaluatedPlan {
    /// Empty sentinel for zero-allocation stack arrays.
    #[inline]
    pub const fn sentinel() -> Self {
        Self {
            plan: PhysicalPlan::SimdColumnarScanSoa {
                table_id: 0,
                simd_width_lanes: 1,
                columns_touched: 1,
                prefetch_stride_lines: 1,
            },
            cost: PlanCost::zero(),
            score: u64::MAX,
        }
    }
}

/// Result of [`RelPlanner::synthesize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthesizedRelPlan {
    pub chosen: PhysicalPlan,
    pub chosen_cost: PlanCost,
    pub chosen_score: u64,
    pub alternatives: FixedVec<EvaluatedPlan, MAX_PLAN_CANDIDATES>,
    pub used_sorted_invariant: bool,
    pub used_associative_invariant: bool,
}

/// Errors returned during relational physical-plan synthesis.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RelPlanError {
    MissingRoot,
    InvalidNodeRef { id: RelNodeId },
    UnknownTable { table_id: u32 },
    CycleOrDepthExceeded,
    NoViablePlan,
    Capacity(CapacityExceeded),
}

/// Exact integer `ceil(log2(n))` with zero floating-point arithmetic.
#[inline]
pub const fn ceil_log2_u64(n: u64) -> u32 {
    if n <= 1 {
        return 0;
    }
    match (n - 1).checked_ilog2() {
        Some(lg) => lg + 1,
        None => 0,
    }
}

#[derive(Clone, Copy)]
struct ResolvedInput<'a> {
    table: &'a TableDescriptor,
    effective_rows: u64,
    touched_cols: u16,
    touched_width_bytes: u16,
    sorted_col: Option<u16>,
    sorted_asc: bool,
}

fn resolve_input(
    query: &RelQuery,
    id: RelNodeId,
    depth: u8,
) -> Result<ResolvedInput<'_>, RelPlanError> {
    if depth > 16 {
        return Err(RelPlanError::CycleOrDepthExceeded);
    }
    let op = query.node(id).ok_or(RelPlanError::InvalidNodeRef { id })?;
    match *op {
        RelOp::Scan { table_id } => {
            let table = query.table(table_id).ok_or(RelPlanError::UnknownTable { table_id })?;
            let cols = u16::try_from(table.columns.len().max(1)).unwrap_or(1);
            let sorted_col = if table.stats.is_sorted_on_key || query.has_sorted_spec_invariant() {
                table.stats.sorted_column_id.or(Some(0))
            } else {
                None
            };
            Ok(ResolvedInput {
                table,
                effective_rows: table.stats.row_count,
                touched_cols: cols,
                touched_width_bytes: table.stats.row_width_bytes.max(1),
                sorted_col,
                sorted_asc: true,
            })
        }
        RelOp::Project { input, column_mask, output_width_bytes } => {
            let mut inner = resolve_input(query, input, depth + 1)?;
            let masked_cols = u16::try_from(column_mask.count_ones().max(1)).unwrap_or(1);
            inner.touched_cols = masked_cols;
            inner.touched_width_bytes = output_width_bytes.max(1);
            Ok(inner)
        }
        RelOp::Filter { input, column_id, pred } => {
            let mut inner = resolve_input(query, input, depth + 1)?;
            inner.touched_cols = 1;
            inner.touched_width_bytes = inner.table.column_width(column_id);
            if pred.is_point_equality() && inner.table.stats.key_unique {
                inner.effective_rows = 1;
            } else {
                let bps = u64::from(inner.table.stats.selectivity_bps.clamp(1, 10_000));
                inner.effective_rows =
                    inner.effective_rows.saturating_mul(bps).div_ceil(10_000).max(1);
            }
            Ok(inner)
        }
        RelOp::SortBy { input, key_col, ascending } => {
            let mut inner = resolve_input(query, input, depth + 1)?;
            inner.sorted_col = Some(key_col);
            inner.sorted_asc = ascending;
            Ok(inner)
        }
        RelOp::Limit { input, k } => {
            let mut inner = resolve_input(query, input, depth + 1)?;
            inner.effective_rows = inner.effective_rows.min(k);
            Ok(inner)
        }
        RelOp::HashJoin { left, .. } | RelOp::GroupAggregate { input: left, .. } => {
            resolve_input(query, left, depth + 1)
        }
    }
}

fn cost_binary_search(rows: u64, chip: TargetChip) -> (u32, PlanCost) {
    let probes = if rows == 0 { 0 } else { u64::BITS - rows.leading_zeros() };
    let probes_u64 = u64::from(probes);
    // Branchless binary search (CMOV/CSEL) eliminates branch misprediction stalls on hot levels.
    let estimated_cycles = probes_u64.saturating_mul(14).saturating_add(12);
    let cost = PlanCost {
        estimated_cycles,
        cache_lines_touched: probes_u64,
        branch_mispredict_cycles: chip.branch_mispredict_cycles() / 2,
        simd_utilization_bps: 1_500,
        memory_bytes_footprint: 0,
    };
    (probes, cost)
}

fn cost_simd_soa_scan(
    rows: u64,
    touched_width_bytes: u16,
    soa_aligned: bool,
    chip: TargetChip,
) -> PlanCost {
    let lanes = u64::from(chip.simd_lanes_i64().max(1));
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let bytes = rows.saturating_mul(u64::from(touched_width_bytes.max(1)));
    let cache_lines = bytes.div_ceil(line_bytes).max(1);
    let simd_iters = rows.div_ceil(lanes).max(1);
    let align_penalty = if soa_aligned { 2u64 } else { 5u64 };
    let estimated_cycles =
        simd_iters.saturating_mul(align_penalty).saturating_add(cache_lines.saturating_mul(3));
    PlanCost {
        estimated_cycles,
        cache_lines_touched: cache_lines,
        branch_mispredict_cycles: 4,
        simd_utilization_bps: if soa_aligned { 9_200 } else { 6_400 },
        memory_bytes_footprint: 0,
    }
}

fn cost_parallel_tree_reduce(
    rows: u64,
    width_bytes: u16,
    chip: TargetChip,
) -> (u16, u32, PlanCost) {
    let simd = u64::from(chip.simd_lanes_i64().max(1));
    let cores = u64::from(chip.parallel_cores().max(1));
    let max_lanes = cores.saturating_mul(simd).min(rows.max(1));
    let worker_lanes = u16::try_from(max_lanes.min(u64::from(u16::MAX))).unwrap_or(u16::MAX).max(1);
    let tree_depth = ceil_log2_u64(u64::from(worker_lanes).max(2));
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let bytes = rows.saturating_mul(u64::from(width_bytes.max(1)));
    let cache_lines = bytes.div_ceil(line_bytes).max(1);
    let per_lane_iters = rows.div_ceil(u64::from(worker_lanes)).max(1);
    let parallel_lines = cache_lines.div_ceil(cores).max(1);
    let estimated_cycles = per_lane_iters
        .saturating_mul(2)
        .saturating_add(u64::from(tree_depth).saturating_mul(14))
        .saturating_add(parallel_lines.saturating_mul(2));
    let cost = PlanCost {
        estimated_cycles,
        cache_lines_touched: cache_lines,
        branch_mispredict_cycles: 0,
        simd_utilization_bps: 9_600,
        memory_bytes_footprint: u64::from(worker_lanes).saturating_mul(16),
    };
    (worker_lanes, tree_depth, cost)
}

fn cost_sequential_fold(rows: u64, width_bytes: u16, chip: TargetChip) -> PlanCost {
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let bytes = rows.saturating_mul(u64::from(width_bytes.max(1)));
    let cache_lines = bytes.div_ceil(line_bytes).max(1);
    // Serial dependency chain cannot be parallelized across SIMD lanes or cores.
    let estimated_cycles = rows.saturating_mul(4).saturating_add(cache_lines.saturating_mul(3));
    PlanCost {
        estimated_cycles,
        cache_lines_touched: cache_lines,
        branch_mispredict_cycles: 4,
        simd_utilization_bps: 1_000,
        memory_bytes_footprint: 0,
    }
}

fn cost_hash_join(
    build_rows: u64,
    probe_rows: u64,
    key_width: u16,
    chip: TargetChip,
) -> (u64, PlanCost) {
    let entry_bytes = u64::from(key_width.max(8)).saturating_add(16);
    let ht_bytes = build_rows.saturating_mul(entry_bytes).saturating_mul(2);
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let build_lines = ht_bytes.div_ceil(line_bytes);
    let probe_lines = probe_rows.saturating_mul(u64::from(key_width.max(8))).div_ceil(line_bytes);
    let estimated_cycles = build_rows
        .saturating_mul(16)
        .saturating_add(probe_rows.saturating_mul(14))
        .saturating_add(build_lines.saturating_mul(4));
    let cost = PlanCost {
        estimated_cycles,
        cache_lines_touched: build_lines.saturating_add(probe_lines),
        branch_mispredict_cycles: chip.branch_mispredict_cycles().saturating_mul(8),
        simd_utilization_bps: 4_000,
        memory_bytes_footprint: ht_bytes,
    };
    (ht_bytes, cost)
}

fn cost_merge_join(left_rows: u64, right_rows: u64, key_width: u16, chip: TargetChip) -> PlanCost {
    let total_rows = left_rows.saturating_add(right_rows);
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let cache_lines = total_rows.saturating_mul(u64::from(key_width.max(8))).div_ceil(line_bytes);
    let estimated_cycles =
        total_rows.saturating_mul(5).saturating_add(cache_lines.saturating_mul(2));
    PlanCost {
        estimated_cycles,
        cache_lines_touched: cache_lines,
        branch_mispredict_cycles: chip.branch_mispredict_cycles().saturating_mul(2),
        simd_utilization_bps: 5_500,
        memory_bytes_footprint: 0,
    }
}

fn cost_top_k_heap(rows: u64, k: u64, row_width: u16, chip: TargetChip) -> PlanCost {
    let log_k = u64::from(ceil_log2_u64(k.max(2)));
    let line_bytes = u64::from(chip.cache_line_bytes().max(64));
    let cache_lines = rows.saturating_mul(u64::from(row_width.max(8))).div_ceil(line_bytes);
    let heap_bytes = k.saturating_mul(u64::from(row_width.max(8)));
    let estimated_cycles = rows
        .saturating_mul(3)
        .saturating_add(k.saturating_mul(log_k).saturating_mul(8))
        .saturating_add(cache_lines.saturating_mul(2));
    PlanCost {
        estimated_cycles,
        cache_lines_touched: cache_lines,
        branch_mispredict_cycles: chip.branch_mispredict_cycles().saturating_mul(2),
        simd_utilization_bps: 3_500,
        memory_bytes_footprint: heap_bytes,
    }
}

/// Declarative `Table<T>` physical-plan synthesizer.
#[derive(Clone, Copy, Default, Debug)]
pub struct RelPlanner;

impl RelPlanner {
    /// Synthesizes the lowest-cost [`PhysicalPlan`] for `query` on `chip` under `objective`.
    pub fn synthesize(
        query: &RelQuery,
        chip: TargetChip,
        objective: SynthObjective,
    ) -> Result<SynthesizedRelPlan, RelPlanError> {
        let root_id = query.root.ok_or(RelPlanError::MissingRoot)?;
        let root_op = query.node(root_id).ok_or(RelPlanError::InvalidNodeRef { id: root_id })?;

        let mut candidates = FixedVec::new(EvaluatedPlan::sentinel());
        let mut used_sorted = false;
        let mut used_assoc = false;

        match *root_op {
            RelOp::Filter { input, column_id, pred } => {
                let resolved = resolve_input(query, input, 0)?;
                let col_width = resolved.table.column_width(column_id);

                // Candidate A: Vectorized SIMD SoA columnar scan (always valid).
                let scan_cost = cost_simd_soa_scan(
                    resolved.effective_rows,
                    col_width,
                    resolved.table.stats.soa_aligned,
                    chip,
                );
                let scan_plan = PhysicalPlan::SimdColumnarScanSoa {
                    table_id: resolved.table.id,
                    simd_width_lanes: chip.simd_lanes_i64(),
                    columns_touched: 1,
                    prefetch_stride_lines: 4,
                };
                candidates
                    .push(EvaluatedPlan {
                        plan: scan_plan,
                        cost: scan_cost,
                        score: scan_cost.score(objective),
                    })
                    .map_err(RelPlanError::Capacity)?;

                // Candidate B: O(log N) binary search point lookup whenever IsSorted applies on a
                // unique key or explicit PointLookupKey predicate.
                let is_sorted_match = resolved.sorted_col == Some(column_id)
                    || (resolved.table.stats.is_sorted_on_key
                        && resolved.table.stats.sorted_column_id.is_none())
                    || query.has_sorted_spec_invariant();
                let unique_point_ok =
                    resolved.table.stats.key_unique || matches!(pred, FilterPred::PointLookupKey);
                if pred.is_point_equality() && is_sorted_match && unique_point_ok {
                    let (max_probes, bs_cost) = cost_binary_search(resolved.effective_rows, chip);
                    let bs_plan = PhysicalPlan::BinarySearchPointLookup {
                        table_id: resolved.table.id,
                        key_col: column_id,
                        max_probes,
                    };
                    candidates
                        .push(EvaluatedPlan {
                            plan: bs_plan,
                            cost: bs_cost,
                            score: bs_cost.score(objective),
                        })
                        .map_err(RelPlanError::Capacity)?;
                }
            }
            RelOp::HashJoin { left, right, left_key_col, right_key_col } => {
                let l = resolve_input(query, left, 0)?;
                let r = resolve_input(query, right, 0)?;
                let key_width =
                    l.table.column_width(left_key_col).max(r.table.column_width(right_key_col));
                let (build, probe) =
                    if l.effective_rows <= r.effective_rows { (l, r) } else { (r, l) };

                let (ht_bytes, hj_cost) =
                    cost_hash_join(build.effective_rows, probe.effective_rows, key_width, chip);
                let hj_plan = PhysicalPlan::HashJoinBuildProbe {
                    build_table_id: build.table.id,
                    probe_table_id: probe.table.id,
                    build_rows: build.effective_rows,
                    probe_rows: probe.effective_rows,
                    ht_bytes,
                };
                candidates
                    .push(EvaluatedPlan {
                        plan: hj_plan,
                        cost: hj_cost,
                        score: hj_cost.score(objective),
                    })
                    .map_err(RelPlanError::Capacity)?;

                let left_sorted = l.sorted_col == Some(left_key_col);
                let right_sorted = r.sorted_col == Some(right_key_col);
                if left_sorted && right_sorted && l.sorted_asc == r.sorted_asc {
                    let mj_cost =
                        cost_merge_join(l.effective_rows, r.effective_rows, key_width, chip);
                    let mj_plan = PhysicalPlan::MergeJoinSorted {
                        left_table_id: l.table.id,
                        right_table_id: r.table.id,
                        total_rows: l.effective_rows.saturating_add(r.effective_rows),
                    };
                    candidates
                        .push(EvaluatedPlan {
                            plan: mj_plan,
                            cost: mj_cost,
                            score: mj_cost.score(objective),
                        })
                        .map_err(RelPlanError::Capacity)?;
                }
            }
            RelOp::GroupAggregate { input, group_col, agg_col, op, is_associative } => {
                let resolved = resolve_input(query, input, 0)?;
                let col_width = resolved.table.column_width(agg_col);

                // Candidate A: Sequential scan-fold baseline.
                let seq_cost = cost_sequential_fold(resolved.effective_rows, col_width, chip);
                let seq_plan = PhysicalPlan::SimdColumnarScanSoa {
                    table_id: resolved.table.id,
                    simd_width_lanes: 1,
                    columns_touched: 1,
                    prefetch_stride_lines: 2,
                };
                candidates
                    .push(EvaluatedPlan {
                        plan: seq_plan,
                        cost: seq_cost,
                        score: seq_cost.score(objective),
                    })
                    .map_err(RelPlanError::Capacity)?;

                // Candidate B: Parallel associative tree reduction when ungrouped & Associative holds.
                let assoc_ok =
                    group_col.is_none() && (is_associative || query.has_associative_spec_invariant(op));
                if assoc_ok {
                    let (worker_lanes, tree_depth, par_cost) =
                        cost_parallel_tree_reduce(resolved.effective_rows, col_width, chip);
                    let par_plan = PhysicalPlan::ParallelTreeReduce {
                        table_id: resolved.table.id,
                        input_rows: resolved.effective_rows,
                        op,
                        worker_lanes,
                        tree_depth,
                    };
                    candidates
                        .push(EvaluatedPlan {
                            plan: par_plan,
                            cost: par_cost,
                            score: par_cost.score(objective),
                        })
                        .map_err(RelPlanError::Capacity)?;
                }
            }
            RelOp::Limit { input, k } => {
                let child = query.node(input).ok_or(RelPlanError::InvalidNodeRef { id: input })?;
                if let RelOp::SortBy { input: sort_in, ascending, .. } = *child {
                    let resolved = resolve_input(query, sort_in, 0)?;
                    let heap_cost = cost_top_k_heap(
                        resolved.effective_rows,
                        k.max(1),
                        resolved.table.stats.row_width_bytes,
                        chip,
                    );
                    let heap_plan = PhysicalPlan::TopKHeap {
                        table_id: resolved.table.id,
                        input_rows: resolved.effective_rows,
                        k,
                        ascending,
                    };
                    candidates
                        .push(EvaluatedPlan {
                            plan: heap_plan,
                            cost: heap_cost,
                            score: heap_cost.score(objective),
                        })
                        .map_err(RelPlanError::Capacity)?;
                } else {
                    let resolved = resolve_input(query, input, 0)?;
                    let scan_cost = cost_simd_soa_scan(
                        resolved.effective_rows.min(k),
                        resolved.touched_width_bytes,
                        resolved.table.stats.soa_aligned,
                        chip,
                    );
                    let scan_plan = PhysicalPlan::SimdColumnarScanSoa {
                        table_id: resolved.table.id,
                        simd_width_lanes: chip.simd_lanes_i64(),
                        columns_touched: resolved.touched_cols,
                        prefetch_stride_lines: 2,
                    };
                    candidates
                        .push(EvaluatedPlan {
                            plan: scan_plan,
                            cost: scan_cost,
                            score: scan_cost.score(objective),
                        })
                        .map_err(RelPlanError::Capacity)?;
                }
            }
            RelOp::Scan { .. } | RelOp::Project { .. } | RelOp::SortBy { .. } => {
                let resolved = resolve_input(query, root_id, 0)?;
                let scan_cost = cost_simd_soa_scan(
                    resolved.effective_rows,
                    resolved.touched_width_bytes,
                    resolved.table.stats.soa_aligned,
                    chip,
                );
                let scan_plan = PhysicalPlan::SimdColumnarScanSoa {
                    table_id: resolved.table.id,
                    simd_width_lanes: chip.simd_lanes_i64(),
                    columns_touched: resolved.touched_cols,
                    prefetch_stride_lines: 4,
                };
                candidates
                    .push(EvaluatedPlan {
                        plan: scan_plan,
                        cost: scan_cost,
                        score: scan_cost.score(objective),
                    })
                    .map_err(RelPlanError::Capacity)?;
            }
        }

        let mut best: Option<EvaluatedPlan> = None;
        for cand in candidates.iter() {
            let is_better = match best {
                None => true,
                Some(current) => cand.score < current.score,
            };
            if is_better {
                best = Some(*cand);
            }
        }

        let chosen = best.ok_or(RelPlanError::NoViablePlan)?;
        match chosen.plan {
            PhysicalPlan::BinarySearchPointLookup { .. }
            | PhysicalPlan::MergeJoinSorted { .. } => {
                used_sorted = true;
            }
            PhysicalPlan::ParallelTreeReduce { .. } => {
                used_assoc = true;
            }
            PhysicalPlan::HashJoinBuildProbe { .. }
            | PhysicalPlan::SimdColumnarScanSoa { .. }
            | PhysicalPlan::TopKHeap { .. } => {}
        }

        Ok(SynthesizedRelPlan {
            chosen: chosen.plan,
            chosen_cost: chosen.cost,
            chosen_score: chosen.score,
            alternatives: candidates,
            used_sorted_invariant: used_sorted,
            used_associative_invariant: used_assoc,
        })
    }
}

/// Feeds the complete canonical representation of a [`PhysicalPlan`] into `h`.
pub fn hash_physical_plan_canonical(h: &mut Hasher, plan: &PhysicalPlan) {
    h.update(&[plan.tag()]);
    match *plan {
        PhysicalPlan::BinarySearchPointLookup { table_id, key_col, max_probes } => {
            h.update(&table_id.to_le_bytes());
            h.update(&key_col.to_le_bytes());
            h.update(&max_probes.to_le_bytes());
        }
        PhysicalPlan::HashJoinBuildProbe {
            build_table_id,
            probe_table_id,
            build_rows,
            probe_rows,
            ht_bytes,
        } => {
            h.update(&build_table_id.to_le_bytes());
            h.update(&probe_table_id.to_le_bytes());
            h.update(&build_rows.to_le_bytes());
            h.update(&probe_rows.to_le_bytes());
            h.update(&ht_bytes.to_le_bytes());
        }
        PhysicalPlan::MergeJoinSorted { left_table_id, right_table_id, total_rows } => {
            h.update(&left_table_id.to_le_bytes());
            h.update(&right_table_id.to_le_bytes());
            h.update(&total_rows.to_le_bytes());
        }
        PhysicalPlan::SimdColumnarScanSoa {
            table_id,
            simd_width_lanes,
            columns_touched,
            prefetch_stride_lines,
        } => {
            h.update(&table_id.to_le_bytes());
            h.update(&simd_width_lanes.to_le_bytes());
            h.update(&columns_touched.to_le_bytes());
            h.update(&prefetch_stride_lines.to_le_bytes());
        }
        PhysicalPlan::ParallelTreeReduce { table_id, input_rows, op, worker_lanes, tree_depth } => {
            h.update(&table_id.to_le_bytes());
            h.update(&input_rows.to_le_bytes());
            h.update(&[op.tag()]);
            h.update(&worker_lanes.to_le_bytes());
            h.update(&tree_depth.to_le_bytes());
        }
        PhysicalPlan::TopKHeap { table_id, input_rows, k, ascending } => {
            h.update(&table_id.to_le_bytes());
            h.update(&input_rows.to_le_bytes());
            h.update(&k.to_le_bytes());
            h.update(&[u8::from(ascending)]);
        }
    }
}

/// Feeds the complete canonical representation of a [`RelQuery`] into `h`.
pub fn hash_rel_query_canonical(h: &mut Hasher, query: &RelQuery) {
    let tbl_len = u64::try_from(query.tables.len()).unwrap_or(u64::MAX);
    h.update(&tbl_len.to_le_bytes());
    for t in query.tables.iter() {
        h.update(&t.id.to_le_bytes());
        h.update(&t.stats.row_count.to_le_bytes());
        h.update(&[
            u8::from(t.stats.key_unique),
            u8::from(t.stats.is_sorted_on_key),
            u8::from(t.stats.soa_aligned),
        ]);
        match t.stats.sorted_column_id {
            Some(c) => {
                h.update(&[1u8]);
                h.update(&c.to_le_bytes());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.update(&t.stats.row_width_bytes.to_le_bytes());
        h.update(&t.stats.key_width_bytes.to_le_bytes());
        h.update(&t.stats.selectivity_bps.to_le_bytes());
        let col_len = u64::try_from(t.columns.len()).unwrap_or(u64::MAX);
        h.update(&col_len.to_le_bytes());
        for col in t.columns.iter() {
            h.update(&col.id.to_le_bytes());
            h.update(&col.width_bytes.to_le_bytes());
            h.update(&[u8::from(col.is_key), u8::from(col.is_nullable)]);
        }
    }

    let node_len = u64::try_from(query.nodes.len()).unwrap_or(u64::MAX);
    h.update(&node_len.to_le_bytes());
    for node in query.nodes.iter() {
        match *node {
            RelOp::Scan { table_id } => {
                h.update(&[1u8]);
                h.update(&table_id.to_le_bytes());
            }
            RelOp::Filter { input, column_id, pred } => {
                let pred_tag = match pred {
                    FilterPred::Eq => 1u8,
                    FilterPred::PointLookupKey => 2u8,
                    FilterPred::Lt => 3u8,
                    FilterPred::Le => 4u8,
                    FilterPred::Gt => 5u8,
                    FilterPred::Ge => 6u8,
                    FilterPred::Between => 7u8,
                };
                h.update(&[2u8, pred_tag]);
                h.update(&input.0.to_le_bytes());
                h.update(&column_id.to_le_bytes());
            }
            RelOp::Project { input, column_mask, output_width_bytes } => {
                h.update(&[3u8]);
                h.update(&input.0.to_le_bytes());
                h.update(&column_mask.to_le_bytes());
                h.update(&output_width_bytes.to_le_bytes());
            }
            RelOp::HashJoin { left, right, left_key_col, right_key_col } => {
                h.update(&[4u8]);
                h.update(&left.0.to_le_bytes());
                h.update(&right.0.to_le_bytes());
                h.update(&left_key_col.to_le_bytes());
                h.update(&right_key_col.to_le_bytes());
            }
            RelOp::SortBy { input, key_col, ascending } => {
                h.update(&[5u8, u8::from(ascending)]);
                h.update(&input.0.to_le_bytes());
                h.update(&key_col.to_le_bytes());
            }
            RelOp::GroupAggregate { input, group_col, agg_col, op, is_associative } => {
                h.update(&[6u8, op.tag(), u8::from(is_associative)]);
                h.update(&input.0.to_le_bytes());
                h.update(&agg_col.to_le_bytes());
                match group_col {
                    Some(g) => {
                        h.update(&[1u8]);
                        h.update(&g.to_le_bytes());
                    }
                    None => {
                        h.update(&[0u8]);
                    }
                }
            }
            RelOp::Limit { input, k } => {
                h.update(&[7u8]);
                h.update(&input.0.to_le_bytes());
                h.update(&k.to_le_bytes());
            }
        }
    }

    match query.root {
        Some(r) => {
            h.update(&[1u8]);
            h.update(&r.0.to_le_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }

    let inv_len = u64::try_from(query.invariants.len()).unwrap_or(u64::MAX);
    h.update(&inv_len.to_le_bytes());
    for prop in query.invariants.iter() {
        hash_spec_prop(h, prop);
    }
}
