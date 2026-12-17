//! `O(E)` causal-forest attribution and query engine.
//!
//! All traversals are strictly iterative and bounded by `E = rows.len()` (Rule 18: bounded
//! progress). Invalid, out-of-range, self-referential, or cyclic parent edges are deterministically
//! broken into diagnostic roots and mark the graph invalid for export.

use core::alloc::Allocator;
use core::fmt;

use blaze_int::Int;
use blaze_own::{
    BTreeMap, DropWith, Erased, LinearGuard, String, Vec, cap,
    planted::{NoPlant, Planted, Plants},
};

use crate::model::{
    CausalHop, CausalRow, OverbroadCell, RootAttribution, StageCutoffStats, StageKind, TaskInput,
};

/// Bound speculative allocation without limiting the number of processed tasks.
pub(crate) const INITIAL_ROWS: usize = 1024;

/// Planted-bug seam for deterministic simulation controls (D165, Rule 43).
///
/// Shipped entry points pass [`NoPlant`], compiling every plant check away to `false`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CausalPlant {
    /// Production behavior (no bug planted).
    None,
    /// Skips accumulating child `subtree_dur_ns` and `fanout_total` into parent tasks.
    SkipParentAccumulation,
    /// Ignores `identical == true` when counting `wasted_descendants`.
    IgnoreIdentical,
    /// Reverses `top_roots` sort order (ascending instead of descending).
    ReverseSort,
}

impl Plants for CausalPlant {}

/// Returns `Some(parent_usize)` if `parent_idx` is a valid non-self index in `0..len`.
#[inline]
fn valid_parent(parent_idx: i32, node: usize, len: usize) -> Option<usize> {
    let Ok(parent) = parent_idx.narrow::<usize>() else {
        return None;
    };
    if parent >= len || parent == node {
        return None;
    }
    Some(parent)
}

/// Attributed causal forest over one build request's executed tasks.
pub struct CausalGraph<A: Allocator> {
    rows: Vec<CausalRow<A>, A>,
    valid: bool,
}

impl<A: Allocator> CausalRow<A> {
    pub(super) fn is_root_at(&self, index: usize) -> bool {
        self.parent_idx == -1
            && self.task_idx.widen_to::<usize>() == index
            && self.depth == 0
            && self.root_idx == self.task_idx
    }
}

impl<A: Allocator + Clone> Clone for CausalGraph<A> {
    fn clone(&self) -> Self {
        CausalGraph { rows: self.rows.clone(), valid: self.valid }
    }
}

impl<A: Allocator> PartialEq for CausalGraph<A> {
    fn eq(&self, other: &Self) -> bool {
        self.valid == other.valid && self.rows.as_slice() == other.rows.as_slice()
    }
}

impl<A: Allocator> Eq for CausalGraph<A> {}

impl<A: Allocator> fmt::Debug for CausalGraph<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CausalGraph").field("valid", &self.valid).field("rows", &self.rows.as_slice()).finish()
    }
}

impl<A: Allocator> CausalGraph<A> {
    /// Checks pre-attributed rows, retaining invalid input for diagnostics only.
    pub fn from_rows(rows: Vec<CausalRow<A>, A>) -> Self {
        let valid = crate::parquet::validate_forest(rows.as_slice(), rows.allocator()).is_ok();
        CausalGraph { rows, valid }
    }

    pub(super) fn from_validated_rows(rows: Vec<CausalRow<A>, A>) -> Self {
        CausalGraph { rows, valid: true }
    }

    /// False after an edge repair, inconsistent import, or unrepresentable totals.
    /// Queries on invalid data are diagnostic only and may report saturated totals.
    pub fn is_valid(&self) -> bool {
        self.valid
    }

    /// Every attributed row in dense `task_idx` order (`0..self.len()`).
    pub fn rows(&self) -> &[CausalRow<A>] {
        self.rows.as_slice()
    }

    /// Number of tasks in the causal forest.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether the causal forest has no tasks.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Row for `task_idx`, or `None` if out of range.
    pub fn row(&self, task_idx: u32) -> Option<&CausalRow<A>> {
        self.rows.get(task_idx.widen_to::<usize>()).filter(|row| row.task_idx == task_idx)
    }

    // Imported rows can bypass attribution. A strict depth decrease proves termination,
    // even when the supplied parent pointers contain cycles.
    fn attributed_parent(&self, node: usize) -> Option<usize> {
        let row = self.rows.get(node)?;
        let parent = valid_parent(row.parent_idx, node, self.len())?;
        let ancestor = self.rows.get(parent)?;
        if row.task_idx.widen_to::<usize>() == node
            && ancestor.task_idx.widen_to::<usize>() == parent
            && row.root_idx == ancestor.root_idx
            && row.depth.checked_sub(1) == Some(ancestor.depth)
        {
            Some(parent)
        } else {
            None
        }
    }

    fn has_rooted_path(&self, task_idx: u32) -> bool {
        let Some(start) = self.row(task_idx) else { return false };
        if start.depth.widen_to::<usize>() >= self.len() {
            return false;
        }
        let mut node = task_idx.widen_to::<usize>();
        while let Some(parent) = self.attributed_parent(node) {
            node = parent;
        }
        matches!(self.rows.get(node), Some(row) if row.is_root_at(node))
    }

    /// Allocator backing this graph's buffers.
    pub fn allocator(&self) -> &A {
        self.rows.allocator()
    }

    /// Computes per-stage early-cutoff and wasted-work statistics in canonical stage order.
    pub fn stage_cutoffs(&self) -> [StageCutoffStats; StageKind::COUNT] {
        let mut stats = [
            StageCutoffStats {
                stage: StageKind::Units,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Scripts,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Outlines,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Names,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Heads,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Bodies,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Lints,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Codegen,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
            StageCutoffStats {
                stage: StageKind::Test,
                entered: 0,
                identical: 0,
                cutoff_pct: 0.0,
                wasted_dur_ns: 0,
                total_dur_ns: 0,
            },
        ];

        for row in self.rows.iter() {
            let [units, scripts, outlines, names, heads, bodies, lints, codegen, test] = &mut stats;
            let slot = match row.stage {
                StageKind::Units => units,
                StageKind::Scripts => scripts,
                StageKind::Outlines => outlines,
                StageKind::Names => names,
                StageKind::Heads => heads,
                StageKind::Bodies => bodies,
                StageKind::Lints => lints,
                StageKind::Codegen => codegen,
                StageKind::Test => test,
            };
            slot.entered = slot.entered.saturating_add(1);
            slot.total_dur_ns = slot.total_dur_ns.saturating_add(row.dur_ns);
            if row.identical {
                slot.identical = slot.identical.saturating_add(1);
                slot.wasted_dur_ns = slot.wasted_dur_ns.saturating_add(row.dur_ns);
            }
        }

        for slot in &mut stats {
            if slot.entered > 0 {
                slot.cutoff_pct = (f64::from(slot.identical) * 100.0) / f64::from(slot.entered);
            }
        }

        stats
    }
}

impl<A: Allocator + Copy> CausalGraph<A> {
    /// Returns up to `limit` causal roots ranked deterministically by
    /// `(subtree_dur_ns DESC, fanout_total DESC, root_idx ASC)`.
    pub fn top_roots(&self, limit: usize) -> Vec<RootAttribution<A>, A> {
        self.top_roots_planted(limit, NoPlant)
    }

    /// [`CausalGraph::top_roots`] with an explicit [`CausalPlant`] seam for DST controls.
    pub fn top_roots_planted(
        &self,
        limit: usize,
        plant: impl Planted<CausalPlant>,
    ) -> Vec<RootAttribution<A>, A> {
        let alloc = *self.rows.allocator();
        if limit == 0 {
            return Vec::new_in(alloc);
        }

        let mut roots = Vec::new_in(alloc);
        for (i, row) in self.rows.iter().enumerate() {
            if row.is_root_at(i) {
                roots.push(RootAttribution {
                    root_idx: row.task_idx,
                    task_id: row.task_id,
                    label: String::from_str_in(row.label.as_str(), alloc),
                    crate_name: String::from_str_in(row.crate_name.as_str(), alloc),
                    stage: row.stage,
                    cause_kind: row.cause_kind,
                    dur_ns: row.dur_ns,
                    subtree_dur_ns: row.subtree_dur_ns,
                    fanout_direct: row.fanout_direct,
                    fanout_total: row.fanout_total,
                    wasted_descendants: row.wasted_descendants,
                    failed: row.failed,
                });
            }
        }

        let reverse = plant.has(CausalPlant::ReverseSort);
        roots.sort_unstable_by(|a, b| {
            let ord = b
                .subtree_dur_ns
                .cmp(&a.subtree_dur_ns)
                .then_with(|| b.fanout_total.cmp(&a.fanout_total))
                .then_with(|| a.root_idx.cmp(&b.root_idx));
            if reverse { ord.reverse() } else { ord }
        });

        if roots.len() > limit {
            roots.truncate(limit);
        }
        roots
    }

    /// Ranks up to `limit` `(definer_label, cell_kind)` pairs that triggered the most wasted
    /// (`identical == true`) work, ordered deterministically by
    /// `(wasted_dur_ns DESC, identical_triggers DESC, definer_label ASC, cell_kind ASC)`.
    pub fn overbroad_cells(&self, limit: usize) -> Vec<OverbroadCell<A>, A> {
        let alloc = *self.rows.allocator();
        if limit == 0 {
            return Vec::new_in(alloc);
        }

        #[derive(Clone, Copy)]
        struct Accum {
            triggered_total: u32,
            identical_triggers: u32,
            wasted_dur_ns: u64,
            total_dur_ns: u64,
        }

        let mut by_cell: BTreeMap<(&str, &str), Accum, A> = BTreeMap::new_in(alloc);
        for row in self.rows.iter() {
            let definer = row.definer_label.as_str();
            let cell = row.cell_kind.as_str();
            if definer.is_empty() && cell.is_empty() {
                continue;
            }
            let key = (definer, cell);
            let entry = by_cell.get_or_insert_with(&key, |&(d, c)| {
                (
                    (d, c),
                    Accum {
                        triggered_total: 0,
                        identical_triggers: 0,
                        wasted_dur_ns: 0,
                        total_dur_ns: 0,
                    },
                )
            });
            entry.triggered_total = entry.triggered_total.saturating_add(1);
            entry.total_dur_ns = entry.total_dur_ns.saturating_add(row.dur_ns);
            if row.identical {
                entry.identical_triggers = entry.identical_triggers.saturating_add(1);
                entry.wasted_dur_ns = entry.wasted_dur_ns.saturating_add(row.dur_ns);
            }
        }

        let arena = Erased::new(alloc);
        let scratch = arena.handle();
        let mut ranked = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(scratch));
        for (&(definer, cell), acc) in by_cell.iter() {
            if acc.identical_triggers > 0 {
                with alloc = scratch { ranked.push((definer, cell, *acc)); }
            }
        }

        ranked.sort_unstable_by(|a, b| {
            b.2.wasted_dur_ns
                .cmp(&a.2.wasted_dur_ns)
                .then_with(|| b.2.identical_triggers.cmp(&a.2.identical_triggers))
                .then_with(|| a.0.cmp(b.0))
                .then_with(|| a.1.cmp(b.1))
        });

        let keep = ranked.len().min(limit);
        let mut out = Vec::with_capacity_in(keep.min(crate::graph::INITIAL_ROWS), alloc);
        for &(definer, cell, acc) in ranked.iter().take(keep) {
            let waste_pct = if acc.triggered_total == 0 {
                0.0
            } else {
                (f64::from(acc.identical_triggers) * 100.0) / f64::from(acc.triggered_total)
            };
            out.push(OverbroadCell {
                definer_label: String::from_str_in(definer, alloc),
                cell_kind: String::from_str_in(cell, alloc),
                triggered_total: acc.triggered_total,
                identical_triggers: acc.identical_triggers,
                wasted_dur_ns: acc.wasted_dur_ns,
                total_dur_ns: acc.total_dur_ns,
                waste_pct,
            });
        }
        out
    }

    /// Returns the exact `[root, hop1, ..., task]` causal chain leading to `task_idx`.
    ///
    /// Returns an empty vector for missing tasks or malformed chains. Walk length is bounded by
    /// `self.len()`.
    pub fn shortest_path_to(&self, task_idx: u32) -> Vec<CausalHop<A>, A> {
        let alloc = *self.rows.allocator();
        if !self.has_rooted_path(task_idx) {
            return Vec::new_in(alloc);
        }

        let mut hops = Vec::new_in(alloc);
        let mut cur = task_idx.widen_to::<usize>();
        loop {
            let Some(row) = self.rows.get(cur) else { return Vec::new_in(alloc) };
            hops.push(CausalHop {
                task_idx: row.task_idx,
                task_id: row.task_id,
                label: String::from_str_in(row.label.as_str(), alloc),
                crate_name: String::from_str_in(row.crate_name.as_str(), alloc),
                stage: row.stage,
                cause_kind: row.cause_kind,
                definer_label: String::from_str_in(row.definer_label.as_str(), alloc),
                cell_kind: String::from_str_in(row.cell_kind.as_str(), alloc),
                was_digest: row.was_digest,
                now_digest: row.now_digest,
                depth: row.depth,
                dur_ns: row.dur_ns,
                identical: row.identical,
            });
            match self.attributed_parent(cur) {
                Some(parent) => cur = parent,
                None => break,
            }
        }
        hops.reverse();
        hops
    }

    /// Returns all downstream task indices triggered by `root_idx` (strict descendants), ordered
    /// deterministically by `(depth ASC, task_idx ASC)`.
    ///
    /// Works for both roots (`depth == 0`) and intermediate tasks in `O(E)` traversal time.
    pub fn impact_cone(&self, root_idx: u32) -> Vec<u32, A> {
        let alloc = *self.rows.allocator();
        let n = self.rows.len();
        let target = root_idx.widen_to::<usize>();
        if !self.has_rooted_path(root_idx) {
            return Vec::new_in(alloc);
        }

        // Prepend in reverse index order so each depth bucket is already sorted.
        // Processing shallower buckets first resolves every parent before its children.
        let Some(root) = self.rows.get(target) else { return Vec::new_in(alloc) };
        let arena = Erased::new(alloc);
        let scratch = arena.handle();
        let mut heads = with alloc = scratch {
            LinearGuard::new(cap::Vec::from_elem(n, n), move |v| v.drop_with(scratch))
        };
        let mut next = with alloc = scratch {
            LinearGuard::new(cap::Vec::from_elem(n, n), move |v| v.drop_with(scratch))
        };
        for (i, (row, link)) in self.rows.iter().zip(next.iter_mut()).enumerate().rev() {
            if row.depth > root.depth {
                if let Some(head) = heads.get_mut(row.depth.widen_to::<usize>()) {
                    *link = *head;
                    *head = i;
                }
            }
        }

        let mut inside = with alloc = scratch {
            LinearGuard::new(cap::Vec::from_elem(false, n), move |v| v.drop_with(scratch))
        };
        let Some(seed) = inside.get_mut(target) else { return Vec::new_in(alloc) };
        *seed = true;
        let mut cone = Vec::new_in(alloc);
        for mut node in heads.iter().copied() {
            while node != n {
                if let Some(parent) = self.attributed_parent(node) {
                    if inside.get(parent) == Some(&true) {
                        let Some(slot) = inside.get_mut(node) else { return Vec::new_in(alloc) };
                        let Some(row) = self.rows.get(node) else { return Vec::new_in(alloc) };
                        *slot = true;
                        cone.push(row.task_idx);
                    }
                }
                let Some(&link) = next.get(node) else { return Vec::new_in(alloc) };
                node = link;
            }
        }
        cone
    }
}

/// Attributes a slice of raw [`TaskInput`] observations into a normalized, cycle-free
/// [`CausalGraph`] in `O(E)` time and `O(E)` space.
///
/// Counts beyond `u32::MAX` return an invalid empty graph. Check
/// [`CausalGraph::is_valid`] before relying on the attribution.
pub fn attribute_causal_forest<A: Allocator + Copy>(
    inputs: &[TaskInput<'_>],
    alloc: A,
) -> CausalGraph<A> {
    attribute_causal_forest_planted(inputs, alloc, NoPlant)
}

/// [`attribute_causal_forest`] with an explicit [`CausalPlant`] seam for DST controls.
/// The same `u32` task index limit applies.
pub fn attribute_causal_forest_planted<A: Allocator + Copy>(
    inputs: &[TaskInput<'_>],
    alloc: A,
    plant: impl Planted<CausalPlant>,
) -> CausalGraph<A> {
    let n = inputs.len();
    if n == 0 {
        return CausalGraph::from_validated_rows(Vec::new_in(alloc));
    }
    let invalid = || CausalGraph { rows: Vec::new_in(alloc), valid: false };
    if u32::try_from(n).is_err() {
        return invalid();
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Active,
        Resolved,
    }

    // Keep each task's traversal state and totals together so one checked
    // lookup covers every field of the same task.
    #[derive(Clone, Copy)]
    struct Node {
        state: Visit,
        parent_idx: i32,
        root_idx: u32,
        depth: u32,
        fanout_direct: u32,
        fanout_total: u32,
        wasted_descendants: u32,
        subtree_dur_ns: u64,
    }
    let initial = n.min(crate::graph::INITIAL_ROWS);
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut nodes = with alloc = scratch {
        LinearGuard::new(cap::Vec::with_capacity(initial), move |v| v.drop_with(scratch))
    };
    let mut valid = true;
    let mut total = Some(0u64);
    for input in inputs {
        total = total.and_then(|sum| sum.checked_add(input.dur_ns));
        valid &= input.start_ns.checked_add(input.dur_ns).is_some();
        let node = Node {
            state: Visit::Unseen,
            parent_idx: input.parent_idx,
            root_idx: 0,
            depth: 0,
            fanout_direct: 0,
            fanout_total: 0,
            wasted_descendants: 0,
            subtree_dur_ns: input.dur_ns,
        };
        with alloc = scratch { nodes.push(node); }
    }
    valid &= total.is_some();

    // Pass 1: break cycles and resolve roots and depths with a three-color walk.
    let mut order = with alloc = scratch {
        LinearGuard::new(cap::Vec::with_capacity(initial), move |v| v.drop_with(scratch))
    };
    let mut path = LinearGuard::new(cap::Vec::<usize>::new(), move |v| v.drop_with(scratch));
    for start in 0..n {
        let Some(first) = nodes.get(start) else { return invalid() };
        if first.state != Visit::Unseen {
            continue;
        }
        let mut cur = start;
        loop {
            let Some(current) = nodes.get_mut(cur) else { return invalid() };
            current.state = Visit::Active;
            if let Some(parent) = valid_parent(current.parent_idx, cur, n) {
                let Some(ancestor) = nodes.get(parent) else { return invalid() };
                match ancestor.state {
                    Visit::Unseen => {
                        with alloc = scratch { path.push(cur); }
                        cur = parent;
                        continue;
                    }
                    Visit::Resolved => {
                        with alloc = scratch { path.push(cur); }
                        break;
                    }
                    Visit::Active => {}
                }
            }
            // A missing, invalid, self, or cycle-closing edge ends this path.
            let Some(current) = nodes.get_mut(cur) else { return invalid() };
            let Ok(index) = u32::try_from(cur) else { return invalid() };
            valid &= current.parent_idx == -1;
            current.parent_idx = -1;
            current.root_idx = index;
            current.state = Visit::Resolved;
            break;
        }

        while let Some(node) = path.pop() {
            let Some(child) = nodes.get(node) else { return invalid() };
            let Some(parent) = valid_parent(child.parent_idx, node, n) else { return invalid() };
            let Some(&ancestor) = nodes.get(parent) else { return invalid() };
            let Some(child) = nodes.get_mut(node) else { return invalid() };
            child.root_idx = ancestor.root_idx;
            child.depth = ancestor.depth.saturating_add(1);
            child.state = Visit::Resolved;
            with alloc = scratch { order.push(node); }
        }
    }

    // Pass 2: reversing the resolution order visits every child before its parent.
    let skip_parent = plant.has(CausalPlant::SkipParentAccumulation);
    let ignore_identical = plant.has(CausalPlant::IgnoreIdentical);
    while let Some(node) = order.pop() {
        let Some(&child) = nodes.get(node) else { return invalid() };
        let Some(input) = inputs.get(node) else { return invalid() };
        let Some(parent) = valid_parent(child.parent_idx, node, n) else { return invalid() };
        let Some(ancestor) = nodes.get_mut(parent) else { return invalid() };
        ancestor.fanout_direct = ancestor.fanout_direct.saturating_add(1);
        if !skip_parent {
            ancestor.fanout_total = ancestor.fanout_total
                .saturating_add(1u32.saturating_add(child.fanout_total));
            ancestor.subtree_dur_ns = ancestor.subtree_dur_ns.saturating_add(child.subtree_dur_ns);
        }
        let self_wasted = u32::from(!ignore_identical && input.identical);
        let wasted_add = child.wasted_descendants.saturating_add(self_wasted);
        ancestor.wasted_descendants = ancestor.wasted_descendants.saturating_add(wasted_add);
    }

    // Pass 3: materialize denormalized `CausalRow`s.
    let mut rows = Vec::with_capacity_in(initial, alloc);
    for (i, (input, node)) in inputs.iter().zip(nodes.iter()).enumerate() {
        let Ok(task_idx) = u32::try_from(i) else { return invalid() };
        let Some(root) = inputs.get(node.root_idx.widen_to::<usize>()) else { return invalid() };
        rows.push(CausalRow {
            task_idx,
            task_id: input.task_id,
            label: String::from_str_in(input.label, alloc),
            crate_name: String::from_str_in(input.crate_name, alloc),
            stage: input.stage,
            wave: input.wave,
            cause_kind: input.cause_kind,
            parent_idx: node.parent_idx,
            definer_label: String::from_str_in(input.definer_label, alloc),
            cell_kind: String::from_str_in(input.cell_kind, alloc),
            was_digest: input.was_digest,
            now_digest: input.now_digest,
            root_idx: node.root_idx,
            root_label: String::from_str_in(root.label, alloc),
            depth: node.depth,
            identical: input.identical,
            cells_moved: input.cells_moved,
            fanout_direct: node.fanout_direct,
            fanout_total: node.fanout_total,
            wasted_descendants: node.wasted_descendants,
            start_ns: input.start_ns,
            dur_ns: input.dur_ns,
            subtree_dur_ns: node.subtree_dur_ns,
            worker_id: input.worker_id,
            failed: input.failed,
        });
    }

    CausalGraph { rows, valid: valid && !skip_parent && !ignore_identical }
}
