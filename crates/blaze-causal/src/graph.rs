//! `O(E)` causal-forest attribution and query engine.
//!
//! All traversals are strictly iterative and bounded by `E = rows.len()` (Rule 18: bounded
//! progress). Invalid, out-of-range, self-referential, or cyclic parent edges are deterministically
//! broken into diagnostic roots and mark the graph invalid for export.

use core::alloc::Allocator;
use core::fmt;

use blaze_int::Int;
use blaze_own::{
    Alloc, AllocFailure, BTreeMap, DropWith, Erased, LinearGuard, String, Vec, cap, replace_linear,
    planted::{NoPlant, Planted, Plants},
};

use crate::model::{
    CausalHop, CausalRow, OverbroadCell, RootAttribution, StageCutoffStats, StageKind, TaskInput,
};

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<TaskInput<'static>>() == 128);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<StageCutoffStats>() == 40);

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
    rows: cap::Vec<CausalRow<A>>,
    alloc: A,
    valid: bool,
}

impl<A: Allocator> Drop for CausalGraph<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator> CausalRow<A> {
    pub(super) fn is_root_at(&self, index: usize) -> bool {
        self.parent_idx == -1
            && self.task_idx.widen_to::<usize>() == index
            && self.depth == 0
            && self.root_idx == self.task_idx
            && self.root_label.as_str() == self.label.as_str()
    }
}

impl<A: Allocator + Clone> Clone for CausalGraph<A> {
    fn clone(&self) -> Self {
        let alloc = self.alloc.clone();
        let arena = Erased::new(&alloc);
        let rows = with alloc = arena.handle() { self.rows.clone_in() };
        CausalGraph { rows, alloc, valid: self.valid }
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

impl<'a> CausalGraph<Alloc<'a>> {
    /// Checks pre-attributed rows, retaining invalid input for diagnostics only.
    /// Supply the same allocation capability used to build the row buffer.
    pub fn from_rows(#[blaze::consumes] rows: cap::Vec<CausalRow<Alloc<'a>>>) -> Self using alloc: Alloc<'a> {
        let rows = LinearGuard::new(rows, |v| v.drop_with(alloc));
        let valid = crate::parquet::validate_forest(rows.as_slice(), alloc).is_ok();
        CausalGraph { rows: LinearGuard::dismiss(rows), alloc, valid }
    }
}

impl<A: Allocator> CausalGraph<A> {
    pub(super) fn from_validated_rows(#[blaze::consumes] rows: cap::Vec<CausalRow<A>>, alloc: A) -> Self {
        CausalGraph { rows, alloc, valid: true }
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
            && row.root_label.as_str() == ancestor.root_label.as_str()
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
        &self.alloc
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
    pub fn top_roots(&self, limit: usize) -> Result<cap::Vec<RootAttribution<A>>, AllocFailure> using alloc: Alloc<'_> {
        self.top_roots_planted(limit, NoPlant)
    }

    /// [`CausalGraph::top_roots`] with an explicit [`CausalPlant`] seam for DST controls.
    pub fn top_roots_planted(
        &self,
        limit: usize,
        plant: impl Planted<CausalPlant>,
    ) -> Result<cap::Vec<RootAttribution<A>>, AllocFailure> using alloc: Alloc<'_> {
        let strings = self.alloc;
        if limit == 0 {
            return Ok(cap::Vec::new());
        }

        let mut roots = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for (i, row) in self.rows.iter().enumerate() {
            if row.is_root_at(i) {
                roots.try_push(RootAttribution {
                    root_idx: row.task_idx,
                    task_id: row.task_id,
                    label: String::try_from_str_in(row.label.as_str(), strings)?,
                    crate_name: String::try_from_str_in(row.crate_name.as_str(), strings)?,
                    stage: row.stage,
                    cause_kind: row.cause_kind,
                    dur_ns: row.dur_ns,
                    subtree_dur_ns: row.subtree_dur_ns,
                    fanout_direct: row.fanout_direct,
                    fanout_total: row.fanout_total,
                    wasted_descendants: row.wasted_descendants,
                    failed: row.failed,
                }).map_err(|refused| refused.why)?;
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
        Ok(LinearGuard::dismiss(roots))
    }

    /// Ranks up to `limit` `(definer_label, cell_kind)` pairs that triggered the most wasted
    /// (`identical == true`) work, ordered deterministically by
    /// `(wasted_dur_ns DESC, identical_triggers DESC, definer_label ASC, cell_kind ASC)`.
    pub fn overbroad_cells(&self, limit: usize) -> Result<cap::Vec<OverbroadCell<A>>, AllocFailure> using alloc: Alloc<'_> {
        if limit == 0 {
            return Ok(cap::Vec::new());
        }

        #[derive(Clone, Copy)]
        struct Accum {
            wasted_dur_ns: u64,
            total_dur_ns: u64,
            triggered_total: u32,
            identical_triggers: u32,
        }
        #[cfg(all(target_pointer_width = "64", not(mblaze)))]
        const _: () = assert!(core::mem::size_of::<Accum>() == 24);

        let mut by_cell: BTreeMap<(&str, &str), Accum, A> = BTreeMap::new_in(self.alloc);
        for row in self.rows.iter() {
            let definer = row.definer_label.as_str();
            let cell = row.cell_kind.as_str();
            if definer.is_empty() && cell.is_empty() {
                continue;
            }
            let key = (definer, cell);
            let entry = by_cell.try_get_or_insert_with(&key, |&(d, c)| {
                (
                    (d, c),
                    Accum {
                        wasted_dur_ns: 0,
                        total_dur_ns: 0,
                        triggered_total: 0,
                        identical_triggers: 0,
                    },
                )
            }).map_err(|refused| refused.why)?;
            entry.triggered_total = entry.triggered_total.saturating_add(1);
            entry.total_dur_ns = entry.total_dur_ns.saturating_add(row.dur_ns);
            if row.identical {
                entry.identical_triggers = entry.identical_triggers.saturating_add(1);
                entry.wasted_dur_ns = entry.wasted_dur_ns.saturating_add(row.dur_ns);
            }
        }

        let mut ranked = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
        for (&(definer, cell), acc) in by_cell.iter() {
            if acc.identical_triggers > 0 {
                ranked.try_push((definer, cell, *acc)).map_err(|refused| refused.why)?;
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
        let mut out = LinearGuard::new(cap::Vec::try_with_capacity(keep.min(INITIAL_ROWS))?, |v| v.drop_with(alloc));
        for &(definer, cell, acc) in ranked.iter().take(keep) {
            let waste_pct = if acc.triggered_total == 0 {
                0.0
            } else {
                (f64::from(acc.identical_triggers) * 100.0) / f64::from(acc.triggered_total)
            };
            out.try_push(OverbroadCell {
                definer_label: String::try_from_str_in(definer, self.alloc)?,
                cell_kind: String::try_from_str_in(cell, self.alloc)?,
                triggered_total: acc.triggered_total,
                identical_triggers: acc.identical_triggers,
                wasted_dur_ns: acc.wasted_dur_ns,
                total_dur_ns: acc.total_dur_ns,
                waste_pct,
            }).map_err(|refused| refused.why)?;
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Returns the exact `[root, hop1, ..., task]` causal chain leading to `task_idx`.
    ///
    /// Returns an empty vector for missing tasks or malformed chains. Walk length is bounded by
    /// `self.len()`.
    pub fn shortest_path_to(&self, task_idx: u32) -> Vec<CausalHop<A>, A> {
        let alloc = self.alloc;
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
    pub fn impact_cone(&self, root_idx: u32) -> Result<cap::Vec<u32>, AllocFailure> using alloc: Alloc<'_> {
        let n = self.rows.len();
        let target = root_idx.widen_to::<usize>();
        if !self.has_rooted_path(root_idx) {
            return Ok(cap::Vec::new());
        }

        // Prepend in reverse index order so each depth bucket is already sorted.
        // Processing shallower buckets first resolves every parent before its children.
        let Some(root) = self.rows.get(target) else { return Ok(cap::Vec::new()) };
        let mut heads = LinearGuard::new(cap::Vec::try_from_elem(n, n)?, |v| v.drop_with(alloc));
        let mut next = LinearGuard::new(cap::Vec::try_from_elem(n, n)?, |v| v.drop_with(alloc));
        for (i, (row, link)) in self.rows.iter().zip(next.iter_mut()).enumerate().rev() {
            if row.depth > root.depth {
                if let Some(head) = heads.get_mut(row.depth.widen_to::<usize>()) {
                    *link = *head;
                    *head = i;
                }
            }
        }

        // Bucket links point strictly forward or to n. A self-link marks
        // membership once the link is consumed. The target is never bucketed.
        let Some(seed) = next.get_mut(target) else { return Ok(cap::Vec::new()) };
        *seed = target;
        let mut cone = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for mut node in heads.iter().copied() {
            while node != n {
                let Some(&link) = next.get(node) else { return Ok(cap::Vec::new()) };
                if let Some(parent) = self.attributed_parent(node) {
                    if next.get(parent) == Some(&parent) {
                        let Some(slot) = next.get_mut(node) else { return Ok(cap::Vec::new()) };
                        let Some(row) = self.rows.get(node) else { return Ok(cap::Vec::new()) };
                        *slot = node;
                        cone.try_push(row.task_idx).map_err(|refused| refused.why)?;
                    }
                }
                node = link;
            }
        }
        Ok(LinearGuard::dismiss(cone))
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
        return CausalGraph::from_validated_rows(cap::Vec::new(), alloc);
    }
    let invalid = || CausalGraph { rows: cap::Vec::new(), alloc, valid: false };
    let Ok(count) = u32::try_from(n) else { return invalid() };

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Active,
        Resolved,
    }

    // Only roots can have a repaired parent. Depth zero identifies them
    // after resolution, so all other edges stay in the input slice.
    #[derive(Clone, Copy)]
    struct Node {
        subtree_dur_ns: u64,
        root_idx: u32,
        depth: u32,
        fanout_direct: u32,
        fanout_total: u32,
        wasted_descendants: u32,
        state: Visit,
    }
    #[cfg(all(target_pointer_width = "64", not(mblaze)))]
    const _: () = assert!(core::mem::size_of::<Node>() == 32);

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
            subtree_dur_ns: input.dur_ns,
            root_idx: 0,
            depth: 0,
            fanout_direct: 0,
            fanout_total: 0,
            wasted_descendants: 0,
            state: Visit::Unseen,
        };
        with alloc = scratch { nodes.push(node); }
    }
    valid &= total.is_some();

    // Pass 1: break cycles and resolve roots and depths with a three-color walk.
    let mut order = with alloc = scratch {
        LinearGuard::new(cap::Vec::<u32>::with_capacity(initial), move |v| v.drop_with(scratch))
    };
    for start in 0..count {
        let Some(first) = nodes.get(start.widen_to::<usize>()) else { return invalid() };
        if first.state != Visit::Unseen {
            continue;
        }
        let path_start = order.len();
        let mut index = start;
        loop {
            let cur = index.widen_to::<usize>();
            let Some(input) = inputs.get(cur) else { return invalid() };
            let Some(current) = nodes.get_mut(cur) else { return invalid() };
            current.state = Visit::Active;
            if let Some(parent) = valid_parent(input.parent_idx, cur, n) {
                let Some(ancestor) = nodes.get(parent) else { return invalid() };
                match ancestor.state {
                    Visit::Unseen => {
                        with alloc = scratch { order.push(index); }
                        let Ok(next) = u32::try_from(parent) else { return invalid() };
                        index = next;
                        continue;
                    }
                    Visit::Resolved => {
                        with alloc = scratch { order.push(index); }
                        break;
                    }
                    Visit::Active => {}
                }
            }
            // A missing, invalid, self, or cycle-closing edge ends this path.
            let Some(current) = nodes.get_mut(cur) else { return invalid() };
            valid &= input.parent_idx == -1;
            current.root_idx = index;
            current.state = Visit::Resolved;
            break;
        }

        // The new suffix is the active path. Reverse it in place to leave
        // each parent before its children without a second index stack.
        let Some(path) = order.as_mut_slice().get_mut(path_start..) else { return invalid() };
        path.reverse();
        for &index in path.iter() {
            let node = index.widen_to::<usize>();
            let Some(input) = inputs.get(node) else { return invalid() };
            let Some(parent) = valid_parent(input.parent_idx, node, n) else { return invalid() };
            let Some(&ancestor) = nodes.get(parent) else { return invalid() };
            let Some(child) = nodes.get_mut(node) else { return invalid() };
            child.root_idx = ancestor.root_idx;
            child.depth = ancestor.depth.saturating_add(1);
            child.state = Visit::Resolved;
        }
    }

    // Pass 2: reversing the resolution order visits every child before its parent.
    let skip_parent = plant.has(CausalPlant::SkipParentAccumulation);
    let ignore_identical = plant.has(CausalPlant::IgnoreIdentical);
    while let Some(index) = order.pop() {
        let node = index.widen_to::<usize>();
        let Some(&child) = nodes.get(node) else { return invalid() };
        let Some(input) = inputs.get(node) else { return invalid() };
        let Some(parent) = valid_parent(input.parent_idx, node, n) else { return invalid() };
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
    let mut rows = with alloc = scratch {
        LinearGuard::new(cap::Vec::with_capacity(initial), move |v| v.drop_with(scratch))
    };
    for (i, (input, node)) in inputs.iter().zip(nodes.iter()).enumerate() {
        let Ok(task_idx) = u32::try_from(i) else { return invalid() };
        let Some(root) = inputs.get(node.root_idx.widen_to::<usize>()) else { return invalid() };
        let row = CausalRow {
            task_idx,
            task_id: input.task_id,
            label: String::from_str_in(input.label, alloc),
            crate_name: String::from_str_in(input.crate_name, alloc),
            stage: input.stage,
            wave: input.wave,
            cause_kind: input.cause_kind,
            parent_idx: if node.depth == 0 { -1 } else { input.parent_idx },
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
        };
        with alloc = scratch { rows.push(row); }
    }

    CausalGraph { rows: LinearGuard::dismiss(rows), alloc, valid: valid && !skip_parent && !ignore_identical }
}
