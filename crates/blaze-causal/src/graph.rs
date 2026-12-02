//! `O(E)` causal-forest attribution and query engine.
//!
//! All traversals are strictly iterative and bounded by `E = rows.len()` (Rule 18: bounded
//! progress). Invalid, out-of-range, self-referential, or cyclic parent edges are deterministically
//! broken into clean forest roots so downstream queries never loop or overflow the stack.

use core::alloc::Allocator;
use core::fmt;

use blaze_int::Int;
use blaze_own::{
    BTreeMap, String, Vec,
    planted::{NoPlant, Planted, Plants},
};

use crate::model::{
    CausalHop, CausalRow, OverbroadCell, RootAttribution, StageCutoffStats, StageKind, TaskInput,
};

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
    if parent_idx < 0 {
        return None;
    }
    let parent = parent_idx.cast_unsigned().widen_to::<usize>();
    if parent >= len || parent == node {
        return None;
    }
    Some(parent)
}

/// Attributed causal forest over one build request's executed tasks.
pub struct CausalGraph<A: Allocator> {
    rows: Vec<CausalRow<A>, A>,
}

impl<A: Allocator + Clone> Clone for CausalGraph<A> {
    fn clone(&self) -> Self {
        CausalGraph { rows: self.rows.clone() }
    }
}

impl<A: Allocator> PartialEq for CausalGraph<A> {
    fn eq(&self, other: &Self) -> bool {
        self.rows.as_slice() == other.rows.as_slice()
    }
}

impl<A: Allocator> Eq for CausalGraph<A> {}

impl<A: Allocator> fmt::Debug for CausalGraph<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CausalGraph").field("rows", &self.rows.as_slice()).finish()
    }
}

impl<A: Allocator> CausalGraph<A> {
    /// Wraps pre-attributed rows (e.g. deserialized from Parquet via [`crate::read_causal_parquet`]).
    pub fn from_rows(rows: Vec<CausalRow<A>, A>) -> Self {
        CausalGraph { rows }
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
        self.rows.get(task_idx.widen_to::<usize>())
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
            let slot = &mut stats[row.stage.index()];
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
        for row in self.rows.iter() {
            if row.parent_idx < 0 {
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

        let mut ranked: Vec<(&str, &str, Accum), A> = Vec::new_in(alloc);
        for (&(definer, cell), acc) in by_cell.iter() {
            if acc.identical_triggers > 0 {
                ranked.push((definer, cell, *acc));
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
        let mut out = Vec::with_capacity_in(keep, alloc);
        for (definer, cell, acc) in ranked.into_iter().take(keep) {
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
    /// Returns an empty vector if `task_idx` is out of range. Walk length is strictly bounded by
    /// `self.len()`.
    pub fn shortest_path_to(&self, task_idx: u32) -> Vec<CausalHop<A>, A> {
        let alloc = *self.rows.allocator();
        let n = self.rows.len();
        let start = task_idx.widen_to::<usize>();
        if start >= n {
            return Vec::new_in(alloc);
        }

        let mut hops = Vec::new_in(alloc);
        let mut cur = start;
        let mut steps = 0usize;
        while steps < n {
            let row = &self.rows[cur];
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
            steps += 1;
            match valid_parent(row.parent_idx, cur, n) {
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
        if target >= n {
            return Vec::new_in(alloc);
        }

        // 0 = unknown, 1 = target or descendant of target, 2 = outside target's cone.
        let mut mark = Vec::from_elem_in(0u8, n, alloc);
        mark[target] = 1;

        let mut trail: Vec<usize, A> = Vec::new_in(alloc);
        for i in 0..n {
            if mark[i] != 0 {
                continue;
            }
            trail.clear();
            let mut cur = i;
            let mut steps = 0usize;
            let outcome = loop {
                if mark[cur] != 0 {
                    break mark[cur];
                }
                if steps >= n {
                    break 2;
                }
                steps += 1;
                trail.push(cur);
                match valid_parent(self.rows[cur].parent_idx, cur, n) {
                    Some(parent) => cur = parent,
                    None => break 2,
                }
            };
            for &node in trail.iter() {
                mark[node] = outcome;
            }
        }

        let mut ranked: Vec<(u32, u32), A> = Vec::new_in(alloc);
        for (i, &m) in mark.iter().enumerate() {
            if m == 1 && i != target {
                let row = &self.rows[i];
                ranked.push((row.depth, row.task_idx));
            }
        }

        ranked.sort_unstable();
        let mut cone = Vec::with_capacity_in(ranked.len(), alloc);
        for (_, task_idx) in ranked {
            cone.push(task_idx);
        }
        cone
    }
}

/// Attributes a slice of raw [`TaskInput`] observations into a normalized, cycle-free
/// [`CausalGraph`] in `O(E)` time and `O(E)` space.
pub fn attribute_causal_forest<A: Allocator + Copy>(
    inputs: &[TaskInput<'_>],
    alloc: A,
) -> CausalGraph<A> {
    attribute_causal_forest_planted(inputs, alloc, NoPlant)
}

/// [`attribute_causal_forest`] with an explicit [`CausalPlant`] seam for DST controls.
pub fn attribute_causal_forest_planted<A: Allocator + Copy>(
    inputs: &[TaskInput<'_>],
    alloc: A,
    plant: impl Planted<CausalPlant>,
) -> CausalGraph<A> {
    let n = inputs.len();
    if n == 0 {
        return CausalGraph { rows: Vec::new_in(alloc) };
    }

    // Pass 1: validate parent pointers, deterministically break cycles/invalid edges,
    // and compute `root_idx` + `depth` in O(E) using an iterative 3-color walk.
    let mut parents = Vec::with_capacity_in(n, alloc);
    for input in inputs {
        parents.push(input.parent_idx);
    }

    // 0 = unvisited, 1 = visiting (on active stack), 2 = resolved acyclic.
    let mut state = Vec::from_elem_in(0u8, n, alloc);
    let mut root_idx = Vec::from_elem_in(0u32, n, alloc);
    let mut depth = Vec::from_elem_in(0u32, n, alloc);
    let mut path: Vec<usize, A> = Vec::new_in(alloc);

    for start in 0..n {
        if state[start] != 0 {
            continue;
        }
        path.clear();
        let mut cur = start;
        loop {
            state[cur] = 1;
            path.push(cur);
            match valid_parent(parents[cur], cur, n) {
                None => {
                    // Root or invalid/self-loop parent normalized to -1.
                    parents[cur] = -1;
                    root_idx[cur] = cur.narrow_or_stop::<u32>();
                    depth[cur] = 0;
                    state[cur] = 2;
                    path.pop();
                    break;
                }
                Some(parent) => match state[parent] {
                    0 => {
                        cur = parent;
                    }
                    2 => {
                        // Attached to an already-resolved acyclic ancestor.
                        break;
                    }
                    _ => {
                        // Cycle detected: break edge `cur -> parent` so `cur` becomes the root.
                        parents[cur] = -1;
                        root_idx[cur] = cur.narrow_or_stop::<u32>();
                        depth[cur] = 0;
                        state[cur] = 2;
                        let _ = path.pop();
                        break;
                    }
                },
            }
        }

        // Unwind active stack in reverse; each popped node's parent is already `state == 2`.
        while let Some(node) = path.pop() {
            let parent = parents[node].cast_unsigned().widen_to::<usize>();
            root_idx[node] = root_idx[parent];
            depth[node] = depth[parent].saturating_add(1);
            state[node] = 2;
        }
    }

    // Pass 2: O(E) bottom-up leaf-peeling accumulation for fanout, wasted descendants,
    // and subtree duration.
    let mut fanout_direct = Vec::from_elem_in(0u32, n, alloc);
    for (i, &p_raw) in parents.iter().enumerate() {
        if let Some(parent) = valid_parent(p_raw, i, n) {
            fanout_direct[parent] = fanout_direct[parent].saturating_add(1);
        }
    }

    let mut remaining = Vec::with_capacity_in(n, alloc);
    remaining.extend_from_slice(fanout_direct.as_slice());

    let mut fanout_total = Vec::from_elem_in(0u32, n, alloc);
    let mut wasted_descendants = Vec::from_elem_in(0u32, n, alloc);
    let mut subtree_dur_ns = Vec::with_capacity_in(n, alloc);
    for input in inputs {
        subtree_dur_ns.push(input.dur_ns);
    }

    let mut ready: Vec<usize, A> = Vec::with_capacity_in(n, alloc);
    for (i, &deg) in remaining.iter().enumerate() {
        if deg == 0 {
            ready.push(i);
        }
    }

    let skip_parent = plant.has(CausalPlant::SkipParentAccumulation);
    let ignore_identical = plant.has(CausalPlant::IgnoreIdentical);

    let mut popped = 0usize;
    while let Some(node) = ready.pop() {
        if popped >= n {
            break;
        }
        popped += 1;
        if let Some(parent) = valid_parent(parents[node], node, n) {
            if !skip_parent {
                fanout_total[parent] = fanout_total[parent]
                    .saturating_add(1u32.saturating_add(fanout_total[node]));
                subtree_dur_ns[parent] = subtree_dur_ns[parent].saturating_add(subtree_dur_ns[node]);
            }
            let self_wasted = if ignore_identical { 0u32 } else { u32::from(inputs[node].identical) };
            let wasted_add = wasted_descendants[node].saturating_add(self_wasted);
            wasted_descendants[parent] = wasted_descendants[parent].saturating_add(wasted_add);

            remaining[parent] = remaining[parent].saturating_sub(1);
            if remaining[parent] == 0 {
                ready.push(parent);
            }
        }
    }

    // Pass 3: materialize denormalized `CausalRow`s.
    let mut rows = Vec::with_capacity_in(n, alloc);
    for (i, input) in inputs.iter().enumerate() {
        let r_idx = root_idx[i];
        let r_label = inputs[r_idx.widen_to::<usize>()].label;
        rows.push(CausalRow {
            task_idx: i.narrow_or_stop::<u32>(),
            task_id: input.task_id,
            label: String::from_str_in(input.label, alloc),
            crate_name: String::from_str_in(input.crate_name, alloc),
            stage: input.stage,
            wave: input.wave,
            cause_kind: input.cause_kind,
            parent_idx: parents[i],
            definer_label: String::from_str_in(input.definer_label, alloc),
            cell_kind: String::from_str_in(input.cell_kind, alloc),
            was_digest: input.was_digest,
            now_digest: input.now_digest,
            root_idx: r_idx,
            root_label: String::from_str_in(r_label, alloc),
            depth: depth[i],
            identical: input.identical,
            cells_moved: input.cells_moved,
            fanout_direct: fanout_direct[i],
            fanout_total: fanout_total[i],
            wasted_descendants: wasted_descendants[i],
            start_ns: input.start_ns,
            dur_ns: input.dur_ns,
            subtree_dur_ns: subtree_dur_ns[i],
            worker_id: input.worker_id,
            failed: input.failed,
        });
    }

    CausalGraph { rows }
}
