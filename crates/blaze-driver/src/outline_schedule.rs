//! Content keys, source-weighted priorities and completion-driven scheduling for name resolution.

use core::cmp;
use core::sync::atomic::{AtomicU32, Ordering};

use blaze_ids::ContentId;
use blaze_own::{Alloc, Heap4, Vec};
use blaze_surface::Edition;
use blaze_zir::Extensions;
use bstd::int::idx;

/// Content-addressed domain for Wave-0 pre-parsed outline cache keys (Rule 21).
const OUTLINE_KEY_DOMAIN: &str = "blaze-cli engine-names preparsed outline 1";

/// Pure content-addressed key for a pre-parsed ZIR [`blaze_zir::file_items::Outline`]: completely independent of crate
/// index, file path, discovery order, or worker schedule (Rule 21, Rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OutlineCacheKey {
    pub text_digest: ContentId,
    pub edition: Edition,
    pub defaults: Extensions,
}

impl OutlineCacheKey {
    #[inline]
    pub fn of(text: &str, edition: Edition, defaults: Extensions) -> Self {
        Self {
            text_digest: ContentId::of(OUTLINE_KEY_DOMAIN, text.as_bytes()),
            edition,
            defaults,
        }
    }
}

/// Telemetry snapshot for the Wave-0 outline pre-pass and cache reuse.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PreparseStats {
    pub preparsed_files: u64,
    pub preparsed_bytes: u64,
    pub preparse_ns: u64,
    pub hits: u64,
    pub misses: u64,
}

/// Graham/Hu Critical-Path + LPT scheduling priority for one DAG node.
///
/// Ordered for `Heap4` (min-heap) so highest `critical_height` pops FIRST, breaking ties by
/// longest remaining `chain_height`, then highest own LPT `work`, then lowest node `id` (Rule 25).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KahnPriority {
    /// Bottom-up critical-path weight: `work(u) + max_{v in dependents(u)} critical_height(v)`.
    pub critical_height: u64,
    /// Bottom-up longest remaining chain length (in nodes): `1 + max_{v in dependents(u)} chain_height(v)`.
    pub chain_height: u32,
    /// Node's own LPT work estimate (e.g. KiB of source bytes + fanout boost, `>= 1`).
    pub work: u64,
    /// Dense node index (deterministic tie-breaker).
    pub id: u32,
}

impl PartialOrd for KahnPriority {
    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for KahnPriority {
    fn cmp(&self, other: &Self) -> cmp::Ordering {
        // `Heap4` is a min-heap: pop largest `critical_height` first, then deepest `chain_height`,
        // then largest own `work`, then smallest `id` (100% deterministic, Rule 25).
        other
            .critical_height
            .cmp(&self.critical_height)
            .then_with(|| other.chain_height.cmp(&self.chain_height))
            .then_with(|| other.work.cmp(&self.work))
            .then_with(|| self.id.cmp(&other.id))
    }
}

/// Parallelism and Wave-0 pre-pass metrics recorded for `Stage::Names` (profile/stats).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct NamesParallelStats {
    pub names_parallel_preparse_ns: u64,
    pub preparsed_files: u64,
    pub preparsed_bytes: u64,
    pub outline_cache_hits: u64,
    pub outline_cache_misses: u64,
    pub names_max_in_flight: u32,
    pub completed_tasks: u64,
    pub total_busy_ns: u64,
    pub min_start_ns: u64,
    pub max_end_ns: u64,
    #[cfg(test)]
    pub names_avg_parallelism: f64,
}

impl NamesParallelStats {
    /// Updates live concurrency & timing spans when a `Names` worker completes.
    pub fn record_task(&mut self, start_ns: u64, end_ns: u64) {
        let dur = end_ns.saturating_sub(start_ns);
        self.total_busy_ns = self.total_busy_ns.saturating_add(dur);
        if self.completed_tasks == 0 {
            self.min_start_ns = start_ns;
            self.max_end_ns = end_ns;
        } else {
            if start_ns < self.min_start_ns {
                self.min_start_ns = start_ns;
            }
            if end_ns > self.max_end_ns {
                self.max_end_ns = end_ns;
            }
        }
        self.completed_tasks = self.completed_tasks.saturating_add(1);
        #[cfg(test)]
        self.recompute_avg();
    }

    /// Updates the high-water concurrency watermark (`names_max_in_flight`).
    pub fn note_in_flight(&mut self, live: u32) {
        if live > self.names_max_in_flight {
            self.names_max_in_flight = live;
        }
    }

    /// Refreshes Wave-0 pre-pass and outline-cache counters from a single stage-wide cache.
    pub fn apply_preparse(&mut self, preparse: PreparseStats) {
        self.names_parallel_preparse_ns = preparse.preparse_ns;
        self.preparsed_files = preparse.preparsed_files;
        self.preparsed_bytes = preparse.preparsed_bytes;
        self.outline_cache_hits = preparse.hits;
        self.outline_cache_misses = preparse.misses;
    }

    /// Accumulates Wave-0 pre-pass and outline-cache counters across independent `run_phase` waves.
    pub fn add_preparse(&mut self, preparse: PreparseStats) {
        self.names_parallel_preparse_ns = self.names_parallel_preparse_ns.saturating_add(preparse.preparse_ns);
        self.preparsed_files = self.preparsed_files.saturating_add(preparse.preparsed_files);
        self.preparsed_bytes = self.preparsed_bytes.saturating_add(preparse.preparsed_bytes);
        self.outline_cache_hits = self.outline_cache_hits.saturating_add(preparse.hits);
        self.outline_cache_misses = self.outline_cache_misses.saturating_add(preparse.misses);
    }

    /// Recomputes `names_avg_parallelism = total_busy_ns / wall_ns` without numeric `as` casts.
    #[cfg(test)]
    fn recompute_avg(&mut self) {
        let wall_ns = self.max_end_ns.saturating_sub(self.min_start_ns);
        if wall_ns == 0 {
            self.names_avg_parallelism = 0.0;
            return;
        }
        // Compute scaled integer hundredths (`busy * 100 / wall`) to avoid floating-point rounding.
        let scaled = u128::from(self.total_busy_ns)
            .saturating_mul(100)
            .checked_div(u128::from(wall_ns))
            .unwrap_or(0);
        let clamped = u32::try_from(scaled).unwrap_or(u32::MAX);
        self.names_avg_parallelism = f64::from(clamped) / 100.0;
    }

    /// Formats one concise profile line reporting Wave-0 pre-pass + Kahn parallelism metrics.
    #[cfg(test)]
    pub fn write_profile_line(&self, text: &mut impl core::fmt::Write) -> core::fmt::Result {
        writeln!(
            text,
            "names parallel: names_parallel_preparse_ms={}, names_max_in_flight={}, names_avg_parallelism={:.2}x (tasks={}, preparsed_files={}, preparsed_bytes={}, outline_cache_hits={}, outline_cache_misses={})",
            self.names_parallel_preparse_ns / 1_000_000,
            self.names_max_in_flight,
            self.names_avg_parallelism,
            self.completed_tasks,
            self.preparsed_files,
            self.preparsed_bytes,
            self.outline_cache_hits,
            self.outline_cache_misses,
        )
    }
}

/// A graph that cannot be scheduled with dense 32-bit node IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KahnError {
    TooManyNodes { count: usize },
    InvalidDependency { node: usize, dependency: usize },
    Cycle { stuck: usize },
}

/// Only a node returned by `pop_ready` can complete, exactly once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KahnCompleteError {
    OutOfBounds { node: usize },
    NotDispatched { node: usize },
    AlreadyCompleted { node: usize },
}

#[derive(Clone, Copy)]
enum NodeState {
    // Includes ready nodes until the coordinator actually dispatches them.
    Pending,
    Dispatched,
    Completed,
}

/// Pure sans-IO Kahn forward-wake priority DAG scheduler (zero fixed wavefront barriers).
///
/// Tracks atomic `remaining_deps[node]` + reverse CSR `dependents[node]` + Graham/Hu Critical-Path
/// + LPT `Heap4` ready queue. Decrementing a dependent's counter to `0` immediately pushes it onto
/// the ready worklist without waiting for any slow sibling in the same topological level.
pub struct KahnScheduler<'a> {
    states: Vec<NodeState, Alloc<'a>>,
    remaining_deps: Vec<AtomicU32, Alloc<'a>>,
    dependents_offsets: Vec<usize, Alloc<'a>>,
    dependents_items: Vec<u32, Alloc<'a>>,
    priorities: Vec<KahnPriority, Alloc<'a>>,
    ready: Heap4<KahnPriority, Alloc<'a>>,
}

impl<'a> KahnScheduler<'a> {
    /// Builds the Kahn forward-wake scheduler in `O(V + E log(1 + D) + R log(1 + R))` worst-case time.
    /// For `V` nodes, sorting dependency rows processes `E` entries with maximum row length `D`
    /// before deduplication. Seeding the ready heap takes `R` pushes for `R` roots.
    ///
    /// Computes the exact bottom-up Graham/Hu
    /// `critical_height(u) = work(u) + max_{v in dependents(u)} critical_height(v)` and seeds
    /// `ready` with all `in_degree == 0` root nodes. Rejects oversized graphs, invalid edges and cycles.
    pub fn new<I>(
        count: usize,
        edges_of: impl Fn(usize) -> I,
        work_of: impl Fn(usize) -> u64,
        alloc: Alloc<'a>,
    ) -> Result<Self, KahnError>
    where
        I: IntoIterator<Item = usize>,
    {
        let node_count = u32::try_from(count).map_err(|_| KahnError::TooManyNodes { count })?;
        let mut deps_offsets = Vec::with_capacity_in(count.saturating_add(1), alloc);
        let mut deps_items = Vec::with_capacity_in(count.saturating_mul(2), alloc);
        let mut in_deg = Vec::with_capacity_in(count, alloc);
        let mut rev_deg = Vec::from_elem_in(0u32, count, alloc);
        let mut row = Vec::new_in(alloc);

        for u in 0..count {
            deps_offsets.push(deps_items.len());
            row.clear();
            for dependency in edges_of(u) {
                let invalid = KahnError::InvalidDependency { node: u, dependency };
                if dependency >= count {
                    return Err(invalid);
                }
                row.push(u32::try_from(dependency).map_err(|_| invalid)?);
            }
            row.sort_unstable();
            row.dedup();
            deps_items.extend_from_slice(&row);
            // A deduplicated row contains at most node_count distinct dependencies.
            in_deg.push(u32::try_from(row.len()).map_err(|_| KahnError::TooManyNodes { count })?);
            for &dep_u32 in row.iter() {
                if let Some(slot) = rev_deg.get_mut(idx(dep_u32)) {
                    *slot = slot.saturating_add(1);
                }
            }
        }
        deps_offsets.push(deps_items.len());

        // Build flat CSR reverse adjacency `dependents[dep]` in two linear passes (Rule 95).
        let mut dependents_offsets = Vec::with_capacity_in(count.saturating_add(1), alloc);
        let mut acc = 0usize;
        dependents_offsets.push(0);
        for &deg in rev_deg.iter() {
            acc = acc.saturating_add(idx(deg));
            dependents_offsets.push(acc);
        }
        let mut cursor = Vec::with_capacity_in(count, alloc);
        if let Some(starts) = dependents_offsets.get(0..count) {
            cursor.extend_from_slice(starts);
        }
        let mut dependents_items = Vec::from_elem_in(0u32, deps_items.len(), alloc);
        for u_u32 in 0..node_count {
            let u = idx(u_u32);
            let from = deps_offsets.get(u).copied().unwrap_or(0);
            let to = deps_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            for &dep_u32 in deps_items.get(from..to).unwrap_or(&[]) {
                if let Some(pos) = cursor.get_mut(idx(dep_u32)) {
                    if let Some(dst) = dependents_items.get_mut(*pos) {
                        *dst = u_u32;
                        *pos = pos.saturating_add(1);
                    }
                }
            }
        }

        // Kahn topological sort to verify acyclicity and compute reverse-topo bottom-up critical height.
        let mut rem = Vec::with_capacity_in(count, alloc);
        rem.extend_from_slice(&in_deg);
        let mut topo = Vec::with_capacity_in(count, alloc);
        for u_u32 in 0..node_count {
            if rem.get(idx(u_u32)) == Some(&0) {
                topo.push(u_u32);
            }
        }
        let mut head = 0usize;
        while let Some(&u_u32) = topo.get(head) {
            head = head.saturating_add(1);
            let u = idx(u_u32);
            let from = dependents_offsets.get(u).copied().unwrap_or(0);
            let to = dependents_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            for &v_u32 in dependents_items.get(from..to).unwrap_or(&[]) {
                if let Some(left) = rem.get_mut(idx(v_u32)) {
                    *left = left.saturating_sub(1);
                    if *left == 0 {
                        topo.push(v_u32);
                    }
                }
            }
        }
        if topo.len() < count {
            let stuck = rem.iter().position(|&left| left > 0).unwrap_or(0);
            return Err(KahnError::Cycle { stuck });
        }

        // Exact Graham/Hu critical-path + LPT priority in reverse topological order.
        let mut priorities = Vec::from_elem_in(
            KahnPriority { critical_height: 0, chain_height: 0, work: 0, id: 0 },
            count,
            alloc,
        );
        for &u_u32 in topo.iter().rev() {
            let u = idx(u_u32);
            let from = dependents_offsets.get(u).copied().unwrap_or(0);
            let to = dependents_offsets.get(u.saturating_add(1)).copied().unwrap_or(from);
            let children = dependents_items.get(from..to).unwrap_or(&[]);
            let own_work = work_of(u).max(1);
            let mut max_child_height = 0u64;
            let mut max_child_chain = 0u32;
            for &v_u32 in children {
                if let Some(pv) = priorities.get(idx(v_u32)) {
                    max_child_height = max_child_height.max(pv.critical_height);
                    max_child_chain = max_child_chain.max(pv.chain_height);
                }
            }
            if let Some(pu) = priorities.get_mut(u) {
                *pu = KahnPriority {
                    critical_height: own_work.saturating_add(max_child_height),
                    chain_height: 1u32.saturating_add(max_child_chain),
                    work: own_work,
                    id: u_u32,
                };
            }
        }

        // Initialize atomic `remaining_deps` and seed `Heap4` with all `in_degree == 0` roots.
        let mut remaining_deps = Vec::with_capacity_in(count, alloc);
        let mut ready = Heap4::new_in(alloc);
        for u in 0..count {
            let deg = in_deg.get(u).copied().unwrap_or(0);
            remaining_deps.push(AtomicU32::new(deg));
            if deg == 0 {
                if let Some(&prio) = priorities.get(u) {
                    ready.push(prio);
                }
            }
        }

        Ok(Self {
            states: Vec::from_elem_in(NodeState::Pending, count, alloc),
            remaining_deps,
            dependents_offsets,
            dependents_items,
            priorities,
            ready,
        })
    }

    #[cfg(test)]
    #[inline]
    pub fn dependents_of(&self, u: usize) -> &[u32] {
        let Some(pair) = self.dependents_offsets.get(u..u.saturating_add(2)) else {
            return &[];
        };
        self.dependents_items.get(pair[0]..pair[1]).unwrap_or(&[])
    }

    #[cfg(test)]
    #[inline]
    pub fn remaining_deps(&self, u: usize) -> u32 {
        self.remaining_deps
            .get(u)
            .map_or(0, |counter| counter.load(Ordering::Acquire))
    }

    #[cfg(test)]
    #[inline]
    pub fn priority_of(&self, u: usize) -> Option<KahnPriority> {
        self.priorities.get(u).copied()
    }

    /// Dispatches the highest-priority ready node.
    pub fn pop_ready(&mut self) -> Option<usize> {
        let node = idx(self.ready.pop()?.id);
        *self.states.get_mut(node)? = NodeState::Dispatched;
        Some(node)
    }

    /// Marks `node` completed and atomically decrements each direct dependent's
    /// `remaining_deps` counter. Enqueues children whose counters reach zero and
    /// returns the number woken. Invalid completions leave scheduler state unchanged.
    pub fn complete(&mut self, node: usize) -> Result<usize, KahnCompleteError> {
        let state = self.states.get_mut(node).ok_or(KahnCompleteError::OutOfBounds { node })?;
        match state {
            NodeState::Pending => return Err(KahnCompleteError::NotDispatched { node }),
            NodeState::Completed => return Err(KahnCompleteError::AlreadyCompleted { node }),
            NodeState::Dispatched => *state = NodeState::Completed,
        }
        let mut woken = 0usize;
        let from = self.dependents_offsets.get(node).copied().unwrap_or(0);
        let to = self.dependents_offsets.get(node.saturating_add(1)).copied().unwrap_or(from);
        let children = self.dependents_items.get(from..to).unwrap_or(&[]);
        for &child_u32 in children {
            let child = idx(child_u32);
            if let Some(counter) = self.remaining_deps.get(child) {
                // Each deduplicated edge contributes one count and is visited exactly once.
                if counter.fetch_sub(1, Ordering::AcqRel) == 1 {
                    if let Some(&prio) = self.priorities.get(child) {
                        self.ready.push(prio);
                        woken = woken.saturating_add(1);
                    }
                }
            }
        }
        Ok(woken)
    }

    #[cfg(test)]
    #[inline]
    pub fn in_flight(&self) -> usize {
        self.states.iter().filter(|state| matches!(state, NodeState::Dispatched)).count()
    }

    #[cfg(test)]
    #[inline]
    pub fn completed(&self) -> usize {
        self.states.iter().filter(|state| matches!(state, NodeState::Completed)).count()
    }

    #[cfg(test)]
    #[inline]
    pub fn ready_len(&self) -> usize {
        self.ready.len()
    }

    #[cfg(test)]
    #[inline]
    pub fn is_done(&self) -> bool {
        self.completed() == self.remaining_deps.len()
    }
}

/// Weight each node by source size and fanout plus the longest dependent path.
/// Supply the nodes in dependency-first order.
pub fn reweight_critical_heights<'a, 'mem>(
    count: usize,
    topo: &[u32],
    dependents_of: impl Fn(usize) -> &'a [u32],
    crate_source_bytes: &[u64],
    alloc: Alloc<'mem>,
) -> Vec<u64, Alloc<'mem>> {
    let mut heights = Vec::from_elem_in(0u64, count, alloc);
    for &u_u32 in topo.iter().rev() {
        let u = idx(u_u32);
        let dependents = dependents_of(u);
        let fanout = u64::try_from(dependents.len()).unwrap_or(u64::MAX);
        let source_kib = crate_source_bytes.get(u).copied().unwrap_or(0) / 1024;
        // Every crate contributes at least 1 unit so `critical_height` strictly increases along
        // every dependency edge (`core > alloc > std > ...`), while larger LPT crates and
        // high-fanout hubs outrank smaller leaves at the same chain depth.
        let own_work = 1u64.saturating_add(source_kib).saturating_add(fanout.saturating_mul(4));
        let mut max_child = 0u64;
        for &v_u32 in dependents {
            max_child = max_child.max(heights.get(idx(v_u32)).copied().unwrap_or(0));
        }
        if let Some(slot) = heights.get_mut(u) {
            *slot = own_work.saturating_add(max_child);
        }
    }
    heights
}

#[cfg(test)]
mod tests {
    use blaze_own::{String, Vec, testing::heap};

    use super::{KahnCompleteError, KahnError, KahnScheduler, NamesParallelStats, OutlineCacheKey, PreparseStats};

    const MS: u64 = 1_000_000;

    #[test]
    fn kahn_rejects_undispatched_and_unknown_nodes() -> Result<(), KahnError> {
        let mut sched = KahnScheduler::new(3, |u| u.checked_sub(1), |_| 1, heap().alloc())?;
        assert_eq!(sched.complete(0), Err(KahnCompleteError::NotDispatched { node: 0 }));
        assert_eq!(sched.pop_ready(), Some(0));
        assert_eq!(sched.complete(1), Err(KahnCompleteError::NotDispatched { node: 1 }));
        for node in [3, usize::MAX] {
            assert_eq!(sched.complete(node), Err(KahnCompleteError::OutOfBounds { node }));
        }
        assert_eq!(sched.in_flight(), 1);
        assert_eq!(sched.completed(), 0);
        assert_eq!(sched.remaining_deps(1), 1);
        assert_eq!(sched.remaining_deps(2), 1);
        assert_eq!(sched.pop_ready(), None);
        assert_eq!(sched.complete(0), Ok(1));
        assert_eq!(sched.pop_ready(), Some(1));
        Ok(())
    }

    #[test]
    fn kahn_duplicate_completion_cannot_wake_a_join_or_underflow_it() -> Result<(), KahnError> {
        let mut sched = KahnScheduler::new(3, |u| if u == 2 { 0..2 } else { 0..0 }, |_| 1, heap().alloc())?;
        assert_eq!(sched.pop_ready(), Some(0));
        assert_eq!(sched.pop_ready(), Some(1));
        assert_eq!(sched.complete(0), Ok(0));
        let duplicate = Err(KahnCompleteError::AlreadyCompleted { node: 0 });
        assert_eq!(sched.complete(0), duplicate);
        assert_eq!(sched.in_flight(), 1);
        assert_eq!(sched.completed(), 1);
        assert_eq!(sched.remaining_deps(2), 1);
        assert_eq!(sched.pop_ready(), None);
        assert_eq!(sched.complete(1), Ok(1));
        assert_eq!(sched.complete(0), duplicate);
        assert_eq!(sched.remaining_deps(2), 0);
        assert_eq!(sched.pop_ready(), Some(2));
        assert_eq!(sched.complete(2), Ok(0));
        assert!(sched.is_done());
        Ok(())
    }

    #[test]
    fn kahn_rejects_invalid_edges_and_oversized_graphs() {
        for dependency in [2, usize::MAX] {
            assert_eq!(
                KahnScheduler::new(2, |_| [dependency], |_| 1, heap().alloc()).err(),
                Some(KahnError::InvalidDependency { node: 0, dependency }),
            );
        }
        if let Some(count) = bstd::int::idx(u32::MAX).checked_add(1) {
            assert_eq!(
                KahnScheduler::new(count, |_| core::iter::empty(), |_| 1, heap().alloc()).err(),
                Some(KahnError::TooManyNodes { count }),
            );
        }
    }

    /// Rule 23 Wavefront-Elimination Causal Test:
    /// Chain `A(10ms) -> B(10ms)` alongside sibling `C(100ms)` at level 0 with 2 workers.
    /// Fixed topological wavefront takes `100 + 10 = 110ms` (`B` waits for `C`).
    /// Kahn forward-wake decrements `remaining_deps[B]` to 0 the exact millisecond `A` completes
    /// at `10ms`, starting `B` BEFORE `C` finishes (`B_start == 10ms < C_end == 100ms`) for total
    /// makespan `100ms`.
    #[test]
    fn kahn_forward_wake_eliminates_fixed_wavefront_barrier_makespan() {
        // Nodes: 0 = A (10ms), 1 = B (10ms, depends on A), 2 = C (100ms, independent root).
        let edges: [&[usize]; 3] = [&[], &[0], &[]];
        let durations: [u64; 3] = [10 * MS, 10 * MS, 100 * MS];
        let alloc = heap().alloc();
        let Ok(mut sched) = KahnScheduler::new(
            3,
            |u| edges[u].iter().copied(),
            |u| durations[u] / MS,
            alloc,
        ) else { panic!("acyclic graph") };
        assert_eq!(sched.remaining_deps(0), 0);
        assert_eq!(sched.remaining_deps(1), 1);
        assert_eq!(sched.remaining_deps(2), 0);
        assert_eq!(sched.dependents_of(0), &[1]);

        let workers = 2usize;
        let mut stats = NamesParallelStats::default();
        let mut running = Vec::new_in(alloc);
        let mut starts = [u64::MAX; 3];
        let mut ends = [0u64; 3];
        let mut now = 0u64;

        // Dispatch initial ready roots at t = 0.
        while running.len() < workers {
            let Some(u) = sched.pop_ready() else { break };
            starts[u] = now;
            running.push((u, now, now + durations[u]));
            stats.note_in_flight(u32::try_from(running.len()).unwrap_or(u32::MAX));
        }
        assert_eq!(running.len(), 2, "both roots A and C run immediately at t = 0");
        assert_eq!(sched.in_flight(), 2);

        while !running.is_empty() {
            // Advance virtual clock to the earliest completing worker (zero wavefront wait).
            let Some((min_pos, _)) = running
                .iter()
                .enumerate()
                .min_by_key(|&(_, &(u, _, end))| (end, u))
            else { panic!("non-empty running") };
            let (u, start, end) = running.remove_swap(min_pos);
            now = end;
            ends[u] = end;
            let woken = sched.complete(u);
            assert_eq!(woken, Ok(usize::from(u == 0)), "only A wakes dependent B");
            stats.record_task(start, end);
            if u == 0 {
                assert_eq!(sched.remaining_deps(1), 0);
            }
            while running.len() < workers {
                let Some(next) = sched.pop_ready() else { break };
                starts[next] = now;
                running.push((next, now, now + durations[next]));
                stats.note_in_flight(u32::try_from(running.len()).unwrap_or(u32::MAX));
            }
        }

        assert!(sched.is_done());
        assert_eq!(sched.completed(), 3);
        let kahn_makespan = ends.into_iter().max().unwrap_or(0);
        assert_eq!(starts[1], 10 * MS, "B must start at 10ms the instant A finishes");
        assert!(starts[1] < ends[2], "B must start strictly BEFORE slow sibling C finishes (10ms < 100ms)");
        assert_eq!(kahn_makespan, 100 * MS, "Kahn forward-wake makespan must be 100ms");

        // Planted fixed-wavefront control (Rule 23): level 0 waits for max(A=10ms, C=100ms) = 100ms
        // before starting level 1 (B=10ms), yielding 110ms > 100ms.
        let wavefront_level0_end = durations[0].max(durations[2]);
        let wavefront_makespan = wavefront_level0_end + durations[1];
        assert_eq!(wavefront_makespan, 110 * MS);
        assert!(kahn_makespan < wavefront_makespan, "Kahn forward-wake must beat fixed-wavefront barrier");

        assert_eq!(stats.names_max_in_flight, 2);
        assert!((stats.names_avg_parallelism - 1.20).abs() < 0.01, "avg parallelism = (10+10+100)/100 = 1.20x, got {}", stats.names_avg_parallelism);
    }

    /// Critical-Path Longest-Remaining-Chain + LPT source-bytes priority test:
    /// 1. Given `core` (deep chain height 5) vs leaf `tiny` (height 1) both ready at t = 0,
    ///    `core` ALWAYS pops first.
    /// 2. Given equal-depth crates `heavy` (100 KiB) vs `light` (2 KiB) both ready at t = 0,
    ///    `heavy` ALWAYS pops first (LPT).
    #[test]
    fn kahn_critical_path_pops_deep_chain_and_heavy_lpt_first() {
        // 0: tiny (leaf, height 1)
        // 1: core -> 2: alloc -> 3: std -> 4: syn -> 5: app (deep chain height 5)
        // 6: light (leaf, 2 KiB)
        // 7: heavy (leaf, 100 KiB)
        let edges: [&[usize]; 8] = [
            &[],
            &[],
            &[1],
            &[2],
            &[3],
            &[4],
            &[],
            &[],
        ];
        let work_kib: [u64; 8] = [1, 10, 10, 10, 10, 10, 2, 100];
        let alloc = heap().alloc();
        let Ok(mut sched) = KahnScheduler::new(
            edges.len(),
            |u| edges[u].iter().copied(),
            |u| work_kib[u],
            alloc,
        ) else { panic!("acyclic") };

        // Verify Graham/Hu critical heights & chain heights.
        let Some(core_p) = sched.priority_of(1) else { panic!("core prio") };
        let Some(tiny_p) = sched.priority_of(0) else { panic!("tiny prio") };
        assert_eq!(core_p.chain_height, 5);
        assert_eq!(tiny_p.chain_height, 1);
        assert_eq!(core_p.critical_height, 50);

        // With equal-work roots (all work = 1), deep chain `core` (height 5) pops strictly before leaf `tiny` (height 1).
        let Ok(mut unit_sched) = KahnScheduler::new(edges.len(), |u| edges[u].iter().copied(), |_| 1, alloc) else { panic!("acyclic") };
        assert_eq!(unit_sched.pop_ready(), Some(1), "deep chain root core (height 5) must pop FIRST over leaves");

        // With LPT weights, `heavy` (100 KiB) > `core` (50 KiB chain) > `light` (2 KiB) > `tiny` (1 KiB).
        assert_eq!(sched.pop_ready(), Some(7), "heaviest LPT critical_height pops first");
        assert_eq!(sched.pop_ready(), Some(1), "deep chain core pops ahead of light/tiny leaves");
        assert_eq!(sched.pop_ready(), Some(6), "light (2 KiB) pops ahead of tiny (1 KiB)");
        assert_eq!(sched.pop_ready(), Some(0), "tiny (1 KiB) pops last");
        assert_eq!(sched.pop_ready(), None);
    }

    /// Deterministic Simulation Test (Rule 43): shuffled completion orders across 64 seeds and
    /// worker widths 1..=8 over a 24-node diamond/multi-chain DAG. Verifies zero deadlocks,
    /// zero missed wakes, exact-once execution, topological soundness, and cycle refusal.
    #[test]
    fn kahn_scheduler_shuffled_completions_zero_deadlock_zero_missed_wake_dst() {
        // 24-node realistic diamond + multi-chain crate DAG (strictly acyclic: deps < u).
        let alloc = heap().alloc();
        let mut edges: [Vec<usize, _>; 24] = core::array::from_fn(|_| Vec::new_in(alloc));
        let n = edges.len();
        // Chain 0 -> 1 -> 2 -> 3 (core -> alloc -> std -> proc_macro)
        edges[1].push(0);
        edges[2].extend_from_slice(&[0, 1]);
        edges[3].extend_from_slice(&[0, 2]);
        // Layer of mid-tier crates depending on combinations of core/alloc/std and earlier crates
        for u in 4..16 {
            edges[u].push(0);
            if u % 2 == 0 {
                edges[u].push(2);
            }
            if u >= 6 {
                edges[u].push(u - 3);
            }
            if u >= 9 {
                edges[u].push(u - 5);
            }
        }
        // Top-tier workspace crates converging from diamonds
        for u in 16..n {
            edges[u].extend_from_slice(&[0, 2, u - 4, u - 8, (u * 3) % 12]);
        }

        for seed in 0u64..64 {
            let mut rng = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(1);
            let mut next_u64 = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            let workers = usize::try_from((next_u64() % 8) + 1).unwrap_or(1);
            let Ok(mut sched) = KahnScheduler::new(
                n,
                |u| edges[u].iter().copied(),
                |u| u64::try_from((u % 7) + 1).unwrap_or(1),
                alloc,
            ) else { panic!("acyclic 24-node DAG") };

            let mut running = Vec::new_in(alloc);
            let mut exec_count = [0u32; 24];
            let mut finish_step = [0u64; 24];
            let mut start_step = [0u64; 24];
            let mut step = 1u64;

            loop {
                while running.len() < workers {
                    let Some(u) = sched.pop_ready() else { break };
                    assert_eq!(exec_count[u], 0, "seed {seed}: node {u} dispatched twice");
                    // Topological invariant: every dependency must already have completed.
                    for &dep in edges[u].iter() {
                        assert_eq!(exec_count[dep], 1, "seed {seed}: node {u} started before dep {dep} completed");
                        assert!(finish_step[dep] <= step, "seed {seed}: dep {dep} finished after {u} started");
                    }
                    start_step[u] = step;
                    running.push(u);
                }
                if running.is_empty() {
                    break;
                }
                // Pick an arbitrary shuffled completion from the in-flight set.
                let pick = usize::try_from(next_u64() % u64::try_from(running.len()).unwrap_or(1)).unwrap_or(0);
                let done_u = running.remove_swap(pick);
                step = step.saturating_add(1);
                exec_count[done_u] = exec_count[done_u].saturating_add(1);
                finish_step[done_u] = step;
                assert!(sched.complete(done_u).is_ok());
            }

            assert!(sched.is_done(), "seed {seed}: scheduler deadlocked ({}/{n} completed)", sched.completed());
            assert_eq!(sched.in_flight(), 0);
            assert_eq!(sched.ready_len(), 0);
            for u in 0..n {
                assert_eq!(exec_count[u], 1, "seed {seed}: node {u} must execute exactly once");
                assert_eq!(sched.remaining_deps(u), 0, "seed {seed}: node {u} must have 0 remaining deps");
                assert!(start_step[u] < finish_step[u]);
            }
        }

        // Cycle refusal including 1-node self-loops (Rule 18).
        let self_loop: [&[usize]; 1] = [&[0]];
        assert_eq!(
            KahnScheduler::new(1, |u| self_loop[u].iter().copied(), |_| 1, alloc).err(),
            Some(KahnError::Cycle { stuck: 0 }),
        );
        let cyclic: [&[usize]; 3] = [&[2], &[0], &[1]];
        assert!(KahnScheduler::new(3, |u| cyclic[u].iter().copied(), |_| 1, alloc).is_err());
    }

    #[test]
    fn outline_identity_includes_source_edition_and_extensions() {
        let src_a = "pub fn alpha(x: u32) -> u32 { x + 1 }\npub struct S;\n";
        let src_b = "pub fn beta() {}\n";
        let k_a_2021 = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2021, blaze_zir::Extensions::NONE);
        let k_a_2024 = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2024, blaze_zir::Extensions::NONE);
        let k_a_ext = OutlineCacheKey::of(src_a, blaze_surface::Edition::E2021, blaze_zir::Extensions::ALL_BLAZE);
        let k_b_2021 = OutlineCacheKey::of(src_b, blaze_surface::Edition::E2021, blaze_zir::Extensions::NONE);
        assert_ne!(k_a_2021, k_a_2024, "edition must be part of outline cache key");
        assert_ne!(k_a_2021, k_a_ext, "extensions must be part of outline cache key");
        assert_ne!(k_a_2021, k_b_2021, "source digest must be part of outline cache key");
    }

    #[test]
    fn profile_tracks_start_at_zero_and_parallelism() {
        let mut pstats = NamesParallelStats::default();
        pstats.apply_preparse(PreparseStats {
            preparsed_files: 120,
            preparsed_bytes: 512_000,
            preparse_ns: 15 * MS,
            hits: 118,
            misses: 2,
        });
        pstats.note_in_flight(16);
        // Verify start_ns == 0 is preserved even when a later task starts at > 0.
        pstats.record_task(0, 100 * MS);
        pstats.record_task(10 * MS, 20 * MS);
        assert_eq!(pstats.min_start_ns, 0, "start_ns == 0 must not be overwritten by later tasks");
        assert!((pstats.names_avg_parallelism - 1.10).abs() < 0.01, "expected (100+10)/100 = 1.10x, got {}", pstats.names_avg_parallelism);
        let mut line = String::new_in(heap().alloc());
        assert_eq!(pstats.write_profile_line(&mut line), Ok(()));
        assert!(line.contains("names_parallel_preparse_ms=15"), "{line}");
        assert!(line.contains("names_max_in_flight=16"), "{line}");
        assert!(line.contains("names_avg_parallelism=1.10x"), "{line}");
    }
}
