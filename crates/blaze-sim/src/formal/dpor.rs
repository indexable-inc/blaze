//! Optimal Source-DPOR (Dynamic Partial-Order Reduction) concurrent explorer.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` implementation of
//! Abdulla, Aronis, Jonsson & Sagonas (POPL 2014 / JACM 2017):
//!
//! - Models concurrent executions as transitions tagged with `(ThreadId, Access)` where
//!   `Access` is `Read(ObjId)`, `Write(ObjId)`, or `AtomicRmw(ObjId)`.
//! - Computes the exact happens-before partial order `<_{hb}` over each maximal execution,
//!   identifies immediate reversible races, and inserts minimal race-reversal sequences into
//!   sleep-filtered **wakeup trees** (Source-DPOR).
//! - Explores exactly one representative trace per Mazurkiewicz trace equivalence class (e.g.,
//!   `N` independent threads explore **`1`** trace instead of `N!`) while still deterministically
//!   visiting every real data race / lost update.
//! - 100% iterative (explicit DFS stack, zero recursion) with zero stored allocators
//!   (`CompactVec` + `Alloc` + `DropWith`).

#![blaze::sans_io]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};

pub use super::ThreadId;

/// Maximum number of concurrent threads supported by one DPOR exploration (`u64` sleep bitset).
pub const MAX_THREADS: u16 = 64;

/// Sentinel index for absent wakeup-tree children/siblings.
const NO_NODE: u32 = u32::MAX;

/// Identifier of a shared memory location, lock, slot, or atomic object.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ObjId(pub u32);

/// Memory/synchronization access kind performed by one concurrent transition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Access {
    /// Shared read of `ObjId` (commutes with other `Read`s of the same object).
    Read(ObjId),
    /// Exclusive write to `ObjId` (conflicts with any access to the same object).
    Write(ObjId),
    /// Atomic read-modify-write on `ObjId` (conflicts with any access to the same object).
    AtomicRmw(ObjId),
}

impl Access {
    /// Target object accessed by this transition.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn obj(self) -> ObjId {
        match self {
            Access::Read(id) | Access::Write(id) | Access::AtomicRmw(id) => id,
        }
    }

    /// Whether this access mutates its target object (`Write` or `AtomicRmw`).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn is_mutating(self) -> bool {
        match self {
            Access::Read(_) => false,
            Access::Write(_) | Access::AtomicRmw(_) => true,
        }
    }

    /// Returns `true` iff `self` and `other` access the same [`ObjId`] and at least one mutates it.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn conflicts_with(self, other: Access) -> bool {
        self.obj().0 == other.obj().0 && (self.is_mutating() || other.is_mutating())
    }
}

/// One executed transition in a concurrent trace: thread identity plus its memory access.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Event {
    /// Thread that executed the transition.
    pub thread: ThreadId,
    /// Shared-object access performed by the transition.
    pub access: Access,
}

impl Event {
    /// Constructs a new [`Event`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new(thread: ThreadId, access: Access) -> Event {
        Event { thread, access }
    }

    /// Returns `true` iff `self` and `other` are dependent (same thread or conflicting accesses).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn dependent_with(self, other: Event) -> bool {
        self.thread.0 == other.thread.0 || self.access.conflicts_with(other.access)
    }
}

/// Deterministic concurrent model driven by [`explore`]. Independent transitions must commute
/// and preserve each other's enabledness. Safety must be invariant under swapping independent
/// transitions (include any shared observation in the modeled dependencies).
pub trait ConcurrentModel {
    /// Snapshotable concurrent machine state (registers, shared memory, thread program counters).
    type State: Clone;
    /// Typed safety violation returned when an invariant fails.
    type Violation: Copy + Eq;

    /// Initial state before any transition executes.
    fn initial_state(&self) -> Self::State;

    /// Total number of threads `0..thread_count()` (must be `<= MAX_THREADS`).
    fn thread_count(&self) -> u16;

    /// Returns the access of `thread`'s next enabled transition in `state`, or `None` if `thread`
    /// is finished or blocked.
    fn next_access(&self, state: &Self::State, thread: ThreadId) -> Option<Access>;

    /// Executes `thread`'s enabled transition in `state`.
    fn step(&self, state: &mut Self::State, thread: ThreadId);

    /// Checks safety invariants on `state`. `terminated` is `true` when no thread is enabled.
    fn check(&self, state: &Self::State, terminated: bool) -> Result<(), Self::Violation>;
}

/// Explicit progress bounds for [`explore`] (rule 18 `bounded-progress`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DporConfig {
    /// Maximum number of maximal traces to explore before stopping with `BoundExceeded`.
    pub max_traces: u64,
    /// Maximum trace length (transitions per execution).
    pub max_depth: usize,
    /// Maximum number of wakeup-tree nodes allocated across the search.
    pub max_wut_nodes: usize,
}

impl DporConfig {
    /// Sensible bounded defaults (`100_000` traces, depth `256`, `65_536` wakeup-tree nodes).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new() -> DporConfig {
        DporConfig { max_traces: 100_000, max_depth: 256, max_wut_nodes: 65_536 }
    }
}

impl Default for DporConfig {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    fn default() -> DporConfig {
        DporConfig::new()
    }
}

/// Telemetry returned by [`explore`] for verifying Mazurkiewicz state-space collapse.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct DporStats {
    /// Number of complete maximal traces explored.
    pub traces_explored: u64,
    /// Number of sleep-set blocked (redundant) branches pruned before termination.
    pub sleep_blocked: u64,
    /// Number of immediate reversible races detected across explored traces.
    pub races_detected: u64,
    /// Total number of individual thread transitions stepped.
    pub transitions_executed: u64,
    /// Maximum trace length reached during exploration.
    pub max_depth_reached: usize,
}

/// Which explicit budget halted [`explore`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DporBound {
    /// Reached [`DporConfig::max_traces`].
    MaxTraces,
    /// Reached [`DporConfig::max_depth`].
    MaxDepth,
    /// Reached [`DporConfig::max_wut_nodes`].
    MaxWutNodes,
}

/// Setup or runtime error during [`explore`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DporError {
    /// `model.thread_count()` exceeded [`MAX_THREADS`].
    TooManyThreads { count: u16, max: u16 },
    /// A scheduled wakeup-tree transition was not enabled when reached (violates independence).
    TransitionDisabled { depth: usize, thread: ThreadId },
    /// Underlying explicit allocator refused growth.
    AllocFailure,
}

/// Outcome of an Optimal Source-DPOR exploration.
#[blaze::linear]
pub enum DporOutcome<V> {
    /// Every Mazurkiewicz equivalence class satisfied [`ConcurrentModel::check`].
    Safe { stats: DporStats },
    /// Found a counterexample trace violating [`ConcurrentModel::check`].
    Violation { violation: V, trace: CompactVec<Event>, stats: DporStats },
    /// Exploration halted cleanly at a configured bound without finding a violation.
    BoundExceeded { bound: DporBound, stats: DporStats },
}

impl<V> DporOutcome<V> {
    /// Exploration statistics regardless of outcome.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn stats(&self) -> DporStats {
        match self {
            DporOutcome::Safe { stats }
            | DporOutcome::Violation { stats, .. }
            | DporOutcome::BoundExceeded { stats, .. } => *stats,
        }
    }
}

impl<V> DropWith<Alloc<'_>> for DporOutcome<V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            DporOutcome::Safe { .. } | DporOutcome::BoundExceeded { .. } => {}
            DporOutcome::Violation { trace, .. } => trace.drop_with(alloc),
        }
    }
}

/// Compact 64-thread bitset used for sleep sets.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct ThreadSet(u64);

impl ThreadSet {
    const EMPTY: ThreadSet = ThreadSet(0);

    #[inline]
    const fn insert(&mut self, t: ThreadId) {
        self.0 |= 1u64 << t.0;
    }

    #[inline]
    const fn contains(self, t: ThreadId) -> bool {
        (self.0 & (1u64 << t.0)) != 0
    }
}

/// One node in the flat wakeup-tree arena (first-child / next-sibling linked representation).
#[derive(Clone, Copy)]
struct WutNode {
    event: Event,
    first_child: u32,
    next_sibling: u32,
}

/// One frame on the explicit iterative Source-DPOR DFS stack.
struct DfsFrame<S> {
    state: S,
    sleep: ThreadSet,
    /// Arena index of the wakeup-tree root for this prefix.
    wut_root: u32,
    /// Whether this frame has already initialized its wakeup tree upon first entry.
    entered: bool,
    /// Arena index of the currently active leftmost child being explored (`NO_NODE` if none).
    active_child: u32,
}

/// One entry on the explicit iterative stack used to search a wakeup tree for a covering leaf.
#[derive(Clone, Copy)]
struct CoverStep {
    next_child: u32,
    matched_idx: Option<usize>,
}

/// Scratch buffers owned for the duration of one [`explore`] run, freed cleanly on all exits.
#[blaze::linear]
struct Workspace<S> {
    frames: CompactVec<DfsFrame<S>>,
    trace: CompactVec<Event>,
    wut_nodes: CompactVec<WutNode>,
    hb_bits: CompactVec<u64>,
    race_v: CompactVec<Event>,
    used: CompactVec<u8>,
    cover_stack: CompactVec<CoverStep>,
}

impl<S> Workspace<S> {
    const fn new() -> Workspace<S> {
        Workspace {
            frames: CompactVec::new(),
            trace: CompactVec::new(),
            wut_nodes: CompactVec::new(),
            hb_bits: CompactVec::new(),
            race_v: CompactVec::new(),
            used: CompactVec::new(),
            cover_stack: CompactVec::new(),
        }
    }
}

impl<S> DropWith<Alloc<'_>> for Workspace<S> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Workspace { frames, trace, wut_nodes, hb_bits, race_v, used, cover_stack } = self;
        let _g6 = LinearGuard::new(cover_stack, move |v| v.drop_with(alloc));
        let _g5 = LinearGuard::new(used, move |v| v.drop_with(alloc));
        let _g4 = LinearGuard::new(race_v, move |v| v.drop_with(alloc));
        let _g3 = LinearGuard::new(hb_bits, move |v| v.drop_with(alloc));
        let _g2 = LinearGuard::new(wut_nodes, move |v| v.drop_with(alloc));
        let _g1 = LinearGuard::new(trace, move |v| v.drop_with(alloc));
        frames.drop_with(alloc);
    }
}

fn alloc_wut_node(
    nodes: &mut CompactVec<WutNode>,
    event: Event,
    max_wut_nodes: usize,
) -> Result<Option<u32>, DporError> using alloc: Alloc<'_> {
    if nodes.len() >= max_wut_nodes {
        return Ok(None);
    }
    let idx = u32::try_from(nodes.len()).map_err(|_| DporError::AllocFailure)?;
    if idx == NO_NODE {
        return Ok(None);
    }
    nodes
        .try_push(WutNode { event, first_child: NO_NODE, next_sibling: NO_NODE })
        .map_err(|_| DporError::AllocFailure)?;
    Ok(Some(idx))
}

fn append_child(nodes: &mut [WutNode], parent: u32, child: u32) -> Result<(), DporError> {
    let p_idx = usize::try_from(parent).map_err(|_| DporError::AllocFailure)?;
    let parent_node = nodes.get_mut(p_idx).ok_or(DporError::AllocFailure)?;
    if parent_node.first_child == NO_NODE {
        parent_node.first_child = child;
        return Ok(());
    }
    let mut cur = parent_node.first_child;
    loop {
        let c_idx = usize::try_from(cur).map_err(|_| DporError::AllocFailure)?;
        let node = nodes.get_mut(c_idx).ok_or(DporError::AllocFailure)?;
        if node.next_sibling == NO_NODE {
            node.next_sibling = child;
            return Ok(());
        }
        cur = node.next_sibling;
    }
}

/// Checks whether a single event `ev` is weakly initial in the remaining (unmarked) subsequence
/// of `v`: either `ev.thread` occurs in remaining `v` with no conflicting event before its first
/// occurrence (`Some(Some(idx))`), or `ev.thread` does not occur in remaining `v` and conflicts
/// with no remaining event (`Some(None)`). Returns `None` if a conflict blocks `ev`.
fn weakly_initial_step(ev: Event, v: &[Event], used: &[u8]) -> Option<Option<usize>> {
    for (i, cur) in v.iter().enumerate() {
        if *used.get(i)? != 0 {
            continue;
        }
        if cur.thread == ev.thread {
            return (cur.access == ev.access).then_some(Some(i));
        }
        if cur.access.conflicts_with(ev.access) {
            return None;
        }
    }
    Some(None)
}

/// Checks whether any thread in `sleep` is weakly initial in `v` at `state`.
fn blocked_by_sleep<M: ConcurrentModel>(
    model: &M,
    state: &M::State,
    thread_count: u16,
    sleep: ThreadSet,
    v: &[Event],
    used: &[u8],
) -> bool {
    let mut t = 0u16;
    while t < thread_count {
        let tid = ThreadId(t);
        if sleep.contains(tid) {
            if let Some(acc) = model.next_access(state, tid) {
                if weakly_initial_step(Event::new(tid, acc), v, used).is_some() {
                    return true;
                }
            }
        }
        t += 1;
    }
    false
}

/// Iteratively checks whether any existing leaf path `u` in the wakeup tree rooted at `wut_root`
/// satisfies `u ⊑ v` (weakly initial), so `v` is already covered.
fn wut_has_covering_leaf(
    nodes: &[WutNode],
    wut_root: u32,
    v: &[Event],
    used: &mut [u8],
    cover_stack: &mut CompactVec<CoverStep>,
) -> Result<bool, DporError> using alloc: Alloc<'_> {
    let root_idx = usize::try_from(wut_root).map_err(|_| DporError::AllocFailure)?;
    let root_first = nodes.get(root_idx).ok_or(DporError::AllocFailure)?.first_child;
    if root_first == NO_NODE {
        return Ok(false);
    }

    cover_stack.clear();
    cover_stack
        .try_push(CoverStep { next_child: root_first, matched_idx: None })
        .map_err(|_| DporError::AllocFailure)?;

    let mut covered = false;
    while let Some(top) = cover_stack.as_mut_slice().last_mut() {
        let ch = top.next_child;
        if ch == NO_NODE {
            if let Some(step) = cover_stack.pop() {
                if let Some(idx) = step.matched_idx {
                    *used.get_mut(idx).ok_or(DporError::AllocFailure)? = 0;
                }
            }
            continue;
        }
        let ch_usize = usize::try_from(ch).map_err(|_| DporError::AllocFailure)?;
        let ch_node = nodes.get(ch_usize).ok_or(DporError::AllocFailure)?;
        top.next_child = ch_node.next_sibling;

        if let Some(matched) = weakly_initial_step(ch_node.event, v, used) {
            if ch_node.first_child == NO_NODE {
                covered = true;
                break;
            }
            if let Some(idx) = matched {
                *used.get_mut(idx).ok_or(DporError::AllocFailure)? = 1;
            }
            cover_stack
                .try_push(
                    CoverStep {
                        next_child: ch_node.first_child,
                        matched_idx: matched,
                    },
                )
                .map_err(|_| DporError::AllocFailure)?;
        }
    }

    // Restore `used` cleanly on early exit.
    while let Some(step) = cover_stack.pop() {
        if let Some(idx) = step.matched_idx {
            *used.get_mut(idx).ok_or(DporError::AllocFailure)? = 0;
        }
    }
    Ok(covered)
}

/// Inserts race-reversal sequence `v` into the wakeup tree at `depth`, unless blocked by `sleep`
/// or already covered by an existing leaf. Returns `Ok(false)` if `max_wut_nodes` was hit.
fn insert_into_wut<M: ConcurrentModel>(
    model: &M,
    thread_count: u16,
    depth: usize,
    max_wut_nodes: usize,
    ws: &mut Workspace<M::State>,
) -> Result<bool, DporError> using alloc: Alloc<'_> {
    let v_len = ws.race_v.len();
    if v_len == 0 {
        return Ok(true);
    }
    ws.used
        .try_resize(v_len, 0)
        .map_err(|_| DporError::AllocFailure)?;
    ws.used.as_mut_slice().fill(0);

    let frame = ws.frames.as_slice().get(depth).ok_or(DporError::AllocFailure)?;
    let wut_root = frame.wut_root;
    if blocked_by_sleep(
        model,
        &frame.state,
        thread_count,
        frame.sleep,
        ws.race_v.as_slice(),
        ws.used.as_slice(),
    ) {
        return Ok(true);
    }

    if wut_has_covering_leaf(
        ws.wut_nodes.as_slice(),
        wut_root,
        ws.race_v.as_slice(),
        ws.used.as_mut_slice(),
        &mut ws.cover_stack,
    )? {
        return Ok(true);
    }

    // Walk down the maximal weakly-initial prefix already present in the wakeup tree.
    let mut parent = wut_root;
    loop {
        let p_idx = usize::try_from(parent).map_err(|_| DporError::AllocFailure)?;
        let nodes = ws.wut_nodes.as_slice();
        let mut cur_child = nodes.get(p_idx).ok_or(DporError::AllocFailure)?.first_child;
        let mut matched_child: Option<(u32, Option<usize>)> = None;
        while cur_child != NO_NODE {
            let c_idx = usize::try_from(cur_child).map_err(|_| DporError::AllocFailure)?;
            let node = nodes.get(c_idx).ok_or(DporError::AllocFailure)?;
            if let Some(m) = weakly_initial_step(node.event, ws.race_v.as_slice(), ws.used.as_slice())
            {
                matched_child = Some((cur_child, m));
                break;
            }
            cur_child = node.next_sibling;
        }
        match matched_child {
            Some((child_id, m)) => {
                if let Some(idx) = m {
                    *ws.used.as_mut_slice().get_mut(idx).ok_or(DporError::AllocFailure)? = 1;
                }
                parent = child_id;
            }
            None => break,
        }
    }

    // Attach all remaining unmatched events of `v` as a linear chain under `parent`.
    for (&ev, &used) in ws.race_v.as_slice().iter().zip(ws.used.as_slice()) {
        if used == 0 {
            let Some(new_node) = alloc_wut_node(&mut ws.wut_nodes, ev, max_wut_nodes)?
            else {
                return Ok(false);
            };
            append_child(ws.wut_nodes.as_mut_slice(), parent, new_node)?;
            parent = new_node;
        }
    }

    Ok(true)
}

#[inline]
fn hb_get(
    hb_bits: &[u64],
    words_per_row: usize,
    row: usize,
    col: usize,
) -> Result<bool, DporError> {
    let word = col / 64;
    let bit = col % 64;
    // The caller checked n * words_per_row and both coordinates are below n.
    let bits = hb_bits.get(row * words_per_row + word).ok_or(DporError::AllocFailure)?;
    Ok((*bits & (1u64 << bit)) != 0)
}

/// Computes transitive `<_{hb}` on `ws.trace`, finds all immediate reversible races, and inserts
/// minimal race-reversal sequences into ancestor wakeup trees. Returns `Ok(false)` if
/// `max_wut_nodes` was exceeded.
fn detect_races_and_schedule<M: ConcurrentModel>(
    model: &M,
    thread_count: u16,
    max_wut_nodes: usize,
    ws: &mut Workspace<M::State>,
    stats: &mut DporStats,
) -> Result<bool, DporError> using alloc: Alloc<'_> {
    let n = ws.trace.len();
    if n < 2 {
        return Ok(true);
    }

    let words_per_row = n / 64 + usize::from(n & 63 != 0);
    let total_words = n.checked_mul(words_per_row).ok_or(DporError::AllocFailure)?;
    ws.hb_bits
        .try_resize(total_words, 0)
        .map_err(|_| DporError::AllocFailure)?;
    ws.hb_bits.as_mut_slice().fill(0);

    // Build transitively closed `<_{hb}` relation: bit `i` in row `j` iff `e_i <_{hb} e_j`.
    for (j, &ej) in ws.trace.as_slice().iter().enumerate().skip(1) {
        // j < n, so this split is within the checked total_words above.
        let (previous, tail) = ws.hb_bits.as_mut_slice().split_at_mut(j * words_per_row);
        let row = tail.get_mut(..words_per_row).ok_or(DporError::AllocFailure)?;
        for (i, (&ei, src)) in ws.trace.as_slice().iter()
            .zip(previous.chunks_exact(words_per_row))
            .enumerate()
        {
            if ei.dependent_with(ej) {
                *row.get_mut(i / 64).ok_or(DporError::AllocFailure)? |= 1u64 << (i % 64);
                for (dest, &word) in row.iter_mut().zip(src) {
                    *dest |= word;
                }
            }
        }
    }

    // Identify immediate reversible races `(i, j)` (`i < j`):
    // different threads, conflicting accesses, and no intermediate `k` with `e_i <_hb e_k <_hb e_j`.
    let mut j2 = 1usize;
    while j2 < n {
        let ej = *ws.trace.as_slice().get(j2).ok_or(DporError::AllocFailure)?;
        let mut i = 0usize;
        while i < j2 {
            let ei = *ws.trace.as_slice().get(i).ok_or(DporError::AllocFailure)?;
            if ei.thread != ej.thread && ei.access.conflicts_with(ej.access) {
                let mut has_intermediate = false;
                let mut k = i + 1;
                while k < j2 {
                    if hb_get(ws.hb_bits.as_slice(), words_per_row, k, i)?
                        && hb_get(ws.hb_bits.as_slice(), words_per_row, j2, k)?
                    {
                        has_intermediate = true;
                        break;
                    }
                    k += 1;
                }
                if !has_intermediate {
                    ws.race_v.clear();
                    let mut m = i + 1;
                    while m < j2 {
                        if !hb_get(ws.hb_bits.as_slice(), words_per_row, m, i)? {
                            let em = *ws.trace.as_slice().get(m).ok_or(DporError::AllocFailure)?;
                            ws.race_v
                                .try_push(em)
                                .map_err(|_| DporError::AllocFailure)?;
                        }
                        m += 1;
                    }
                    // Remove i, replay the independent prefix, then ask whether j can
                    // actually run. Testing at i alone would miss a thread enabled by
                    // that prefix. Testing after i would reverse unlock -> acquire.
                    let before = &ws.frames.as_slice().get(i).ok_or(DporError::AllocFailure)?.state;
                    let alternative = if ws.race_v.is_empty() {
                        model.next_access(before, ej.thread)
                    } else {
                        let mut probe = before.clone();
                        for (offset, event) in ws.race_v.as_slice().iter().enumerate() {
                            if model.next_access(&probe, event.thread) != Some(event.access) {
                                return Err(DporError::TransitionDisabled {
                                    depth: i + offset,
                                    thread: event.thread,
                                });
                            }
                            model.step(&mut probe, event.thread);
                            stats.transitions_executed = stats.transitions_executed.saturating_add(1);
                        }
                        model.next_access(&probe, ej.thread)
                    };
                    let Some(access) = alternative else {
                        i += 1;
                        continue;
                    };
                    stats.races_detected = stats.races_detected.saturating_add(1);
                    ws.race_v
                        .try_push(Event::new(ej.thread, access))
                        .map_err(|_| DporError::AllocFailure)?;

                    if !insert_into_wut(model, thread_count, i, max_wut_nodes, ws)? {
                        return Ok(false);
                    }
                }
            }
            i += 1;
        }
        j2 += 1;
    }

    Ok(true)
}

/// Runs Optimal Source-DPOR over `model` within `config`, allocating exclusively in `alloc`.
pub fn explore<M: ConcurrentModel>(
    model: &M,
    config: DporConfig,
) -> Result<DporOutcome<M::Violation>, DporError> using alloc: Alloc<'_> {
    let thread_count = model.thread_count();
    if thread_count > MAX_THREADS {
        return Err(DporError::TooManyThreads { count: thread_count, max: MAX_THREADS });
    }

    let mut stats = DporStats::default();
    let init_state = model.initial_state();
    let mut ws = LinearGuard::new(
        Workspace::<M::State>::new(),
        move |w: Workspace<M::State>| w.drop_with(alloc),
    );

    let dummy_root_ev = Event::new(ThreadId(0), Access::Read(ObjId(0)));
    let Some(root_wut) =
        alloc_wut_node(&mut ws.wut_nodes, dummy_root_ev, config.max_wut_nodes)?
    else {
        return Ok(DporOutcome::BoundExceeded { bound: DporBound::MaxWutNodes, stats });
    };

    ws.frames
        .try_push(
            DfsFrame {
                state: init_state,
                sleep: ThreadSet::EMPTY,
                wut_root: root_wut,
                entered: false,
                active_child: NO_NODE,
            },
        )
        .map_err(|_| DporError::AllocFailure)?;

    while !ws.frames.is_empty() {
        let depth = ws.frames.len() - 1;

        // If returning from an active child branch, retire it from the wakeup tree and add its
        // thread to this depth's sleep set before exploring remaining siblings.
        let workspace = &mut *ws;
        let frame = workspace.frames.as_mut_slice().last_mut().ok_or(DporError::AllocFailure)?;
        let nodes = workspace.wut_nodes.as_mut_slice();
        let root_id = frame.wut_root;
        let r_idx = usize::try_from(root_id).map_err(|_| DporError::AllocFailure)?;
        let prev_active = frame.active_child;
        if prev_active != NO_NODE {
            let act_idx = usize::try_from(prev_active).map_err(|_| DporError::AllocFailure)?;
            let act_node = *nodes.get(act_idx).ok_or(DporError::AllocFailure)?;
            nodes.get_mut(r_idx).ok_or(DporError::AllocFailure)?.first_child = act_node.next_sibling;
            frame.sleep.insert(act_node.event.thread);
            frame.active_child = NO_NODE;
        }

        // First entry into this node: if wakeup tree is empty, pick one enabled thread outside
        // `sleep`; if none exists, either terminate (maximal trace) or prune (sleep-set blocked).
        if !frame.entered {
            frame.entered = true;
            let pending = nodes.get(r_idx).ok_or(DporError::AllocFailure)?.first_child;
            let mut any_enabled = false;
            let mut chosen = None;
            for t in 0..thread_count {
                let tid = ThreadId(t);
                if let Some(acc) = model.next_access(&frame.state, tid) {
                    any_enabled = true;
                    if !frame.sleep.contains(tid) {
                        chosen = Some(Event::new(tid, acc));
                        break;
                    }
                }
            }

            // Classify the state before calling the invariant. A terminal state must never
            // be checked as a running state (including the empty initial execution).
            if !any_enabled {
                if pending != NO_NODE {
                    let idx = usize::try_from(pending).map_err(|_| DporError::AllocFailure)?;
                    let thread = nodes.get(idx).ok_or(DporError::AllocFailure)?.event.thread;
                    return Err(DporError::TransitionDisabled { depth, thread });
                }
                if stats.traces_explored >= config.max_traces {
                    return Ok(DporOutcome::BoundExceeded { bound: DporBound::MaxTraces, stats });
                }
                stats.traces_explored += 1;
            }
            if let Err(violation) = model.check(&frame.state, !any_enabled) {
                let trace = LinearGuard::new(
                    blaze_own::replace_linear(&mut ws.trace, CompactVec::new()),
                    move |v: CompactVec<Event>| v.drop_with(alloc),
                );
                drop(ws);
                return Ok(DporOutcome::Violation {
                    violation,
                    trace: LinearGuard::dismiss(trace),
                    stats,
                });
            }

            if pending == NO_NODE {
                if let Some(ev) = chosen {
                    let Some(child_id) =
                        alloc_wut_node(&mut ws.wut_nodes, ev, config.max_wut_nodes)?
                    else {
                        return Ok(DporOutcome::BoundExceeded {
                            bound: DporBound::MaxWutNodes,
                            stats,
                        });
                    };
                    append_child(ws.wut_nodes.as_mut_slice(), root_id, child_id)?;
                } else {
                    if any_enabled {
                        stats.sleep_blocked = stats.sleep_blocked.saturating_add(1);
                    }
                    // A sleep-blocked suffix can still contain a race in its executed prefix.
                    if !detect_races_and_schedule(
                        model,
                        thread_count,
                        config.max_wut_nodes,
                        &mut ws,
                        &mut stats,
                    )? {
                        return Ok(DporOutcome::BoundExceeded {
                            bound: DporBound::MaxWutNodes,
                            stats,
                        });
                    }
                    let _ = ws.frames.pop();
                    let _ = ws.trace.pop();
                    continue;
                }
            }
        }

        // Pick the next leftmost child from this node's wakeup tree, or backtrack if exhausted.
        let nodes = ws.wut_nodes.as_slice();
        let next_child = nodes.get(r_idx).ok_or(DporError::AllocFailure)?.first_child;
        if next_child == NO_NODE {
            let _ = ws.frames.pop();
            let _ = ws.trace.pop();
            continue;
        }

        if depth >= config.max_depth {
            return Ok(DporOutcome::BoundExceeded { bound: DporBound::MaxDepth, stats });
        }

        let c_idx = usize::try_from(next_child).map_err(|_| DporError::AllocFailure)?;
        let scheduled = *nodes.get(c_idx).ok_or(DporError::AllocFailure)?;
        let scheduled_thread = scheduled.event.thread;
        let workspace = &mut *ws;
        let frame = workspace.frames.as_mut_slice().last_mut().ok_or(DporError::AllocFailure)?;
        let Some(live_access) =
            model.next_access(&frame.state, scheduled_thread)
        else {
            return Err(DporError::TransitionDisabled { depth, thread: scheduled_thread });
        };
        let live_event = Event::new(scheduled_thread, live_access);
        if scheduled.event != live_event {
            return Err(DporError::TransitionDisabled { depth, thread: scheduled_thread });
        }

        let mut next_state = frame.state.clone();
        model.step(&mut next_state, scheduled_thread);
        stats.transitions_executed = stats.transitions_executed.saturating_add(1);

        // A competing transition can disappear entirely (two claimants for one token).
        // Such a race has no second event in the trace. Preserve the alternative here,
        // before the disappearing event becomes invisible to happens-before analysis.
        let parent_sleep = frame.sleep;
        let wut_nodes = &mut workspace.wut_nodes;
        let mut child_sleep = ThreadSet::EMPTY;
        for q in 0..thread_count {
            let qid = ThreadId(q);
            if qid == scheduled_thread {
                continue;
            }
            let Some(access) = model.next_access(&frame.state, qid) else {
                continue;
            };
            if model.next_access(&next_state, qid) == Some(access) {
                if parent_sleep.contains(qid) && !access.conflicts_with(live_access) {
                    child_sleep.insert(qid);
                }
            } else if !parent_sleep.contains(qid) {
                let alternative = Event::new(qid, access);
                let nodes = wut_nodes.as_slice();
                let mut sibling = nodes.get(c_idx).ok_or(DporError::AllocFailure)?.next_sibling;
                while sibling != NO_NODE {
                    let idx = usize::try_from(sibling).map_err(|_| DporError::AllocFailure)?;
                    let node = nodes.get(idx).ok_or(DporError::AllocFailure)?;
                    if node.event == alternative {
                        break;
                    }
                    sibling = node.next_sibling;
                }
                if sibling == NO_NODE {
                    let Some(child) =
                        alloc_wut_node(wut_nodes, alternative, config.max_wut_nodes)?
                    else {
                        return Ok(DporOutcome::BoundExceeded {
                            bound: DporBound::MaxWutNodes,
                            stats,
                        });
                    };
                    stats.races_detected = stats.races_detected.saturating_add(1);
                    append_child(wut_nodes.as_mut_slice(), root_id, child)?;
                }
            }
        }

        frame.active_child = next_child;
        ws.trace
            .try_push(live_event)
            .map_err(|_| DporError::AllocFailure)?;
        if ws.trace.len() > stats.max_depth_reached {
            stats.max_depth_reached = ws.trace.len();
        }

        ws.frames
            .try_push(
                DfsFrame {
                    state: next_state,
                    sleep: child_sleep,
                    wut_root: next_child,
                    entered: false,
                    active_child: NO_NODE,
                },
            )
            .map_err(|_| DporError::AllocFailure)?;
    }

    Ok(DporOutcome::Safe { stats })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::{Erased, testing::TestHeap};

    struct Claim {
        initially_taken: bool,
    }

    impl ConcurrentModel for Claim {
        type State = Option<ThreadId>;
        type Violation = u8;

        fn initial_state(&self) -> Self::State {
            self.initially_taken.then_some(ThreadId(0))
        }

        fn thread_count(&self) -> u16 {
            2
        }

        fn next_access(&self, state: &Self::State, _thread: ThreadId) -> Option<Access> {
            state.is_none().then_some(Access::AtomicRmw(ObjId(0)))
        }

        fn step(&self, state: &mut Self::State, thread: ThreadId) {
            *state = Some(thread);
        }

        fn check(&self, state: &Self::State, terminated: bool) -> Result<(), u8> {
            assert_eq!(terminated, state.is_some());
            if *state == Some(ThreadId(1)) {
                return Err(1);
            }
            Ok(())
        }
    }

    #[test]
    fn terminal_flag_and_disabled_competitor_are_preserved() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        with alloc = alloc {
            for initially_taken in [true, false] {
                let out = match explore(&Claim { initially_taken }, DporConfig::new()) {
                    Ok(out) => LinearGuard::new(out, move |v| v.drop_with(alloc)),
                    Err(_) => panic!("one-shot claim exploration failed"),
                };
                if initially_taken {
                    assert!(matches!(&*out, DporOutcome::Safe { .. }));
                } else {
                    assert!(matches!(&*out, DporOutcome::Violation { violation: 1, .. }));
                    assert_eq!(out.stats().traces_explored, 2);
                }
            }
        }
    }

    // A and B write distinct objects. C conflicts with A, but can run only after
    // the specified enabler. The first trace is A B C in both cases.
    struct GatedWrite {
        enabler: u8,
    }

    impl ConcurrentModel for GatedWrite {
        type State = u8;
        type Violation = u8;

        fn initial_state(&self) -> u8 {
            0
        }

        fn thread_count(&self) -> u16 {
            3
        }

        fn next_access(&self, state: &u8, thread: ThreadId) -> Option<Access> {
            if *state & (1 << thread.0) != 0 || (thread.0 == 2 && *state & self.enabler == 0) {
                return None;
            }
            Some(Access::Write(ObjId(u32::from(thread.0 == 1))))
        }

        fn step(&self, state: &mut u8, thread: ThreadId) {
            *state |= 1 << thread.0;
        }

        fn check(&self, state: &u8, _terminated: bool) -> Result<(), u8> {
            if *state & 5 == 4 {
                return Err(1);
            }
            Ok(())
        }
    }

    #[test]
    fn reversal_requires_the_waiter_to_be_enabled_after_the_moved_prefix() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        with alloc = alloc {
            for enabler in [1, 2] {
                let out = match explore(&GatedWrite { enabler }, DporConfig::new()) {
                    Ok(out) => LinearGuard::new(out, move |v| v.drop_with(alloc)),
                    Err(_) => panic!("scheduled a disabled waiter"),
                };
                if enabler == 1 {
                    assert!(matches!(&*out, DporOutcome::Safe { .. }));
                } else {
                    assert!(matches!(&*out, DporOutcome::Violation { violation: 1, .. }));
                }
            }
        }
    }
}
