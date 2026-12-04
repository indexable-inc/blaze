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
//!   (`UnmanagedVec` + `BrandedAlloc` + `DropWith`).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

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

/// Deterministic concurrent model driven by [`explore`].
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
pub enum DporOutcome<'id, V> {
    /// Every Mazurkiewicz equivalence class satisfied [`ConcurrentModel::check`].
    Safe { stats: DporStats },
    /// Found a counterexample trace violating [`ConcurrentModel::check`].
    Violation { violation: V, trace: UnmanagedVec<'id, Event>, stats: DporStats },
    /// Exploration halted cleanly at a configured bound without finding a violation.
    BoundExceeded { bound: DporBound, stats: DporStats },
}

impl<'id, V> DporOutcome<'id, V> {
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

    /// Releases any owned trace buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            DporOutcome::Safe { .. } | DporOutcome::BoundExceeded { .. } => {}
            DporOutcome::Violation { trace, .. } => trace.free(alloc),
        }
    }
}

impl<'a, 'id, V, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DporOutcome<'id, V> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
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
    node: u32,
    next_child: u32,
    matched_idx: Option<usize>,
}

/// Scratch buffers owned for the duration of one [`explore`] run, freed cleanly on all exits.
#[blaze::linear]
struct Workspace<'id, S> {
    frames: UnmanagedVec<'id, DfsFrame<S>>,
    trace: UnmanagedVec<'id, Event>,
    wut_nodes: UnmanagedVec<'id, WutNode>,
    hb_bits: UnmanagedVec<'id, u64>,
    race_v: UnmanagedVec<'id, Event>,
    used: UnmanagedVec<'id, u8>,
    cover_stack: UnmanagedVec<'id, CoverStep>,
}

impl<'id, S> Workspace<'id, S> {
    const fn new() -> Workspace<'id, S> {
        Workspace {
            frames: UnmanagedVec::new(),
            trace: UnmanagedVec::new(),
            wut_nodes: UnmanagedVec::new(),
            hb_bits: UnmanagedVec::new(),
            race_v: UnmanagedVec::new(),
            used: UnmanagedVec::new(),
            cover_stack: UnmanagedVec::new(),
        }
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Workspace { frames, trace, wut_nodes, hb_bits, race_v, used, cover_stack } = self;
        let _g6 = LinearGuard::new(cover_stack, move |v| v.free(alloc));
        let _g5 = LinearGuard::new(used, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(race_v, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(hb_bits, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(wut_nodes, move |v| v.free(alloc));
        let _g1 = LinearGuard::new(trace, move |v| v.free(alloc));
        frames.free(alloc);
    }
}

fn alloc_wut_node<'id, A: Allocator>(
    nodes: &mut UnmanagedVec<'id, WutNode>,
    event: Event,
    max_wut_nodes: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Option<u32>, DporError> {
    if nodes.len() >= max_wut_nodes {
        return Ok(None);
    }
    let idx = u32::try_from(nodes.len()).map_err(|_| DporError::AllocFailure)?;
    nodes
        .try_push(alloc, WutNode { event, first_child: NO_NODE, next_sibling: NO_NODE })
        .map_err(|_| DporError::AllocFailure)?;
    Ok(Some(idx))
}

fn append_child(nodes: &mut [WutNode], parent: u32, child: u32) {
    let Ok(p_idx) = usize::try_from(parent) else {
        return;
    };
    let first = nodes[p_idx].first_child;
    if first == NO_NODE {
        nodes[p_idx].first_child = child;
        return;
    }
    let mut cur = first;
    while let Ok(c_idx) = usize::try_from(cur) {
        let next = nodes[c_idx].next_sibling;
        if next == NO_NODE {
            nodes[c_idx].next_sibling = child;
            return;
        }
        cur = next;
    }
}

/// Checks whether a single event `ev` is weakly initial in the remaining (unmarked) subsequence
/// of `v`: either `ev.thread` occurs in remaining `v` with no conflicting event before its first
/// occurrence (`Some(Some(idx))`), or `ev.thread` does not occur in remaining `v` and conflicts
/// with no remaining event (`Some(None)`). Returns `None` if a conflict blocks `ev`.
fn weakly_initial_step(ev: Event, v: &[Event], used: &[u8]) -> Option<Option<usize>> {
    let mut i = 0usize;
    while i < v.len() {
        if used[i] != 0 {
            i += 1;
            continue;
        }
        let cur = v[i];
        if cur.thread == ev.thread {
            return Some(Some(i));
        }
        if cur.access.conflicts_with(ev.access) {
            return None;
        }
        i += 1;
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
fn wut_has_covering_leaf<'id, A: Allocator>(
    nodes: &[WutNode],
    wut_root: u32,
    v: &[Event],
    used: &mut [u8],
    cover_stack: &mut UnmanagedVec<'id, CoverStep>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, DporError> {
    let Ok(root_idx) = usize::try_from(wut_root) else {
        return Ok(false);
    };
    let root_first = nodes[root_idx].first_child;
    if root_first == NO_NODE {
        return Ok(false);
    }

    cover_stack.clear();
    cover_stack
        .try_push(
            alloc,
            CoverStep { node: wut_root, next_child: root_first, matched_idx: None },
        )
        .map_err(|_| DporError::AllocFailure)?;

    let mut covered = false;
    while !cover_stack.is_empty() {
        let top_idx = cover_stack.len() - 1;
        let ch = cover_stack.as_slice()[top_idx].next_child;
        if ch == NO_NODE {
            if let Some(step) = cover_stack.pop() {
                if let Some(idx) = step.matched_idx {
                    used[idx] = 0;
                }
            }
            continue;
        }
        let Ok(ch_usize) = usize::try_from(ch) else {
            break;
        };
        let ch_node = nodes[ch_usize];
        cover_stack.as_mut_slice()[top_idx].next_child = ch_node.next_sibling;

        if let Some(matched) = weakly_initial_step(ch_node.event, v, used) {
            if ch_node.first_child == NO_NODE {
                covered = true;
                break;
            }
            if let Some(idx) = matched {
                used[idx] = 1;
            }
            cover_stack
                .try_push(
                    alloc,
                    CoverStep {
                        node: ch,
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
            used[idx] = 0;
        }
    }
    Ok(covered)
}

/// Inserts race-reversal sequence `v` into the wakeup tree at `depth`, unless blocked by `sleep`
/// or already covered by an existing leaf. Returns `Ok(false)` if `max_wut_nodes` was hit.
fn insert_into_wut<'id, M: ConcurrentModel, A: Allocator>(
    model: &M,
    thread_count: u16,
    depth: usize,
    max_wut_nodes: usize,
    ws: &mut Workspace<'id, M::State>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, DporError> {
    let v_len = ws.race_v.len();
    if v_len == 0 {
        return Ok(true);
    }
    ws.used
        .try_resize(alloc, v_len, 0)
        .map_err(|_| DporError::AllocFailure)?;
    let mut k = 0usize;
    while k < v_len {
        ws.used.as_mut_slice()[k] = 0;
        k += 1;
    }

    let sleep = ws.frames.as_slice()[depth].sleep;
    let wut_root = ws.frames.as_slice()[depth].wut_root;
    if blocked_by_sleep(
        model,
        &ws.frames.as_slice()[depth].state,
        thread_count,
        sleep,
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
        alloc,
    )? {
        return Ok(true);
    }

    // Walk down the maximal weakly-initial prefix already present in the wakeup tree.
    let mut parent = wut_root;
    loop {
        let Ok(p_idx) = usize::try_from(parent) else {
            break;
        };
        let mut cur_child = ws.wut_nodes.as_slice()[p_idx].first_child;
        let mut matched_child: Option<(u32, Option<usize>)> = None;
        while cur_child != NO_NODE {
            let Ok(c_idx) = usize::try_from(cur_child) else {
                break;
            };
            let node = ws.wut_nodes.as_slice()[c_idx];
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
                    ws.used.as_mut_slice()[idx] = 1;
                }
                parent = child_id;
            }
            None => break,
        }
    }

    // Attach all remaining unmatched events of `v` as a linear chain under `parent`.
    let mut i = 0usize;
    while i < v_len {
        if ws.used.as_slice()[i] == 0 {
            let ev = ws.race_v.as_slice()[i];
            let Some(new_node) = alloc_wut_node(&mut ws.wut_nodes, ev, max_wut_nodes, alloc)?
            else {
                return Ok(false);
            };
            append_child(ws.wut_nodes.as_mut_slice(), parent, new_node);
            parent = new_node;
        }
        i += 1;
    }

    Ok(true)
}

#[inline]
fn hb_get(hb_bits: &[u64], words_per_row: usize, row: usize, col: usize) -> bool {
    let word = col / 64;
    let bit = col % 64;
    (hb_bits[row * words_per_row + word] & (1u64 << bit)) != 0
}

#[inline]
fn hb_set(hb_bits: &mut [u64], words_per_row: usize, row: usize, col: usize) {
    let word = col / 64;
    let bit = col % 64;
    hb_bits[row * words_per_row + word] |= 1u64 << bit;
}

/// Computes transitive `<_{hb}` on `ws.trace`, finds all immediate reversible races, and inserts
/// minimal race-reversal sequences into ancestor wakeup trees. Returns `Ok(false)` if
/// `max_wut_nodes` was exceeded.
fn detect_races_and_schedule<'id, M: ConcurrentModel, A: Allocator>(
    model: &M,
    thread_count: u16,
    max_wut_nodes: usize,
    ws: &mut Workspace<'id, M::State>,
    stats: &mut DporStats,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, DporError> {
    let n = ws.trace.len();
    if n < 2 {
        return Ok(true);
    }

    let words_per_row = n.div_ceil(64);
    let total_words = n.checked_mul(words_per_row).ok_or(DporError::AllocFailure)?;
    ws.hb_bits
        .try_resize(alloc, total_words, 0)
        .map_err(|_| DporError::AllocFailure)?;
    let mut z = 0usize;
    while z < total_words {
        ws.hb_bits.as_mut_slice()[z] = 0;
        z += 1;
    }

    // Build transitively closed `<_{hb}` relation: bit `i` in row `j` iff `e_i <_{hb} e_j`.
    let mut j = 1usize;
    while j < n {
        let ej = ws.trace.as_slice()[j];
        let mut i = 0usize;
        while i < j {
            let ei = ws.trace.as_slice()[i];
            if ei.dependent_with(ej) {
                hb_set(ws.hb_bits.as_mut_slice(), words_per_row, j, i);
                let mut w = 0usize;
                while w < words_per_row {
                    let src = ws.hb_bits.as_slice()[i * words_per_row + w];
                    ws.hb_bits.as_mut_slice()[j * words_per_row + w] |= src;
                    w += 1;
                }
            }
            i += 1;
        }
        j += 1;
    }

    // Identify immediate reversible races `(i, j)` (`i < j`):
    // different threads, conflicting accesses, and no intermediate `k` with `e_i <_hb e_k <_hb e_j`.
    let mut j2 = 1usize;
    while j2 < n {
        let ej = ws.trace.as_slice()[j2];
        let mut i = 0usize;
        while i < j2 {
            let ei = ws.trace.as_slice()[i];
            if ei.thread != ej.thread && ei.access.conflicts_with(ej.access) {
                let mut has_intermediate = false;
                let mut k = i + 1;
                while k < j2 {
                    if hb_get(ws.hb_bits.as_slice(), words_per_row, k, i)
                        && hb_get(ws.hb_bits.as_slice(), words_per_row, j2, k)
                    {
                        has_intermediate = true;
                        break;
                    }
                    k += 1;
                }
                if !has_intermediate {
                    stats.races_detected = stats.races_detected.saturating_add(1);
                    ws.race_v.clear();
                    let mut m = i + 1;
                    while m < j2 {
                        if !hb_get(ws.hb_bits.as_slice(), words_per_row, m, i) {
                            let em = ws.trace.as_slice()[m];
                            ws.race_v
                                .try_push(alloc, em)
                                .map_err(|_| DporError::AllocFailure)?;
                        }
                        m += 1;
                    }
                    ws.race_v
                        .try_push(alloc, ej)
                        .map_err(|_| DporError::AllocFailure)?;

                    if !insert_into_wut(model, thread_count, i, max_wut_nodes, ws, alloc)? {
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
pub fn explore<'id, M: ConcurrentModel, A: Allocator>(
    model: &M,
    config: DporConfig,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DporOutcome<'id, M::Violation>, DporError> {
    let thread_count = model.thread_count();
    if thread_count > MAX_THREADS {
        return Err(DporError::TooManyThreads { count: thread_count, max: MAX_THREADS });
    }

    let mut stats = DporStats::default();
    let init_state = model.initial_state();
    if let Err(violation) = model.check(&init_state, false) {
        return Ok(DporOutcome::Violation {
            violation,
            trace: UnmanagedVec::new(),
            stats,
        });
    }

    let mut ws = LinearGuard::new(
        Workspace::<M::State>::new(),
        move |w: Workspace<'id, M::State>| w.free(alloc),
    );

    let dummy_root_ev = Event::new(ThreadId(0), Access::Read(ObjId(0)));
    let Some(root_wut) =
        alloc_wut_node(&mut ws.wut_nodes, dummy_root_ev, config.max_wut_nodes, alloc)?
    else {
        return Ok(DporOutcome::BoundExceeded { bound: DporBound::MaxWutNodes, stats });
    };

    ws.frames
        .try_push(
            alloc,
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
        let prev_active = ws.frames.as_slice()[depth].active_child;
        if prev_active != NO_NODE {
            let Ok(act_idx) = usize::try_from(prev_active) else {
                return Err(DporError::AllocFailure);
            };
            let act_node = ws.wut_nodes.as_slice()[act_idx];
            let root_id = ws.frames.as_slice()[depth].wut_root;
            if let Ok(r_idx) = usize::try_from(root_id) {
                ws.wut_nodes.as_mut_slice()[r_idx].first_child = act_node.next_sibling;
            }
            ws.frames.as_mut_slice()[depth].sleep.insert(act_node.event.thread);
            ws.frames.as_mut_slice()[depth].active_child = NO_NODE;
        }

        // First entry into this node: if wakeup tree is empty, pick one enabled thread outside
        // `sleep`; if none exists, either terminate (maximal trace) or prune (sleep-set blocked).
        if !ws.frames.as_slice()[depth].entered {
            ws.frames.as_mut_slice()[depth].entered = true;
            let root_id = ws.frames.as_slice()[depth].wut_root;
            let Ok(r_idx) = usize::try_from(root_id) else {
                return Err(DporError::AllocFailure);
            };
            if ws.wut_nodes.as_slice()[r_idx].first_child == NO_NODE {
                let sleep = ws.frames.as_slice()[depth].sleep;
                let mut any_enabled = false;
                let mut chosen: Option<Event> = None;
                let mut t = 0u16;
                while t < thread_count {
                    let tid = ThreadId(t);
                    if let Some(acc) = model.next_access(&ws.frames.as_slice()[depth].state, tid) {
                        any_enabled = true;
                        if !sleep.contains(tid) {
                            chosen = Some(Event::new(tid, acc));
                            break;
                        }
                    }
                    t += 1;
                }

                match chosen {
                    Some(ev) => {
                        let Some(child_id) = alloc_wut_node(
                            &mut ws.wut_nodes,
                            ev,
                            config.max_wut_nodes,
                            alloc,
                        )?
                        else {
                            return Ok(DporOutcome::BoundExceeded {
                                bound: DporBound::MaxWutNodes,
                                stats,
                            });
                        };
                        append_child(ws.wut_nodes.as_mut_slice(), root_id, child_id);
                    }
                    None => {
                        if any_enabled {
                            // Sleep-set blocked: all enabled transitions are already covered.
                            stats.sleep_blocked = stats.sleep_blocked.saturating_add(1);
                        } else {
                            // Maximal terminated execution.
                            if stats.traces_explored >= config.max_traces {
                                return Ok(DporOutcome::BoundExceeded {
                                    bound: DporBound::MaxTraces,
                                    stats,
                                });
                            }
                            stats.traces_explored = stats.traces_explored.saturating_add(1);
                            if let Err(violation) =
                                model.check(&ws.frames.as_slice()[depth].state, true)
                            {
                                let mut out_trace = LinearGuard::new(
                                    UnmanagedVec::try_with_capacity_in(alloc, ws.trace.len())
                                        .map_err(|_| DporError::AllocFailure)?,
                                    move |v: UnmanagedVec<'id, Event>| v.free(alloc),
                                );
                                out_trace
                                    .try_extend_from_slice(alloc, ws.trace.as_slice())
                                    .map_err(|_| DporError::AllocFailure)?;
                                return Ok(DporOutcome::Violation {
                                    violation,
                                    trace: LinearGuard::dismiss(out_trace),
                                    stats,
                                });
                            }
                            if !detect_races_and_schedule(
                                model,
                                thread_count,
                                config.max_wut_nodes,
                                &mut ws,
                                &mut stats,
                                alloc,
                            )? {
                                return Ok(DporOutcome::BoundExceeded {
                                    bound: DporBound::MaxWutNodes,
                                    stats,
                                });
                            }
                        }
                        let _ = ws.frames.pop();
                        let _ = ws.trace.pop();
                        continue;
                    }
                }
            }
        }

        // Pick the next leftmost child from this node's wakeup tree, or backtrack if exhausted.
        let root_id = ws.frames.as_slice()[depth].wut_root;
        let Ok(r_idx) = usize::try_from(root_id) else {
            return Err(DporError::AllocFailure);
        };
        let next_child = ws.wut_nodes.as_slice()[r_idx].first_child;
        if next_child == NO_NODE {
            let _ = ws.frames.pop();
            let _ = ws.trace.pop();
            continue;
        }

        if depth >= config.max_depth {
            return Ok(DporOutcome::BoundExceeded { bound: DporBound::MaxDepth, stats });
        }

        let Ok(c_idx) = usize::try_from(next_child) else {
            return Err(DporError::AllocFailure);
        };
        let scheduled_thread = ws.wut_nodes.as_slice()[c_idx].event.thread;
        let Some(live_access) =
            model.next_access(&ws.frames.as_slice()[depth].state, scheduled_thread)
        else {
            return Err(DporError::TransitionDisabled { depth, thread: scheduled_thread });
        };
        let live_event = Event::new(scheduled_thread, live_access);
        ws.wut_nodes.as_mut_slice()[c_idx].event = live_event;

        // Compute child sleep set: threads in parent's sleep whose enabled access is independent
        // of `live_event`.
        let parent_sleep = ws.frames.as_slice()[depth].sleep;
        let mut child_sleep = ThreadSet::EMPTY;
        let mut q = 0u16;
        while q < thread_count {
            let qid = ThreadId(q);
            if qid != scheduled_thread && parent_sleep.contains(qid) {
                if let Some(q_acc) = model.next_access(&ws.frames.as_slice()[depth].state, qid) {
                    if !q_acc.conflicts_with(live_access) {
                        child_sleep.insert(qid);
                    }
                }
            }
            q += 1;
        }

        let mut next_state = ws.frames.as_slice()[depth].state.clone();
        model.step(&mut next_state, scheduled_thread);
        stats.transitions_executed = stats.transitions_executed.saturating_add(1);

        ws.trace
            .try_push(alloc, live_event)
            .map_err(|_| DporError::AllocFailure)?;
        if ws.trace.len() > stats.max_depth_reached {
            stats.max_depth_reached = ws.trace.len();
        }

        if let Err(violation) = model.check(&next_state, false) {
            let mut out_trace = LinearGuard::new(
                UnmanagedVec::try_with_capacity_in(alloc, ws.trace.len())
                    .map_err(|_| DporError::AllocFailure)?,
                move |v: UnmanagedVec<'id, Event>| v.free(alloc),
            );
            out_trace
                .try_extend_from_slice(alloc, ws.trace.as_slice())
                .map_err(|_| DporError::AllocFailure)?;
            return Ok(DporOutcome::Violation {
                violation,
                trace: LinearGuard::dismiss(out_trace),
                stats,
            });
        }

        ws.frames.as_mut_slice()[depth].active_child = next_child;
        ws.frames
            .try_push(
                alloc,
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
