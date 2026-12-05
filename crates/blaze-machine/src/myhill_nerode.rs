//! Hopcroft `O(n log n)` Myhill-Nerode partition-refinement minimizer operating directly over
//! [`MachineGraph`] (`crates/blaze-machine/src/graph.rs`, Rule 30: zero duplicate graph types).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero recursion, zero
//! `core::fmt`, zero `as` casts, strictly bounded by [`MAX_GRAPH_STATES`] and
//! [`MAX_MINIMIZE_EDGES`] (Rule 18 `bounded-progress`).
//!
//! ## Semantics
//!
//! 1. **Reachability pruning:** states unreachable from `graph.entry` via `Ask` or `CancelCleanup`
//!    edges are dropped and recorded as `None` in [`StateEquivalenceMap`].
//! 2. **Observable signature (`P_0`):** two reachable states start in the same initial partition
//!    block iff they agree on:
//!    - `StateNode::loop_state`,
//!    - their exact set of terminal observations `(Done | Fail | Abandon, label, handle_op)`, and
//!    - their exact set of enabled non-terminal transition symbols `(Ask | CancelCleanup, label, handle_op)`.
//! 3. **Hopcroft partition refinement:** uses a reverse-adjacency CSR index and an `O(1)`-move
//!    refinable partition (`elem`, `loc`, `[first, past)`):
//!    - For deterministic machines (at most one target per `(state, symbol)`), pushes only the
//!      smaller half on each split when the parent block is not in the worklist (`O((n + m) log n)`).
//!    - For non-deterministic labeled transition systems, pushes both halves on split to compute
//!      the exact coarsest strong bisimulation in at most `2 * n` worklist pops.
//! 4. **Canonical quotient + independent proof verification:** numbers equivalence classes
//!    deterministically in BFS order from `entry` (`StateId(0)`), emits [`MinimizedMachineGraph`]
//!    (convertible directly back to [`MachineGraph`] via [`MinimizedMachineGraph::as_machine_graph`]),
//!    and mints [`MinimalityProof`] only after [`verify_minimality`] independently confirms both
//!    bisimulation congruence and pairwise Myhill-Nerode irreducibility.

use crate::fixed::FixedVec;
use crate::graph::{
    EdgeKind, GraphEdge, HandleOp, HandleSlot, MAX_GRAPH_STATES, MachineGraph, StateId, StateNode,
};
use crate::planted::{NoPlant, Planted, Plants};

/// Hard upper bound on edges in one minimized [`MachineGraph`] (Rule 18 `bounded-progress`).
pub const MAX_MINIMIZE_EDGES: usize = 1024;

const NONE_U16: u16 = u16::MAX;

/// Typed error returned when minimizing a [`MachineGraph`] fails validation or exceeds bounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MinimizeError {
    TooManyStates { count: usize, max: usize },
    TooManyEdges { count: usize, max: usize },
    DuplicateStateId(StateId),
    InvalidEntry(StateId),
    InvalidEdgeSource(StateId),
    InvalidEdgeTarget { from: StateId, to: StateId },
    InvalidHandleSlot { from: StateId, slot: HandleSlot },
    InvalidTerminalState(StateId),
    TransitionFromTerminalState(StateId),
    QuotientVerificationFailed(QuotientError),
}

/// Typed error returned by the independent quotient oracle [`verify_minimality`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuotientError {
    EntryMismatch { expected: StateId, actual: Option<StateId> },
    UnmappedReachableState(StateId),
    InvalidClassId { state: StateId, class: StateId, class_count: u16 },
    ObservableMismatch { state_a: StateId, state_b: StateId, class: StateId },
    TransitionMismatch { state_a: StateId, state_b: StateId, class: StateId },
    MinimizedEdgeMismatch { class: StateId },
    NotMinimal { class_a: StateId, class_b: StateId },
}

/// Planted-bug seam for [`minimize_graph_unverified_with`] controls (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MinimizePlant {
    /// Planted bug: stop immediately after the initial partition `P_0` without Hopcroft
    /// refinement, leaving non-bisimilar states collapsed in one class.
    SkipRefinement,
    /// Planted bug: forcibly merge the last two equivalence classes after refinement, breaking
    /// transition bisimulation congruence.
    CorruptMerge,
    /// Planted bug: duplicate one equivalence class into two identical classes, preserving
    /// bisimulation soundness while violating Myhill-Nerode minimality.
    SplitEquivalent,
}

impl Plants for MinimizePlant {}

/// One mapping entry from an original [`StateId`] to its canonical minimized [`StateId`], or
/// `None` if the original state was unreachable from `entry`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateMappingEntry {
    pub original: StateId,
    pub minimized: Option<StateId>,
}

/// Total map from every original [`StateId`] in the input [`MachineGraph`] to its canonical
/// equivalence class in [`MinimizedMachineGraph`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StateEquivalenceMap {
    entries: FixedVec<StateMappingEntry, MAX_GRAPH_STATES>,
    class_count: u16,
    reachable_count: u16,
}

impl StateEquivalenceMap {
    /// Canonical minimized [`StateId`] for `original`, or `None` if `original` is unreachable or
    /// absent.
    #[inline]
    pub fn map_state(&self, original: StateId) -> Option<StateId> {
        for entry in self.entries.as_slice() {
            if entry.original == original {
                return entry.minimized;
            }
        }
        None
    }

    /// Returns `true` iff both `a` and `b` are reachable and map to the same equivalence class.
    #[inline]
    pub fn are_equivalent(&self, a: StateId, b: StateId) -> bool {
        match (self.map_state(a), self.map_state(b)) {
            (Some(ca), Some(cb)) => ca == cb,
            _ => false,
        }
    }

    /// Number of canonical equivalence classes in the minimized graph.
    #[inline]
    pub fn class_count(&self) -> usize {
        usize::from(self.class_count)
    }

    /// Number of reachable original states mapped into equivalence classes.
    #[inline]
    pub fn reachable_count(&self) -> usize {
        usize::from(self.reachable_count)
    }

    /// Number of unreachable original states pruned during minimization.
    #[inline]
    pub fn unreachable_count(&self) -> usize {
        self.entries.len().saturating_sub(usize::from(self.reachable_count))
    }

    /// All original [`StateId`] entries in declaration order.
    #[inline]
    pub fn entries(&self) -> &[StateMappingEntry] {
        self.entries.as_slice()
    }

    /// Collects all original [`StateId`]s belonging to canonical equivalence class `class`.
    pub fn class_members(&self, class: StateId) -> FixedVec<StateId, MAX_GRAPH_STATES> {
        let mut out = FixedVec::new();
        for entry in self.entries.as_slice() {
            if entry.minimized == Some(class) {
                let _ = out.push(entry.original);
            }
        }
        out
    }
}

/// Owned canonical minimized machine graph directly convertible back into a [`MachineGraph`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MinimizedMachineGraph {
    pub name: &'static str,
    pub entry: StateId,
    pub grace_max_steps: u32,
    pub states: FixedVec<StateNode, MAX_GRAPH_STATES>,
    pub edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES>,
}

impl MinimizedMachineGraph {
    /// Borrows this minimized graph directly as a [`MachineGraph`] for [`crate::verify_graph`],
    /// [`crate::emit_lean`], or [`crate::verify_buchi_liveness`] with zero conversion overhead.
    #[inline]
    pub fn as_machine_graph(&self) -> MachineGraph<'_> {
        MachineGraph {
            name: self.name,
            entry: self.entry,
            grace_max_steps: self.grace_max_steps,
            states: self.states.as_slice(),
            edges: self.edges.as_slice(),
        }
    }
}

/// Proof token minted exclusively by [`verify_minimality`] confirming that a
/// [`MinimizedMachineGraph`] is both bisimulation-congruent to the original [`MachineGraph`] and
/// Myhill-Nerode minimal (no two distinct classes are bisimilar).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MinimalityProof {
    original_states: u16,
    reachable_states: u16,
    minimized_states: u16,
    refinement_splits: u16,
    deterministic: bool,
}

impl MinimalityProof {
    #[inline]
    pub const fn original_states(&self) -> u16 {
        self.original_states
    }

    #[inline]
    pub const fn reachable_states(&self) -> u16 {
        self.reachable_states
    }

    #[inline]
    pub const fn minimized_states(&self) -> u16 {
        self.minimized_states
    }

    #[inline]
    pub const fn collapsed_states(&self) -> u16 {
        self.reachable_states.saturating_sub(self.minimized_states)
    }

    #[inline]
    pub const fn refinement_splits(&self) -> u16 {
        self.refinement_splits
    }

    #[inline]
    pub const fn is_deterministic(&self) -> bool {
        self.deterministic
    }
}

/// Unverified candidate output produced by [`minimize_graph_unverified_with`] for oracle testing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UnverifiedMinimization {
    pub graph: MinimizedMachineGraph,
    pub map: StateEquivalenceMap,
    pub refinement_splits: u16,
    pub deterministic: bool,
}

/// Verified output of [`minimize_graph`]: canonical quotient graph, equivalence map, and
/// independently verified [`MinimalityProof`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MinimizedMachine {
    pub graph: MinimizedMachineGraph,
    pub map: StateEquivalenceMap,
    pub proof: MinimalityProof,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TerminalKind {
    Done,
    Fail,
    Abandon,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TerminalObs {
    kind: TerminalKind,
    handle_op: HandleOp,
    label: &'static str,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct TransitionSymbol {
    is_cancel_cleanup: bool,
    handle_op: HandleOp,
    label: &'static str,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct DenseEdge {
    from: u16,
    to: u16,
    sym: u16,
}

#[inline]
fn find_state_idx(states: &[StateNode], id: StateId) -> Option<usize> {
    states.iter().position(|s| s.id == id)
}

#[inline]
fn to_u16(val: usize) -> Option<u16> {
    u16::try_from(val).ok()
}

fn validate_graph(graph: &MachineGraph<'_>) -> Result<usize, MinimizeError> {
    let n = graph.states.len();
    if n > MAX_GRAPH_STATES {
        return Err(MinimizeError::TooManyStates { count: n, max: MAX_GRAPH_STATES });
    }
    if graph.edges.len() > MAX_MINIMIZE_EDGES {
        return Err(MinimizeError::TooManyEdges {
            count: graph.edges.len(),
            max: MAX_MINIMIZE_EDGES,
        });
    }
    for (i, state) in graph.states.iter().enumerate() {
        if let Some(rest) = graph.states.get(i + 1..)
            && rest.iter().any(|other| other.id == state.id)
        {
            return Err(MinimizeError::DuplicateStateId(state.id));
        }
    }
    let Some(entry_idx) = find_state_idx(graph.states, graph.entry) else {
        return Err(MinimizeError::InvalidEntry(graph.entry));
    };
    for edge in graph.edges {
        if find_state_idx(graph.states, edge.from).is_none() {
            return Err(MinimizeError::InvalidEdgeSource(edge.from));
        }
        match edge.kind {
            EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                if find_state_idx(graph.states, to).is_none() {
                    return Err(MinimizeError::InvalidEdgeTarget { from: edge.from, to });
                }
            }
            EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => {}
        }
        match edge.handle_op {
            HandleOp::None => {}
            HandleOp::Open(slot) | HandleOp::Close(slot) | HandleOp::TransferOut(slot) => {
                if slot.bit().is_none() {
                    return Err(MinimizeError::InvalidHandleSlot { from: edge.from, slot });
                }
            }
        }
    }
    Ok(entry_idx)
}

fn intern_symbol(
    symbols: &mut FixedVec<TransitionSymbol, MAX_MINIMIZE_EDGES>,
    sym: TransitionSymbol,
) -> Option<u16> {
    for (idx, existing) in symbols.as_slice().iter().enumerate() {
        if *existing == sym {
            return to_u16(idx);
        }
    }
    let idx = to_u16(symbols.len())?;
    if symbols.push(sym).is_err() {
        return None;
    }
    Some(idx)
}

fn terminal_obs_of(edge: &GraphEdge) -> Option<TerminalObs> {
    let kind = match edge.kind {
        EdgeKind::Done => TerminalKind::Done,
        EdgeKind::Fail => TerminalKind::Fail,
        EdgeKind::Abandon => TerminalKind::Abandon,
        EdgeKind::Ask { .. } | EdgeKind::CancelCleanup { .. } => return None,
    };
    Some(TerminalObs { kind, handle_op: edge.handle_op, label: edge.label })
}

fn same_terminal_signature(graph: &MachineGraph<'_>, a_id: StateId, b_id: StateId) -> bool {
    for edge in graph.edges {
        if edge.from == a_id
            && let Some(obs) = terminal_obs_of(edge)
        {
            let found = graph
                .edges
                .iter()
                .any(|other| other.from == b_id && terminal_obs_of(other) == Some(obs));
            if !found {
                return false;
            }
        }
    }
    for edge in graph.edges {
        if edge.from == b_id
            && let Some(obs) = terminal_obs_of(edge)
        {
            let found = graph
                .edges
                .iter()
                .any(|other| other.from == a_id && terminal_obs_of(other) == Some(obs));
            if !found {
                return false;
            }
        }
    }
    true
}

fn same_enabled_symbols(edges: &[DenseEdge], u: u16, v: u16) -> bool {
    for e in edges {
        if e.from == u {
            let found = edges.iter().any(|o| o.from == v && o.sym == e.sym);
            if !found {
                return false;
            }
        }
    }
    for e in edges {
        if e.from == v {
            let found = edges.iter().any(|o| o.from == u && o.sym == e.sym);
            if !found {
                return false;
            }
        }
    }
    true
}

/// Runs Hopcroft `O(n log n)` partition refinement on `graph` and independently verifies the
/// resulting quotient via [`verify_minimality`], minting a [`MinimalityProof`].
#[inline]
pub fn minimize_graph(graph: &MachineGraph<'_>) -> Result<MinimizedMachine, MinimizeError> {
    minimize_graph_with_terminals(graph, &[])
}

/// Runs Hopcroft `O(n log n)` partition refinement on `graph` with explicit absorbing
/// `terminal_states` (refusing any outgoing edge from a terminal state and keeping terminal
/// states separated from non-terminal states in `P_0`), then independently verifies the quotient.
#[inline]
pub fn minimize_graph_with_terminals(
    graph: &MachineGraph<'_>,
    terminal_states: &[StateId],
) -> Result<MinimizedMachine, MinimizeError> {
    let candidate = minimize_graph_with_terminals_unverified_with(graph, terminal_states, NoPlant)?;
    let proof = verify_minimality_with_terminals(graph, &candidate, terminal_states)
        .map_err(MinimizeError::QuotientVerificationFailed)?;
    Ok(MinimizedMachine { graph: candidate.graph, map: candidate.map, proof })
}

/// Runs Hopcroft partition refinement through the [`Planted`] seam without running the
/// [`verify_minimality`] oracle (for planted-bug control tests).
#[inline]
pub fn minimize_graph_unverified_with<P: Planted<MinimizePlant>>(
    graph: &MachineGraph<'_>,
    plant: P,
) -> Result<UnverifiedMinimization, MinimizeError> {
    minimize_graph_with_terminals_unverified_with(graph, &[], plant)
}

/// Runs Hopcroft partition refinement with explicit absorbing `terminal_states` through the
/// [`Planted`] seam without running the minimality oracle.
pub fn minimize_graph_with_terminals_unverified_with<P: Planted<MinimizePlant>>(
    graph: &MachineGraph<'_>,
    terminal_states: &[StateId],
    plant: P,
) -> Result<UnverifiedMinimization, MinimizeError> {
    let entry_orig = validate_graph(graph)?;

    let mut is_terminal = [false; MAX_GRAPH_STATES];
    for &tid in terminal_states {
        let Some(idx) = find_state_idx(graph.states, tid) else {
            return Err(MinimizeError::InvalidTerminalState(tid));
        };
        is_terminal[idx] = true;
    }
    if !terminal_states.is_empty() {
        for edge in graph.edges {
            if let Some(src_idx) = find_state_idx(graph.states, edge.from)
                && is_terminal[src_idx]
            {
                return Err(MinimizeError::TransitionFromTerminalState(edge.from));
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 1: Iterative BFS reachability from `entry` (dense `0..r` numbering).
    // -----------------------------------------------------------------------
    let mut orig_to_reach = [NONE_U16; MAX_GRAPH_STATES];
    let mut reach_to_orig = [0u16; MAX_GRAPH_STATES];
    let mut bfs_queue: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();

    let Some(entry_orig_u16) = to_u16(entry_orig) else {
        return Err(MinimizeError::TooManyStates {
            count: graph.states.len(),
            max: MAX_GRAPH_STATES,
        });
    };
    orig_to_reach[entry_orig] = 0;
    reach_to_orig[0] = entry_orig_u16;
    let mut r_count: usize = 1;
    let _ = bfs_queue.push(entry_orig_u16);

    let mut q_head: usize = 0;
    while q_head < bfs_queue.len() {
        let u_orig = usize::from(bfs_queue.as_slice()[q_head]);
        q_head += 1;
        let u_id = graph.states[u_orig].id;
        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let target = match edge.kind {
                EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => to,
                EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => continue,
            };
            let Some(v_orig) = find_state_idx(graph.states, target) else {
                return Err(MinimizeError::InvalidEdgeTarget { from: u_id, to: target });
            };
            if orig_to_reach[v_orig] == NONE_U16 {
                let Some(r_u16) = to_u16(r_count) else {
                    return Err(MinimizeError::TooManyStates {
                        count: r_count,
                        max: MAX_GRAPH_STATES,
                    });
                };
                let Some(v_orig_u16) = to_u16(v_orig) else {
                    return Err(MinimizeError::TooManyStates {
                        count: graph.states.len(),
                        max: MAX_GRAPH_STATES,
                    });
                };
                orig_to_reach[v_orig] = r_u16;
                reach_to_orig[r_count] = v_orig_u16;
                r_count += 1;
                let _ = bfs_queue.push(v_orig_u16);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 2: Extract transition alphabet, deduplicated dense edges, and determinism check.
    // -----------------------------------------------------------------------
    let mut symbols: FixedVec<TransitionSymbol, MAX_MINIMIZE_EDGES> = FixedVec::new();
    let mut dense_edges: FixedVec<DenseEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();

    for edge in graph.edges {
        let Some(u_orig) = find_state_idx(graph.states, edge.from) else {
            continue;
        };
        let u = orig_to_reach[u_orig];
        if u == NONE_U16 {
            continue;
        }
        let (is_cancel_cleanup, to_id) = match edge.kind {
            EdgeKind::Ask { to } => (false, to),
            EdgeKind::CancelCleanup { to } => (true, to),
            EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => continue,
        };
        let Some(v_orig) = find_state_idx(graph.states, to_id) else {
            return Err(MinimizeError::InvalidEdgeTarget { from: edge.from, to: to_id });
        };
        let v = orig_to_reach[v_orig];
        if v == NONE_U16 {
            continue;
        }
        let Some(sym) = intern_symbol(
            &mut symbols,
            TransitionSymbol { is_cancel_cleanup, handle_op: edge.handle_op, label: edge.label },
        ) else {
            return Err(MinimizeError::TooManyEdges {
                count: graph.edges.len(),
                max: MAX_MINIMIZE_EDGES,
            });
        };
        let de = DenseEdge { from: u, to: v, sym };
        if !dense_edges.as_slice().contains(&de) && dense_edges.push(de).is_err() {
            return Err(MinimizeError::TooManyEdges {
                count: graph.edges.len(),
                max: MAX_MINIMIZE_EDGES,
            });
        }
    }

    let mut deterministic = true;
    let edge_slice = dense_edges.as_slice();
    for (i, a) in edge_slice.iter().enumerate() {
        if let Some(rest) = edge_slice.get(i + 1..)
            && rest.iter().any(|b| b.from == a.from && b.sym == a.sym && b.to != a.to)
        {
            deterministic = false;
            break;
        }
    }

    // -----------------------------------------------------------------------
    // Pass 3: Initial partition P_0 by `(loop_state, terminal_obs_set, enabled_symbols)`.
    // -----------------------------------------------------------------------
    let mut init_class = [0u16; MAX_GRAPH_STATES];
    let mut class_rep = [0u16; MAX_GRAPH_STATES];
    let mut num_blocks: usize = 0;

    for u in 0..r_count {
        let u_orig = usize::from(reach_to_orig[u]);
        let u_node = graph.states[u_orig];
        let mut found_block = None;
        for b in 0..num_blocks {
            let rep_reach = usize::from(class_rep[b]);
            let rep_orig = usize::from(reach_to_orig[rep_reach]);
            let rep_node = graph.states[rep_orig];
            if u_node.loop_state == rep_node.loop_state
                && is_terminal[u_orig] == is_terminal[rep_orig]
                && same_terminal_signature(graph, u_node.id, rep_node.id)
                && same_enabled_symbols(
                    dense_edges.as_slice(),
                    to_u16(u).unwrap_or(0),
                    class_rep[b],
                )
            {
                found_block = Some(b);
                break;
            }
        }
        let b_idx = match found_block {
            Some(b) => b,
            None => {
                let b = num_blocks;
                class_rep[b] = to_u16(u).unwrap_or(0);
                num_blocks += 1;
                b
            }
        };
        init_class[u] = to_u16(b_idx).unwrap_or(0);
    }

    // Build Valmari/Hopcroft O(1)-move refinable partition (`elem`, `loc`, `first`, `past`, `block_of`).
    let mut block_counts = [0usize; MAX_GRAPH_STATES];
    for u in 0..r_count {
        block_counts[usize::from(init_class[u])] += 1;
    }

    let mut first = [0usize; MAX_GRAPH_STATES];
    let mut past = [0usize; MAX_GRAPH_STATES];
    let mut cursor = [0usize; MAX_GRAPH_STATES];
    let mut offset = 0usize;
    for b in 0..num_blocks {
        first[b] = offset;
        cursor[b] = offset;
        offset += block_counts[b];
        past[b] = offset;
    }

    let mut elem = [0u16; MAX_GRAPH_STATES];
    let mut loc = [0usize; MAX_GRAPH_STATES];
    let mut block_of = [0u16; MAX_GRAPH_STATES];
    for u in 0..r_count {
        let b = usize::from(init_class[u]);
        let pos = cursor[b];
        cursor[b] += 1;
        elem[pos] = to_u16(u).unwrap_or(0);
        loc[u] = pos;
        block_of[u] = init_class[u];
    }

    // -----------------------------------------------------------------------
    // Pass 4: Build reverse CSR adjacency list for O(deg_in(C)) splitter refinement.
    // -----------------------------------------------------------------------
    let m = dense_edges.len();
    let mut rev_start = [0usize; MAX_GRAPH_STATES + 1];
    for e in dense_edges.as_slice() {
        rev_start[usize::from(e.to) + 1] += 1;
    }
    for v in 0..r_count {
        rev_start[v + 1] += rev_start[v];
    }
    let mut rev_fill = rev_start;
    let mut rev_src = [0u16; MAX_MINIMIZE_EDGES];
    let mut rev_sym = [0u16; MAX_MINIMIZE_EDGES];
    for e in dense_edges.as_slice() {
        let v = usize::from(e.to);
        let pos = rev_fill[v];
        rev_fill[v] += 1;
        rev_src[pos] = e.from;
        rev_sym[pos] = e.sym;
    }

    // -----------------------------------------------------------------------
    // Pass 5: Hopcroft O((n + m) log n) partition-refinement loop.
    // -----------------------------------------------------------------------
    let mut refinement_splits: u16 = 0;

    if !plant.has(MinimizePlant::SkipRefinement) && num_blocks < r_count {
        let mut worklist: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();
        let mut in_worklist = [false; MAX_GRAPH_STATES];

        // Push all initial blocks into the splitter worklist (for deterministic graphs, skipping
        // the single largest block is also sound; pushing all initial blocks is uniform and
        // preserves O((n + m) log n)).
        for b in 0..num_blocks {
            if let Some(b_u16) = to_u16(b) {
                let _ = worklist.push(b_u16);
                in_worklist[b] = true;
            }
        }

        // Per-splitter symbol grouping lists (`sym_head`, `list_src`, `list_next`).
        let mut sym_head = [NONE_U16; MAX_MINIMIZE_EDGES];
        let mut list_src = [0u16; MAX_MINIMIZE_EDGES];
        let mut list_next = [NONE_U16; MAX_MINIMIZE_EDGES];
        let mut touched_syms: FixedVec<u16, MAX_MINIMIZE_EDGES> = FixedVec::new();

        // Per-symbol deduplication epoch + touched-block tracking.
        let mut seen_epoch = [0u32; MAX_GRAPH_STATES];
        let mut epoch: u32 = 0;
        let mut in_touched_blocks = [false; MAX_GRAPH_STATES];
        let mut split_pos = [0usize; MAX_GRAPH_STATES];
        let mut touched_blocks: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();

        // Bounded pops: every block can be pushed at most O(log n) times (deterministic) or
        // O(n) times (non-deterministic), with total splits <= r_count - 1 < MAX_GRAPH_STATES.
        let max_pops = r_count.saturating_mul(4).max(16);
        let mut pops = 0usize;

        while let Some(c_u16) = worklist.pop() {
            if pops >= max_pops {
                break;
            }
            pops += 1;
            let c = usize::from(c_u16);
            in_worklist[c] = false;

            // Gather all incoming edges `(u, sym)` into states `v in C`, grouped by `sym`.
            let c_first = first[c];
            let c_past = past[c];
            let mut list_len: usize = 0;
            touched_syms.clear();

            for pos in c_first..c_past {
                let v = usize::from(elem[pos]);
                let e_start = rev_start[v];
                let e_end = rev_start[v + 1];
                for e_idx in e_start..e_end {
                    let sym = usize::from(rev_sym[e_idx]);
                    if sym_head[sym] == NONE_U16 {
                        let _ = touched_syms.push(rev_sym[e_idx]);
                    }
                    if list_len < m {
                        list_src[list_len] = rev_src[e_idx];
                        list_next[list_len] = sym_head[sym];
                        sym_head[sym] = to_u16(list_len).unwrap_or(NONE_U16);
                        list_len += 1;
                    }
                }
            }

            // Refine blocks against `(C, sym)` for each symbol that actually enters `C`.
            for &sym_u16 in touched_syms.as_slice() {
                let sym = usize::from(sym_u16);
                epoch = epoch.wrapping_add(1);
                if epoch == 0 {
                    seen_epoch = [0u32; MAX_GRAPH_STATES];
                    epoch = 1;
                }
                touched_blocks.clear();

                let mut cur = sym_head[sym];
                while cur != NONE_U16 {
                    let node_idx = usize::from(cur);
                    let u_u16 = list_src[node_idx];
                    let u = usize::from(u_u16);
                    cur = list_next[node_idx];

                    if seen_epoch[u] == epoch {
                        continue;
                    }
                    seen_epoch[u] = epoch;

                    let b_u16 = block_of[u];
                    let b = usize::from(b_u16);
                    if !in_touched_blocks[b] {
                        in_touched_blocks[b] = true;
                        split_pos[b] = first[b];
                        let _ = touched_blocks.push(b_u16);
                    }

                    // Move `u` into the hit prefix `[first[b], split_pos[b])` in O(1).
                    let target_pos = split_pos[b];
                    let cur_pos = loc[u];
                    if cur_pos != target_pos {
                        let swapped_u = elem[target_pos];
                        elem[target_pos] = u_u16;
                        elem[cur_pos] = swapped_u;
                        loc[u] = target_pos;
                        loc[usize::from(swapped_u)] = cur_pos;
                    }
                    split_pos[b] += 1;
                }

                // Commit every strict split `first[b] < split_pos[b] < past[b]`.
                for &b_u16 in touched_blocks.as_slice() {
                    let b = usize::from(b_u16);
                    in_touched_blocks[b] = false;
                    let b_first = first[b];
                    let b_past = past[b];
                    let hit_end = split_pos[b];

                    if hit_end <= b_first || hit_end >= b_past {
                        continue;
                    }

                    let left_len = hit_end - b_first;
                    let right_len = b_past - hit_end;
                    let new_b = num_blocks;
                    if new_b >= MAX_GRAPH_STATES {
                        continue;
                    }
                    let Some(new_b_u16) = to_u16(new_b) else {
                        continue;
                    };
                    num_blocks += 1;
                    refinement_splits = refinement_splits.saturating_add(1);

                    // Assign the smaller half to `new_b` so `block_of` updates touch O(n log n)
                    // elements total across the entire refinement run.
                    if left_len <= right_len {
                        first[new_b] = b_first;
                        past[new_b] = hit_end;
                        first[b] = hit_end;
                    } else {
                        first[new_b] = hit_end;
                        past[new_b] = b_past;
                        past[b] = hit_end;
                    }

                    for pos in first[new_b]..past[new_b] {
                        block_of[usize::from(elem[pos])] = new_b_u16;
                    }

                    // Hopcroft smaller-half worklist rule (and both halves for non-deterministic
                    // LTS to guarantee exact strong bisimulation).
                    if !in_worklist[new_b] {
                        let _ = worklist.push(new_b_u16);
                        in_worklist[new_b] = true;
                    }
                    if !deterministic && !in_worklist[b] {
                        let _ = worklist.push(b_u16);
                        in_worklist[b] = true;
                    }
                }

                sym_head[sym] = NONE_U16;
            }
        }
    }

    // Optional planted bug: corrupt the quotient by merging two distinct classes.
    if plant.has(MinimizePlant::CorruptMerge) && num_blocks >= 2 {
        let victim = to_u16(num_blocks - 1).unwrap_or(1);
        let target = to_u16(num_blocks - 2).unwrap_or(0);
        for u in 0..r_count {
            if block_of[u] == victim {
                block_of[u] = target;
            }
        }
        num_blocks -= 1;
    }

    // -----------------------------------------------------------------------
    // Pass 6: Canonical BFS-order class numbering starting from `entry` (`StateId(0)`).
    // -----------------------------------------------------------------------
    let mut old_to_canon = [NONE_U16; MAX_GRAPH_STATES];
    let mut canon_rep_orig = [0u16; MAX_GRAPH_STATES];
    let mut canon_count: usize = 0;

    for u in 0..r_count {
        let old_b = usize::from(block_of[u]);
        if old_to_canon[old_b] == NONE_U16 {
            let Some(cid) = to_u16(canon_count) else {
                return Err(MinimizeError::TooManyStates {
                    count: canon_count,
                    max: MAX_GRAPH_STATES,
                });
            };
            old_to_canon[old_b] = cid;
            canon_rep_orig[canon_count] = reach_to_orig[u];
            canon_count += 1;
        }
    }

    let mut reach_canon = [0u16; MAX_GRAPH_STATES];
    for u in 0..r_count {
        reach_canon[u] = old_to_canon[usize::from(block_of[u])];
    }

    // Optional planted bug: split a class with >= 2 members into two identical duplicate classes
    // (preserves bisimulation soundness while breaking minimality).
    if plant.has(MinimizePlant::SplitEquivalent) && canon_count < MAX_GRAPH_STATES {
        for c in 0..canon_count {
            let c_u16 = to_u16(c).unwrap_or(0);
            let mut first_member = None;
            let mut second_member = None;
            for u in 0..r_count {
                if reach_canon[u] == c_u16 {
                    if first_member.is_none() {
                        first_member = Some(u);
                    } else {
                        second_member = Some(u);
                        break;
                    }
                }
            }
            if let Some(u2) = second_member
                && let Some(new_cid) = to_u16(canon_count)
            {
                reach_canon[u2] = new_cid;
                canon_rep_orig[canon_count] = reach_to_orig[u2];
                canon_count += 1;
                break;
            }
        }
    }

    // Build `StateEquivalenceMap`.
    let mut map_entries: FixedVec<StateMappingEntry, MAX_GRAPH_STATES> = FixedVec::new();
    for (orig_idx, state) in graph.states.iter().enumerate() {
        let r_idx = orig_to_reach[orig_idx];
        let mapped = if r_idx == NONE_U16 {
            None
        } else {
            Some(StateId(reach_canon[usize::from(r_idx)]))
        };
        let _ = map_entries.push(StateMappingEntry { original: state.id, minimized: mapped });
    }
    let map = StateEquivalenceMap {
        entries: map_entries,
        class_count: to_u16(canon_count).unwrap_or(0),
        reachable_count: to_u16(r_count).unwrap_or(0),
    };

    // Build canonical `MinimizedMachineGraph`.
    let mut min_states: FixedVec<StateNode, MAX_GRAPH_STATES> = FixedVec::new();
    for c in 0..canon_count {
        let rep = graph.states[usize::from(canon_rep_orig[c])];
        let initial_handles = if c == 0 { graph.states[entry_orig].initial_handles } else { 0 };
        let _ = min_states.push(StateNode {
            id: StateId(to_u16(c).unwrap_or(0)),
            name: rep.name,
            loop_state: rep.loop_state,
            initial_handles,
        });
    }

    let mut min_edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();
    for c in 0..canon_count {
        let rep_id = graph.states[usize::from(canon_rep_orig[c])].id;
        let from_id = StateId(to_u16(c).unwrap_or(0));
        for edge in graph.edges {
            if edge.from != rep_id {
                continue;
            }
            let kind = match edge.kind {
                EdgeKind::Ask { to } => {
                    let Some(to_orig) = find_state_idx(graph.states, to) else {
                        continue;
                    };
                    let r_to = orig_to_reach[to_orig];
                    if r_to == NONE_U16 {
                        continue;
                    }
                    EdgeKind::Ask { to: StateId(reach_canon[usize::from(r_to)]) }
                }
                EdgeKind::CancelCleanup { to } => {
                    let Some(to_orig) = find_state_idx(graph.states, to) else {
                        continue;
                    };
                    let r_to = orig_to_reach[to_orig];
                    if r_to == NONE_U16 {
                        continue;
                    }
                    EdgeKind::CancelCleanup { to: StateId(reach_canon[usize::from(r_to)]) }
                }
                EdgeKind::Done => EdgeKind::Done,
                EdgeKind::Fail => EdgeKind::Fail,
                EdgeKind::Abandon => EdgeKind::Abandon,
            };
            let new_edge = GraphEdge {
                from: from_id,
                kind,
                handle_op: edge.handle_op,
                label: edge.label,
            };
            if !min_edges.as_slice().contains(&new_edge) && min_edges.push(new_edge).is_err() {
                return Err(MinimizeError::TooManyEdges {
                    count: graph.edges.len(),
                    max: MAX_MINIMIZE_EDGES,
                });
            }
        }
    }

    let minimized_graph = MinimizedMachineGraph {
        name: graph.name,
        entry: StateId(0),
        grace_max_steps: graph.grace_max_steps,
        states: min_states,
        edges: min_edges,
    };

    Ok(UnverifiedMinimization {
        graph: minimized_graph,
        map,
        refinement_splits,
        deterministic,
    })
}

fn mapped_edge_kind(kind: EdgeKind, map: &StateEquivalenceMap) -> Option<EdgeKind> {
    match kind {
        EdgeKind::Ask { to } => Some(EdgeKind::Ask { to: map.map_state(to)? }),
        EdgeKind::CancelCleanup { to } => Some(EdgeKind::CancelCleanup { to: map.map_state(to)? }),
        EdgeKind::Done => Some(EdgeKind::Done),
        EdgeKind::Fail => Some(EdgeKind::Fail),
        EdgeKind::Abandon => Some(EdgeKind::Abandon),
    }
}

fn same_quotient_transitions(
    original: &MachineGraph<'_>,
    map: &StateEquivalenceMap,
    a_id: StateId,
    b_id: StateId,
) -> bool {
    for e in original.edges {
        if e.from != a_id {
            continue;
        }
        let Some(ak) = mapped_edge_kind(e.kind, map) else {
            return false;
        };
        let found = original.edges.iter().any(|o| {
            o.from == b_id
                && o.handle_op == e.handle_op
                && o.label == e.label
                && mapped_edge_kind(o.kind, map) == Some(ak)
        });
        if !found {
            return false;
        }
    }
    for e in original.edges {
        if e.from != b_id {
            continue;
        }
        let Some(bk) = mapped_edge_kind(e.kind, map) else {
            return false;
        };
        let found = original.edges.iter().any(|o| {
            o.from == a_id
                && o.handle_op == e.handle_op
                && o.label == e.label
                && mapped_edge_kind(o.kind, map) == Some(bk)
        });
        if !found {
            return false;
        }
    }
    true
}

/// Independent quotient & minimality oracle: verifies that `candidate` is (1) a sound strong
/// bisimulation quotient of `original` and (2) Myhill-Nerode minimal (every pair of distinct
/// classes is finitely distinguishable), minting a [`MinimalityProof`].
#[inline]
pub fn verify_minimality(
    original: &MachineGraph<'_>,
    candidate: &UnverifiedMinimization,
) -> Result<MinimalityProof, QuotientError> {
    verify_minimality_with_terminals(original, candidate, &[])
}

/// Independent quotient & minimality oracle accounting for explicit absorbing `terminal_states`.
pub fn verify_minimality_with_terminals(
    original: &MachineGraph<'_>,
    candidate: &UnverifiedMinimization,
    terminal_states: &[StateId],
) -> Result<MinimalityProof, QuotientError> {
    let map = &candidate.map;
    let min = &candidate.graph;
    let class_count = min.states.len();
    let class_count_u16 = to_u16(class_count).unwrap_or(0);

    let mut is_terminal = [false; MAX_GRAPH_STATES];
    for &tid in terminal_states {
        if let Some(idx) = find_state_idx(original.states, tid) {
            is_terminal[idx] = true;
        }
    }

    // 1. Entry mapping check.
    let actual_entry = map.map_state(original.entry);
    if actual_entry != Some(min.entry) {
        return Err(QuotientError::EntryMismatch { expected: min.entry, actual: actual_entry });
    }

    // 2. Compute reachable original states independently via iterative BFS.
    let mut reachable = [false; MAX_GRAPH_STATES];
    let mut queue: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let Some(entry_idx) = find_state_idx(original.states, original.entry) else {
        return Err(QuotientError::EntryMismatch { expected: min.entry, actual: None });
    };
    reachable[entry_idx] = true;
    let _ = queue.push(entry_idx);
    let mut qh = 0usize;
    while qh < queue.len() {
        let u = queue.as_slice()[qh];
        qh += 1;
        let u_id = original.states[u].id;
        for edge in original.edges {
            if edge.from != u_id {
                continue;
            }
            if let EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } = edge.kind
                && let Some(v) = find_state_idx(original.states, to)
                && !reachable[v]
            {
                reachable[v] = true;
                let _ = queue.push(v);
            }
        }
    }

    // 3. Every reachable original state maps to a valid class `0..class_count`.
    let mut class_first_orig = [NONE_U16; MAX_GRAPH_STATES];
    let mut reachable_count: u16 = 0;
    for (orig_idx, state) in original.states.iter().enumerate() {
        if !reachable[orig_idx] {
            continue;
        }
        reachable_count = reachable_count.saturating_add(1);
        let Some(class) = map.map_state(state.id) else {
            return Err(QuotientError::UnmappedReachableState(state.id));
        };
        let c_idx = usize::from(class.0);
        if c_idx >= class_count {
            return Err(QuotientError::InvalidClassId {
                state: state.id,
                class,
                class_count: class_count_u16,
            });
        }
        if class_first_orig[c_idx] == NONE_U16 {
            class_first_orig[c_idx] = to_u16(orig_idx).unwrap_or(0);
        } else {
            let rep_idx = usize::from(class_first_orig[c_idx]);
            let rep = original.states[rep_idx];
            if rep.loop_state != state.loop_state
                || is_terminal[rep_idx] != is_terminal[orig_idx]
                || !same_terminal_signature(original, rep.id, state.id)
            {
                return Err(QuotientError::ObservableMismatch {
                    state_a: rep.id,
                    state_b: state.id,
                    class,
                });
            }
            if !same_quotient_transitions(original, map, rep.id, state.id) {
                return Err(QuotientError::TransitionMismatch {
                    state_a: rep.id,
                    state_b: state.id,
                    class,
                });
            }
        }
    }

    // 4. Verify minimized graph edges match each class representative's quotient edges bidirectionally.
    for c in 0..class_count {
        if class_first_orig[c] == NONE_U16 {
            return Err(QuotientError::MinimizedEdgeMismatch {
                class: StateId(to_u16(c).unwrap_or(0)),
            });
        }
        let rep = original.states[usize::from(class_first_orig[c])];
        let c_id = StateId(to_u16(c).unwrap_or(0));
        if min.states.as_slice()[c].loop_state != rep.loop_state {
            return Err(QuotientError::MinimizedEdgeMismatch { class: c_id });
        }
        for oe in original.edges {
            if oe.from != rep.id {
                continue;
            }
            let Some(mk) = mapped_edge_kind(oe.kind, map) else {
                return Err(QuotientError::MinimizedEdgeMismatch { class: c_id });
            };
            let expected = GraphEdge {
                from: c_id,
                kind: mk,
                handle_op: oe.handle_op,
                label: oe.label,
            };
            if !min.edges.as_slice().contains(&expected) {
                return Err(QuotientError::MinimizedEdgeMismatch { class: c_id });
            }
        }
        for me in min.edges.as_slice() {
            if me.from != c_id {
                continue;
            }
            let found = original.edges.iter().any(|oe| {
                oe.from == rep.id
                    && oe.handle_op == me.handle_op
                    && oe.label == me.label
                    && mapped_edge_kind(oe.kind, map) == Some(me.kind)
            });
            if !found {
                return Err(QuotientError::MinimizedEdgeMismatch { class: c_id });
            }
        }
    }

    // 5. Pairwise Myhill-Nerode minimality (table-filling distinguishability fixpoint):
    //    bit `(i, j)` in `dist` (8 KB bit-packed matrix for 256x256) becomes `1` once classes
    //    `i` and `j` are witnessed distinguishable. If any pair `i < j` remains indistinguishable
    //    at fixpoint, the quotient is not minimal.
    let mut dist = [[0u64; 4]; MAX_GRAPH_STATES];
    let min_graph = min.as_machine_graph();

    for i in 0..class_count {
        let rep_i_term = is_terminal[usize::from(class_first_orig[i])];
        for j in (i + 1)..class_count {
            let si = min.states.as_slice()[i];
            let sj = min.states.as_slice()[j];
            let rep_j_term = is_terminal[usize::from(class_first_orig[j])];
            if si.loop_state != sj.loop_state
                || rep_i_term != rep_j_term
                || !same_terminal_signature(&min_graph, si.id, sj.id)
            {
                set_dist(&mut dist, i, j);
            }
        }
    }

    for _ in 0..class_count {
        let mut changed = false;
        for i in 0..class_count {
            let id_i = min.states.as_slice()[i].id;
            for j in (i + 1)..class_count {
                if is_dist(&dist, i, j) {
                    continue;
                }
                let id_j = min.states.as_slice()[j].id;
                let separated = has_distinguishing_step(&min_graph, id_i, id_j, &dist)
                    || has_distinguishing_step(&min_graph, id_j, id_i, &dist);
                if separated {
                    set_dist(&mut dist, i, j);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    for i in 0..class_count {
        for j in (i + 1)..class_count {
            if !is_dist(&dist, i, j) {
                return Err(QuotientError::NotMinimal {
                    class_a: min.states.as_slice()[i].id,
                    class_b: min.states.as_slice()[j].id,
                });
            }
        }
    }

    Ok(MinimalityProof {
        original_states: to_u16(original.states.len()).unwrap_or(0),
        reachable_states: reachable_count,
        minimized_states: class_count_u16,
        refinement_splits: candidate.refinement_splits,
        deterministic: candidate.deterministic,
    })
}

#[inline]
fn is_dist(dist: &[[u64; 4]; MAX_GRAPH_STATES], i: usize, j: usize) -> bool {
    let word = j >> 6;
    let bit = j & 63;
    (dist[i][word] & (1u64 << bit)) != 0
}

#[inline]
fn set_dist(dist: &mut [[u64; 4]; MAX_GRAPH_STATES], i: usize, j: usize) {
    dist[i][j >> 6] |= 1u64 << (j & 63);
    dist[j][i >> 6] |= 1u64 << (i & 63);
}

fn has_distinguishing_step(
    min_graph: &MachineGraph<'_>,
    from_a: StateId,
    from_b: StateId,
    dist: &[[u64; 4]; MAX_GRAPH_STATES],
) -> bool {
    for ea in min_graph.edges {
        if ea.from != from_a {
            continue;
        }
        let (is_cancel, to_a) = match ea.kind {
            EdgeKind::Ask { to } => (false, to),
            EdgeKind::CancelCleanup { to } => (true, to),
            EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => continue,
        };
        let ta_idx = usize::from(to_a.0);
        // `from_a` has an edge `(is_cancel, handle_op, label)` to `to_a`; check if `from_b` has
        // ANY matching edge to a state indistinguishable from `to_a`.
        let matched = min_graph.edges.iter().any(|eb| {
            if eb.from != from_b || eb.handle_op != ea.handle_op || eb.label != ea.label {
                return false;
            }
            match (is_cancel, eb.kind) {
                (false, EdgeKind::Ask { to: to_b })
                | (true, EdgeKind::CancelCleanup { to: to_b }) => {
                    !is_dist(dist, ta_idx, usize::from(to_b.0))
                }
                _ => false,
            }
        });
        if !matched {
            return true;
        }
    }
    false
}
