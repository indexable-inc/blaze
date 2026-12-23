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
//!    - `StateNode::loop_state`, absorbing terminal status and incoming live-handle mask,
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
//!    bisimulation congruence and Myhill-Nerode irreducibility by independent Moore refinement.

mod minimize;
mod verify;

pub use minimize::{
    minimize_graph, minimize_graph_unverified_with, minimize_graph_with_terminals,
    minimize_graph_with_terminals_unverified_with,
};
pub use verify::{MinimalityProof, verify_minimality, verify_minimality_with_terminals};

use crate::fixed::{FixedVec, Full};
use crate::graph::{
    EdgeKind, GraphEdge, GraphError, HandleOp, HandleSlot, MAX_GRAPH_STATES, MachineGraph, StateId, StateNode,
};
use crate::planted::Plants;

/// Hard upper bound on edges in one minimized [`MachineGraph`] (Rule 18 `bounded-progress`).
pub const MAX_MINIMIZE_EDGES: usize = 1024;

const NONE_U16: u16 = u16::MAX;
const INVALID_METADATA: MinimizeError =
    MinimizeError::QuotientVerificationFailed(QuotientError::InvalidMetadata);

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
    HandleError(crate::graph::GraphError),
    QuotientVerificationFailed(QuotientError),
}

impl MinimizeError {
    fn states_full<T>(full: Full<T>) -> Self {
        Self::TooManyStates { count: full.cap.saturating_add(1), max: full.cap }
    }

    fn edges_full<T>(full: Full<T>) -> Self {
        Self::TooManyEdges { count: full.cap.saturating_add(1), max: full.cap }
    }
}

impl From<MinimizeError> for QuotientError {
    // The oracle can encounter the same indexing errors as the minimizer.
    // Unwrap an existing oracle error to avoid a recursive error type.
    fn from(error: MinimizeError) -> Self {
        let cause = match error {
            MinimizeError::QuotientVerificationFailed(error) => return error,
            MinimizeError::TooManyEdges { count, max } => return QuotientError::TooManyEdges { count, max },
            MinimizeError::TooManyStates { count, max } => GraphError::TooManyStates { count, max },
            MinimizeError::DuplicateStateId(id) => GraphError::DuplicateStateId(id),
            MinimizeError::InvalidEntry(id) => GraphError::InvalidEntry(id),
            MinimizeError::InvalidEdgeSource(id) => GraphError::InvalidEdgeSource(id),
            MinimizeError::InvalidEdgeTarget { from, to } => GraphError::InvalidEdgeTarget { from, to },
            MinimizeError::InvalidHandleSlot { from, slot } => GraphError::InvalidHandleSlot { from, slot },
            MinimizeError::InvalidTerminalState(id) => GraphError::InvalidTerminalState(id),
            MinimizeError::TransitionFromTerminalState(from) => GraphError::TransitionFromTerminalState { from },
            MinimizeError::HandleError(error) => error,
        };
        QuotientError::OriginalGraph(cause)
    }
}

/// Typed error returned by the independent quotient oracle [`verify_minimality`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuotientError {
    InvalidOriginal,
    OriginalGraph(GraphError),
    TooManyEdges { count: usize, max: usize },
    IndexOverflow { value: usize, cause: core::num::TryFromIntError },
    InvalidMetadata,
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
            (None, _) | (Some(_), None) => false,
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

    /// Original [`StateId`]s belonging to `class`, in declaration order.
    pub fn class_members(&self, class: StateId) -> impl Iterator<Item = StateId> + '_ {
        self.entries().iter()
            .filter(move |entry| entry.minimized == Some(class))
            .map(|entry| entry.original)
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

#[inline]
fn find_state_idx(states: &[StateNode], id: StateId) -> Option<usize> {
    states.iter().position(|s| s.id == id)
}

#[inline]
fn to_u16(value: usize) -> Result<u16, MinimizeError> {
    u16::try_from(value).map_err(|cause| {
        MinimizeError::QuotientVerificationFailed(QuotientError::IndexOverflow { value, cause })
    })
}

fn advance(cursor: &mut usize) -> Result<(), MinimizeError> {
    *cursor = cursor.checked_add(1).ok_or(INVALID_METADATA)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn exhausted_cursor_never_reuses_the_first_row() {
    let mut cursor = usize::MAX - 1;
    assert_eq!(advance(&mut cursor), Ok(()));
    assert_eq!(cursor, usize::MAX);
    assert_eq!(advance(&mut cursor), Err(INVALID_METADATA));
    assert_eq!(cursor, usize::MAX);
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
    let mut states = graph.states.iter();
    while let Some(state) = states.next() {
        if states.clone().any(|other| other.id == state.id) {
            return Err(MinimizeError::DuplicateStateId(state.id));
        }
    }
    let Some(entry_idx) = find_state_idx(graph.states, graph.entry) else {
        return Err(MinimizeError::InvalidEntry(graph.entry));
    };
    for edge in graph.edges {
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

// Index only validated graphs. Each edge occurs once in its source's row, in declaration
// order. Targets are original indices, never sparse StateIds.
struct IndexedGraph<'a> {
    graph: MachineGraph<'a>,
    start: [usize; MAX_GRAPH_STATES + 1],
    rows: [u16; MAX_MINIMIZE_EDGES],
    target: [Option<usize>; MAX_MINIMIZE_EDGES],
    terminal: [bool; MAX_GRAPH_STATES],
    mask: [u32; MAX_GRAPH_STATES],
    order: FixedVec<usize, MAX_GRAPH_STATES>,
    rank: [u16; MAX_GRAPH_STATES],
}

impl<'a> IndexedGraph<'a> {
    fn new(graph: &MachineGraph<'a>, terminals: &[StateId]) -> Result<Self, MinimizeError> {
        let entry = validate_graph(graph)?;
        let mut index = Self {
            graph: *graph,
            start: [0; MAX_GRAPH_STATES + 1],
            rows: [0; MAX_MINIMIZE_EDGES],
            target: [None; MAX_MINIMIZE_EDGES],
            terminal: [false; MAX_GRAPH_STATES],
            mask: [0; MAX_GRAPH_STATES],
            order: FixedVec::new(),
            rank: [NONE_U16; MAX_GRAPH_STATES],
        };
        for &id in terminals {
            let i = find_state_idx(graph.states, id).ok_or(MinimizeError::InvalidTerminalState(id))?;
            *index.terminal.get_mut(i).ok_or(INVALID_METADATA)? = true;
        }
        let mut source = [0usize; MAX_MINIMIZE_EDGES];
        for (i, e) in graph.edges.iter().enumerate() {
            let u = find_state_idx(graph.states, e.from).ok_or(MinimizeError::InvalidEdgeSource(e.from))?;
            if *index.terminal.get(u).ok_or(INVALID_METADATA)? {
                return Err(MinimizeError::TransitionFromTerminalState(e.from));
            }
            *source.get_mut(i).ok_or(INVALID_METADATA)? = u;
            let end = u.checked_add(1).ok_or(INVALID_METADATA)?;
            advance(index.start.get_mut(end).ok_or(INVALID_METADATA)?)?;
            *index.target.get_mut(i).ok_or(INVALID_METADATA)? = match e.kind {
                EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => Some(
                    find_state_idx(graph.states, to)
                        .ok_or(MinimizeError::InvalidEdgeTarget { from: e.from, to })?,
                ),
                EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => None,
            };
        }
        let mut total = 0usize;
        for end in index.start.iter_mut().skip(1).take(graph.states.len()) {
            total = total.checked_add(*end).ok_or(INVALID_METADATA)?;
            *end = total;
        }
        let mut cursor = index.start;
        for (i, &u) in source.iter().take(graph.edges.len()).enumerate() {
            let slot = cursor.get_mut(u).ok_or(INVALID_METADATA)?;
            *index.rows.get_mut(*slot).ok_or(INVALID_METADATA)? = to_u16(i)?;
            advance(slot)?;
        }

        // Every reachable state has a unique incoming mask. Merging equal-looking
        // Abandon states with different obligations would create a conflicting join.
        *index.mask.get_mut(entry).ok_or(INVALID_METADATA)? =
            graph.states.get(entry).ok_or(INVALID_METADATA)?.initial_handles;
        *index.rank.get_mut(entry).ok_or(INVALID_METADATA)? = 0;
        index.order.push(entry).map_err(MinimizeError::states_full)?;
        for head in 0..MAX_GRAPH_STATES {
            let Some(&u) = index.order.as_slice().get(head) else { break };
            let incoming = *index.mask.get(u).ok_or(INVALID_METADATA)?;
            if *index.terminal.get(u).ok_or(INVALID_METADATA)? && incoming != 0 {
                return Err(MinimizeError::HandleError(crate::graph::GraphError::HandleLeakedOnTerminal {
                    state: graph.states.get(u).ok_or(INVALID_METADATA)?.id,
                    live_mask: incoming,
                }));
            }
            for &row in index.rows.get(index.row_range(u)?).ok_or(INVALID_METADATA)? {
                let i = usize::from(row);
                let edge = graph.edges.get(i).ok_or(INVALID_METADATA)?;
                let mask = crate::graph::apply_handle_op(edge.from, incoming, edge.handle_op)
                    .map_err(MinimizeError::HandleError)?;
                let Some(v) = *index.target.get(i).ok_or(INVALID_METADATA)? else {
                    let from = edge.from;
                    let live_mask = mask;
                    let error = match edge.kind {
                        EdgeKind::Done => crate::graph::GraphError::HandleLeakedOnDone { from, live_mask },
                        EdgeKind::Fail => crate::graph::GraphError::HandleLeakedOnFail { from, live_mask },
                        EdgeKind::Abandon => continue,
                        EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                            return Err(MinimizeError::InvalidEdgeTarget { from, to });
                        }
                    };
                    if mask != 0 {
                        return Err(MinimizeError::HandleError(error));
                    }
                    continue;
                };
                let rank = index.rank.get_mut(v).ok_or(INVALID_METADATA)?;
                let known = index.mask.get_mut(v).ok_or(INVALID_METADATA)?;
                if *rank == NONE_U16 {
                    *known = mask;
                    *rank = to_u16(index.order.len())?;
                    index.order.push(v).map_err(MinimizeError::states_full)?;
                } else if *known != mask {
                    return Err(MinimizeError::HandleError(crate::graph::GraphError::HandleMaskConflict {
                        state: graph.states.get(v).ok_or(INVALID_METADATA)?.id, a: *known, b: mask,
                    }));
                }
            }
        }
        Ok(index)
    }

    fn row_range(&self, u: usize) -> Result<core::ops::Range<usize>, MinimizeError> {
        let &[start, end, ..] = self.start.get(u..).ok_or(INVALID_METADATA)? else {
            return Err(INVALID_METADATA);
        };
        Ok(start..end)
    }

    fn outgoing(&self, u: usize) -> Result<&[u16], MinimizeError> {
        self.rows.get(self.row_range(u)?).ok_or(INVALID_METADATA)
    }

    fn same_symbol(&self, i: usize, j: usize) -> Result<bool, MinimizeError> {
        let a = self.graph.edges.get(i).ok_or(INVALID_METADATA)?;
        let b = self.graph.edges.get(j).ok_or(INVALID_METADATA)?;
        Ok(a.label == b.label && a.handle_op == b.handle_op
            && match a.kind {
                EdgeKind::Ask { .. } => matches!(b.kind, EdgeKind::Ask { .. }),
                EdgeKind::CancelCleanup { .. } => matches!(b.kind, EdgeKind::CancelCleanup { .. }),
                EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => a.kind == b.kind,
            })
    }

    fn same_signature(
        &self,
        u: usize,
        v: usize,
        classes: &[u16; MAX_GRAPH_STATES],
    ) -> Result<bool, MinimizeError> {
        let observation = |s: usize| {
            Ok::<_, MinimizeError>((
                self.graph.states.get(s).ok_or(INVALID_METADATA)?.loop_state,
                *self.terminal.get(s).ok_or(INVALID_METADATA)?,
                *self.mask.get(s).ok_or(INVALID_METADATA)?,
            ))
        };
        if observation(u)? != observation(v)? {
            return Ok(false);
        }
        let target_class = |i: usize| {
            self.target.get(i).ok_or(INVALID_METADATA)?
                .map(|t| classes.get(t).copied().ok_or(INVALID_METADATA))
                .transpose()
        };
        let left = self.outgoing(u)?;
        let right = self.outgoing(v)?;
        for (a, b) in [(left, right), (right, left)] {
            'rows: for &row in a {
                let i = usize::from(row);
                let target = target_class(i)?;
                for &other in b {
                    let j = usize::from(other);
                    if self.same_symbol(i, j)? && target == target_class(j)? {
                        continue 'rows;
                    }
                }
                return Ok(false);
            }
        }
        Ok(true)
    }
}
