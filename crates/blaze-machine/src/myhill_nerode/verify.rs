//! Independent Moore refinement and quotient verification.

use super::{
    IndexedGraph, NONE_U16, QuotientError, StateEquivalenceMap, UnverifiedMinimization, to_u16,
};
use crate::graph::{EdgeKind, GraphEdge, MAX_GRAPH_STATES, MachineGraph, StateId};

/// Proof token minted exclusively by [`verify_minimality`] confirming that a
/// [`super::MinimizedMachineGraph`] is both bisimulation-congruent to the original [`MachineGraph`] and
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

fn mapped_edge_kind(kind: EdgeKind, map: &StateEquivalenceMap) -> Option<EdgeKind> {
    match kind {
        EdgeKind::Ask { to } => Some(EdgeKind::Ask { to: map.map_state(to)? }),
        EdgeKind::CancelCleanup { to } => Some(EdgeKind::CancelCleanup { to: map.map_state(to)? }),
        EdgeKind::Done => Some(EdgeKind::Done),
        EdgeKind::Fail => Some(EdgeKind::Fail),
        EdgeKind::Abandon => Some(EdgeKind::Abandon),
    }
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
    let index = IndexedGraph::new(original, terminal_states)
        .map_err(|_| QuotientError::InvalidOriginal)?;
    let map = &candidate.map;
    let min = &candidate.graph;
    let count = min.states.len();
    let actual = map.map_state(original.entry);
    if min.entry != StateId(0) || actual != Some(min.entry) {
        return Err(QuotientError::EntryMismatch { expected: StateId(0), actual });
    }
    if min.name != original.name || min.grace_max_steps != original.grace_max_steps
        || map.entries().len() != original.states.len() || map.class_count() != count
        || map.reachable_count() != index.order.len()
    {
        return Err(QuotientError::InvalidMetadata);
    }
    for (i, entry) in map.entries().iter().enumerate() {
        if entry.original != original.states[i].id
            || (index.rank[i] == NONE_U16 && entry.minimized.is_some())
        {
            return Err(QuotientError::InvalidMetadata);
        }
    }

    // Independently refine the original with Moore rounds. Each old block has a
    // list of representatives of its new subblocks. Only compare within that list,
    // and only inspect the two outgoing rows. Every non-final round splits a block.
    let mut classes = [0u16; MAX_GRAPH_STATES];
    let mut old_count = 1;
    let mut initial_count = 0;
    let mut initial = classes;
    loop {
        let mut first = [NONE_U16; MAX_GRAPH_STATES];
        let mut next = [NONE_U16; MAX_GRAPH_STATES];
        let mut refined = [0u16; MAX_GRAPH_STATES];
        let mut blocks = 0;
        for &u in index.order.as_slice() {
            let b = usize::from(classes[u]);
            let mut rep = first[b];
            while rep != NONE_U16 && !index.same_signature(u, usize::from(rep), &classes) {
                rep = next[usize::from(rep)];
            }
            if rep == NONE_U16 {
                next[u] = first[b];
                first[b] = to_u16(u).expect("validated state index");
                refined[u] = to_u16(blocks).expect("validated state count");
                blocks += 1;
            } else {
                refined[u] = refined[usize::from(rep)];
            }
        }
        classes = refined;
        if initial_count == 0 {
            initial_count = blocks;
            initial = classes;
        }
        if blocks == old_count {
            break;
        }
        old_count = blocks;
    }

    let mut representatives: [Option<usize>; MAX_GRAPH_STATES] = [None; MAX_GRAPH_STATES];
    let mut image = [None; MAX_GRAPH_STATES];
    let mut deterministic = true;
    for &u in index.order.as_slice() {
        let state = original.states[u].id;
        let class = map.entries()[u].minimized.ok_or(QuotientError::UnmappedReachableState(state))?;
        let c = usize::from(class.0);
        if c >= count {
            return Err(QuotientError::InvalidClassId { state, class, class_count: map.class_count });
        }
        if let Some(v) = representatives[c] {
            if classes[u] != classes[v] {
                let state_a = original.states[v].id;
                return Err(if initial[u] != initial[v] {
                    QuotientError::ObservableMismatch { state_a, state_b: state, class }
                } else {
                    QuotientError::TransitionMismatch { state_a, state_b: state, class }
                });
            }
        } else {
            representatives[c] = Some(u);
        }
        let b = usize::from(classes[u]);
        if let Some(other) = image[b] {
            if class != other {
                return Err(QuotientError::NotMinimal { class_a: other, class_b: class });
            }
        }
        image[b] = Some(class);

        let rows = index.outgoing(u);
        for (k, &row) in rows.iter().enumerate() {
            let i = usize::from(row);
            if index.target[i].is_some() && rows[..k].iter().any(|&other| {
                let j = usize::from(other);
                index.target[i] != index.target[j] && index.same_symbol(i, j)
            }) {
                deterministic = false;
            }
        }
    }

    // Check every canonical row, including its source and all targets, before
    // trusting any candidate-supplied index. Distinct original edges can coalesce.
    let mut cursor = 0;
    let edges = min.edges.as_slice();
    for (c, node) in min.states.as_slice().iter().enumerate() {
        let class = StateId(to_u16(c).expect("bounded class count"));
        let mismatch = QuotientError::MinimizedEdgeMismatch { class };
        let u = representatives[c].ok_or(mismatch)?;
        let rep = original.states[u];
        let initial_handles = if c == 0 { rep.initial_handles } else { 0 };
        if classes[u] != class.0 || node.id != class || node.name != rep.name
            || node.loop_state != rep.loop_state
            || node.initial_handles != initial_handles
        {
            return Err(mismatch);
        }
        let start = cursor;
        for &row in index.outgoing(u) {
            let edge = original.edges[usize::from(row)];
            let kind = mapped_edge_kind(edge.kind, map).ok_or(mismatch)?;
            let expected = GraphEdge { from: class, kind, ..edge };
            if !edges[start..cursor].contains(&expected) {
                if edges.get(cursor) != Some(&expected) {
                    return Err(mismatch);
                }
                cursor += 1;
            }
        }
    }
    if let Some(extra) = edges.get(cursor) {
        return Err(QuotientError::MinimizedEdgeMismatch { class: extra.from });
    }
    let splits = to_u16(old_count - initial_count).expect("bounded refinement count");
    if candidate.refinement_splits != splits || candidate.deterministic != deterministic {
        return Err(QuotientError::InvalidMetadata);
    }
    Ok(MinimalityProof {
        original_states: to_u16(original.states.len()).expect("validated state count"),
        reachable_states: map.reachable_count,
        minimized_states: map.class_count,
        refinement_splits: splits,
        deterministic,
    })
}
