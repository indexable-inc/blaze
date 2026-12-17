//! Hopcroft refinement and canonical quotient construction.

use super::{
    INVALID_METADATA, IndexedGraph, MAX_MINIMIZE_EDGES, MinimizeError, MinimizePlant, MinimizedMachine,
    MinimizedMachineGraph, NONE_U16, StateEquivalenceMap, StateMappingEntry,
    UnverifiedMinimization, to_u16, verify_minimality_with_terminals,
};
use crate::fixed::FixedVec;
use crate::graph::{EdgeKind, GraphEdge, HandleOp, MAX_GRAPH_STATES, MachineGraph, StateId, StateNode};
use crate::planted::{NoPlant, Planted};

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

/// Runs Hopcroft `O(n log n)` partition refinement on `graph` and independently verifies the
/// resulting quotient via [`super::verify_minimality`], minting a [`super::MinimalityProof`].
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
/// [`super::verify_minimality`] oracle (for planted-bug control tests).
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
    let index = IndexedGraph::new(graph, terminal_states)?;
    let reach_to_orig = index.order.as_slice();
    let r_count = reach_to_orig.len();
    let orig_to_reach = &index.rank;

    // -----------------------------------------------------------------------
    // Pass 2: Extract transition alphabet, deduplicated dense edges, and determinism check.
    // -----------------------------------------------------------------------
    let mut symbols: FixedVec<TransitionSymbol, MAX_MINIMIZE_EDGES> = FixedVec::new();
    let mut dense_edges: FixedVec<DenseEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();

    let mut deterministic = true;
    for &u_orig in reach_to_orig {
        let first_edge = dense_edges.len();
        let u = *orig_to_reach.get(u_orig).ok_or(INVALID_METADATA)?;
        for &row in index.outgoing(u_orig)? {
            let i = usize::from(row);
            let Some(v_orig) = *index.target.get(i).ok_or(INVALID_METADATA)? else { continue };
            let edge = graph.edges.get(i).ok_or(INVALID_METADATA)?;
            let v = *orig_to_reach.get(v_orig).ok_or(INVALID_METADATA)?;
            let is_cancel_cleanup = matches!(edge.kind, EdgeKind::CancelCleanup { .. });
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
            let row_edges = dense_edges.as_slice().get(first_edge..).ok_or(INVALID_METADATA)?;
            if row_edges.contains(&de) {
                continue;
            }
            if row_edges.iter().any(|e| e.sym == sym) {
                deterministic = false;
            }
            if dense_edges.push(de).is_err() {
                return Err(MinimizeError::TooManyEdges {
                    count: graph.edges.len(),
                    max: MAX_MINIMIZE_EDGES,
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 3: Initial partition P_0 by `(loop_state, terminal_obs_set, enabled_symbols)`.
    // -----------------------------------------------------------------------
    let initial = [0u16; MAX_GRAPH_STATES];
    let mut block_of = [0u16; MAX_GRAPH_STATES];
    let mut class_rep: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let mut block_counts = [0usize; MAX_GRAPH_STATES];

    for (&u_orig, class) in reach_to_orig.iter().zip(&mut block_of) {
        let mut found_block = None;
        for (b, &rep_orig) in class_rep.as_slice().iter().enumerate() {
            if index.same_signature(u_orig, rep_orig, &initial)? {
                found_block = Some(b);
                break;
            }
        }
        let b = match found_block {
            Some(b) => b,
            None => {
                let b = class_rep.len();
                class_rep.push(u_orig).map_err(|_| INVALID_METADATA)?;
                b
            }
        };
        *class = to_u16(b).ok_or(INVALID_METADATA)?;
        *block_counts.get_mut(b).ok_or(INVALID_METADATA)? += 1;
    }

    // Each block occupies one half-open range in the permutation of reachable states.
    let mut num_blocks = class_rep.len();
    let mut bounds = [(0usize, 0usize); MAX_GRAPH_STATES];
    let mut cursor = [0usize; MAX_GRAPH_STATES];
    let mut offset = 0usize;
    let blocks = bounds.iter_mut().zip(&mut cursor).zip(block_counts);
    for ((range, next), count) in blocks.take(num_blocks) {
        *next = offset;
        *range = (offset, offset + count);
        offset += count;
    }

    let mut elem = [0u16; MAX_GRAPH_STATES];
    let mut loc = [0usize; MAX_GRAPH_STATES];
    for (u, (&block, location)) in block_of.iter().zip(&mut loc).take(r_count).enumerate() {
        let next = cursor.get_mut(usize::from(block)).ok_or(INVALID_METADATA)?;
        *elem.get_mut(*next).ok_or(INVALID_METADATA)? = to_u16(u).ok_or(INVALID_METADATA)?;
        *location = *next;
        *next += 1;
    }

    // -----------------------------------------------------------------------
    // Pass 4: Build reverse CSR adjacency list for O(deg_in(C)) splitter refinement.
    // -----------------------------------------------------------------------
    let mut rev_start = [0usize; MAX_GRAPH_STATES + 1];
    for e in dense_edges.as_slice() {
        *rev_start.get_mut(usize::from(e.to) + 1).ok_or(INVALID_METADATA)? += 1;
    }
    let mut total = 0;
    for end in rev_start.iter_mut().skip(1).take(r_count) {
        total += *end;
        *end = total;
    }
    let mut rev_fill = rev_start;
    let mut incoming = [(0u16, 0u16); MAX_MINIMIZE_EDGES];
    for e in dense_edges.as_slice() {
        let next = rev_fill.get_mut(usize::from(e.to)).ok_or(INVALID_METADATA)?;
        *incoming.get_mut(*next).ok_or(INVALID_METADATA)? = (e.from, e.sym);
        *next += 1;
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
        for (b, queued) in in_worklist.iter_mut().take(num_blocks).enumerate() {
            worklist.push(to_u16(b).ok_or(INVALID_METADATA)?).map_err(|_| INVALID_METADATA)?;
            *queued = true;
        }

        // Each symbol heads a linked list of (source, next) pairs.
        let mut sym_head = [NONE_U16; MAX_MINIMIZE_EDGES];
        let mut nodes: FixedVec<(u16, u16), MAX_MINIMIZE_EDGES> = FixedVec::new();
        let mut touched_syms: FixedVec<u16, MAX_MINIMIZE_EDGES> = FixedVec::new();

        // Per-symbol deduplication epoch + touched-block tracking.
        let mut seen_epoch = [0u32; MAX_GRAPH_STATES];
        let mut epoch: u32 = 0;
        let mut split_pos = [None; MAX_GRAPH_STATES];
        let mut touched_blocks: FixedVec<u16, MAX_GRAPH_STATES> = FixedVec::new();

        // Initially <= r_count entries. Every push thereafter requires a strict
        // split, with at most two pushes per split and fewer than r_count splits.
        while let Some(c_u16) = worklist.pop() {
            let c = usize::from(c_u16);
            *in_worklist.get_mut(c).ok_or(INVALID_METADATA)? = false;

            // Gather all incoming edges (u, sym) into states v in C, grouped by symbol.
            let &(start, end) = bounds.get(c).ok_or(INVALID_METADATA)?;
            nodes.clear();
            touched_syms.clear();
            for &v in elem.get(start..end).ok_or(INVALID_METADATA)? {
                let v = usize::from(v);
                let start = *rev_start.get(v).ok_or(INVALID_METADATA)?;
                let end = *rev_fill.get(v).ok_or(INVALID_METADATA)?;
                for &(src, sym) in incoming.get(start..end).ok_or(INVALID_METADATA)? {
                    let head = sym_head.get_mut(usize::from(sym)).ok_or(INVALID_METADATA)?;
                    if *head == NONE_U16 {
                        touched_syms.push(sym).map_err(|_| INVALID_METADATA)?;
                    }
                    let node = to_u16(nodes.len()).ok_or(INVALID_METADATA)?;
                    nodes.push((src, *head)).map_err(|_| INVALID_METADATA)?;
                    *head = node;
                }
            }

            // Refine blocks against (C, sym) for each symbol that actually enters C.
            for &sym in touched_syms.as_slice() {
                epoch = epoch.wrapping_add(1);
                if epoch == 0 {
                    seen_epoch = [0u32; MAX_GRAPH_STATES];
                    epoch = 1;
                }
                touched_blocks.clear();

                let head = sym_head.get_mut(usize::from(sym)).ok_or(INVALID_METADATA)?;
                let mut cur = core::mem::replace(head, NONE_U16);
                while cur != NONE_U16 {
                    let &(source, next) =
                        nodes.as_slice().get(usize::from(cur)).ok_or(INVALID_METADATA)?;
                    cur = next;
                    let u = usize::from(source);
                    let seen = seen_epoch.get_mut(u).ok_or(INVALID_METADATA)?;
                    if *seen == epoch {
                        continue;
                    }
                    *seen = epoch;

                    let block = *block_of.get(u).ok_or(INVALID_METADATA)?;
                    let b = usize::from(block);
                    let split = split_pos.get_mut(b).ok_or(INVALID_METADATA)?;
                    if split.is_none() {
                        touched_blocks.push(block).map_err(|_| INVALID_METADATA)?;
                    }
                    let target = split.get_or_insert(bounds.get(b).ok_or(INVALID_METADATA)?.0);

                    // Move u into the hit prefix in O(1) and update both inverse positions.
                    let pos = *loc.get(u).ok_or(INVALID_METADATA)?;
                    if pos != *target {
                        let dest = elem.get_mut(*target).ok_or(INVALID_METADATA)?;
                        let swapped = core::mem::replace(dest, source);
                        *elem.get_mut(pos).ok_or(INVALID_METADATA)? = swapped;
                        *loc.get_mut(u).ok_or(INVALID_METADATA)? = *target;
                        *loc.get_mut(usize::from(swapped)).ok_or(INVALID_METADATA)? = pos;
                    }
                    *target += 1;
                }

                // Commit strict splits only.
                for &block in touched_blocks.as_slice() {
                    let b = usize::from(block);
                    let range = bounds.get_mut(b).ok_or(INVALID_METADATA)?;
                    let (start, end) = *range;
                    let split = split_pos.get_mut(b).ok_or(INVALID_METADATA)?;
                    let hit_end = split.take().ok_or(INVALID_METADATA)?;
                    if hit_end == end {
                        continue;
                    }
                    if hit_end <= start || hit_end > end {
                        return Err(INVALID_METADATA);
                    }
                    let new_b = num_blocks;
                    let new_id = to_u16(new_b).ok_or(INVALID_METADATA)?;
                    num_blocks += 1;
                    refinement_splits = refinement_splits.checked_add(1).ok_or(INVALID_METADATA)?;

                    // Assign the smaller half to new_b so block_of updates touch O(n log n)
                    // elements total across the entire refinement run.
                    let (lo, hi) = if hit_end - start <= end - hit_end {
                        range.0 = hit_end;
                        (start, hit_end)
                    } else {
                        range.1 = hit_end;
                        (hit_end, end)
                    };
                    *bounds.get_mut(new_b).ok_or(INVALID_METADATA)? = (lo, hi);
                    for &u in elem.get(lo..hi).ok_or(INVALID_METADATA)? {
                        *block_of.get_mut(usize::from(u)).ok_or(INVALID_METADATA)? = new_id;
                    }

                    // Hopcroft smaller-half worklist rule (both halves for non-deterministic LTS).
                    worklist.push(new_id).map_err(|_| INVALID_METADATA)?;
                    *in_worklist.get_mut(new_b).ok_or(INVALID_METADATA)? = true;
                    let queued = in_worklist.get_mut(b).ok_or(INVALID_METADATA)?;
                    if !deterministic && !*queued {
                        worklist.push(block).map_err(|_| INVALID_METADATA)?;
                        *queued = true;
                    }
                }
            }
        }
    }

    let classes = block_of.get_mut(..r_count).ok_or(INVALID_METADATA)?;
    // Optional planted bug: corrupt the quotient by merging two distinct classes.
    if plant.has(MinimizePlant::CorruptMerge) && num_blocks >= 2 {
        let victim = to_u16(num_blocks - 1).ok_or(INVALID_METADATA)?;
        let target = to_u16(num_blocks - 2).ok_or(INVALID_METADATA)?;
        for class in classes.iter_mut() {
            if *class == victim {
                *class = target;
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 6: Canonical BFS-order class numbering starting from entry (StateId(0)).
    // -----------------------------------------------------------------------
    let mut old_to_canon = [NONE_U16; MAX_GRAPH_STATES];
    class_rep.clear();
    let reps = &mut class_rep;
    for (class, &orig) in classes.iter_mut().zip(reach_to_orig) {
        let canon = old_to_canon.get_mut(usize::from(*class)).ok_or(INVALID_METADATA)?;
        if *canon == NONE_U16 {
            *canon = to_u16(reps.len()).ok_or(INVALID_METADATA)?;
            reps.push(orig).map_err(|_| INVALID_METADATA)?;
        }
        *class = *canon;
    }

    // Optional planted bug: split a class with >= 2 members into two identical duplicate classes
    // (preserves bisimulation soundness while breaking minimality).
    if plant.has(MinimizePlant::SplitEquivalent) && reps.len() < MAX_GRAPH_STATES {
        for c in 0..reps.len() {
            let id = to_u16(c).ok_or(INVALID_METADATA)?;
            let mut members = classes.iter_mut().zip(reach_to_orig)
                .filter(|(class, _)| **class == id);
            if let Some((class, &orig)) = members.nth(1) {
                *class = to_u16(reps.len()).ok_or(INVALID_METADATA)?;
                reps.push(orig).map_err(|_| INVALID_METADATA)?;
                break;
            }
        }
    }

    // Build StateEquivalenceMap.
    let mut map_entries: FixedVec<StateMappingEntry, MAX_GRAPH_STATES> = FixedVec::new();
    for (state, &rank) in graph.states.iter().zip(orig_to_reach) {
        let mapped = if rank == NONE_U16 {
            None
        } else {
            Some(StateId(*classes.get(usize::from(rank)).ok_or(INVALID_METADATA)?))
        };
        let entry = StateMappingEntry { original: state.id, minimized: mapped };
        map_entries.push(entry).map_err(|_| INVALID_METADATA)?;
    }
    let map = StateEquivalenceMap {
        entries: map_entries,
        class_count: to_u16(reps.len()).ok_or(INVALID_METADATA)?,
        reachable_count: to_u16(r_count).ok_or(INVALID_METADATA)?,
    };

    // Build canonical MinimizedMachineGraph.
    let mut min_states: FixedVec<StateNode, MAX_GRAPH_STATES> = FixedVec::new();
    let mut min_edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();
    for (c, &orig) in reps.as_slice().iter().enumerate() {
        let rep = graph.states.get(orig).ok_or(INVALID_METADATA)?;
        let from_id = StateId(to_u16(c).ok_or(INVALID_METADATA)?);
        let state = StateNode {
            id: from_id,
            name: rep.name,
            loop_state: rep.loop_state,
            initial_handles: if c == 0 { rep.initial_handles } else { 0 },
        };
        min_states.push(state).map_err(|_| INVALID_METADATA)?;
        let first_edge = min_edges.len();
        for &row in index.outgoing(orig)? {
            let i = usize::from(row);
            let edge = *graph.edges.get(i).ok_or(INVALID_METADATA)?;
            let kind = match edge.kind {
                EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                    let v = index.target.get(i).copied().flatten()
                        .ok_or(MinimizeError::InvalidEdgeTarget { from: edge.from, to })?;
                    let rank = *index.rank.get(v).ok_or(INVALID_METADATA)?;
                    let target = StateId(*classes.get(usize::from(rank)).ok_or(INVALID_METADATA)?);
                    if matches!(edge.kind, EdgeKind::Ask { .. }) {
                        EdgeKind::Ask { to: target }
                    } else {
                        EdgeKind::CancelCleanup { to: target }
                    }
                }
                EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => edge.kind,
            };
            let new_edge = GraphEdge { from: from_id, kind, ..edge };
            let row_edges = min_edges.as_slice().get(first_edge..).ok_or(INVALID_METADATA)?;
            if !row_edges.contains(&new_edge) && min_edges.push(new_edge).is_err() {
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
