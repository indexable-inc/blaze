//! Hopcroft refinement and canonical quotient construction.

use super::{
    IndexedGraph, MAX_MINIMIZE_EDGES, MinimizeError, MinimizePlant, MinimizedMachine,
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
    let entry_orig = reach_to_orig[0];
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
        let u = orig_to_reach[u_orig];
        for &row in index.outgoing(u_orig) {
            let i = usize::from(row);
            let Some(v_orig) = index.target[i] else { continue };
            let edge = graph.edges[i];
            let v = orig_to_reach[v_orig];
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
            let row_edges = &dense_edges.as_slice()[first_edge..];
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
    let mut init_class = [0u16; MAX_GRAPH_STATES];
    let mut class_rep = [0u16; MAX_GRAPH_STATES];
    let mut num_blocks: usize = 0;

    for u in 0..r_count {
        let u_orig = reach_to_orig[u];
        let mut found_block = None;
        for b in 0..num_blocks {
            let rep_reach = usize::from(class_rep[b]);
            let rep_orig = reach_to_orig[rep_reach];
            if index.same_signature(u_orig, rep_orig, &initial) {
                found_block = Some(b);
                break;
            }
        }
        let b_idx = match found_block {
            Some(b) => b,
            None => {
                let b = num_blocks;
                class_rep[b] = to_u16(u).expect("bounded index");
                num_blocks += 1;
                b
            }
        };
        init_class[u] = to_u16(b_idx).expect("bounded index");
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
        elem[pos] = to_u16(u).expect("bounded index");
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

        // Initially <= r_count entries. Every push thereafter requires a strict
        // split, with at most two pushes per split and fewer than r_count splits.
        while let Some(c_u16) = worklist.pop() {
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
                        sym_head[sym] = to_u16(list_len).expect("bounded index");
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
        let victim = to_u16(num_blocks - 1).expect("bounded index");
        let target = to_u16(num_blocks - 2).expect("bounded index");
        for u in 0..r_count {
            if block_of[u] == victim {
                block_of[u] = target;
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 6: Canonical BFS-order class numbering starting from `entry` (`StateId(0)`).
    // -----------------------------------------------------------------------
    let mut old_to_canon = [NONE_U16; MAX_GRAPH_STATES];
    let mut canon_rep_orig = [0usize; MAX_GRAPH_STATES];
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
            let c_u16 = to_u16(c).expect("bounded index");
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
            if let Some(u2) = second_member {
                let new_cid = to_u16(canon_count).expect("bounded class count");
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
        class_count: to_u16(canon_count).expect("bounded index"),
        reachable_count: to_u16(r_count).expect("bounded index"),
    };

    // Build canonical `MinimizedMachineGraph`.
    let mut min_states: FixedVec<StateNode, MAX_GRAPH_STATES> = FixedVec::new();
    for c in 0..canon_count {
        let rep = graph.states[canon_rep_orig[c]];
        let initial_handles = if c == 0 { graph.states[entry_orig].initial_handles } else { 0 };
        let _ = min_states.push(StateNode {
            id: StateId(to_u16(c).expect("bounded index")),
            name: rep.name,
            loop_state: rep.loop_state,
            initial_handles,
        });
    }

    let mut min_edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();
    for c in 0..canon_count {
        let from_id = StateId(to_u16(c).expect("bounded class count"));
        let first_edge = min_edges.len();
        for &row in index.outgoing(canon_rep_orig[c]) {
            let edge = graph.edges[usize::from(row)];
            let kind = match edge.kind {
                EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                    let v = index.target[usize::from(row)]
                        .ok_or(MinimizeError::InvalidEdgeTarget { from: edge.from, to })?;
                    let target = StateId(reach_canon[usize::from(index.rank[v])]);
                    if matches!(edge.kind, EdgeKind::Ask { .. }) {
                        EdgeKind::Ask { to: target }
                    } else {
                        EdgeKind::CancelCleanup { to: target }
                    }
                }
                EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => edge.kind,
            };
            let new_edge = GraphEdge { from: from_id, kind, ..edge };
            if !min_edges.as_slice()[first_edge..].contains(&new_edge) && min_edges.push(new_edge).is_err() {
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
