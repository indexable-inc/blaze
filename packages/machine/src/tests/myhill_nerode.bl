//! Hopcroft minimization and rejection of forged quotients.

use crate::{
    EdgeKind, GraphEdge, HandleOp, HandleSlot, MachineGraph, StateId, StateNode, must_ok, verify_graph,
};

#[test]
fn minimization_preserves_handles_and_rejects_forged_quotients() {
    use crate::{MAX_GRAPH_STATES, NoPlant, minimize_graph_unverified_with, verify_minimality};

    const ENTRY: StateId = StateId(0);
    const LIVE: StateId = StateId(1);
    const EMPTY: StateId = StateId(2);
    const STATES: [StateNode; 3] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: LIVE, name: "Live", loop_state: false, initial_handles: 0 },
        StateNode { id: EMPTY, name: "Empty", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 4] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: LIVE }, handle_op: HandleOp::Open(HandleSlot(0)), label: "open" },
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: EMPTY }, handle_op: HandleOp::None, label: "skip" },
        GraphEdge { from: LIVE, kind: EdgeKind::Abandon, handle_op: HandleOp::None, label: "stop" },
        GraphEdge { from: EMPTY, kind: EdgeKind::Abandon, handle_op: HandleOp::None, label: "stop" },
    ];
    let graph = MachineGraph {
        name: "DistinctObligations",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));
    let mut candidate = must_ok(minimize_graph_unverified_with(&graph, NoPlant));
    assert!(!candidate.map.are_equivalent(LIVE, EMPTY));
    assert_eq!(verify_graph(&candidate.graph.as_machine_graph()), Ok(()));
    assert!(verify_minimality(&graph, &candidate).is_ok());

    let [entry, ..] = STATES;
    let mut oversized = [entry; MAX_GRAPH_STATES + 1];
    for (i, state) in oversized.iter_mut().enumerate() {
        state.id = StateId(must_ok(u16::try_from(i)));
    }
    let too_many = MachineGraph { states: &oversized, ..graph };
    assert!(verify_minimality(&too_many, &candidate).is_err());
    candidate.graph.grace_max_steps = 2;
    assert!(verify_minimality(&graph, &candidate).is_err());
    candidate.graph.grace_max_steps = graph.grace_max_steps;
    let [_, _, stop, _] = EDGES;
    let extra = GraphEdge { from: StateId(u16::MAX), ..stop };
    assert!(candidate.graph.edges.push(extra).is_ok());
    assert!(verify_minimality(&graph, &candidate).is_err());
}

#[test]
fn myhill_nerode_collapses_bisimilar_states_prunes_unreachable_and_preserves_verify_graph() {
    use crate::{
        MinimizePlant, QuotientError, minimize_graph, minimize_graph_unverified_with,
        verify_minimality,
    };

    const INIT: StateId = StateId(0);
    const BRANCH_A: StateId = StateId(1);
    const BRANCH_B: StateId = StateId(2);
    const FINAL_A: StateId = StateId(3);
    const FINAL_B: StateId = StateId(4);
    const ORPHAN: StateId = StateId(99);
    const FILE: HandleSlot = HandleSlot(0);

    // BRANCH_A and BRANCH_B are symmetric clones; FINAL_A and FINAL_B are symmetric clones;
    // ORPHAN is unreachable from INIT.
    const STATES: [StateNode; 6] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: BRANCH_A, name: "BranchA", loop_state: false, initial_handles: 0 },
        StateNode { id: BRANCH_B, name: "BranchB", loop_state: false, initial_handles: 0 },
        StateNode { id: FINAL_A, name: "FinalA", loop_state: false, initial_handles: 0 },
        StateNode { id: FINAL_B, name: "FinalB", loop_state: false, initial_handles: 0 },
        StateNode { id: ORPHAN, name: "Orphan", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 10] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: BRANCH_A },
            handle_op: HandleOp::Open(FILE),
            label: "route_left",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: BRANCH_B },
            handle_op: HandleOp::Open(FILE),
            label: "route_right",
        },
        GraphEdge {
            from: BRANCH_A,
            kind: EdgeKind::Ask { to: FINAL_A },
            handle_op: HandleOp::Close(FILE),
            label: "flush",
        },
        GraphEdge {
            from: BRANCH_B,
            kind: EdgeKind::Ask { to: FINAL_B },
            handle_op: HandleOp::Close(FILE),
            label: "flush",
        },
        GraphEdge {
            from: BRANCH_A,
            kind: EdgeKind::CancelCleanup { to: FINAL_A },
            handle_op: HandleOp::Close(FILE),
            label: "cancel_close",
        },
        GraphEdge {
            from: BRANCH_B,
            kind: EdgeKind::CancelCleanup { to: FINAL_B },
            handle_op: HandleOp::Close(FILE),
            label: "cancel_close",
        },
        GraphEdge {
            from: FINAL_A,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "ok",
        },
        GraphEdge {
            from: FINAL_B,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "ok",
        },
        GraphEdge {
            from: ORPHAN,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "dead",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "open_err",
        },
    ];

    let graph = MachineGraph {
        name: "RedundantPipeline",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = must_ok(minimize_graph(&graph));
    assert_eq!(minimized.proof.original_states(), 6);
    assert_eq!(minimized.proof.reachable_states(), 5);
    assert_eq!(minimized.proof.minimized_states(), 3);
    assert_eq!(minimized.proof.collapsed_states(), 2);
    assert!(minimized.proof.is_deterministic());

    assert_eq!(minimized.map.unreachable_count(), 1);
    assert_eq!(minimized.map.map_state(ORPHAN), None);
    assert_eq!(minimized.map.map_state(INIT), Some(StateId(0)));
    assert!(minimized.map.are_equivalent(BRANCH_A, BRANCH_B));
    assert!(minimized.map.are_equivalent(FINAL_A, FINAL_B));
    assert!(!minimized.map.are_equivalent(BRANCH_A, FINAL_A));

    // Minimized quotient is directly verifiable by `verify_graph` with zero conversion.
    let min_view = minimized.graph.as_machine_graph();
    assert_eq!(verify_graph(&min_view), Ok(()));

    // Idempotence: minimizing the minimized graph collapses 0 states.
    let again = must_ok(minimize_graph(&min_view));
    assert_eq!(again.proof.minimized_states(), 3);
    assert_eq!(again.proof.collapsed_states(), 0);

    // Planted-bug control 1: `SplitEquivalent` preserves bisimulation but breaks minimality;
    // `verify_minimality` must catch `NotMinimal`.
    let non_minimal = must_ok(minimize_graph_unverified_with(&graph, MinimizePlant::SplitEquivalent));
    assert_eq!(non_minimal.graph.states.len(), 4);
    assert!(matches!(
        verify_minimality(&graph, &non_minimal),
        Err(QuotientError::NotMinimal { .. })
    ));

    // Planted-bug control 2: `CorruptMerge` breaks transition bisimulation; `verify_minimality`
    // must catch it.
    let corrupted = must_ok(minimize_graph_unverified_with(&graph, MinimizePlant::CorruptMerge));
    assert!(verify_minimality(&graph, &corrupted).is_err());
}

#[test]
fn myhill_nerode_hopcroft_splits_identical_p0_states_and_catches_skip_refinement_plant() {
    use crate::{
        MinimizePlant, QuotientError, minimize_graph, minimize_graph_unverified_with,
        verify_minimality,
    };

    const ENTRY: StateId = StateId(0);
    const S_GOOD: StateId = StateId(1);
    const S_BAD: StateId = StateId(2);
    const TERM_OK: StateId = StateId(3);
    const TERM_ERR: StateId = StateId(4);

    // S_GOOD and S_BAD have IDENTICAL P_0 signatures (`loop_state: false`, no terminal edges,
    // same enabled symbol `"next"`), but `"next"` leads S_GOOD -> TERM_OK (Done) and
    // S_BAD -> TERM_ERR (Fail). Hopcroft refinement must split them!
    const STATES: [StateNode; 5] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: S_GOOD, name: "Good", loop_state: false, initial_handles: 0 },
        StateNode { id: S_BAD, name: "Bad", loop_state: false, initial_handles: 0 },
        StateNode { id: TERM_OK, name: "TermOk", loop_state: false, initial_handles: 0 },
        StateNode { id: TERM_ERR, name: "TermErr", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 6] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: S_GOOD }, handle_op: HandleOp::None, label: "a" },
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: S_BAD }, handle_op: HandleOp::None, label: "b" },
        GraphEdge { from: S_GOOD, kind: EdgeKind::Ask { to: TERM_OK }, handle_op: HandleOp::None, label: "next" },
        GraphEdge { from: S_BAD, kind: EdgeKind::Ask { to: TERM_ERR }, handle_op: HandleOp::None, label: "next" },
        GraphEdge { from: TERM_OK, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "done" },
        GraphEdge { from: TERM_ERR, kind: EdgeKind::Fail, handle_op: HandleOp::None, label: "fail" },
    ];

    let graph = MachineGraph {
        name: "RefinementNeeded",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = must_ok(minimize_graph(&graph));
    assert_eq!(minimized.proof.minimized_states(), 5);
    assert!(minimized.proof.refinement_splits() >= 1);
    assert!(!minimized.map.are_equivalent(S_GOOD, S_BAD));

    // Planted-bug control: skipping Hopcroft refinement leaves S_GOOD and S_BAD collapsed in P_0,
    // which `verify_minimality` must catch as `TransitionMismatch`!
    let unrefined = must_ok(minimize_graph_unverified_with(&graph, MinimizePlant::SkipRefinement));
    assert!(unrefined.map.are_equivalent(S_GOOD, S_BAD));
    assert!(matches!(
        verify_minimality(&graph, &unrefined),
        Err(QuotientError::TransitionMismatch { .. })
    ));
}

#[test]
fn myhill_nerode_nondeterministic_bisimulation_collapses_exact_clones() {
    use crate::minimize_graph;

    const INIT: StateId = StateId(0);
    const ND_1: StateId = StateId(1);
    const ND_2: StateId = StateId(2);
    const OK: StateId = StateId(3);
    const ERR: StateId = StateId(4);

    // ND_1 and ND_2 both nondeterministically transition on `"step"` to `{OK, ERR}`.
    const STATES: [StateNode; 5] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: ND_1, name: "Nd1", loop_state: false, initial_handles: 0 },
        StateNode { id: ND_2, name: "Nd2", loop_state: false, initial_handles: 0 },
        StateNode { id: OK, name: "Ok", loop_state: false, initial_handles: 0 },
        StateNode { id: ERR, name: "Err", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 8] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: ND_1 }, handle_op: HandleOp::None, label: "go" },
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: ND_2 }, handle_op: HandleOp::None, label: "go" },
        GraphEdge { from: ND_1, kind: EdgeKind::Ask { to: OK }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_1, kind: EdgeKind::Ask { to: ERR }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_2, kind: EdgeKind::Ask { to: OK }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_2, kind: EdgeKind::Ask { to: ERR }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: OK, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "done" },
        GraphEdge { from: ERR, kind: EdgeKind::Fail, handle_op: HandleOp::None, label: "fail" },
    ];

    let graph = MachineGraph {
        name: "NondetBisim",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = must_ok(minimize_graph(&graph));
    assert!(!minimized.proof.is_deterministic());
    assert_eq!(minimized.proof.minimized_states(), 4);
    assert!(minimized.map.are_equivalent(ND_1, ND_2));
    assert!(!minimized.map.are_equivalent(OK, ERR));
}

#[test]
fn cleanup_chain_uses_the_last_row_and_splits_to_capacity() {
    use crate::{MAX_GRAPH_STATES, minimize_graph};

    const ENTRY: StateId = StateId(0);
    let mut states = [StateNode { id: ENTRY, name: "Step", loop_state: false, initial_handles: 0 }; MAX_GRAPH_STATES];
    let mut edges = [GraphEdge {
        from: ENTRY, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "next",
    }; MAX_GRAPH_STATES];
    for (id, (state, edge)) in (0u16..).zip(states.iter_mut().zip(&mut edges)) {
        state.id = StateId(id);
        edge.from = state.id;
    }
    let [_, rest @ ..] = &states;
    for (edge, next) in edges.iter_mut().zip(rest) {
        edge.kind = EdgeKind::CancelCleanup { to: next.id };
    }
    let graph = MachineGraph {
        name: "CleanupChain", entry: ENTRY, grace_max_steps: must_ok(u32::try_from(rest.len())),
        states: &states, edges: &edges,
    };
    assert_eq!(verify_graph(&graph), Ok(()));
    let minimized = must_ok(minimize_graph(&graph));
    assert_eq!(usize::from(minimized.proof.minimized_states()), MAX_GRAPH_STATES);
    assert_eq!(minimized.graph.edges.as_slice(), &edges);
}
