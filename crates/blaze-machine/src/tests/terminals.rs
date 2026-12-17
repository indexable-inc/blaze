//! Absorbing terminal states in graph verification, minimization and liveness.

use super::*;

#[test]
fn terminal_state_absorbing_enforced_in_graph_myhill_nerode_and_buchi() {
    use crate::{
        BuchiError, LivenessSpec, MinimizeError, minimize_graph_with_terminals,
        verify_buchi_liveness_with_terminals, verify_graph_with_terminals,
        verify_graph_with_terminals_planted,
    };

    const INIT: StateId = StateId(0);
    const OPEN: StateId = StateId(1);
    const CLOSED_A: StateId = StateId(2);
    const CLOSED_B: StateId = StateId(3);
    const TERMINALS: [StateId; 2] = [CLOSED_A, CLOSED_B];

    const VALID_STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPEN, name: "Open", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "ClosedA", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_B, name: "ClosedB", loop_state: false, initial_handles: 0 },
    ];
    const VALID_EDGES: [GraphEdge; 3] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::Open(HandleSlot(0)), label: "connect" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::Close(HandleSlot(0)), label: "close_ok" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_B }, handle_op: HandleOp::Close(HandleSlot(0)), label: "close_err" },
    ];
    let valid_graph = MachineGraph {
        name: "TerminalConn",
        entry: INIT,
        grace_max_steps: 2,
        states: &VALID_STATES,
        edges: &VALID_EDGES,
    };

    assert_eq!(verify_graph_with_terminals(&valid_graph, &TERMINALS), Ok(()));
    let [init, ..] = VALID_STATES;
    let terminal = [StateNode { initial_handles: 1, ..init }];
    let terminal_entry = MachineGraph { states: &terminal, edges: &[], ..valid_graph };
    assert_eq!(
        verify_graph_with_terminals(&terminal_entry, &[INIT]),
        Err(GraphError::HandleLeakedOnTerminal { state: INIT, live_mask: 1 })
    );
    let minimized = minimize_graph_with_terminals(&valid_graph, &TERMINALS)
        .expect("valid terminal machine must minimize cleanly");
    // Equivalent absorbing terminal states CLOSED_A and CLOSED_B collapse into one class,
    // while never merging with non-terminal states INIT or OPEN.
    assert!(minimized.map.are_equivalent(CLOSED_A, CLOSED_B));
    assert!(!minimized.map.are_equivalent(OPEN, CLOSED_A));
    assert_eq!(minimized.proof.minimized_states(), 3);

    let spec = LivenessSpec::new(&[INIT, OPEN], &[]);
    let live_proof = verify_buchi_liveness_with_terminals(&valid_graph, &spec, &TERMINALS)
        .expect("all non-terminal states reach absorbing terminal states");
    assert_eq!(live_proof.states_explored(), 4);

    // Negative control 1: transition leaving a declared `terminal state` is refused by all 3 verifiers.
    const ESCAPE_EDGES: [GraphEdge; 4] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::None, label: "connect" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "close_ok" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_B }, handle_op: HandleOp::None, label: "close_err" },
        GraphEdge { from: CLOSED_A, kind: EdgeKind::Ask { to: INIT }, handle_op: HandleOp::None, label: "reopen" },
    ];
    let escape_graph = MachineGraph {
        name: "EscapingTerminal",
        entry: INIT,
        grace_max_steps: 2,
        states: &VALID_STATES,
        edges: &ESCAPE_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&escape_graph, &TERMINALS),
        Err(GraphError::TransitionFromTerminalState { from: CLOSED_A })
    );
    assert_eq!(
        verify_graph_with_terminals_planted(&escape_graph, &TERMINALS, GraphPlant::SkipTerminalCheck),
        Ok(())
    );
    assert_eq!(
        minimize_graph_with_terminals(&escape_graph, &TERMINALS),
        Err(MinimizeError::TransitionFromTerminalState(CLOSED_A))
    );
    assert_eq!(
        verify_buchi_liveness_with_terminals(&escape_graph, &spec, &TERMINALS),
        Err(BuchiError::TransitionFromTerminalState(CLOSED_A))
    );

    // Negative control 2: non-terminal dead state with no outgoing edges is refused.
    const DEAD: StateId = StateId(4);
    const DEAD_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: DEAD, name: "Stuck", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "Closed", loop_state: false, initial_handles: 0 },
    ];
    const DEAD_EDGES: [GraphEdge; 2] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: DEAD }, handle_op: HandleOp::None, label: "stall" },
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "finish" },
    ];
    let dead_graph = MachineGraph {
        name: "DeadState",
        entry: INIT,
        grace_max_steps: 2,
        states: &DEAD_STATES,
        edges: &DEAD_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&dead_graph, &[CLOSED_A]),
        Err(GraphError::DeadEnd(DEAD))
    );
    assert_eq!(
        verify_buchi_liveness_with_terminals(&dead_graph, &LivenessSpec::new(&[INIT], &[]), &[CLOSED_A]),
        Err(BuchiError::DeadNonTerminalState(DEAD))
    );
    let mut marked = DEAD_STATES;
    let [_, dead, _] = &mut marked;
    dead.loop_state = true;
    let marked_dead = MachineGraph { states: &marked, ..dead_graph };
    assert_eq!(
        verify_buchi_liveness_with_terminals(&marked_dead, &LivenessSpec::new(&[INIT], &[DEAD]), &[CLOSED_A]),
        Err(BuchiError::DeadNonTerminalState(DEAD))
    );

    // Negative control 3: leaking a linear handle into a `terminal state` is refused.
    const LEAK_EDGES: [GraphEdge; 2] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::Open(HandleSlot(0)), label: "open" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "leak_close" },
    ];
    const LEAK_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPEN, name: "Open", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "Closed", loop_state: false, initial_handles: 0 },
    ];
    let leak_graph = MachineGraph {
        name: "LeakTerminal",
        entry: INIT,
        grace_max_steps: 2,
        states: &LEAK_STATES,
        edges: &LEAK_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&leak_graph, &[CLOSED_A]),
        Err(GraphError::HandleLeakedOnTerminal { state: CLOSED_A, live_mask: 1 })
    );
}
