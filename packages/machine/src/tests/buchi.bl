//! Fairness and livelock witnesses with planted controls.

use crate::{
    EdgeKind, GraphEdge, HandleOp, MachineGraph, StateId, StateNode, must_err, must_ok, must_some,
};

#[test]
fn buchi_proves_fair_retry_progress_and_catches_unfair_starvation_with_plant_controls() {
    use crate::{
        BuchiError, BuchiPlant, FairnessRule, LivenessSpec, verify_buchi_liveness,
        verify_buchi_liveness_with,
    };

    const INIT: StateId = StateId(0);
    const WAITING: StateId = StateId(1);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WAITING, name: "Waiting", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: WAITING }, handle_op: HandleOp::None, label: "send" },
        GraphEdge { from: WAITING, kind: EdgeKind::Ask { to: WAITING }, handle_op: HandleOp::None, label: "timeout_retry" },
        GraphEdge { from: WAITING, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "ack" },
    ];

    let graph = MachineGraph {
        name: "RetryClient",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    const REQ: [StateId; 1] = [WAITING];
    const ACC: [StateId; 0] = [];

    // 1. Without fairness: `Waiting -> Waiting` is an infinite starvation cycle.
    let unfair_spec = LivenessSpec::new(&REQ, &ACC);
    let err = must_err(verify_buchi_liveness(&graph, &unfair_spec));
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert_eq!(lasso.trigger_state, WAITING);
    assert_eq!(lasso.prefix.as_slice(), &[INIT]);
    assert_eq!(lasso.cycle.as_slice(), &[WAITING]);
    assert!(lasso.verify(&graph, &unfair_spec));

    // Raw edges alone are insufficient when a state is missing or ambiguous.
    let [init, waiting] = STATES;
    let missing = MachineGraph { states: &[init], ..graph };
    assert!(!lasso.verify(&missing, &unfair_spec));
    let duplicated = [init, waiting, waiting];
    let ambiguous = MachineGraph { states: &duplicated, ..graph };
    assert!(!lasso.verify(&ambiguous, &unfair_spec));
    let repeated = [init, waiting, waiting, init];
    let two_duplicates = MachineGraph { states: &repeated, ..graph };
    assert_eq!(verify_buchi_liveness(&two_duplicates, &unfair_spec), Err(BuchiError::DuplicateStateId(INIT)));
    let invalid_spec = LivenessSpec::new(&REQ, &[StateId(99)]);
    assert!(!lasso.verify(&graph, &invalid_spec));

    // Planted-bug control: skipping Red DFS misses the starvation cycle!
    assert!(verify_buchi_liveness_with(&graph, &unfair_spec, BuchiPlant::SkipRedDfs).is_ok());

    // 2. With strong fairness on `(Waiting, "ack")`: liveness holds!
    const STRONG_FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: WAITING, label: "ack" }];
    let fair_spec = LivenessSpec::with_fairness(&REQ, &ACC, &STRONG_FAIR);
    let proof = must_ok(verify_buchi_liveness(&graph, &fair_spec));
    assert_eq!(proof.states_explored(), 2);
    assert_eq!(proof.request_states_monitored(), 1);
    assert_eq!(proof.fairness_rules_count(), 1);

    // Planted-bug control: ignoring fairness produces a spurious violation!
    assert!(matches!(
        verify_buchi_liveness_with(&graph, &fair_spec, BuchiPlant::IgnoreFairness),
        Err(BuchiError::LivenessViolation(_))
    ));

    // 3. With weak fairness justice on `Waiting`: pure self-loop is ruled out because `ack` escapes.
    const WEAK_FAIR: [FairnessRule; 1] = [FairnessRule::WeakState { state: WAITING }];
    let weak_spec = LivenessSpec::with_fairness(&REQ, &ACC, &WEAK_FAIR);
    assert!(verify_buchi_liveness(&graph, &weak_spec).is_ok());
    let mut repeated = lasso;
    assert!(repeated.cycle.push(WAITING).is_ok());
    assert!(!repeated.verify(&graph, &weak_spec));

    // A disabled cancel edge cannot force progress on a normal execution.
    let mut cancel_edges = EDGES;
    let [_, _, ack] = &mut cancel_edges;
    ack.kind = EdgeKind::CancelCleanup { to: INIT };
    let cancel_graph = MachineGraph { edges: &cancel_edges, ..graph };
    let err = must_err(verify_buchi_liveness(&cancel_graph, &fair_spec));
    let BuchiError::LivenessViolation(witness) = err else {
        panic!("expected starvation on disabled cancel edge, got {err:?}");
    };
    assert!(witness.verify(&cancel_graph, &fair_spec));
}

#[test]
fn buchi_catches_livelock_cycle_even_under_fairness_and_composes_with_myhill_nerode() {
    use crate::{
        BuchiError, BuchiPlant, FairnessRule, LivenessSpec, minimize_graph, verify_buchi_liveness,
        verify_buchi_liveness_with,
    };

    const IDLE: StateId = StateId(0);
    const REQ: StateId = StateId(1);
    const PING: StateId = StateId(2);
    const PONG: StateId = StateId(3);

    const STATES: [StateNode; 4] = [
        StateNode { id: IDLE, name: "Idle", loop_state: true, initial_handles: 0 },
        StateNode { id: REQ, name: "Req", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: false, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 5] = [
        GraphEdge { from: IDLE, kind: EdgeKind::Ask { to: REQ }, handle_op: HandleOp::None, label: "accept" },
        GraphEdge { from: REQ, kind: EdgeKind::Ask { to: IDLE }, handle_op: HandleOp::None, label: "fast_reply" },
        GraphEdge { from: REQ, kind: EdgeKind::Ask { to: PING }, handle_op: HandleOp::None, label: "slow_path" },
        GraphEdge { from: PING, kind: EdgeKind::Ask { to: PONG }, handle_op: HandleOp::None, label: "ping" },
        GraphEdge { from: PONG, kind: EdgeKind::Ask { to: PING }, handle_op: HandleOp::None, label: "pong" },
    ];

    let graph = MachineGraph {
        name: "ServerLivelock",
        entry: IDLE,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };

    const REQ_SET: [StateId; 1] = [REQ];
    const ACC_SET: [StateId; 1] = [IDLE];
    // Even with strong fairness on `(REQ, "fast_reply")`, once a run takes `slow_path` into
    // `Ping <-> Pong`, `REQ` is never revisited and `Ping <-> Pong` livelocks forever!
    const FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: REQ, label: "fast_reply" }];
    let spec = LivenessSpec::with_fairness(&REQ_SET, &ACC_SET, &FAIR);

    let err = must_err(verify_buchi_liveness(&graph, &spec));
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert_eq!(lasso.trigger_state, REQ);
    assert_eq!(lasso.cycle.len(), 2);
    assert!(lasso.cycle.as_slice().contains(&PING));
    assert!(lasso.cycle.as_slice().contains(&PONG));
    assert!(lasso.verify(&graph, &spec));

    // Planted-bug control: skipping Red DFS misses the livelock.
    assert!(verify_buchi_liveness_with(&graph, &spec, BuchiPlant::SkipRedDfs).is_ok());

    // Compose with Myhill-Nerode minimization: minimize a redundant fair daemon and verify
    // Büchi liveness directly on `minimized.graph.as_machine_graph()`.
    const D_IDLE: StateId = StateId(0);
    const D_WORK_A: StateId = StateId(1);
    const D_WORK_B: StateId = StateId(2);
    const D_STATES: [StateNode; 3] = [
        StateNode { id: D_IDLE, name: "Idle", loop_state: true, initial_handles: 0 },
        StateNode { id: D_WORK_A, name: "WorkA", loop_state: false, initial_handles: 0 },
        StateNode { id: D_WORK_B, name: "WorkB", loop_state: false, initial_handles: 0 },
    ];
    const D_EDGES: [GraphEdge; 4] = [
        GraphEdge { from: D_IDLE, kind: EdgeKind::Ask { to: D_WORK_A }, handle_op: HandleOp::None, label: "req_a" },
        GraphEdge { from: D_IDLE, kind: EdgeKind::Ask { to: D_WORK_B }, handle_op: HandleOp::None, label: "req_b" },
        GraphEdge { from: D_WORK_A, kind: EdgeKind::Ask { to: D_IDLE }, handle_op: HandleOp::None, label: "reply" },
        GraphEdge { from: D_WORK_B, kind: EdgeKind::Ask { to: D_IDLE }, handle_op: HandleOp::None, label: "reply" },
    ];
    let daemon = MachineGraph {
        name: "FairDaemon",
        entry: D_IDLE,
        grace_max_steps: 1,
        states: &D_STATES,
        edges: &D_EDGES,
    };
    let min_daemon = must_ok(minimize_graph(&daemon));
    assert_eq!(min_daemon.proof.minimized_states(), 2);
    assert!(min_daemon.map.are_equivalent(D_WORK_A, D_WORK_B));

    let min_idle = must_some(min_daemon.map.map_state(D_IDLE));
    let min_work = must_some(min_daemon.map.map_state(D_WORK_A));
    let min_reqs = [min_work];
    let min_accs = [min_idle];
    let min_spec = LivenessSpec::new(&min_reqs, &min_accs);
    let min_view = min_daemon.graph.as_machine_graph();
    assert!(verify_buchi_liveness(&min_view, &min_spec).is_ok());
}

#[test]
fn buchi_reports_oversized_fair_cycle_without_truncating_it() {
    use crate::{BuchiError, FairnessRule, LivenessSpec, MAX_GRAPH_STATES, verify_buchi_liveness};

    const ENTRY: StateId = StateId(0);
    let mut states = [StateNode { id: ENTRY, name: "Ring", loop_state: false, initial_handles: 0 }; MAX_GRAPH_STATES];
    let mut edges = [GraphEdge {
        from: ENTRY, kind: EdgeKind::Ask { to: ENTRY }, handle_op: HandleOp::None, label: "advance",
    }; MAX_GRAPH_STATES + 1];
    let [advance @ .., wait] = &mut edges;
    for (i, (state, edge)) in states.iter_mut().zip(advance).enumerate() {
        state.id = StateId(must_ok(u16::try_from(i)));
        edge.from = state.id;
        let to = StateId(must_ok(u16::try_from((i + 1) % MAX_GRAPH_STATES)));
        edge.kind = EdgeKind::Ask { to };
    }
    wait.label = "wait";
    let graph = MachineGraph {
        name: "FairRing", entry: ENTRY, grace_max_steps: 1, states: &states, edges: &edges,
    };
    // Every fair period needs one full ring traversal and at least one extra self-loop.
    let rules = [
        FairnessRule::StrongEdge { from: ENTRY, label: "wait" },
        FairnessRule::StrongEdge { from: ENTRY, label: "advance" },
    ];
    let spec = LivenessSpec::with_fairness(&[ENTRY], &[], &rules);
    assert_eq!(verify_buchi_liveness(&graph, &spec), Err(BuchiError::WitnessLimit));
}

#[test]
fn buchi_handles_fair_edge_staying_inside_livelock_scc() {
    use crate::{BuchiError, FairnessRule, LivenessSpec, verify_buchi_liveness};

    const ENTRY: StateId = StateId(0);
    const SPIN_A: StateId = StateId(1);
    const SPIN_B: StateId = StateId(2);
    const DETOUR: StateId = StateId(3);

    // Even if `SPIN_A --fair_detour--> DETOUR` is fair, `DETOUR` loops right back to `SPIN_A`,
    // so a fair starvation cycle (`SPIN_A -> DETOUR -> SPIN_A`) still exists and must be caught!
    const STATES: [StateNode; 4] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: SPIN_A, name: "SpinA", loop_state: false, initial_handles: 0 },
        StateNode { id: SPIN_B, name: "SpinB", loop_state: false, initial_handles: 0 },
        StateNode { id: DETOUR, name: "Detour", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 5] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "start" },
        GraphEdge { from: SPIN_A, kind: EdgeKind::Ask { to: SPIN_B }, handle_op: HandleOp::None, label: "ab" },
        GraphEdge { from: SPIN_B, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "ba" },
        GraphEdge { from: SPIN_A, kind: EdgeKind::Ask { to: DETOUR }, handle_op: HandleOp::None, label: "fair_detour" },
        GraphEdge { from: DETOUR, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "return" },
    ];

    let graph = MachineGraph {
        name: "FairDetourLivelock",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    const REQS: [StateId; 1] = [SPIN_A];
    const ACCS: [StateId; 0] = [];
    const FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: SPIN_A, label: "fair_detour" }];
    let spec = LivenessSpec::with_fairness(&REQS, &ACCS, &FAIR);

    let err = must_err(verify_buchi_liveness(&graph, &spec));
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert!(lasso.cycle.as_slice().contains(&DETOUR));
    assert!(lasso.verify(&graph, &spec));

    // The first forced detour introduces another fairness obligation earlier in rule order.
    let [start, mut ab, mut ba, detour, back] = EDGES;
    ab.kind = EdgeKind::Ask { to: SPIN_A };
    ba.kind = EdgeKind::Ask { to: DETOUR };
    let extra = GraphEdge { from: DETOUR, kind: EdgeKind::Ask { to: SPIN_B }, handle_op: HandleOp::None, label: "nested" };
    let edges = [start, ab, ba, detour, back, extra];
    let nested = MachineGraph { edges: &edges, ..graph };
    let [fair_detour] = FAIR;
    let rules = [FairnessRule::StrongEdge { from: DETOUR, label: "nested" }, fair_detour];
    let spec = LivenessSpec::with_fairness(&REQS, &ACCS, &rules);
    let err = must_err(verify_buchi_liveness(&nested, &spec));
    let BuchiError::LivenessViolation(witness) = err else {
        panic!("expected fair nested detour, got {err:?}");
    };
    assert!(witness.cycle.as_slice().contains(&SPIN_B));
    assert!(witness.verify(&nested, &spec));
}
