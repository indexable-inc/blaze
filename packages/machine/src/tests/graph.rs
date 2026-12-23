//! State-graph verification, Lean emission and planted controls.

use blaze_own::FixedString;

use crate::{
    EdgeKind, GraphEdge, GraphError, GraphPlant, HandleOp, HandleSlot, MachineGraph, StateId,
    StateNode, emit_lean, must_ok, verify_graph, verify_graph_with,
};

#[test]
fn verify_graph_valid_open_write_flush_close_and_emit_lean() {
    const INIT: StateId = StateId(0);
    const WRITING: StateId = StateId(1);
    const FLUSHING: StateId = StateId(2);
    const CLOSING: StateId = StateId(3);
    const FILE: HandleSlot = HandleSlot(0);

    const STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WRITING, name: "Writing", loop_state: false, initial_handles: 0 },
        StateNode { id: FLUSHING, name: "Flushing", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSING, name: "Closing", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 10] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WRITING },
            handle_op: HandleOp::Open(FILE),
            label: "open_ok",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "open_err",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: WRITING },
            handle_op: HandleOp::None,
            label: "write_partial",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: FLUSHING },
            handle_op: HandleOp::None,
            label: "write_done",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::CancelCleanup { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "write_cancel_close",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::Ask { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "flush_then_close",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::CancelCleanup { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "flush_cancel_close",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "close_ok",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "close_err",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "close_abandon",
        },
    ];

    let graph = MachineGraph {
        name: "DurableWrite",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));

    let mut lean = FixedString::<4096>::new();
    assert_eq!(emit_lean(&graph, &mut lean), Ok(()));
    let text = must_ok(lean.text());
    assert!(text.contains("namespace DurableWrite"), "missing namespace:\n{text}");
    assert!(text.contains("inductive State where"), "missing inductive State:\n{text}");
    assert!(
        text.contains("inductive Step : State -> Nat -> State -> Nat -> Prop where"),
        "missing inductive Step:\n{text}"
    );
    assert!(text.contains("def legalTerminal"), "missing legalTerminal:\n{text}");
    assert!(
        text.contains("theorem verified_machine_no_leak"),
        "missing verified_machine_no_leak:\n{text}"
    );
    assert!(text.contains("| Writing"), "missing Writing constructor:\n{text}");
    assert!(text.contains("end DurableWrite"), "missing end namespace:\n{text}");

    for name in ["Type", "Prop", "Sort"] {
        let mut lean = FixedString::<4096>::new();
        assert_eq!(emit_lean(&MachineGraph { name, ..graph }, &mut lean), Ok(()));
        let text = must_ok(lean.text());
        assert!(text.contains("namespace Machine_"));
        assert!(text.contains("end Machine_"));
    }
}

#[test]
fn verify_graph_accepts_abandon_with_live_handle_and_transfer_out() {
    const INIT: StateId = StateId(0);
    const OPENED: StateId = StateId(1);
    const FILE: HandleSlot = HandleSlot(0);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPENED, name: "Opened", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: OPENED },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        // External `Stopped` abandons the live handle to the driver's HandleTable.
        GraphEdge {
            from: OPENED,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "abandon_live",
        },
        // Normal `Done` transfers ownership of the handle out to the caller.
        GraphEdge {
            from: OPENED,
            kind: EdgeKind::Done,
            handle_op: HandleOp::TransferOut(FILE),
            label: "return_file",
        },
    ];

    let graph = MachineGraph {
        name: "OpenAndReturn",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));
}

#[test]
fn verify_graph_catches_unmarked_cycle_and_plant_control_misses_it() {
    const INIT: StateId = StateId(0);
    const PING: StateId = StateId(1);
    const PONG: StateId = StateId(2);

    const CYCLIC_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: false, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: PING },
            handle_op: HandleOp::None,
            label: "start",
        },
        GraphEdge {
            from: PING,
            kind: EdgeKind::Ask { to: PONG },
            handle_op: HandleOp::None,
            label: "ping",
        },
        GraphEdge {
            from: PONG,
            kind: EdgeKind::Ask { to: PING },
            handle_op: HandleOp::None,
            label: "pong",
        },
    ];

    let cyclic = MachineGraph {
        name: "UnmarkedSpin",
        entry: INIT,
        grace_max_steps: 4,
        states: &CYCLIC_STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&cyclic), Err(GraphError::UnmarkedCycle(PING)));
    // Planted-bug control: SkipCycleCheck misses the unmarked cycle.
    assert_eq!(verify_graph_with(&cyclic, GraphPlant::SkipCycleCheck), Ok(()));

    // Marking one state in the cycle `loop_state: true` explicitly accepts an intentional loop.
    const LOOP_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: true, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    let intentional_loop = MachineGraph {
        name: "ServerLoop",
        entry: INIT,
        grace_max_steps: 4,
        states: &LOOP_STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&intentional_loop), Ok(()));
}

#[test]
fn verify_graph_catches_handle_leak_on_fail_and_done_with_plant_control() {
    const INIT: StateId = StateId(0);
    const WORKING: StateId = StateId(1);
    const FILE: HandleSlot = HandleSlot(2);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WORKING, name: "Working", loop_state: false, initial_handles: 0 },
    ];

    // Leak on Fail.
    const LEAK_ON_FAIL_EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WORKING },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Close(FILE),
            label: "ok_close",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "fail_leak",
        },
    ];
    let leak_fail = MachineGraph {
        name: "LeakOnFail",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LEAK_ON_FAIL_EDGES,
    };
    assert_eq!(
        verify_graph(&leak_fail),
        Err(GraphError::HandleLeakedOnFail { from: WORKING, live_mask: 1 << 2 })
    );
    // Planted-bug control: SkipLeakCheck misses the leaked handle on Fail.
    assert_eq!(verify_graph_with(&leak_fail, GraphPlant::SkipLeakCheck), Ok(()));
    let mut lean = FixedString::<4096>::new();
    assert!(emit_lean(&leak_fail, &mut lean).is_err());
    assert_eq!(must_ok(lean.text()), "");

    // Leak on Done.
    const LEAK_ON_DONE_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WORKING },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done_leak",
        },
    ];
    let leak_done = MachineGraph {
        name: "LeakOnDone",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LEAK_ON_DONE_EDGES,
    };
    assert_eq!(
        verify_graph(&leak_done),
        Err(GraphError::HandleLeakedOnDone { from: WORKING, live_mask: 1 << 2 })
    );
    assert_eq!(verify_graph_with(&leak_done, GraphPlant::SkipLeakCheck), Ok(()));
}

#[test]
fn verify_graph_catches_unbounded_cancel_cleanup_with_plant_control() {
    const INIT: StateId = StateId(0);
    const C1: StateId = StateId(1);
    const C2: StateId = StateId(2);
    const C3: StateId = StateId(3);

    const STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: C1, name: "Cleanup1", loop_state: false, initial_handles: 0 },
        StateNode { id: C2, name: "Cleanup2", loop_state: false, initial_handles: 0 },
        StateNode { id: C3, name: "Cleanup3", loop_state: false, initial_handles: 0 },
    ];

    // 3-step cleanup chain exceeds `grace_max_steps: 2`.
    const LONG_CLEANUP: [GraphEdge; 5] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c1",
        },
        GraphEdge {
            from: C1,
            kind: EdgeKind::CancelCleanup { to: C2 },
            handle_op: HandleOp::None,
            label: "c2",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C3 },
            handle_op: HandleOp::None,
            label: "c3",
        },
        GraphEdge {
            from: C3,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "c_end",
        },
    ];
    let long_graph = MachineGraph {
        name: "TooLongCleanup",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LONG_CLEANUP,
    };
    assert_eq!(
        verify_graph(&long_graph),
        Err(GraphError::UnboundedCancelCleanup { start: INIT, steps: 3, max_steps: 2 })
    );
    // Planted-bug control: SkipCancelBoundCheck misses the unbounded cleanup chain.
    assert_eq!(verify_graph_with(&long_graph, GraphPlant::SkipCancelBoundCheck), Ok(()));

    // Cyclic cleanup loop caught even with a generous `grace_max_steps`.
    const CYCLIC_CLEANUP: [GraphEdge; 6] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c1",
        },
        GraphEdge {
            from: C1,
            kind: EdgeKind::CancelCleanup { to: C2 },
            handle_op: HandleOp::None,
            label: "c2",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c_loop",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C3 },
            handle_op: HandleOp::None,
            label: "c3",
        },
        GraphEdge {
            from: C3,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "c_end",
        },
    ];
    let cyclic_cleanup = MachineGraph {
        name: "CyclicCleanup",
        entry: INIT,
        grace_max_steps: 16,
        states: &STATES,
        edges: &CYCLIC_CLEANUP,
    };
    assert_eq!(
        verify_graph(&cyclic_cleanup),
        Err(GraphError::UnboundedCancelCleanup { start: INIT, steps: 17, max_steps: 16 })
    );
    assert_eq!(verify_graph_with(&cyclic_cleanup, GraphPlant::SkipCancelBoundCheck), Ok(()));
    let max_grace = MachineGraph { grace_max_steps: u32::MAX, ..cyclic_cleanup };
    assert!(matches!(verify_graph(&max_grace), Err(GraphError::UnboundedCancelCleanup { .. })));
}

#[test]
fn verify_graph_catches_structural_and_handle_errors() {
    const S0: StateId = StateId(0);
    const S1: StateId = StateId(1);
    const S2: StateId = StateId(2);
    const MISSING: StateId = StateId(99);
    const H0: HandleSlot = HandleSlot(0);

    const TWO_STATES: [StateNode; 2] = [
        StateNode { id: S0, name: "S0", loop_state: false, initial_handles: 0 },
        StateNode { id: S1, name: "S1", loop_state: false, initial_handles: 0 },
    ];

    // 1. InvalidEntry.
    let bad_entry = MachineGraph {
        name: "BadEntry",
        entry: MISSING,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &[],
    };
    assert_eq!(verify_graph(&bad_entry), Err(GraphError::InvalidEntry(MISSING)));

    // 2. InvalidEdgeTarget.
    const BAD_TARGET_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Ask { to: MISSING },
        handle_op: HandleOp::None,
        label: "dangling",
    }];
    let bad_target = MachineGraph {
        name: "BadTarget",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &BAD_TARGET_EDGES,
    };
    assert_eq!(
        verify_graph(&bad_target),
        Err(GraphError::InvalidEdgeTarget { from: S0, to: MISSING })
    );

    // 3. UnreachableState.
    const UNREACHABLE_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Done,
        handle_op: HandleOp::None,
        label: "done",
    }];
    let unreachable_graph = MachineGraph {
        name: "Unreachable",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &UNREACHABLE_EDGES,
    };
    assert_eq!(verify_graph(&unreachable_graph), Err(GraphError::UnreachableState(S1)));

    // 4. DeadEnd.
    const DEAD_END_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Ask { to: S1 },
        handle_op: HandleOp::None,
        label: "go",
    }];
    let dead_end = MachineGraph {
        name: "DeadEnd",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DEAD_END_EDGES,
    };
    assert_eq!(verify_graph(&dead_end), Err(GraphError::DeadEnd(S1)));

    // 5. DoubleOpen.
    const DOUBLE_OPEN_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::Open(H0),
            label: "open1",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Open(H0),
            label: "open2",
        },
    ];
    let double_open = MachineGraph {
        name: "DoubleOpen",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DOUBLE_OPEN_EDGES,
    };
    assert_eq!(
        verify_graph(&double_open),
        Err(GraphError::DoubleOpen { from: S1, slot: H0 })
    );

    // 6. DoubleClose.
    const DOUBLE_CLOSE_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::None,
            label: "go",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Close(H0),
            label: "close_unopened",
        },
    ];
    let double_close = MachineGraph {
        name: "DoubleClose",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DOUBLE_CLOSE_EDGES,
    };
    assert_eq!(
        verify_graph(&double_close),
        Err(GraphError::DoubleClose { from: S1, slot: H0 })
    );

    // 7. HandleMaskConflict on state merge.
    const THREE_STATES: [StateNode; 3] = [
        StateNode { id: S0, name: "S0", loop_state: false, initial_handles: 0 },
        StateNode { id: S1, name: "S1", loop_state: false, initial_handles: 0 },
        StateNode { id: S2, name: "S2", loop_state: false, initial_handles: 0 },
    ];
    const CONFLICT_EDGES: [GraphEdge; 4] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::Open(H0),
            label: "branch_open",
        },
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S2 },
            handle_op: HandleOp::None,
            label: "branch_none",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Ask { to: S2 },
            handle_op: HandleOp::None,
            label: "merge_open",
        },
        GraphEdge {
            from: S2,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
    ];
    let conflict = MachineGraph {
        name: "MaskConflict",
        entry: S0,
        grace_max_steps: 1,
        states: &THREE_STATES,
        edges: &CONFLICT_EDGES,
    };
    assert!(matches!(
        verify_graph(&conflict),
        Err(GraphError::HandleMaskConflict { state: S2, a: 0, b: 1 })
            | Err(GraphError::HandleMaskConflict { state: S2, a: 1, b: 0 })
    ));
}
