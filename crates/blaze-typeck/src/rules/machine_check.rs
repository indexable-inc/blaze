//! F7b Verified `machine` State-Machine Compiler Pass (`blaze-typeck::rules::machine_check`).
//!
//! Lowers parsed `machine Name { state ... { on Event => Target } }` declarations into
//! [`blaze_machine::MachineGraph`] and runs the complete verification pipeline:
//!
//! 1. **Structural, linear-handle & absorbing `terminal state` verification**
//!    ([`blaze_machine::verify_graph_with_terminals`]): refuses any transition leaving a
//!    `terminal state`, any non-terminal dead-end state, any unreachable state, any unmarked
//!    non-terminating cycle, any linear handle double-open/double-close/conflict/leak on
//!    `Done`/`Fail`/`terminal state`, and any unbounded `#[cancel]` cleanup chain.
//! 2. **Myhill-Nerode state minimization** ([`blaze_machine::minimize_graph_with_terminals`]):
//!    collapses bisimilar states into canonical equivalence classes and mints a verified
//!    [`MinimalityProof`].
//! 3. **Büchi fair-liveness verification** ([`blaze_machine::verify_buchi_liveness_with_terminals`]):
//!    proves every reachable non-terminal state makes progress toward an accepting/terminal state
//!    without fair starvation cycles, minting a [`LivenessProof`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero heap allocation, zero `core::fmt`, zero `as`
//! casts, strictly bounded by [`MAX_GRAPH_STATES`] and [`MAX_MINIMIZE_EDGES`] (Rule 18).

#![blaze::sans_io]

use blaze_machine::{
    BuchiError, EdgeKind, FairnessRule, FixedVec, GraphEdge, GraphError, HandleOp, HandleSlot,
    LivenessProof, LivenessSpec, MAX_GRAPH_STATES, MAX_MINIMIZE_EDGES, MachineGraph,
    MinimalityProof, MinimizeError, StateId, StateNode, minimize_graph_with_terminals,
    verify_buchi_liveness_with_terminals, verify_graph_with_terminals,
};

use crate::hash::StableHasher;
use crate::ids::Name;

const MACHINE_PROOF_DOMAIN: &str = "blaze.machine_proof.v1";

/// Maximum number of distinct event labels interned per machine verification pass.
pub const MAX_MACHINE_EVENTS: usize = 64;

/// Canonical static event labels assigned deterministically to distinct source event names
/// without heap allocation or leaking source slices (Rule 11).
const EVENT_LABELS: [&str; MAX_MACHINE_EVENTS] = [
    "e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7",
    "e8", "e9", "e10", "e11", "e12", "e13", "e14", "e15",
    "e16", "e17", "e18", "e19", "e20", "e21", "e22", "e23",
    "e24", "e25", "e26", "e27", "e28", "e29", "e30", "e31",
    "e32", "e33", "e34", "e35", "e36", "e37", "e38", "e39",
    "e40", "e41", "e42", "e43", "e44", "e45", "e46", "e47",
    "e48", "e49", "e50", "e51", "e52", "e53", "e54", "e55",
    "e56", "e57", "e58", "e59", "e60", "e61", "e62", "e63",
];

/// Special built-in terminal edge target kind in a `machine` transition (`on Ev => Done|Fail|Abandon`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TransitionTarget {
    /// Transition to another declared state by name hash.
    State(Name),
    /// Normal successful completion (`EdgeKind::Done`).
    Done,
    /// Normal typed error exit (`EdgeKind::Fail`).
    Fail,
    /// External cancellation abandonment (`EdgeKind::Abandon`).
    Abandon,
}

/// One transition edge declared inside a `machine` state.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MachineTransitionSpec {
    /// Interned event label name (`on Connect => ...`).
    pub event: Name,
    /// Target state or built-in terminal outcome.
    pub target: TransitionTarget,
    /// `true` when annotated `#[cancel]` (`EdgeKind::CancelCleanup`).
    pub is_cancel: bool,
    /// Linear handle effect (`#[open(k)]`, `#[close(k)]`, `#[transfer_out(k)]`).
    pub handle_op: HandleOp,
}

/// One state declared inside a `machine` item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MachineStateSpec<'a> {
    /// State identifier name hash.
    pub name: Name,
    /// Declared `#[entry]` (first declared state defaults to entry if none carries `#[entry]`).
    pub is_entry: bool,
    /// Declared `#[loop]` (explicit infinite-service state).
    pub is_loop: bool,
    /// Declared `terminal state` (`state Closed;` or `#[terminal]`).
    pub is_terminal: bool,
    /// Declared `#[accept]` (Büchi accepting progress state).
    pub is_accepting: bool,
    /// Initial live linear handle bitmask on entry into this state.
    pub initial_handles: u32,
    /// Outgoing transitions declared on this state.
    pub transitions: &'a [MachineTransitionSpec],
}

/// Fairness assumption declared on a `machine` item (`#[fair(state, event)]` / `#[weak_fair(state)]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MachineFairnessSpec {
    StrongEdge { from: Name, event: Name },
    WeakState { state: Name },
}

/// Complete lowered specification of one `machine Name { ... }` item ready for verification.
#[derive(Clone, Copy, Debug)]
pub struct MachineSpec<'a> {
    /// Machine item name hash.
    pub name: Name,
    /// Bounded cancellation cleanup step budget (`grace_max_steps`, default `16`).
    pub grace_max_steps: u32,
    /// Declared states in source order.
    pub states: &'a [MachineStateSpec<'a>],
    /// Optional fairness assumptions for Büchi liveness verification.
    pub fairness: &'a [MachineFairnessSpec],
}

/// Typed compile-time failure emitted when a `machine` item fails structural, terminal-state,
/// minimization, or Büchi liveness verification.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MachineCheckError {
    /// Machine declared zero states.
    EmptyMachine,
    /// Machine declared more states than [`MAX_GRAPH_STATES`].
    TooManyStates { count: usize, max: usize },
    /// Machine declared more transitions than [`MAX_MINIMIZE_EDGES`].
    TooManyTransitions { count: usize, max: usize },
    /// Machine declared more distinct event labels than [`MAX_MACHINE_EVENTS`].
    TooManyEvents { count: usize, max: usize },
    /// Two states in the same machine share the same name.
    DuplicateState(Name),
    /// More than one state carries `#[entry]`.
    MultipleEntryStates { first: Name, second: Name },
    /// Transition targets a state name that is not declared in this machine.
    UnknownTargetState { from: Name, target: Name },
    /// Fairness rule names a state not declared in this machine.
    UnknownFairnessState(Name),
    /// Fairness rule names an event not present in this machine.
    UnknownFairnessEvent(Name),
    /// `#[cancel]` transition targets `Done`/`Fail`/`Abandon` instead of a cleanup state.
    CancelTransitionNeedsState { from: Name, event: Name },
    /// Absorbing `terminal state` declares an outgoing transition (refused at compile time).
    TransitionLeavingTerminalState { state: Name },
    /// Non-terminal state has no outgoing transitions (dead state refused at compile time).
    DeadNonTerminalState { state: Name },
    /// Graph structural, cycle, handle-leak, or cancel-bound verification failed.
    Graph(GraphError),
    /// Myhill-Nerode state minimization failed.
    Minimize(MinimizeError),
    /// Büchi liveness verification found a fair starvation/non-terminating cycle.
    Buchi(BuchiError),
}

/// Rule-74 proof witness minted exclusively by [`check_machine_spec`] after a `machine` item
/// passes structural verification, Myhill-Nerode minimization, and Büchi fair-liveness checking.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedMachine {
    name: Name,
    state_count: u16,
    terminal_count: u16,
    minimality: MinimalityProof,
    liveness: LivenessProof,
    digest: u64,
}

impl VerifiedMachine {
    #[inline]
    pub const fn name(self) -> Name {
        self.name
    }

    #[inline]
    pub const fn state_count(self) -> u16 {
        self.state_count
    }

    #[inline]
    pub const fn terminal_count(self) -> u16 {
        self.terminal_count
    }

    #[inline]
    pub const fn minimality(self) -> MinimalityProof {
        self.minimality
    }

    #[inline]
    pub const fn liveness(self) -> LivenessProof {
        self.liveness
    }

    #[inline]
    pub const fn digest(self) -> u64 {
        self.digest
    }
}

fn intern_event_label(
    interned: &mut FixedVec<Name, MAX_MACHINE_EVENTS>,
    event: Name,
) -> Result<&'static str, MachineCheckError> {
    for (idx, &existing) in interned.as_slice().iter().enumerate() {
        if existing == event {
            return EVENT_LABELS
                .get(idx)
                .copied()
                .ok_or(MachineCheckError::TooManyEvents { count: idx + 1, max: MAX_MACHINE_EVENTS });
        }
    }
    let next_idx = interned.len();
    if interned.push(event).is_err() {
        return Err(MachineCheckError::TooManyEvents {
            count: next_idx + 1,
            max: MAX_MACHINE_EVENTS,
        });
    }
    EVENT_LABELS.get(next_idx).copied().ok_or(MachineCheckError::TooManyEvents {
        count: next_idx + 1,
        max: MAX_MACHINE_EVENTS,
    })
}

/// Verifies a lowered `machine` specification through `blaze-machine`'s full pipeline:
/// `MachineGraph` (with absorbing `terminal state` enforcement) -> `myhill_nerode` state
/// minimization -> `buchi` fair-liveness checking, minting [`VerifiedMachine`] on success.
pub fn check_machine_spec(spec: &MachineSpec<'_>) -> Result<VerifiedMachine, MachineCheckError> {
    if spec.states.is_empty() {
        return Err(MachineCheckError::EmptyMachine);
    }
    if spec.states.len() > MAX_GRAPH_STATES {
        return Err(MachineCheckError::TooManyStates {
            count: spec.states.len(),
            max: MAX_GRAPH_STATES,
        });
    }

    // Sort declaration indices so duplicate errors still follow source order,
    // and every transition and fairness edge reuses the same lookup table.
    let mut order = [0usize; MAX_GRAPH_STATES];
    let order = &mut order[..spec.states.len()];
    for (idx, slot) in order.iter_mut().enumerate() {
        *slot = idx;
    }
    order.sort_unstable_by_key(|&idx| (spec.states[idx].name, idx));
    let first_duplicate = order.windows(2)
        .filter(|pair| spec.states[pair[0]].name == spec.states[pair[1]].name)
        .map(|pair| pair[1])
        .min();
    let find_state = |name: Name| {
        let pos = order.binary_search_by_key(&name, |&idx| spec.states[idx].name).ok()?;
        u16::try_from(order[pos]).ok().map(StateId)
    };
    let mut nodes: FixedVec<StateNode, MAX_GRAPH_STATES> = FixedVec::new();
    let mut terminal_states: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    let mut accepting_states: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    let mut request_states: FixedVec<StateId, MAX_GRAPH_STATES> = FixedVec::new();
    let mut entry_state: Option<(StateId, Name)> = None;

    for (idx, st) in spec.states.iter().enumerate() {
        if first_duplicate == Some(idx) {
            return Err(MachineCheckError::DuplicateState(st.name));
        }
        let sid = StateId(u16::try_from(idx).map_err(|_| MachineCheckError::TooManyStates {
            count: spec.states.len(),
            max: MAX_GRAPH_STATES,
        })?);
        if st.is_entry {
            if let Some((_, first)) = entry_state {
                return Err(MachineCheckError::MultipleEntryStates { first, second: st.name });
            }
            entry_state = Some((sid, st.name));
        }
        if st.is_terminal {
            let _ = terminal_states.push(sid);
            if !st.transitions.is_empty() {
                return Err(MachineCheckError::TransitionLeavingTerminalState { state: st.name });
            }
        }
        if st.is_accepting || st.is_loop {
            let _ = accepting_states.push(sid);
        }
        if !st.is_terminal && !st.is_accepting && !st.is_loop {
            let _ = request_states.push(sid);
        }
        let _ = nodes.push(StateNode {
            id: sid,
            name: "State",
            loop_state: st.is_loop,
            initial_handles: st.initial_handles,
        });
    }

    let entry_id = match entry_state {
        Some((sid, _)) => sid,
        None => StateId(0),
    };

    const { assert!(MAX_MACHINE_EVENTS <= 64); }
    let mut events: FixedVec<Name, MAX_MACHINE_EVENTS> = FixedVec::new();
    let mut edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();

    for (idx, st) in spec.states.iter().enumerate() {
        let from_id = StateId(u16::try_from(idx).unwrap_or(0));
        for tr in st.transitions {
            let label = intern_event_label(&mut events, tr.event)?;
            let kind = match tr.target {
                TransitionTarget::State(target_name) => {
                    let Some(to_id) = find_state(target_name) else {
                        return Err(MachineCheckError::UnknownTargetState {
                            from: st.name,
                            target: target_name,
                        });
                    };
                    if tr.is_cancel {
                        EdgeKind::CancelCleanup { to: to_id }
                    } else {
                        EdgeKind::Ask { to: to_id }
                    }
                }
                TransitionTarget::Done => {
                    if tr.is_cancel {
                        return Err(MachineCheckError::CancelTransitionNeedsState {
                            from: st.name,
                            event: tr.event,
                        });
                    }
                    EdgeKind::Done
                }
                TransitionTarget::Fail => {
                    if tr.is_cancel {
                        return Err(MachineCheckError::CancelTransitionNeedsState {
                            from: st.name,
                            event: tr.event,
                        });
                    }
                    EdgeKind::Fail
                }
                TransitionTarget::Abandon => {
                    if tr.is_cancel {
                        return Err(MachineCheckError::CancelTransitionNeedsState {
                            from: st.name,
                            event: tr.event,
                        });
                    }
                    EdgeKind::Abandon
                }
            };

            if edges
                .push(GraphEdge { from: from_id, kind, handle_op: tr.handle_op, label })
                .is_err()
            {
                return Err(MachineCheckError::TooManyTransitions {
                    count: edges.len() + 1,
                    max: MAX_MINIMIZE_EDGES,
                });
            }
        }
    }

    let mut fairness_rules: FixedVec<FairnessRule, MAX_GRAPH_STATES> = FixedVec::new();
    for &rule in spec.fairness {
        let converted = match rule {
            MachineFairnessSpec::StrongEdge { from, event } => {
                let Some(from_id) = find_state(from) else {
                    return Err(MachineCheckError::UnknownFairnessState(from));
                };
                let label = match events.as_slice().iter().position(|&e| e == event) {
                    Some(pos) => EVENT_LABELS.get(pos).copied().unwrap_or("e0"),
                    None => return Err(MachineCheckError::UnknownFairnessEvent(event)),
                };
                FairnessRule::StrongEdge { from: from_id, label }
            }
            MachineFairnessSpec::WeakState { state } => {
                let Some(sid) = find_state(state) else {
                    return Err(MachineCheckError::UnknownFairnessState(state));
                };
                FairnessRule::WeakState { state: sid }
            }
        };
        let _ = fairness_rules.push(converted);
    }

    let graph = MachineGraph {
        name: "VerifiedMachine",
        entry: entry_id,
        grace_max_steps: spec.grace_max_steps,
        states: nodes.as_slice(),
        edges: edges.as_slice(),
    };

    // 1. Structural, absorbing `terminal state`, handle-leak, cycle & cancel-bound verification.
    if let Err(err) = verify_graph_with_terminals(&graph, terminal_states.as_slice()) {
        return Err(match err {
            GraphError::TransitionFromTerminalState { from } => {
                let name = spec.states.get(usize::from(from.0)).map_or(spec.name, |state| state.name);
                MachineCheckError::TransitionLeavingTerminalState { state: name }
            }
            GraphError::DeadEnd(id) => {
                let name = spec.states.get(usize::from(id.0)).map_or(spec.name, |state| state.name);
                MachineCheckError::DeadNonTerminalState { state: name }
            }
            other => MachineCheckError::Graph(other),
        });
    }

    // 2. Myhill-Nerode O(n log n) state minimization + independent MinimalityProof oracle.
    let minimized = minimize_graph_with_terminals(&graph, terminal_states.as_slice())
        .map_err(MachineCheckError::Minimize)?;

    // 3. Büchi fair-liveness verification (refusing fair starvation cycles and dead non-terminals).
    let liveness_spec = LivenessSpec::with_fairness(
        request_states.as_slice(),
        accepting_states.as_slice(),
        fairness_rules.as_slice(),
    );
    let liveness = verify_buchi_liveness_with_terminals(
        &graph,
        &liveness_spec,
        terminal_states.as_slice(),
    )
    .map_err(|err| match err {
        BuchiError::DeadNonTerminalState(id) => {
            let name = spec.states.get(usize::from(id.0)).map_or(spec.name, |state| state.name);
            MachineCheckError::DeadNonTerminalState { state: name }
        }
        BuchiError::TransitionFromTerminalState(id) => {
            let name = spec.states.get(usize::from(id.0)).map_or(spec.name, |state| state.name);
            MachineCheckError::TransitionLeavingTerminalState { state: name }
        }
        other => MachineCheckError::Buchi(other),
    })?;

    // Mint deterministic Rule-74 proof witness digest.
    let mut h = StableHasher::new(MACHINE_PROOF_DOMAIN);
    h.u64(spec.name.0);
    h.u32(spec.grace_max_steps);
    h.u32(u32::from(minimized.proof.original_states()));
    h.u32(u32::from(minimized.proof.minimized_states()));
    h.u32(u32::from(liveness.states_explored()));
    let state_count = u16::try_from(spec.states.len()).unwrap_or(u16::MAX);
    let terminal_count = u16::try_from(terminal_states.len()).unwrap_or(u16::MAX);
    h.u32(u32::from(terminal_count));

    Ok(VerifiedMachine {
        name: spec.name,
        state_count,
        terminal_count,
        minimality: minimized.proof,
        liveness,
        digest: h.finish(),
    })
}

/// Parses a `HandleOp` helper from `(tag, slot_idx)` when lowering transition attributes.
#[inline]
pub const fn handle_op_from_attr(kind: u8, slot: u8) -> Option<HandleOp> {
    if slot >= HandleSlot::MAX_SLOTS {
        return None;
    }
    match kind {
        0 => Some(HandleOp::None),
        1 => Some(HandleOp::Open(HandleSlot(slot))),
        2 => Some(HandleOp::Close(HandleSlot(slot))),
        3 => Some(HandleOp::TransferOut(HandleSlot(slot))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_machine_with_terminal_state_verifies_minimizes_and_proves_liveness() {
        let idle = Name::of("Idle");
        let open = Name::of("Open");
        let closed_ok = Name::of("ClosedOk");
        let closed_err = Name::of("ClosedErr");

        let idle_trs = [
            MachineTransitionSpec {
                event: Name::of("Connect"),
                target: TransitionTarget::State(open),
                is_cancel: false,
                handle_op: HandleOp::Open(HandleSlot(0)),
            },
            MachineTransitionSpec {
                event: Name::of("Abort"),
                target: TransitionTarget::State(closed_err),
                is_cancel: false,
                handle_op: HandleOp::None,
            },
        ];
        let open_trs = [
            MachineTransitionSpec {
                event: Name::of("CloseOk"),
                target: TransitionTarget::State(closed_ok),
                is_cancel: false,
                handle_op: HandleOp::Close(HandleSlot(0)),
            },
            MachineTransitionSpec {
                event: Name::of("CloseErr"),
                target: TransitionTarget::State(closed_err),
                is_cancel: false,
                handle_op: HandleOp::Close(HandleSlot(0)),
            },
        ];
        let states = [
            MachineStateSpec {
                name: idle,
                is_entry: true,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &idle_trs,
            },
            MachineStateSpec {
                name: open,
                is_entry: false,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &open_trs,
            },
            MachineStateSpec {
                name: closed_ok,
                is_entry: false,
                is_loop: false,
                is_terminal: true,
                is_accepting: false,
                initial_handles: 0,
                transitions: &[],
            },
            MachineStateSpec {
                name: closed_err,
                is_entry: false,
                is_loop: false,
                is_terminal: true,
                is_accepting: false,
                initial_handles: 0,
                transitions: &[],
            },
        ];
        let spec = MachineSpec {
            name: Name::of("Conn"),
            grace_max_steps: 4,
            states: &states,
            fairness: &[],
        };

        let verified = check_machine_spec(&spec).expect("valid machine must verify");
        assert_eq!(verified.state_count(), 4);
        assert_eq!(verified.terminal_count(), 2);
        // Equivalent absorbing terminal states collapse in Myhill-Nerode minimization (4 -> 3).
        assert_eq!(verified.minimality().minimized_states(), 3);
        assert_eq!(verified.liveness().states_explored(), 4);
    }

    #[test]
    fn refuses_transition_leaving_terminal_state() {
        let idle = Name::of("Idle");
        let closed = Name::of("Closed");
        let idle_trs = [MachineTransitionSpec {
            event: Name::of("Close"),
            target: TransitionTarget::State(closed),
            is_cancel: false,
            handle_op: HandleOp::None,
        }];
        let bad_terminal_trs = [MachineTransitionSpec {
            event: Name::of("Reopen"),
            target: TransitionTarget::State(idle),
            is_cancel: false,
            handle_op: HandleOp::None,
        }];
        let states = [
            MachineStateSpec {
                name: idle,
                is_entry: true,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &idle_trs,
            },
            MachineStateSpec {
                name: closed,
                is_entry: false,
                is_loop: false,
                is_terminal: true,
                is_accepting: false,
                initial_handles: 0,
                transitions: &bad_terminal_trs,
            },
        ];
        let spec = MachineSpec {
            name: Name::of("BadTerminal"),
            grace_max_steps: 2,
            states: &states,
            fairness: &[],
        };
        assert_eq!(
            check_machine_spec(&spec),
            Err(MachineCheckError::TransitionLeavingTerminalState { state: closed })
        );
    }

    #[test]
    fn refuses_dead_non_terminal_state_and_non_terminating_cycle() {
        let idle = Name::of("Idle");
        let stuck = Name::of("Stuck");
        let done = Name::of("DoneState");
        let idle_trs = [
            MachineTransitionSpec {
                event: Name::of("Stall"),
                target: TransitionTarget::State(stuck),
                is_cancel: false,
                handle_op: HandleOp::None,
            },
            MachineTransitionSpec {
                event: Name::of("End"),
                target: TransitionTarget::State(done),
                is_cancel: false,
                handle_op: HandleOp::None,
            },
        ];
        let dead_states = [
            MachineStateSpec {
                name: idle,
                is_entry: true,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &idle_trs,
            },
            MachineStateSpec {
                name: stuck,
                is_entry: false,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &[],
            },
            MachineStateSpec {
                name: done,
                is_entry: false,
                is_loop: false,
                is_terminal: true,
                is_accepting: false,
                initial_handles: 0,
                transitions: &[],
            },
        ];
        let dead_spec = MachineSpec {
            name: Name::of("DeadMachine"),
            grace_max_steps: 2,
            states: &dead_states,
            fairness: &[],
        };
        assert_eq!(
            check_machine_spec(&dead_spec),
            Err(MachineCheckError::DeadNonTerminalState { state: stuck })
        );

        // Non-terminating unmarked livelock cycle `Ping <-> Pong`.
        let ping = Name::of("Ping");
        let pong = Name::of("Pong");
        let ping_trs = [MachineTransitionSpec {
            event: Name::of("ToPong"),
            target: TransitionTarget::State(pong),
            is_cancel: false,
            handle_op: HandleOp::None,
        }];
        let pong_trs = [MachineTransitionSpec {
            event: Name::of("ToPing"),
            target: TransitionTarget::State(ping),
            is_cancel: false,
            handle_op: HandleOp::None,
        }];
        let cycle_states = [
            MachineStateSpec {
                name: ping,
                is_entry: true,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &ping_trs,
            },
            MachineStateSpec {
                name: pong,
                is_entry: false,
                is_loop: false,
                is_terminal: false,
                is_accepting: false,
                initial_handles: 0,
                transitions: &pong_trs,
            },
        ];
        let cycle_spec = MachineSpec {
            name: Name::of("LivelockMachine"),
            grace_max_steps: 2,
            states: &cycle_states,
            fairness: &[],
        };
        assert!(matches!(
            check_machine_spec(&cycle_spec),
            Err(MachineCheckError::Graph(GraphError::UnmarkedCycle(_)))
        ));
    }
}
