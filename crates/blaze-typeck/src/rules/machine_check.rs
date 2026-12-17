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

const MACHINE_PROOF_DOMAIN: &str = "blaze.machine_proof.v2";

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
    StateNumberOverflow(blaze_own::blaze_int::Narrowed),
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
    /// Fairness rule names an event not present on its source state.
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

// Names are already hashed. Keep the probe table at most half full, and
// assign labels in encounter order independently of collisions.
const EVENT_SLOTS: usize = 2 * MAX_MACHINE_EVENTS;

#[derive(Clone, Copy)]
struct EventLabel {
    name: Name,
    label: &'static str,
    bit: u64,
}

struct EventIndex {
    slots: [Option<EventLabel>; EVENT_SLOTS],
    count: usize,
}

impl EventIndex {
    fn slot(&mut self, event: Name) -> Option<&mut Option<EventLabel>> {
        let [low, ..] = event.0.to_le_bytes();
        let (before, after) = self.slots.split_at_mut(usize::from(low) % EVENT_SLOTS);
        for slot in after.iter_mut().chain(before) {
            if slot.is_none_or(|entry| entry.name == event) {
                return Some(slot);
            }
        }
        None
    }

    fn intern(&mut self, name: Name) -> Result<EventLabel, MachineCheckError> {
        let index = self.count;
        let overflow = || MachineCheckError::TooManyEvents {
            count: index + 1,
            max: MAX_MACHINE_EVENTS,
        };
        let slot = self.slot(name).ok_or_else(overflow)?;
        if let Some(existing) = *slot {
            return Ok(existing);
        }
        let label = EVENT_LABELS.get(index).copied().ok_or_else(overflow)?;
        let entry = EventLabel { name, label, bit: 1u64 << index };
        *slot = Some(entry);
        self.count += 1;
        Ok(entry)
    }
}

/// Verifies a lowered `machine` specification through `blaze-machine`'s full pipeline:
/// `MachineGraph` (with absorbing `terminal state` enforcement) -> `myhill_nerode` state
/// minimization -> `buchi` fair-liveness checking, minting [`VerifiedMachine`] on success.
pub fn check_machine_spec(spec: &MachineSpec<'_>) -> Result<VerifiedMachine, MachineCheckError> {
    if spec.states.is_empty() {
        return Err(MachineCheckError::EmptyMachine);
    }
    let too_many_states = || MachineCheckError::TooManyStates {
        count: spec.states.len(),
        max: MAX_GRAPH_STATES,
    };
    let state_number = |n: usize| blaze_own::blaze_int::Cast::<usize, u16>::narrow(n)
        .map_err(MachineCheckError::StateNumberOverflow);
    let state_capacity = |full: blaze_machine::Full<StateId>| MachineCheckError::TooManyStates {
        count: spec.states.len(),
        max: full.cap,
    };
    // Sort name/index pairs so duplicate errors still follow source order,
    // and every transition and fairness edge reuses the same lookup table.
    let mut order = [(spec.name, StateId(0)); MAX_GRAPH_STATES];
    let order = order.get_mut(..spec.states.len()).ok_or_else(too_many_states)?;
    for (idx, (slot, state)) in order.iter_mut().zip(spec.states).enumerate() {
        *slot = (state.name, StateId(state_number(idx)?));
    }
    order.sort_unstable();
    let first_duplicate = order.windows(2)
        .filter_map(|pair| match pair {
            [(a, _), (b, id)] if a == b => Some(usize::from(id.0)),
            [..] => None,
        })
        .min();
    let find_state = |name: Name| {
        let Ok(pos) = order.binary_search_by_key(&name, |&(key, _)| key) else { return None };
        order.get(pos).map(|&(_, id)| id)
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
        let sid = StateId(state_number(idx)?);
        if st.is_entry {
            if let Some((_, first)) = entry_state {
                return Err(MachineCheckError::MultipleEntryStates { first, second: st.name });
            }
            entry_state = Some((sid, st.name));
        }
        if st.is_terminal {
            terminal_states.push(sid).map_err(state_capacity)?;
            if !st.transitions.is_empty() {
                return Err(MachineCheckError::TransitionLeavingTerminalState { state: st.name });
            }
        }
        if st.is_accepting || st.is_loop {
            accepting_states.push(sid).map_err(state_capacity)?;
        }
        if !st.is_terminal && !st.is_accepting && !st.is_loop {
            request_states.push(sid).map_err(state_capacity)?;
        }
        nodes.push(StateNode {
            id: sid,
            name: "State",
            loop_state: st.is_loop,
            initial_handles: st.initial_handles,
        }).map_err(|full| MachineCheckError::TooManyStates { count: spec.states.len(), max: full.cap })?;
    }

    let entry_id = match entry_state {
        Some((sid, _)) => sid,
        None => StateId(0),
    };

    const { assert!(MAX_MACHINE_EVENTS <= 64); }
    let mut events = EventIndex { slots: [None; EVENT_SLOTS], count: 0 };
    let mut outgoing = [0u64; MAX_GRAPH_STATES];
    let mut edges: FixedVec<GraphEdge, MAX_MINIMIZE_EDGES> = FixedVec::new();

    for ((node, st), mask) in nodes.as_slice().iter().zip(spec.states).zip(&mut outgoing) {
        let from_id = node.id;
        for tr in st.transitions {
            let EventLabel { label, bit, .. } = events.intern(tr.event)?;
            *mask |= bit;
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
                let entry = events.slot(event).and_then(|slot| *slot)
                    .filter(|entry| outgoing.get(usize::from(from_id.0))
                        .is_some_and(|mask| mask & entry.bit != 0))
                    .ok_or(MachineCheckError::UnknownFairnessEvent(event))?;
                FairnessRule::StrongEdge { from: from_id, label: entry.label }
            }
            MachineFairnessSpec::WeakState { state } => {
                let Some(sid) = find_state(state) else {
                    return Err(MachineCheckError::UnknownFairnessState(state));
                };
                FairnessRule::WeakState { state: sid }
            }
        };
        fairness_rules.push(converted).map_err(|blaze_machine::Full { .. }| MachineCheckError::Buchi(BuchiError::SpecCountOverflow {
            accepting: accepting_states.len(),
            fairness: spec.fairness.len(),
        }))?;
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
            other @ (GraphError::TooManyStates { .. } | GraphError::DuplicateStateId(_)
            | GraphError::InvalidEntry(_) | GraphError::InvalidEdgeSource(_)
            | GraphError::InvalidEdgeTarget { .. } | GraphError::InvalidHandleSlot { .. }
            | GraphError::UnreachableState(_) | GraphError::UnmarkedCycle(_)
            | GraphError::HandleLeakedOnDone { .. } | GraphError::HandleLeakedOnFail { .. }
            | GraphError::DoubleClose { .. } | GraphError::DoubleOpen { .. }
            | GraphError::HandleMaskConflict { .. } | GraphError::UnboundedCancelCleanup { .. }
            | GraphError::InvalidTerminalState(_) | GraphError::HandleLeakedOnTerminal { .. }) => {
                MachineCheckError::Graph(other)
            }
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
        other @ (BuchiError::TooManyStates { .. } | BuchiError::DuplicateStateId(_)
        | BuchiError::InvalidEntry(_) | BuchiError::InvalidEdgeSource(_)
        | BuchiError::InvalidEdgeTarget { .. } | BuchiError::InvalidSpecState(_)
        | BuchiError::InvalidTerminalState(_) | BuchiError::WitnessLimit
        | BuchiError::SpecCountOverflow { .. } | BuchiError::LivenessViolation(_)) => {
            MachineCheckError::Buchi(other)
        }
    })?;

    // Mint deterministic Rule-74 proof witness digest.
    let mut h = StableHasher::new(MACHINE_PROOF_DOMAIN);
    h.u64(spec.name.0);
    h.u32(spec.grace_max_steps);
    h.u32(u32::from(minimized.proof.original_states()));
    h.u32(u32::from(minimized.proof.minimized_states()));
    h.u32(u32::from(liveness.states_explored()));
    let state_count = state_number(spec.states.len())?;
    let terminal_count = state_number(terminal_states.len())?;
    h.u32(u32::from(terminal_count));
    // Counts alone cannot distinguish different machines with equal proof sizes.
    h.u32(u32::from(entry_id.0));
    for state in spec.states {
        h.u64(state.name.0);
        h.tag(u8::from(state.is_loop));
        h.tag(u8::from(state.is_terminal));
        h.tag(u8::from(state.is_accepting));
        h.u32(state.initial_handles);
        for transition in state.transitions {
            h.tag(1);
            h.u64(transition.event.0);
            h.tag(u8::from(transition.is_cancel));
            match transition.target {
                TransitionTarget::State(name) => {
                    h.tag(0);
                    h.u64(name.0);
                }
                TransitionTarget::Done => h.tag(1),
                TransitionTarget::Fail => h.tag(2),
                TransitionTarget::Abandon => h.tag(3),
            }
            match transition.handle_op {
                HandleOp::None => h.tag(0),
                HandleOp::Open(slot) => { h.tag(1); h.tag(slot.0); }
                HandleOp::Close(slot) => { h.tag(2); h.tag(slot.0); }
                HandleOp::TransferOut(slot) => { h.tag(3); h.tag(slot.0); }
            }
        }
        h.tag(0);
    }
    for rule in spec.fairness {
        match rule {
            MachineFairnessSpec::StrongEdge { from, event } => {
                h.tag(0);
                h.u64(from.0);
                h.u64(event.0);
            }
            MachineFairnessSpec::WeakState { state } => {
                h.tag(1);
                h.u64(state.0);
            }
        }
    }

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
    use super::{
        EVENT_SLOTS, EventIndex, GraphError, HandleOp, HandleSlot, MachineCheckError,
        MachineFairnessSpec, MachineSpec, MachineStateSpec, MachineTransitionSpec, Name,
        TransitionTarget, check_machine_spec,
    };

    #[test]
    fn colliding_events_keep_first_seen_labels_across_wraparound() -> Result<(), MachineCheckError> {
        let mut events = EventIndex { slots: [None; EVENT_SLOTS], count: 0 };
        assert_eq!(events.intern(Name(127))?.label, "e0");
        assert_eq!(events.intern(Name(255))?.label, "e1");
        assert_eq!(events.intern(Name(127))?.bit, 1);
        assert_eq!(events.intern(Name(255))?.bit, 2);
        Ok(())
    }

    #[test]
    fn valid_machine_with_terminal_state_verifies_minimizes_and_proves_liveness() -> Result<(), MachineCheckError> {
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

        let verified = check_machine_spec(&spec)?;
        assert_eq!(verified.state_count(), 4);
        assert_eq!(verified.terminal_count(), 2);
        // Equivalent absorbing terminal states collapse in Myhill-Nerode minimization (4 -> 3).
        assert_eq!(verified.minimality().minimized_states(), 3);
        assert_eq!(verified.liveness().states_explored(), 4);
        let event = Name::of("Connect");
        let fairness = [MachineFairnessSpec::StrongEdge { from: open, event }];
        let invalid = MachineSpec { fairness: &fairness, ..spec };
        assert!(matches!(check_machine_spec(&invalid),
            Err(MachineCheckError::UnknownFairnessEvent(name)) if name == event));
        Ok(())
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
