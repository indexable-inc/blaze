//! Unified sans-IO machine state-graph verifier and Lean 4 transition-system emitter
//! (`docs/plan/design/sans-io-machines.md`).
//!
//! Pure `#![no_std]`, zero global heap, `#![forbid(unsafe_code)]`, strictly bounded iterative
//! passes (rule 18 `bounded-progress`, no recursion):
//!
//! 1. **Reachability:** valid `entry` and edge endpoints; every declared state is reachable from
//!    `entry`.
//! 2. **Progress (dead ends & unmarked cycles):** every reachable state has an outgoing edge and
//!    can reach a terminal (`Done`, `Fail`, `Abandon`) or an explicit `loop_state: true` state.
//! 3. **Path-sensitive linear handle discipline:** tracks up to 32 linear handles in a `u32`
//!    bitmask via bounded forward worklist, refusing `DoubleOpen`, `DoubleClose`, inconsistent
//!    handle masks at state merges, and non-zero live masks on `Done` or `Fail` (while allowing
//!    `Abandon` with live handles for driver table reclamation on `Stopped`).
//! 4. **Bounded cancellation cleanup:** every `CancelCleanup` chain from any state terminates in
//!    `Done`/`Fail`/`Abandon` within `graph.grace_max_steps` steps (no unbounded cleanup loops).
//! 5. **Lean 4 emission:** [`emit_lean`] emits a self-contained Lean 4 transition system
//!    (`State`, `Step`, `legalTerminal`, `verified_machine_no_leak`) for formal refinement proofs.

use core::fmt;

use crate::fixed::FixedVec;
use crate::planted::{NoPlant, Planted, Plants};

/// Hard upper bound on states in one verified [`MachineGraph`] (rule 18 `bounded-progress`).
pub const MAX_GRAPH_STATES: usize = 256;

/// Dense or sparse identifier of a state node in a [`MachineGraph`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StateId(pub u16);

/// Slot index (`0..32`) of one tracked linear handle in a machine's `u32` live-handle bitmask.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct HandleSlot(pub u8);

impl HandleSlot {
    /// Maximum number of distinct linear handle slots tracked per machine (`32`).
    pub const MAX_SLOTS: u8 = 32;

    /// Single-bit mask `1u32 << self.0`, or `None` when `self.0 >= 32`.
    #[inline]
    pub const fn bit(self) -> Option<u32> {
        if self.0 < Self::MAX_SLOTS {
            Some(1u32 << self.0)
        } else {
            None
        }
    }
}

/// Linear handle effect performed along one transition edge.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum HandleOp {
    /// Transition neither opens nor consumes a tracked linear handle.
    None,
    /// Transition opens/acquires the linear handle in `slot` (must not already be live).
    Open(HandleSlot),
    /// Transition closes the linear handle in `slot` (must currently be live).
    Close(HandleSlot),
    /// Transition transfers ownership of the linear handle in `slot` out to the caller (must
    /// currently be live; clears the bit before terminal leak checks).
    TransferOut(HandleSlot),
}

/// Target/outcome classification of one [`GraphEdge`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeKind {
    /// Normal request/resume edge moving to waiting state `to`.
    Ask { to: StateId },
    /// Normal successful completion (`Turn::Done`).
    Done,
    /// Normal typed error exit (`Turn::Fail`).
    Fail,
    /// Graceful cancellation cleanup step (`CancelAction::Cleanup`) moving to state `to`.
    CancelCleanup { to: StateId },
    /// Immediate abandonment on external `Stopped` (`CancelAction::Abandon`); live handles are
    /// reclaimed by the driver's handle table.
    Abandon,
}

/// One directed transition edge in a [`MachineGraph`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GraphEdge {
    pub from: StateId,
    pub kind: EdgeKind,
    pub handle_op: HandleOp,
    pub label: &'static str,
}

/// One state node in a [`MachineGraph`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateNode {
    pub id: StateId,
    pub name: &'static str,
    pub loop_state: bool,
    pub initial_handles: u32,
}

/// Reflected state graph of a sans-IO [`crate::Machine`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MachineGraph<'a> {
    pub name: &'static str,
    pub entry: StateId,
    pub grace_max_steps: u32,
    pub states: &'a [StateNode],
    pub edges: &'a [GraphEdge],
}

/// Typed verification failure naming the exact state, slot, mask, or bound violated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GraphError {
    TooManyStates { count: usize, max: usize },
    DuplicateStateId(StateId),
    InvalidEntry(StateId),
    InvalidEdgeSource(StateId),
    InvalidEdgeTarget { from: StateId, to: StateId },
    InvalidHandleSlot { from: StateId, slot: HandleSlot },
    UnreachableState(StateId),
    DeadEnd(StateId),
    UnmarkedCycle(StateId),
    HandleLeakedOnDone { from: StateId, live_mask: u32 },
    HandleLeakedOnFail { from: StateId, live_mask: u32 },
    DoubleClose { from: StateId, slot: HandleSlot },
    DoubleOpen { from: StateId, slot: HandleSlot },
    HandleMaskConflict { state: StateId, a: u32, b: u32 },
    UnboundedCancelCleanup { start: StateId, steps: u32, max_steps: u32 },
    InvalidTerminalState(StateId),
    TransitionFromTerminalState { from: StateId },
    HandleLeakedOnTerminal { state: StateId, live_mask: u32 },
}

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            GraphError::TooManyStates { count, max } => {
                write!(f, "machine graph has {count} states, exceeding cap {max}")
            }
            GraphError::DuplicateStateId(id) => {
                write!(f, "machine graph declares duplicate state id {}", id.0)
            }
            GraphError::InvalidEntry(id) => {
                write!(f, "machine graph entry state {} is not declared", id.0)
            }
            GraphError::InvalidEdgeSource(id) => {
                write!(f, "machine graph edge source state {} is not declared", id.0)
            }
            GraphError::InvalidEdgeTarget { from, to } => {
                write!(f, "edge from state {} targets undeclared state {}", from.0, to.0)
            }
            GraphError::InvalidHandleSlot { from, slot } => {
                write!(
                    f,
                    "edge from state {} names handle slot {} >= {}",
                    from.0,
                    slot.0,
                    HandleSlot::MAX_SLOTS
                )
            }
            GraphError::UnreachableState(id) => {
                write!(f, "state {} is unreachable from entry", id.0)
            }
            GraphError::DeadEnd(id) => {
                write!(f, "reachable state {} has no outgoing edges", id.0)
            }
            GraphError::UnmarkedCycle(id) => {
                write!(
                    f,
                    "state {} lies on an unmarked cycle that cannot reach a terminal or loop_state",
                    id.0
                )
            }
            GraphError::HandleLeakedOnDone { from, live_mask } => {
                write!(f, "Done edge from state {} leaks linear handle mask {live_mask:#x}", from.0)
            }
            GraphError::HandleLeakedOnFail { from, live_mask } => {
                write!(f, "Fail edge from state {} leaks linear handle mask {live_mask:#x}", from.0)
            }
            GraphError::DoubleClose { from, slot } => {
                write!(
                    f,
                    "edge from state {} closes/transfers handle slot {} which is not live",
                    from.0, slot.0
                )
            }
            GraphError::DoubleOpen { from, slot } => {
                write!(
                    f,
                    "edge from state {} opens handle slot {} which is already live",
                    from.0, slot.0
                )
            }
            GraphError::HandleMaskConflict { state, a, b } => {
                write!(
                    f,
                    "state {} reached with conflicting live handle masks {a:#x} vs {b:#x}",
                    state.0
                )
            }
            GraphError::UnboundedCancelCleanup { start, steps, max_steps } => {
                if steps == u32::MAX && max_steps == u32::MAX {
                    return write!(f, "CancelCleanup from state {} can enter a cycle", start.0);
                }
                write!(
                    f,
                    "CancelCleanup from state {} takes {steps} step(s), exceeding grace_max_steps {max_steps}",
                    start.0
                )
            }
            GraphError::InvalidTerminalState(id) => {
                write!(f, "declared terminal state {} is not in machine graph", id.0)
            }
            GraphError::TransitionFromTerminalState { from } => {
                write!(
                    f,
                    "terminal state {} is absorbing and may not have outgoing transitions",
                    from.0
                )
            }
            GraphError::HandleLeakedOnTerminal { state, live_mask } => {
                write!(
                    f,
                    "terminal state {} reached with leaked linear handle mask {live_mask:#x}",
                    state.0
                )
            }
        }
    }
}

/// Planted-bug seam for [`verify_graph_with`] controls (rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GraphPlant {
    /// Planted bug: skip the unmarked-cycle / reachability-to-terminal check.
    SkipCycleCheck,
    /// Planted bug: skip checking `live_mask == 0` on `Done`, `Fail`, and terminal states.
    SkipLeakCheck,
    /// Planted bug: skip checking that `CancelCleanup` chains terminate within `grace_max_steps`.
    SkipCancelBoundCheck,
    /// Planted bug: skip enforcing that `terminal state`s have zero outgoing transitions.
    SkipTerminalCheck,
}

impl Plants for GraphPlant {}

#[inline]
fn find_state_idx(states: &[StateNode], id: StateId) -> Option<usize> {
    states.iter().position(|s| s.id == id)
}

#[inline]
pub(crate) fn apply_handle_op(from: StateId, mask: u32, op: HandleOp) -> Result<u32, GraphError> {
    match op {
        HandleOp::None => Ok(mask),
        HandleOp::Open(slot) => {
            let Some(bit) = slot.bit() else {
                return Err(GraphError::InvalidHandleSlot { from, slot });
            };
            if (mask & bit) != 0 {
                return Err(GraphError::DoubleOpen { from, slot });
            }
            Ok(mask | bit)
        }
        HandleOp::Close(slot) | HandleOp::TransferOut(slot) => {
            let Some(bit) = slot.bit() else {
                return Err(GraphError::InvalidHandleSlot { from, slot });
            };
            if (mask & bit) == 0 {
                return Err(GraphError::DoubleClose { from, slot });
            }
            Ok(mask & !bit)
        }
    }
}

/// Verifies `graph` against all structural, progress, linear-handle, and bounded-cleanup
/// invariants with zero planted bugs.
#[inline]
pub fn verify_graph(graph: &MachineGraph<'_>) -> Result<(), GraphError> {
    verify_graph_with_terminals_planted(graph, &[], NoPlant)
}

/// Verifies `graph` through the [`Planted`] seam for planted-bug controls.
#[inline]
pub fn verify_graph_with<P: Planted<GraphPlant>>(
    graph: &MachineGraph<'_>,
    plant: P,
) -> Result<(), GraphError> {
    verify_graph_with_terminals_planted(graph, &[], plant)
}

/// Verifies `graph` with explicit absorbing `terminal_states` (no transition may leave a terminal
/// state, no non-terminal state may dead-end or trap in an unmarked cycle, and linear handles must
/// be zero on entry into any terminal state).
#[inline]
pub fn verify_graph_with_terminals(
    graph: &MachineGraph<'_>,
    terminal_states: &[StateId],
) -> Result<(), GraphError> {
    verify_graph_with_terminals_planted(graph, terminal_states, NoPlant)
}

/// Verifies `graph` with absorbing `terminal_states` through the [`Planted`] seam.
pub fn verify_graph_with_terminals_planted<P: Planted<GraphPlant>>(
    graph: &MachineGraph<'_>,
    terminal_states: &[StateId],
    plant: P,
) -> Result<(), GraphError> {
    let n = graph.states.len();
    let overflow = GraphError::TooManyStates { count: n, max: MAX_GRAPH_STATES };
    if n > MAX_GRAPH_STATES {
        return Err(overflow);
    }

    // All indices below are positions in this slice, bounded by MAX_GRAPH_STATES.
    let mut states = graph.states.iter();
    while let Some(state) = states.next() {
        if states.as_slice().iter().any(|other| other.id == state.id) {
            return Err(GraphError::DuplicateStateId(state.id));
        }
    }

    let Some(entry_idx) = find_state_idx(graph.states, graph.entry) else {
        return Err(GraphError::InvalidEntry(graph.entry));
    };

    // Validate declared absorbing `terminal state`s.
    let mut is_terminal = [false; MAX_GRAPH_STATES];
    for &tid in terminal_states {
        let Some(idx) = find_state_idx(graph.states, tid) else {
            return Err(GraphError::InvalidTerminalState(tid));
        };
        *is_terminal.get_mut(idx).ok_or(overflow)? = true;
    }

    // Cache the unlabelled relation once. Parallel edges count once for progress
    // and depth, but retain their individual handle effects in pass 3.
    let mut successors = [[0u64; MAX_GRAPH_STATES / 64]; MAX_GRAPH_STATES];
    let mut has_outgoing = is_terminal;
    let mut can_escape = is_terminal;
    for (escape, state) in can_escape.iter_mut().zip(graph.states) {
        *escape |= state.loop_state;
    }
    for edge in graph.edges {
        let Some(u) = find_state_idx(graph.states, edge.from) else {
            return Err(GraphError::InvalidEdgeSource(edge.from));
        };
        if !plant.has(GraphPlant::SkipTerminalCheck) && *is_terminal.get(u).ok_or(overflow)? {
            return Err(GraphError::TransitionFromTerminalState { from: edge.from });
        }
        *has_outgoing.get_mut(u).ok_or(overflow)? = true;
        match edge.kind {
            EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                let Some(v) = find_state_idx(graph.states, to) else {
                    return Err(GraphError::InvalidEdgeTarget { from: edge.from, to });
                };
                let row = successors.get_mut(u).ok_or(overflow)?;
                *row.get_mut(v / 64).ok_or(overflow)? |= 1u64 << (v % 64);
            }
            EdgeKind::Done | EdgeKind::Fail | EdgeKind::Abandon => {
                *can_escape.get_mut(u).ok_or(overflow)? = true;
            }
        }
        match edge.handle_op {
            HandleOp::None => {}
            HandleOp::Open(slot) | HandleOp::Close(slot) | HandleOp::TransferOut(slot) => {
                if slot.bit().is_none() {
                    return Err(GraphError::InvalidHandleSlot { from: edge.from, slot });
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 1: Reachability from `entry` (bounded iterative DFS/BFS worklist).
    // -----------------------------------------------------------------------
    let mut reachable = [false; MAX_GRAPH_STATES];
    let mut worklist: FixedVec<usize, MAX_GRAPH_STATES> = FixedVec::new();
    let worklist_full = |full: crate::Full<usize>| GraphError::TooManyStates {
        count: full.cap.saturating_add(1),
        max: full.cap,
    };
    let adjacent = |u: usize, v: usize| -> Result<bool, GraphError> {
        let row = successors.get(u).ok_or(overflow)?;
        Ok(*row.get(v / 64).ok_or(overflow)? & (1u64 << (v % 64)) != 0)
    };
    *reachable.get_mut(entry_idx).ok_or(overflow)? = true;
    worklist.push(entry_idx).map_err(worklist_full)?;
    while let Some(u) = worklist.pop() {
        for (v, seen) in reachable.iter_mut().take(n).enumerate() {
            if !*seen && adjacent(u, v)? {
                *seen = true;
                worklist.push(v).map_err(worklist_full)?;
            }
        }
    }
    for (state, &seen) in graph.states.iter().zip(&reachable) {
        if !seen {
            return Err(GraphError::UnreachableState(state.id));
        }
    }

    // Pass 2: propagate escape backwards from terminals and explicit loops.
    for (idx, state) in graph.states.iter().enumerate() {
        if !*has_outgoing.get(idx).ok_or(overflow)? {
            return Err(GraphError::DeadEnd(state.id));
        }
        if *can_escape.get(idx).ok_or(overflow)? {
            worklist.push(idx).map_err(worklist_full)?;
        }
    }
    if !plant.has(GraphPlant::SkipCycleCheck) {
        while let Some(v) = worklist.pop() {
            for (u, escape) in can_escape.iter_mut().take(n).enumerate() {
                if !*escape && adjacent(u, v)? {
                    *escape = true;
                    worklist.push(u).map_err(worklist_full)?;
                }
            }
        }
        // Every successor of a trapped state is trapped too. After n hops the
        // deterministic first-successor walk must be on a cycle.
        if let Some(mut cur) = can_escape.iter().take(n).position(|&escape| !escape) {
            for _ in 0..n {
                let mut next = 0;
                while next < n && !adjacent(cur, next)? {
                    next = next.strict_add(1);
                }
                if next == n {
                    return Err(GraphError::DeadEnd(graph.states.get(cur).ok_or(overflow)?.id));
                }
                cur = next;
            }
            return Err(GraphError::UnmarkedCycle(graph.states.get(cur).ok_or(overflow)?.id));
        }
    }

    // -----------------------------------------------------------------------
    // Pass 3: Forward path-sensitive handle-bitmask check (bounded worklist).
    // Each state acquires at most one canonical `u32` live-handle bitmask;
    // conflicting merges fail immediately, so the worklist pops <= `n` times.
    // -----------------------------------------------------------------------
    let mut known_mask: [Option<u32>; MAX_GRAPH_STATES] = [None; MAX_GRAPH_STATES];
    worklist.clear();
    let entry = graph.states.get(entry_idx).ok_or(GraphError::InvalidEntry(graph.entry))?;
    *known_mask.get_mut(entry_idx).ok_or(overflow)? = Some(entry.initial_handles);
    worklist.push(entry_idx).map_err(worklist_full)?;
    while let Some(u) = worklist.pop() {
        let u_id = graph.states.get(u).ok_or(overflow)?.id;
        let Some(mask) = *known_mask.get(u).ok_or(overflow)? else {
            return Err(GraphError::UnreachableState(u_id));
        };
        if !plant.has(GraphPlant::SkipLeakCheck) && *is_terminal.get(u).ok_or(overflow)? && mask != 0 {
            return Err(GraphError::HandleLeakedOnTerminal { state: u_id, live_mask: mask });
        }
        for edge in graph.edges {
            if edge.from != u_id {
                continue;
            }
            let next_mask = apply_handle_op(u_id, mask, edge.handle_op)?;
            match edge.kind {
                EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                    let Some(v) = find_state_idx(graph.states, to) else {
                        return Err(GraphError::InvalidEdgeTarget { from: u_id, to });
                    };
                    let slot = known_mask.get_mut(v).ok_or(overflow)?;
                    match *slot {
                        None => {
                            *slot = Some(next_mask);
                            worklist.push(v).map_err(worklist_full)?;
                        }
                        Some(prev) => {
                            if prev != next_mask {
                                return Err(GraphError::HandleMaskConflict {
                                    state: to,
                                    a: prev,
                                    b: next_mask,
                                });
                            }
                        }
                    }
                }
                EdgeKind::Done => {
                    if !plant.has(GraphPlant::SkipLeakCheck) && next_mask != 0 {
                        return Err(GraphError::HandleLeakedOnDone {
                            from: u_id,
                            live_mask: next_mask,
                        });
                    }
                }
                EdgeKind::Fail => {
                    if !plant.has(GraphPlant::SkipLeakCheck) && next_mask != 0 {
                        return Err(GraphError::HandleLeakedOnFail {
                            from: u_id,
                            live_mask: next_mask,
                        });
                    }
                }
                EdgeKind::Abandon => {
                    // Abandoning with non-zero live handles is permitted: the handler's
                    // `HandleTable` reclaims task-owned handles on external `Stopped`.
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Pass 4: Bounded `CancelCleanup` chain termination check.
    // Peel sinks in reverse topological order. A state left with successors
    // can reach a cycle, independently of the numeric grace bound. Each peeled
    // state has exact longest depth at most n - 1, including ordinary Ask
    // continuations after the cancellation request.
    if !plant.has(GraphPlant::SkipCancelBoundCheck) {
        let mut remaining = [0u32; MAX_GRAPH_STATES];
        let mut depth = [0u32; MAX_GRAPH_STATES];
        for (u, (count, row)) in remaining.iter_mut().zip(&successors).take(n).enumerate() {
            *count = row.iter().map(|word| word.count_ones()).sum();
            if *count == 0 {
                worklist.push(u).map_err(worklist_full)?;
            }
        }
        while let Some(v) = worklist.pop() {
            let next_depth = depth.get(v).ok_or(overflow)?.checked_add(1).ok_or(overflow)?;
            for (u, (count, longest)) in remaining.iter_mut().zip(&mut depth).take(n).enumerate() {
                if adjacent(u, v)? {
                    *longest = (*longest).max(next_depth);
                    *count = count.checked_sub(1).ok_or(overflow)?;
                    if *count == 0 {
                        worklist.push(u).map_err(worklist_full)?;
                    }
                }
            }
        }
        for edge in graph.edges {
            if let EdgeKind::CancelCleanup { to } = edge.kind {
                let Some(v) = find_state_idx(graph.states, to) else {
                    return Err(GraphError::InvalidEdgeTarget { from: edge.from, to });
                };
                let max_steps = graph.grace_max_steps;
                let cyclic = *remaining.get(v).ok_or(overflow)? != 0;
                let steps = depth.get(v).ok_or(overflow)?.checked_add(1).ok_or(overflow)?;
                if cyclic || steps > max_steps {
                    let steps = if cyclic {
                        max_steps.saturating_add(1)
                    } else {
                        steps
                    };
                    return Err(GraphError::UnboundedCancelCleanup { start: edge.from, steps, max_steps });
                }
            }
        }
    }

    Ok(())
}

fn write_lean_ident(out: &mut impl fmt::Write, raw: &str) -> fmt::Result {
    if raw.is_empty() {
        return out.write_str("unnamed");
    }
    for (idx, ch) in raw.chars().enumerate() {
        let valid = ch.is_ascii_alphanumeric() || ch == '_';
        if idx == 0 && ch.is_ascii_digit() {
            out.write_char('_')?;
        }
        if valid {
            out.write_char(ch)?;
        } else {
            out.write_char('_')?;
        }
    }
    Ok(())
}

// Sanitization alone can alias two states or a generated terminal. The
// verified numeric ID also keeps Lean keywords out of constructor names.
fn write_lean_state(out: &mut impl fmt::Write, state: &StateNode) -> fmt::Result {
    write_lean_ident(out, state.name)?;
    write!(out, "_{}", state.id.0)
}

fn write_next_mask(out: &mut impl fmt::Write, op: HandleOp) -> fmt::Result {
    match op {
        HandleOp::None => write!(out, "m"),
        HandleOp::Open(slot) => write!(out, "(m ||| (1 <<< {}))", slot.0),
        HandleOp::Close(slot) | HandleOp::TransferOut(slot) => {
            write!(out, "(m - (1 <<< {}))", slot.0)
        }
    }
}

/// A rejected graph is distinct from a failure writing a verified system.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmitLeanError {
    InvalidGraph(GraphError),
    Write(fmt::Error),
}

/// Emits a Lean 4 transition system (`namespace`, `inductive State`, `inductive Step`,
/// `def legalTerminal`, and `theorem verified_machine_no_leak`) for formal refinement proofs.
pub fn emit_lean(graph: &MachineGraph<'_>, out: &mut impl fmt::Write) -> Result<(), EmitLeanError> {
    // Terminal constructors assume a zero mask. Never emit a system that
    // silently drops violating transitions from an invalid machine.
    verify_graph(graph).map_err(EmitLeanError::InvalidGraph)?;
    write_verified_lean(graph, out).map_err(EmitLeanError::Write)
}

fn write_verified_lean(graph: &MachineGraph<'_>, out: &mut impl fmt::Write) -> fmt::Result {
    let state_for = |id: StateId| graph.states.iter().find(|s| s.id == id).ok_or(fmt::Error);
    let entry = state_for(graph.entry)?;

    writeln!(out, "-- Generated by blaze-machine::graph::emit_lean")?;
    write!(out, "-- Machine: ")?;
    write_lean_ident(out, graph.name)?;
    write!(out, " (entry: ")?;
    write_lean_state(out, entry)?;
    writeln!(out, ", grace_max_steps: {})", graph.grace_max_steps)?;

    // Avoid keywords and the anonymous "_" namespace after sanitization.
    let prefix = match graph.name.as_bytes().first() {
        Some(first) if first.is_ascii_uppercase() && !matches!(graph.name, "Type" | "Prop" | "Sort") => "",
        Some(_) | None => "Machine_",
    };
    write!(out, "namespace {prefix}")?;
    write_lean_ident(out, graph.name)?;
    writeln!(out)?;
    writeln!(out)?;

    writeln!(out, "inductive State where")?;
    for state in graph.states {
        write!(out, "  | ")?;
        write_lean_state(out, state)?;
        writeln!(out)?;
    }
    writeln!(out, "  | terminalDone")?;
    writeln!(out, "  | terminalFail")?;
    writeln!(out, "  | terminalAbandoned")?;
    writeln!(out, "  deriving DecidableEq, Repr")?;
    writeln!(out)?;

    writeln!(out, "inductive Step : State -> Nat -> State -> Nat -> Prop where")?;
    for (idx, edge) in graph.edges.iter().enumerate() {
        let from = state_for(edge.from)?;
        write!(out, "  | step_{idx}_")?;
        write_lean_ident(out, edge.label)?;
        write!(out, " (m : Nat)")?;

        match edge.handle_op {
            HandleOp::None => {}
            HandleOp::Open(slot) => {
                write!(out, " (hopen : (m &&& (1 <<< {})) = 0)", slot.0)?;
            }
            HandleOp::Close(slot) | HandleOp::TransferOut(slot) => {
                write!(out, " (hclose : (m &&& (1 <<< {})) != 0)", slot.0)?;
            }
        }

        match edge.kind {
            EdgeKind::Ask { to } | EdgeKind::CancelCleanup { to } => {
                let target = state_for(to)?;
                write!(out, " : Step .")?;
                write_lean_state(out, from)?;
                write!(out, " m .")?;
                write_lean_state(out, target)?;
                write!(out, " ")?;
                write_next_mask(out, edge.handle_op)?;
                writeln!(out)?;
            }
            EdgeKind::Done => {
                write!(out, " (hzero : ")?;
                write_next_mask(out, edge.handle_op)?;
                write!(out, " = 0) : Step .")?;
                write_lean_state(out, from)?;
                writeln!(out, " m .terminalDone 0")?;
            }
            EdgeKind::Fail => {
                write!(out, " (hzero : ")?;
                write_next_mask(out, edge.handle_op)?;
                write!(out, " = 0) : Step .")?;
                write_lean_state(out, from)?;
                writeln!(out, " m .terminalFail 0")?;
            }
            EdgeKind::Abandon => {
                write!(out, " : Step .")?;
                write_lean_state(out, from)?;
                writeln!(out, " m .terminalAbandoned 0")?;
            }
        }
    }
    writeln!(out)?;

    writeln!(out, "def legalTerminal (s : State) (m : Nat) : Prop :=")?;
    writeln!(out, "  match s with")?;
    writeln!(out, "  | .terminalDone => m = 0")?;
    writeln!(out, "  | .terminalFail => m = 0")?;
    writeln!(out, "  | .terminalAbandoned => True")?;
    for state in graph.states {
        write!(out, "  | .")?;
        write_lean_state(out, state)?;
        writeln!(out, " => True")?;
    }
    writeln!(out)?;

    writeln!(out, "theorem verified_machine_no_leak")?;
    writeln!(out, "    (s s' : State) (m m' : Nat) (h : Step s m s' m') :")?;
    writeln!(out, "    legalTerminal s' m' := by")?;
    writeln!(out, "  cases h <;> simp [legalTerminal]")?;
    writeln!(out)?;

    write!(out, "end {prefix}")?;
    write_lean_ident(out, graph.name)?;
    writeln!(out)?;

    Ok(())
}
