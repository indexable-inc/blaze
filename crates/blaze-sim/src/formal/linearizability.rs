//! Bounded-backtrack Wing-Gong linearizability oracle.
//!
//! Verifies whether a recorded concurrent execution history (`Invoke` / `Return` events) is
//! linearizable with respect to any sequential specification ([`SequentialSpec`]) (Herlihy & Wing,
//! 1990; Wing & Gong, 1993; Lowe, 2017):
//!
//! - Supports both completed operations and in-flight (pending) operations without a `Return`
//!   (a pending operation may legally take effect once after its invocation or never take effect).
//! - Uses an explicit iterative backtracking stack (zero recursion) with `(linearized_mask, state)`
//!   memoization and explicit step/state bounds (`bounded-progress`).
//! - Returns either a [`LinearizableProof`] carrying an explicit witness linearization order of
//!   [`OpId`]s (independently auditable via [`verify_linearization_proof`]), OR a
//!   [`NonLinearizableWitness`] delta-minimized to the smallest violating sub-history.
//! - Zero stored allocators (`CompactVec` + `Alloc` + `DropWith`), zero `core::fmt`,
//!   zero `as` casts, `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`.

#![blaze::sans_io]

use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};

pub use super::ThreadId;

/// Maximum number of distinct operations in one history (`u128` bitmask).
pub const MAX_OPS: usize = 128;

/// Unique identifier of one concurrent operation invocation/return pair.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct OpId(pub u32);

/// One recorded event in a concurrent execution history.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum HistoryEvent<Arg, Ret> {
    /// `thread` invoked operation `op_id` with argument `arg`.
    Invoke { op_id: OpId, thread: ThreadId, arg: Arg },
    /// Operation `op_id` completed and returned `result`.
    Return { op_id: OpId, result: Ret },
}

/// Pure sequential specification of a concurrent object (register, stack, queue, counter, map).
pub trait SequentialSpec {
    /// Deterministic sequential state of the object.
    type State: Clone + Eq;
    /// Operation input argument.
    type Arg: Copy + Eq;
    /// Operation return value.
    type Ret: Copy + Eq;

    /// Initial sequential state before any operations execute.
    fn initial_state(&self) -> Self::State;

    /// Executes `arg` sequentially from `state`, returning `Some((next_state, expected_ret))`
    /// when valid or `None` if `arg` is disallowed in `state`.
    fn apply(&self, state: &Self::State, arg: Self::Arg) -> Option<(Self::State, Self::Ret)>;

    /// Compares the specification's `expected` return value with the `observed` return value.
    fn matches(&self, expected: &Self::Ret, observed: &Self::Ret) -> bool {
        expected == observed
    }
}

/// Explicit search bounds and options for [`check_linearizability`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LinearizabilityConfig {
    /// Maximum backtracking transitions expanded during the primary search.
    pub max_steps: u64,
    /// Maximum `(linearized_set, state)` pairs retained in the memoization table.
    pub max_visited: usize,
    /// When `true`, shrinks a non-linearizable history to a minimal violating subset of operations.
    pub minimize_witness: bool,
    /// Step budget per delta-minimization probe.
    pub minimize_steps_per_probe: u64,
}

impl LinearizabilityConfig {
    /// Sensible bounded defaults (`200_000` steps, `65_536` memoized states, witness minimization on).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new() -> LinearizabilityConfig {
        LinearizabilityConfig {
            max_steps: 200_000,
            max_visited: 65_536,
            minimize_witness: true,
            minimize_steps_per_probe: 50_000,
        }
    }
}

impl Default for LinearizabilityConfig {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    fn default() -> LinearizabilityConfig {
        LinearizabilityConfig::new()
    }
}

/// Structural error in an input concurrent history.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HistoryError {
    /// Two `Invoke` events reused the same [`OpId`].
    DuplicateInvoke { op_id: OpId },
    /// A `Return` event had no preceding `Invoke` with the same [`OpId`].
    ReturnWithoutInvoke { op_id: OpId },
    /// Two `Return` events matched the same [`OpId`].
    DuplicateReturn { op_id: OpId },
    /// A thread invoked `new_op` while `active_op` was still pending on the same thread.
    ThreadBusy { thread: ThreadId, active_op: OpId, new_op: OpId },
    /// The history contained more than [`MAX_OPS`] distinct operations.
    TooManyOps { count: usize, max: usize },
    /// Underlying explicit allocator refused growth.
    AllocFailure,
}

/// Error returned by [`verify_linearization_proof`] when a candidate order is invalid.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProofCheckError {
    /// Underlying history itself was malformed.
    InvalidHistory(HistoryError),
    /// Candidate order referenced an `OpId` not present in the history.
    UnknownOp { op_id: OpId },
    /// Candidate order listed the same `OpId` twice.
    DuplicateOp { op_id: OpId },
    /// A completed operation from the history was omitted from the candidate order.
    MissingCompletedOp { op_id: OpId },
    /// Candidate order violated real-time precedence (`earlier` returned before `later` invoked).
    RealTimeOrderViolated { earlier: OpId, later: OpId },
    /// Specification rejected `op_id` in the sequential state reached before it.
    SpecRejected { op_id: OpId },
    /// Observed return value of `op_id` did not match the specification's return value.
    ReturnMismatch { op_id: OpId },
}

/// Witness proof that a concurrent history is linearizable against a [`SequentialSpec`].
#[blaze::linear]
pub struct LinearizableProof {
    /// Explicit linearization order of [`OpId`]s satisfying both real-time order and the spec.
    pub order: CompactVec<OpId>,
    /// Number of Wing-Gong search steps taken to find this witness.
    pub steps: u64,
}

impl DropWith<Alloc<'_>> for LinearizableProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.order.drop_with(alloc);
    }
}

/// Minimal violating sub-history proving non-linearizability.
#[blaze::linear]
pub struct NonLinearizableWitness {
    /// Subset of [`OpId`]s (in invocation order) that already has no valid linearization.
    pub minimal_ops: CompactVec<OpId>,
    /// Total Wing-Gong search steps across the proof and any minimization probes.
    pub steps: u64,
}

impl DropWith<Alloc<'_>> for NonLinearizableWitness {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.minimal_ops.drop_with(alloc);
    }
}

/// Outcome of [`check_linearizability`].
#[blaze::linear]
pub enum LinearizabilityOutcome {
    /// The history is linearizable, with an explicit witness order.
    Linearizable(LinearizableProof),
    /// The history is NOT linearizable, with a minimal violating sub-history.
    NonLinearizable(NonLinearizableWitness),
    /// Search or requested minimization exhausted its step budget or counter.
    BoundExceeded { steps: u64 },
}

impl DropWith<Alloc<'_>> for LinearizabilityOutcome {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            LinearizabilityOutcome::Linearizable(proof) => proof.drop_with(alloc),
            LinearizabilityOutcome::NonLinearizable(witness) => witness.drop_with(alloc),
            LinearizabilityOutcome::BoundExceeded { .. } => {}
        }
    }
}

/// Compact 128-operation bitset.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct OpMask(u128);

impl OpMask {
    const EMPTY: OpMask = OpMask(0);

    #[inline]
    fn bit(index: usize) -> OpMask {
        OpMask(1u128 << index)
    }

    #[inline]
    fn insert(&mut self, index: usize) {
        self.0 |= OpMask::bit(index).0;
    }

    #[inline]
    fn remove(&mut self, index: usize) {
        self.0 &= !OpMask::bit(index).0;
    }

    #[inline]
    fn contains(self, index: usize) -> bool {
        (self.0 & OpMask::bit(index).0) != 0
    }

    #[inline]
    const fn intersect(self, other: OpMask) -> OpMask {
        OpMask(self.0 & other.0)
    }

    #[inline]
    const fn contains_all(self, subset: OpMask) -> bool {
        (self.0 & subset.0) == subset.0
    }

    #[inline]
    const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Clone, Copy)]
struct OpRecord<Arg, Ret> {
    op_id: OpId,
    thread: ThreadId,
    arg: Arg,
    invoke_pos: usize,
    return_pos: Option<usize>,
    ret: Option<Ret>,
}

struct SearchFrame<State> {
    state: State,
    linearized: OpMask,
    min_ret: usize,
    next_idx: usize,
    chosen_op: Option<OpId>,
}

#[blaze::linear]
enum SolveResult {
    Found { order: CompactVec<OpId>, steps: u64 },
    Unsat { steps: u64 },
    BudgetExceeded { steps: u64 },
}

fn parse_history<Arg: Copy, Ret: Copy>(
    history: &[HistoryEvent<Arg, Ret>],
) -> Result<(CompactVec<OpRecord<Arg, Ret>>, OpMask), HistoryError> using alloc: Alloc<'_> {
    let mut ops = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<OpRecord<Arg, Ret>>| v.drop_with(alloc),
    );
    let mut completed = OpMask::EMPTY;

    for (pos, &event) in history.iter().enumerate() {
        match event {
            HistoryEvent::Invoke { op_id, thread, arg } => {
                for existing in ops.as_slice() {
                    if existing.op_id == op_id {
                        return Err(HistoryError::DuplicateInvoke { op_id });
                    }
                    if existing.thread == thread && existing.return_pos.is_none() {
                        return Err(HistoryError::ThreadBusy {
                            thread,
                            active_op: existing.op_id,
                            new_op: op_id,
                        });
                    }
                }
                if ops.len() >= MAX_OPS {
                    return Err(HistoryError::TooManyOps { count: ops.len() + 1, max: MAX_OPS });
                }
                ops.try_push(
                    OpRecord {
                        op_id,
                        thread,
                        arg,
                        invoke_pos: pos,
                        return_pos: None,
                        ret: None,
                    },
                )
                .map_err(|_| HistoryError::AllocFailure)?;
            }
            HistoryEvent::Return { op_id, result } => {
                let Some((idx, op)) = ops.as_mut_slice().iter_mut().enumerate()
                    .find(|(_, op)| op.op_id == op_id)
                else {
                    return Err(HistoryError::ReturnWithoutInvoke { op_id });
                };
                if op.return_pos.is_some() {
                    return Err(HistoryError::DuplicateReturn { op_id });
                }
                op.return_pos = Some(pos);
                op.ret = Some(result);
                completed.insert(idx);
            }
        }
    }

    Ok((LinearGuard::dismiss(ops), completed))
}

fn compute_min_unlinearized_return<Arg, Ret>(
    ops: &[OpRecord<Arg, Ret>],
    active: OpMask,
    linearized: OpMask,
) -> usize {
    let mut min_ret = usize::MAX;
    for (i, op) in ops.iter().enumerate() {
        if active.contains(i) && !linearized.contains(i) {
            if let Some(rpos) = op.return_pos {
                if rpos < min_ret {
                    min_ret = rpos;
                }
            }
        }
    }
    min_ret
}

fn solve_wing_gong<S: SequentialSpec>(
    spec: &S,
    ops: &[OpRecord<S::Arg, S::Ret>],
    active: OpMask,
    completed: OpMask,
    max_steps: u64,
    max_visited: usize,
) -> Result<SolveResult, HistoryError> using alloc: Alloc<'_> {
    let target_completed = active.intersect(completed);
    if target_completed.is_empty() {
        return Ok(SolveResult::Found { order: CompactVec::new(), steps: 0 });
    }

    let mut stack = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<SearchFrame<S::State>>| v.drop_with(alloc),
    );
    let mut visited = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<(OpMask, S::State)>| v.drop_with(alloc),
    );

    let init_state = spec.initial_state();
    let init_min_ret = compute_min_unlinearized_return(ops, active, OpMask::EMPTY);
    stack
        .try_push(
            SearchFrame {
                state: init_state,
                linearized: OpMask::EMPTY,
                min_ret: init_min_ret,
                next_idx: 0,
                chosen_op: None,
            },
        )
        .map_err(|_| HistoryError::AllocFailure)?;

    let mut steps = 0u64;

    while let Some(frame) = stack.as_mut_slice().last_mut() {
        let linearized = frame.linearized;
        let min_ret = frame.min_ret;
        let mut pushed_child = false;
        for (cur_idx, op) in ops.iter().enumerate().skip(frame.next_idx) {
            if !active.contains(cur_idx) || linearized.contains(cur_idx) {
                continue;
            }
            // Wing-Gong minimality: `op` has no unlinearized real-time predecessor iff its
            // invocation precedes the earliest return among all unlinearized completed ops.
            if op.invoke_pos >= min_ret {
                continue;
            }

            if steps >= max_steps {
                return Ok(SolveResult::BudgetExceeded { steps });
            }
            steps += 1;

            let Some((next_state, expected_ret)) = spec.apply(&frame.state, op.arg) else {
                continue;
            };
            if let Some(observed_ret) = op.ret {
                if !spec.matches(&expected_ret, &observed_ret) {
                    continue;
                }
            }

            let mut next_linearized = linearized;
            next_linearized.insert(cur_idx);

            if next_linearized.contains_all(target_completed) {
                // Reconstruct witness linearization order from the explicit stack.
                let mut order = LinearGuard::new(
                    CompactVec::try_with_capacity(stack.len())
                        .map_err(|_| HistoryError::AllocFailure)?,
                    move |v: CompactVec<OpId>| v.drop_with(alloc),
                );
                for ancestor in stack.as_slice() {
                    if let Some(id) = ancestor.chosen_op {
                        order.try_push(id).map_err(|_| HistoryError::AllocFailure)?;
                    }
                }
                order
                    .try_push(op.op_id)
                    .map_err(|_| HistoryError::AllocFailure)?;
                // Keep the order guarded while user-defined state destructors run.
                drop(next_state);
                drop(visited);
                drop(stack);
                return Ok(SolveResult::Found { order: LinearGuard::dismiss(order), steps });
            }

            // Memoize `(next_linearized, next_state)` to collapse redundant diamonds.
            if visited.as_slice().iter().any(|entry| {
                entry.0 == next_linearized && entry.1 == next_state
            }) {
                continue;
            }
            if visited.len() < max_visited {
                visited
                    .try_push((next_linearized, next_state.clone()))
                    .map_err(|_| HistoryError::AllocFailure)?;
            }

            let next_min_ret = compute_min_unlinearized_return(ops, active, next_linearized);
            frame.next_idx = cur_idx + 1;
            stack
                .try_push(
                    SearchFrame {
                        state: next_state,
                        linearized: next_linearized,
                        min_ret: next_min_ret,
                        next_idx: 0,
                        chosen_op: Some(op.op_id),
                    },
                )
                .map_err(|_| HistoryError::AllocFailure)?;
            pushed_child = true;
            break;
        }

        if !pushed_child {
            let _ = stack.pop();
        }
    }

    Ok(SolveResult::Unsat { steps })
}

/// Checks whether `history` is linearizable with respect to `spec` within `config`.
pub fn check_linearizability<S: SequentialSpec>(
    spec: &S,
    history: &[HistoryEvent<S::Arg, S::Ret>],
    config: LinearizabilityConfig,
) -> Result<LinearizabilityOutcome, HistoryError> using alloc: Alloc<'_> {
    let (ops_raw, completed) = parse_history(history)?;
    let ops = LinearGuard::new(
        ops_raw,
        move |v: CompactVec<OpRecord<S::Arg, S::Ret>>| v.drop_with(alloc),
    );

    let mut all_active = OpMask::EMPTY;
    let mut i = 0usize;
    while i < ops.len() {
        all_active.insert(i);
        i += 1;
    }

    match solve_wing_gong(
        spec,
        ops.as_slice(),
        all_active,
        completed,
        config.max_steps,
        config.max_visited,
    )? {
        SolveResult::Found { order, steps } => {
            Ok(LinearizabilityOutcome::Linearizable(LinearizableProof { order, steps }))
        }
        SolveResult::BudgetExceeded { steps } => {
            Ok(LinearizabilityOutcome::BoundExceeded { steps })
        }
        SolveResult::Unsat { mut steps } => {
            let mut minimal = all_active;
            if config.minimize_witness {
                // Deleting a later operation can make an earlier one removable.
                // Restart after each deletion to establish single-deletion minimality.
                let mut cand = 0usize;
                while cand < ops.len() {
                    if minimal.contains(cand) {
                        let mut trial = minimal;
                        trial.remove(cand);
                        if !trial.intersect(completed).is_empty() {
                            let (probe_steps, removed) = match solve_wing_gong(
                                spec,
                                ops.as_slice(),
                                trial,
                                completed,
                                config.minimize_steps_per_probe,
                                config.max_visited,
                            )? {
                                SolveResult::Unsat { steps } => (steps, true),
                                SolveResult::Found { order, steps } => {
                                    order.drop_with(alloc);
                                    (steps, false)
                                }
                                SolveResult::BudgetExceeded { steps: probe_steps } => {
                                    return Ok(LinearizabilityOutcome::BoundExceeded {
                                        steps: steps.saturating_add(probe_steps),
                                    });
                                }
                            };
                            let Some(total) = steps.checked_add(probe_steps) else {
                                return Ok(LinearizabilityOutcome::BoundExceeded { steps: u64::MAX });
                            };
                            steps = total;
                            if removed {
                                minimal = trial;
                                cand = 0;
                                continue;
                            }
                        }
                    }
                    cand += 1;
                }
            }

            let mut minimal_ops = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<OpId>| v.drop_with(alloc),
            );
            for (k, op) in ops.as_slice().iter().enumerate() {
                if minimal.contains(k) {
                    minimal_ops
                        .try_push(op.op_id)
                        .map_err(|_| HistoryError::AllocFailure)?;
                }
            }

            Ok(LinearizabilityOutcome::NonLinearizable(NonLinearizableWitness {
                minimal_ops: LinearGuard::dismiss(minimal_ops),
                steps,
            }))
        }
    }
}

/// Independently audits a witness linearization `order` against `history` and `spec` in `O(N^2)`
/// worst-case time (zero search), proving every completed op is present, real-time precedence is
/// preserved, and every step matches `spec`.
pub fn verify_linearization_proof<S: SequentialSpec>(
    spec: &S,
    history: &[HistoryEvent<S::Arg, S::Ret>],
    order: &[OpId],
) -> Result<(), ProofCheckError> using alloc: Alloc<'_> {
    let (ops_raw, completed) =
        parse_history(history).map_err(ProofCheckError::InvalidHistory)?;
    let ops = LinearGuard::new(
        ops_raw,
        move |v: CompactVec<OpRecord<S::Arg, S::Ret>>| v.drop_with(alloc),
    );

    let mut seen = OpMask::EMPTY;
    let mut state = spec.initial_state();
    let mut order_pos = [usize::MAX; MAX_OPS];

    for (step, &op_id) in order.iter().enumerate() {
        let Some((idx, (op, position))) = ops.as_slice().iter()
            .zip(order_pos.iter_mut())
            .enumerate()
            .find(|(_, (op, _))| op.op_id == op_id)
        else {
            return Err(ProofCheckError::UnknownOp { op_id });
        };
        if seen.contains(idx) {
            return Err(ProofCheckError::DuplicateOp { op_id });
        }
        seen.insert(idx);
        *position = step;
        let Some((next_state, expected_ret)) = spec.apply(&state, op.arg) else {
            return Err(ProofCheckError::SpecRejected { op_id });
        };
        if let Some(observed_ret) = op.ret {
            if !spec.matches(&expected_ret, &observed_ret) {
                return Err(ProofCheckError::ReturnMismatch { op_id });
            }
        }
        state = next_state;
    }

    // Verify all completed operations were linearized.
    for (i, op) in ops.as_slice().iter().enumerate() {
        if completed.contains(i) && !seen.contains(i) {
            return Err(ProofCheckError::MissingCompletedOp { op_id: op.op_id });
        }
    }

    // A completed operation must precede every later invocation included in the proof.
    for (a, &pos_a) in ops.as_slice().iter().zip(order_pos.iter()) {
        if let Some(ret_a) = a.return_pos {
            for (i, (b, &pos_b)) in ops.as_slice().iter().zip(order_pos.iter()).enumerate() {
                if seen.contains(i) && ret_a < b.invoke_pos && pos_a >= pos_b {
                    return Err(ProofCheckError::RealTimeOrderViolated {
                        earlier: a.op_id,
                        later: b.op_id,
                    });
                }
            }
        }
    }

    Ok(())
}
