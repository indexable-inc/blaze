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
//! - Zero stored allocators (`UnmanagedVec` + `BrandedAlloc` + `DropWith`), zero `core::fmt`,
//!   zero `as` casts, `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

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
pub struct LinearizableProof<'id> {
    /// Explicit linearization order of [`OpId`]s satisfying both real-time order and the spec.
    pub order: UnmanagedVec<'id, OpId>,
    /// Number of Wing-Gong search steps taken to find this witness.
    pub steps: u64,
}

impl<'id> LinearizableProof<'id> {
    /// Releases the witness order buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.order.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LinearizableProof<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Minimal violating sub-history proving non-linearizability.
#[blaze::linear]
pub struct NonLinearizableWitness<'id> {
    /// Subset of [`OpId`]s (in invocation order) that already has no valid linearization.
    pub minimal_ops: UnmanagedVec<'id, OpId>,
    /// Total Wing-Gong search steps across the proof and any minimization probes.
    pub steps: u64,
}

impl<'id> NonLinearizableWitness<'id> {
    /// Releases the minimal violating operation list back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.minimal_ops.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NonLinearizableWitness<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Outcome of [`check_linearizability`].
#[blaze::linear]
pub enum LinearizabilityOutcome<'id> {
    /// The history is linearizable, with an explicit witness order.
    Linearizable(LinearizableProof<'id>),
    /// The history is NOT linearizable, with a minimal violating sub-history.
    NonLinearizable(NonLinearizableWitness<'id>),
    /// Search reached [`LinearizabilityConfig::max_steps`] before deciding.
    BoundExceeded { steps: u64 },
}

impl<'id> LinearizabilityOutcome<'id> {
    /// Releases any owned witness buffer back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            LinearizabilityOutcome::Linearizable(proof) => proof.free(alloc),
            LinearizabilityOutcome::NonLinearizable(witness) => witness.free(alloc),
            LinearizabilityOutcome::BoundExceeded { .. } => {}
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for LinearizabilityOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Compact 128-operation bitset.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct OpMask(u128);

impl OpMask {
    const EMPTY: OpMask = OpMask(0);

    #[inline]
    fn bit(index: usize) -> OpMask {
        let shift = u32::try_from(index).unwrap_or(0);
        OpMask(1u128 << shift)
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
    chosen_op: Option<usize>,
}

enum SolveResult<'id> {
    Found { order: UnmanagedVec<'id, OpId>, steps: u64 },
    Unsat { steps: u64 },
    BudgetExceeded { steps: u64 },
}

fn parse_history<'id, Arg: Copy, Ret: Copy, A: Allocator>(
    history: &[HistoryEvent<Arg, Ret>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(UnmanagedVec<'id, OpRecord<Arg, Ret>>, OpMask), HistoryError> {
    let mut ops = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, OpRecord<Arg, Ret>>| v.free(alloc),
    );
    let mut completed = OpMask::EMPTY;

    let mut pos = 0usize;
    while pos < history.len() {
        match history[pos] {
            HistoryEvent::Invoke { op_id, thread, arg } => {
                let mut i = 0usize;
                while i < ops.len() {
                    let existing = ops.as_slice()[i];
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
                    i += 1;
                }
                if ops.len() >= MAX_OPS {
                    return Err(HistoryError::TooManyOps { count: ops.len() + 1, max: MAX_OPS });
                }
                ops.try_push(
                    alloc,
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
                let mut found: Option<usize> = None;
                let mut i = 0usize;
                while i < ops.len() {
                    if ops.as_slice()[i].op_id == op_id {
                        found = Some(i);
                        break;
                    }
                    i += 1;
                }
                let Some(idx) = found else {
                    return Err(HistoryError::ReturnWithoutInvoke { op_id });
                };
                if ops.as_slice()[idx].return_pos.is_some() {
                    return Err(HistoryError::DuplicateReturn { op_id });
                }
                ops.as_mut_slice()[idx].return_pos = Some(pos);
                ops.as_mut_slice()[idx].ret = Some(result);
                completed.insert(idx);
            }
        }
        pos += 1;
    }

    Ok((LinearGuard::dismiss(ops), completed))
}

fn compute_min_unlinearized_return<Arg, Ret>(
    ops: &[OpRecord<Arg, Ret>],
    active: OpMask,
    linearized: OpMask,
) -> usize {
    let mut min_ret = usize::MAX;
    let mut i = 0usize;
    while i < ops.len() {
        if active.contains(i) && !linearized.contains(i) {
            if let Some(rpos) = ops[i].return_pos {
                if rpos < min_ret {
                    min_ret = rpos;
                }
            }
        }
        i += 1;
    }
    min_ret
}

fn solve_wing_gong<'id, S: SequentialSpec, A: Allocator>(
    spec: &S,
    ops: &[OpRecord<S::Arg, S::Ret>],
    active: OpMask,
    completed: OpMask,
    max_steps: u64,
    max_visited: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SolveResult<'id>, HistoryError> {
    let target_completed = active.intersect(completed);
    if target_completed.is_empty() {
        return Ok(SolveResult::Found { order: UnmanagedVec::new(), steps: 0 });
    }

    let mut stack = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, SearchFrame<S::State>>| v.free(alloc),
    );
    let mut visited = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, (OpMask, S::State)>| v.free(alloc),
    );

    let init_state = spec.initial_state();
    let init_min_ret = compute_min_unlinearized_return(ops, active, OpMask::EMPTY);
    stack
        .try_push(
            alloc,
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

    while !stack.is_empty() {
        let top = stack.len() - 1;
        let linearized = stack.as_slice()[top].linearized;
        let min_ret = stack.as_slice()[top].min_ret;
        let mut idx = stack.as_slice()[top].next_idx;

        let mut pushed_child = false;
        while idx < ops.len() {
            let cur_idx = idx;
            idx += 1;
            if !active.contains(cur_idx) || linearized.contains(cur_idx) {
                continue;
            }
            let op = ops[cur_idx];
            // Wing-Gong minimality: `op` has no unlinearized real-time predecessor iff its
            // invocation precedes the earliest return among all unlinearized completed ops.
            if op.invoke_pos >= min_ret {
                continue;
            }

            if steps >= max_steps {
                return Ok(SolveResult::BudgetExceeded { steps });
            }
            steps = steps.saturating_add(1);

            let Some((next_state, expected_ret)) =
                spec.apply(&stack.as_slice()[top].state, op.arg)
            else {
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
                    UnmanagedVec::try_with_capacity_in(alloc, stack.len())
                        .map_err(|_| HistoryError::AllocFailure)?,
                    move |v: UnmanagedVec<'id, OpId>| v.free(alloc),
                );
                let mut f = 1usize;
                while f < stack.len() {
                    if let Some(op_i) = stack.as_slice()[f].chosen_op {
                        order
                            .try_push(alloc, ops[op_i].op_id)
                            .map_err(|_| HistoryError::AllocFailure)?;
                    }
                    f += 1;
                }
                order
                    .try_push(alloc, op.op_id)
                    .map_err(|_| HistoryError::AllocFailure)?;
                return Ok(SolveResult::Found { order: LinearGuard::dismiss(order), steps });
            }

            // Memoize `(next_linearized, next_state)` to collapse redundant diamonds.
            let mut already_seen = false;
            let mut v_i = 0usize;
            while v_i < visited.len() {
                let entry = &visited.as_slice()[v_i];
                if entry.0 == next_linearized && entry.1 == next_state {
                    already_seen = true;
                    break;
                }
                v_i += 1;
            }
            if already_seen {
                continue;
            }
            if visited.len() < max_visited {
                visited
                    .try_push(alloc, (next_linearized, next_state.clone()))
                    .map_err(|_| HistoryError::AllocFailure)?;
            }

            let next_min_ret = compute_min_unlinearized_return(ops, active, next_linearized);
            stack.as_mut_slice()[top].next_idx = idx;
            stack
                .try_push(
                    alloc,
                    SearchFrame {
                        state: next_state,
                        linearized: next_linearized,
                        min_ret: next_min_ret,
                        next_idx: 0,
                        chosen_op: Some(cur_idx),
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
pub fn check_linearizability<'id, S: SequentialSpec, A: Allocator>(
    spec: &S,
    history: &[HistoryEvent<S::Arg, S::Ret>],
    config: LinearizabilityConfig,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<LinearizabilityOutcome<'id>, HistoryError> {
    let (ops_raw, completed) = parse_history(history, alloc)?;
    let ops = LinearGuard::new(
        ops_raw,
        move |v: UnmanagedVec<'id, OpRecord<S::Arg, S::Ret>>| v.free(alloc),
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
        alloc,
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
                // Single-pass 1-minimal delta shrinking: drop any operation whose removal leaves
                // the sub-history provably non-linearizable.
                let mut cand = 0usize;
                while cand < ops.len() {
                    if minimal.contains(cand) {
                        let mut trial = minimal;
                        trial.remove(cand);
                        if !trial.intersect(completed).is_empty() {
                            match solve_wing_gong(
                                spec,
                                ops.as_slice(),
                                trial,
                                completed,
                                config.minimize_steps_per_probe,
                                config.max_visited,
                                alloc,
                            )? {
                                SolveResult::Unsat { steps: probe_steps } => {
                                    steps = steps.saturating_add(probe_steps);
                                    minimal = trial;
                                }
                                SolveResult::Found { order, steps: probe_steps } => {
                                    order.free(alloc);
                                    steps = steps.saturating_add(probe_steps);
                                }
                                SolveResult::BudgetExceeded { steps: probe_steps } => {
                                    steps = steps.saturating_add(probe_steps);
                                }
                            }
                        }
                    }
                    cand += 1;
                }
            }

            let mut minimal_ops = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, OpId>| v.free(alloc),
            );
            let mut k = 0usize;
            while k < ops.len() {
                if minimal.contains(k) {
                    minimal_ops
                        .try_push(alloc, ops.as_slice()[k].op_id)
                        .map_err(|_| HistoryError::AllocFailure)?;
                }
                k += 1;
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
pub fn verify_linearization_proof<'id, S: SequentialSpec, A: Allocator>(
    spec: &S,
    history: &[HistoryEvent<S::Arg, S::Ret>],
    order: &[OpId],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProofCheckError> {
    let (ops_raw, completed) =
        parse_history(history, alloc).map_err(ProofCheckError::InvalidHistory)?;
    let ops = LinearGuard::new(
        ops_raw,
        move |v: UnmanagedVec<'id, OpRecord<S::Arg, S::Ret>>| v.free(alloc),
    );

    let mut seen = OpMask::EMPTY;
    let mut state = spec.initial_state();
    let mut order_pos = [usize::MAX; MAX_OPS];

    let mut step = 0usize;
    while step < order.len() {
        let op_id = order[step];
        let mut found: Option<usize> = None;
        let mut i = 0usize;
        while i < ops.len() {
            if ops.as_slice()[i].op_id == op_id {
                found = Some(i);
                break;
            }
            i += 1;
        }
        let Some(idx) = found else {
            return Err(ProofCheckError::UnknownOp { op_id });
        };
        if seen.contains(idx) {
            return Err(ProofCheckError::DuplicateOp { op_id });
        }
        seen.insert(idx);
        order_pos[idx] = step;

        let op = ops.as_slice()[idx];
        let Some((next_state, expected_ret)) = spec.apply(&state, op.arg) else {
            return Err(ProofCheckError::SpecRejected { op_id });
        };
        if let Some(observed_ret) = op.ret {
            if !spec.matches(&expected_ret, &observed_ret) {
                return Err(ProofCheckError::ReturnMismatch { op_id });
            }
        }
        state = next_state;
        step += 1;
    }

    // Verify all completed operations were linearized.
    let mut i = 0usize;
    while i < ops.len() {
        if completed.contains(i) && !seen.contains(i) {
            return Err(ProofCheckError::MissingCompletedOp { op_id: ops.as_slice()[i].op_id });
        }
        i += 1;
    }

    // Verify real-time precedence: if `a` returned before `b` invoked, `a` must appear before `b`.
    let mut a = 0usize;
    while a < ops.len() {
        if let Some(ret_a) = ops.as_slice()[a].return_pos {
            let pos_a = order_pos[a];
            let mut b = 0usize;
            while b < ops.len() {
                if seen.contains(b) && ret_a < ops.as_slice()[b].invoke_pos {
                    let pos_b = order_pos[b];
                    if pos_a >= pos_b {
                        return Err(ProofCheckError::RealTimeOrderViolated {
                            earlier: ops.as_slice()[a].op_id,
                            later: ops.as_slice()[b].op_id,
                        });
                    }
                }
                b += 1;
            }
        }
        a += 1;
    }

    Ok(())
}
