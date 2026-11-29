//! Definite-initialization flow checker for `&out T` and `&out [T]` parameters
//! (`blaze-typeck::rules::out_init`).
//!
//! Walks structured body control-flow graphs iteratively over an explicit `Alloc<'a>` (zero
//! recursion, `#![forbid(unsafe_code)]`, `#![no_std]`, bounded by [`MAX_FLOW_DEPTH`] and
//! [`MAX_FLOW_STEPS`], Rule 18) and proves that:
//!
//! - Every `&out T` and `&out [T]` parameter is definitely initialized before any normal return
//!   or fallthrough exit.
//! - No `&out` parameter is read, borrowed, moved out, or escaped before reaching
//!   [`InitState::Init`].
//! - No `&out` parameter is initialized twice without an intervening drop or move-out.
//! - Converging branches agree linearly via [`blaze_ty::out_ref_ty::join_states`] (no hidden
//!   runtime drop flags).
//! - Every unwind / diverging edge produces an exact [`UnwindDropPlan`] per `&out` parameter so
//!   partially initialized slices or already-written single slots are dropped cleanly on unwind.
//!
//! On success, returns the sealed proof value [`InitProof`] (Rule 74: verify once).

#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::{Alloc, Vec};
use blaze_ty::out_ref_ty::{
    InitPathVerdict, InitState, OutRefError, OutRefTy, UnwindDropPlan, check_escape,
    check_exit_state, check_read, join_states, transition_drop_in_place, transition_finish_slice,
    transition_move_out, transition_write_full, transition_write_slice_prefix,
};

use crate::ids::{ExprId, Name};

/// Maximum nested branch depth allowed in one definite-init flow check (Rule 18).
pub const MAX_FLOW_DEPTH: usize = 64;

/// Maximum total flow steps evaluated in one definite-init check (Rule 18).
pub const MAX_FLOW_STEPS: usize = 16_384;

/// Maximum number of `&out` parameters checked in a single function signature (Rule 18).
pub const MAX_OUT_PARAMS: usize = 256;

/// Numeric identifier for one `&out` parameter in a function body.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct OutParamId(pub u32);

/// Index into `blocks: &[OutFlowBlock<'_>]`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct OutBlockId(pub u32);

/// Descriptor of one `&out T` or `&out [T]` parameter tracked by [`check_out_ref_flow`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct OutParam {
    /// Stable parameter handle referenced by [`OutFlowOp`]s.
    pub id: OutParamId,
    /// Parameter name for diagnostics.
    pub name: Name,
    /// Output reference type (`&out T` or `&out [T]`).
    pub ty: OutRefTy,
}

/// One control-flow or state-transition operation over `&out` parameters.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OutFlowOp {
    /// Writes a full value to `&out T` or fills all of `&out [T]` (`Uninit`/`MovedOut` -> `Init`).
    WriteFull { expr: ExprId, param: OutParamId },
    /// Initializes `count` contiguous elements at the frontier of `&out [T]`.
    WriteSlicePrefix { expr: ExprId, param: OutParamId, count: u32 },
    /// Proves that `expected_len` elements of `&out [T]` have been written (`PartialSlice` -> `Init`).
    FinishSlice { expr: ExprId, param: OutParamId, expected_len: u32 },
    /// Reads or borrows the value behind `param`; requires `InitState::Init`.
    Read { expr: ExprId, param: OutParamId },
    /// Moves the value out of `param` (`Init` -> `MovedOut`).
    MoveOut { expr: ExprId, param: OutParamId },
    /// Explicitly drops an initialized or partially initialized `param` back to `Uninit`.
    DropInPlace { expr: ExprId, param: OutParamId },
    /// Escapes `param` (store/capture/return); requires `InitState::Init`.
    Escape { expr: ExprId, param: OutParamId },
    /// Two-way conditional branch whose live paths merge linearly via [`join_states`].
    Branch { expr: ExprId, then_block: OutBlockId, else_block: OutBlockId },
    /// Early normal `return`: every `&out` parameter must already be `InitState::Init`.
    EarlyReturn { expr: ExprId },
    /// Potential unwind / panic edge whose non-unwinding path continues to the next op.
    UnwindEdge { expr: ExprId },
    /// Unconditional diverging unwind (`panic!`, `?` error exit): records unwind drop plans and
    /// terminates the current path without requiring full initialization.
    DivergeUnwind { expr: ExprId },
}

/// One basic block of sequential [`OutFlowOp`]s.
#[derive(Clone, Copy, Debug)]
pub struct OutFlowBlock<'b> {
    pub ops: &'b [OutFlowOp],
}

/// Complete flow-checking input for one function body.
#[derive(Clone, Copy, Debug)]
pub struct OutFlowBody<'b> {
    /// `&out` parameters declared by the function.
    pub params: &'b [OutParam],
    /// Pool of structured blocks referenced by [`OutBlockId`].
    pub blocks: &'b [OutFlowBlock<'b>],
    /// Entry block executed on function entry.
    pub entry: OutBlockId,
    /// Anchor expression reported when normal function fallthrough leaves an `&out` uninitialized.
    pub exit_expr: ExprId,
}

/// One recorded unwind cleanup obligation for a specific `(expr, param)` site.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct UnwindSitePlan {
    /// Expression where unwinding may occur.
    pub expr: ExprId,
    /// Affected `&out` parameter.
    pub param: OutParamId,
    /// Exact drop action required on unwind.
    pub plan: UnwindDropPlan,
}

/// Sealed proof produced by [`check_out_ref_flow`] certifying that every reachable normal exit
/// leaves every `&out` parameter definitely initialized and recording all unwind cleanup plans.
#[derive(Debug)]
pub struct InitProof<'a> {
    checked_params: u32,
    normal_exits_verified: u32,
    unwind_plans: Vec<UnwindSitePlan, Alloc<'a>>,
    _sealed: (),
}

impl<'a> InitProof<'a> {
    /// Number of `&out` parameters verified by this proof.
    #[inline]
    pub fn checked_params(&self) -> u32 {
        self.checked_params
    }

    /// Number of reachable normal exits (early `return`s plus fallthrough) verified.
    #[inline]
    pub fn normal_exits_verified(&self) -> u32 {
        self.normal_exits_verified
    }

    /// All unwind cleanup plans emitted for [`OutFlowOp::UnwindEdge`] and
    /// [`OutFlowOp::DivergeUnwind`] sites in flow order.
    #[inline]
    pub fn unwind_plans(&self) -> &[UnwindSitePlan] {
        self.unwind_plans.as_slice()
    }
}

/// Branch nesting limit exceeded during flow checking (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlowDepthLimit {
    pub max_depth: usize,
}

/// Step budget exceeded during flow checking (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlowStepLimit {
    pub max_steps: usize,
}

/// Parameter count limit exceeded during flow checking (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParamCountLimit {
    pub count: usize,
    pub max_params: usize,
}

/// Typed diagnostic emitted when [`check_out_ref_flow`] rejects a body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutInitDiagnostic {
    /// Definite-initialization violation at `expr` for `param`.
    Violation {
        expr: ExprId,
        param: OutParamId,
        name: Name,
        error: OutRefError,
    },
    /// Operation referenced an [`OutParamId`] not declared in [`OutFlowBody::params`].
    UnknownParam { expr: ExprId, param: OutParamId },
    /// Two parameters in [`OutFlowBody::params`] shared the same [`OutParamId`].
    DuplicateParam { param: OutParamId },
    /// Branch or entry referenced an out-of-range [`OutBlockId`].
    InvalidBlock { block: OutBlockId },
    /// Exceeded [`MAX_FLOW_DEPTH`] nested branches (Rule 18).
    DepthLimit(FlowDepthLimit),
    /// Exceeded [`MAX_FLOW_STEPS`] total flow steps (Rule 18).
    StepLimit(FlowStepLimit),
    /// Exceeded [`MAX_OUT_PARAMS`] `&out` parameters (Rule 18).
    ParamLimit(ParamCountLimit),
}

blaze_own::enum_from!(OutInitDiagnostic {
    DepthLimit(FlowDepthLimit),
    StepLimit(FlowStepLimit),
    ParamLimit(ParamCountLimit),
});

impl fmt::Display for OutInitDiagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OutInitDiagnostic::Violation { expr, param, name, error } => write!(
                f,
                "expr #{}: &out param #{} (name #{}): {error}",
                expr.0, param.0, name.0
            ),
            OutInitDiagnostic::UnknownParam { expr, param } => {
                write!(f, "expr #{}: unknown &out parameter #{}", expr.0, param.0)
            }
            OutInitDiagnostic::DuplicateParam { param } => {
                write!(f, "duplicate &out parameter #{}", param.0)
            }
            OutInitDiagnostic::InvalidBlock { block } => {
                write!(f, "invalid flow block #{}", block.0)
            }
            OutInitDiagnostic::DepthLimit(FlowDepthLimit { max_depth }) => {
                write!(f, "&out flow check exceeded max branch depth of {max_depth}")
            }
            OutInitDiagnostic::StepLimit(FlowStepLimit { max_steps }) => {
                write!(f, "&out flow check exceeded max step budget of {max_steps}")
            }
            OutInitDiagnostic::ParamLimit(ParamCountLimit { count, max_params }) => {
                write!(f, "&out flow check received {count} params (max {max_params})")
            }
        }
    }
}

/// Explicit-stack frame for iterative structured control-flow traversal.
#[derive(Clone, Copy, Debug)]
enum FlowFrame {
    RunBlock { block: OutBlockId, pc: usize },
    AfterThen { expr: ExprId, else_block: OutBlockId, entry_states_start: usize },
    AfterElse { expr: ExprId, then_live: bool, then_states_start: usize },
}

fn find_param_index(
    params: &[OutParam],
    expr: ExprId,
    target: OutParamId,
) -> Result<usize, OutInitDiagnostic> {
    for (idx, param) in params.iter().enumerate() {
        if param.id == target {
            return Ok(idx);
        }
    }
    Err(OutInitDiagnostic::UnknownParam { expr, param: target })
}

fn validate_block(
    blocks: &[OutFlowBlock<'_>],
    block: OutBlockId,
) -> Result<usize, OutInitDiagnostic> {
    let idx = usize::try_from(block.0).unwrap_or(usize::MAX);
    if idx < blocks.len() {
        Ok(idx)
    } else {
        Err(OutInitDiagnostic::InvalidBlock { block })
    }
}

fn verify_normal_exit(
    params: &[OutParam],
    states: &[InitState],
    expr: ExprId,
) -> Result<(), OutInitDiagnostic> {
    for (param, &state) in params.iter().zip(states.iter()) {
        match check_exit_state(param.ty, state) {
            InitPathVerdict::DefinitelyInit => {}
            InitPathVerdict::InProgress(_) => {
                return Err(OutInitDiagnostic::Violation {
                    expr,
                    param: param.id,
                    name: param.name,
                    error: OutRefError::NotInitializedOnExit,
                });
            }
            InitPathVerdict::Rejected(error) => {
                return Err(OutInitDiagnostic::Violation {
                    expr,
                    param: param.id,
                    name: param.name,
                    error,
                });
            }
        }
    }
    Ok(())
}

fn record_unwind_plans(
    params: &[OutParam],
    states: &[InitState],
    expr: ExprId,
    out: &mut Vec<UnwindSitePlan, Alloc<'_>>,
) {
    for (param, &state) in params.iter().zip(states.iter()) {
        let plan = UnwindDropPlan::for_state(param.ty, state);
        out.push(UnwindSitePlan { expr, param: param.id, plan });
    }
}

/// Verifies definite initialization of all `&out T` and `&out [T]` parameters in `body`.
///
/// Tracks per-parameter [`InitState`] across writes, slice prefix updates, reads, moves, drops,
/// escapes, nested `if`/`else` joins, early returns, and unwind edges without recursion,
/// returning [`InitProof`] on success or a typed [`OutInitDiagnostic`] naming the offending
/// expression and parameter.
pub fn check_out_ref_flow<'a>(
    body: &OutFlowBody<'_>,
    alloc: Alloc<'a>,
) -> Result<InitProof<'a>, OutInitDiagnostic> {
    let param_count = body.params.len();
    if param_count > MAX_OUT_PARAMS {
        return Err(ParamCountLimit { count: param_count, max_params: MAX_OUT_PARAMS }.into());
    }
    for (i, p) in body.params.iter().enumerate() {
        for q in body.params.get(i + 1..).unwrap_or(&[]) {
            if p.id == q.id {
                return Err(OutInitDiagnostic::DuplicateParam { param: p.id });
            }
        }
    }
    let _ = validate_block(body.blocks, body.entry)?;

    let mut states: Vec<InitState, Alloc<'a>> = Vec::with_capacity_in(param_count, alloc);
    for p in body.params {
        states.push(p.ty.entry_state());
    }
    let mut saved_states: Vec<InitState, Alloc<'a>> =
        Vec::with_capacity_in(param_count.saturating_mul(4), alloc);
    let mut unwind_plans: Vec<UnwindSitePlan, Alloc<'a>> = Vec::new_in(alloc);
    let mut frames: Vec<FlowFrame, Alloc<'a>> = Vec::with_capacity_in(16, alloc);
    frames.push(FlowFrame::RunBlock { block: body.entry, pc: 0 });

    let mut live = true;
    let mut branch_depth: usize = 0;
    let mut steps: usize = 0;
    let mut normal_exits_verified: u32 = 0;

    while let Some(frame) = frames.pop() {
        steps += 1;
        if steps > MAX_FLOW_STEPS {
            return Err(FlowStepLimit { max_steps: MAX_FLOW_STEPS }.into());
        }

        match frame {
            FlowFrame::RunBlock { block, pc } => {
                if !live {
                    continue;
                }
                let block_idx = validate_block(body.blocks, block)?;
                let Some(blk) = body.blocks.get(block_idx) else {
                    return Err(OutInitDiagnostic::InvalidBlock { block });
                };
                let ops = blk.ops;
                let Some(&op) = ops.get(pc) else {
                    continue;
                };

                match op {
                    OutFlowOp::WriteFull { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_write_full(*slot).map_err(|error| {
                            OutInitDiagnostic::Violation {
                                expr,
                                param,
                                name: param_info.name,
                                error,
                            }
                        })?;
                        *slot = next;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::WriteSlicePrefix { expr, param, count } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_write_slice_prefix(param_info.ty, *slot, count)
                            .map_err(|error| OutInitDiagnostic::Violation {
                                expr,
                                param,
                                name: param_info.name,
                                error,
                            })?;
                        *slot = next;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::FinishSlice { expr, param, expected_len } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_finish_slice(param_info.ty, *slot, expected_len)
                            .map_err(|error| OutInitDiagnostic::Violation {
                                expr,
                                param,
                                name: param_info.name,
                                error,
                            })?;
                        *slot = next;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::Read { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(&state)) =
                            (body.params.get(ix), states.get(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        check_read(state).map_err(|error| OutInitDiagnostic::Violation {
                            expr,
                            param,
                            name: param_info.name,
                            error,
                        })?;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::MoveOut { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_move_out(*slot).map_err(|error| {
                            OutInitDiagnostic::Violation {
                                expr,
                                param,
                                name: param_info.name,
                                error,
                            }
                        })?;
                        *slot = next;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::DropInPlace { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_drop_in_place(*slot).map_err(|error| {
                            OutInitDiagnostic::Violation {
                                expr,
                                param,
                                name: param_info.name,
                                error,
                            }
                        })?;
                        *slot = next;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::Escape { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(&state)) =
                            (body.params.get(ix), states.get(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        check_escape(state).map_err(|error| OutInitDiagnostic::Violation {
                            expr,
                            param,
                            name: param_info.name,
                            error,
                        })?;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::Branch { expr, then_block, else_block } => {
                        if branch_depth >= MAX_FLOW_DEPTH {
                            return Err(FlowDepthLimit { max_depth: MAX_FLOW_DEPTH }.into());
                        }
                        let _ = validate_block(body.blocks, then_block)?;
                        let _ = validate_block(body.blocks, else_block)?;
                        let entry_states_start = saved_states.len();
                        saved_states.extend_from_slice(states.as_slice());
                        branch_depth += 1;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                        frames.push(FlowFrame::AfterThen {
                            expr,
                            else_block,
                            entry_states_start,
                        });
                        frames.push(FlowFrame::RunBlock { block: then_block, pc: 0 });
                    }
                    OutFlowOp::EarlyReturn { expr } => {
                        verify_normal_exit(body.params, states.as_slice(), expr)?;
                        normal_exits_verified = normal_exits_verified.saturating_add(1);
                        live = false;
                    }
                    OutFlowOp::UnwindEdge { expr } => {
                        record_unwind_plans(body.params, states.as_slice(), expr, &mut unwind_plans);
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::DivergeUnwind { expr } => {
                        record_unwind_plans(body.params, states.as_slice(), expr, &mut unwind_plans);
                        live = false;
                    }
                }
            }
            FlowFrame::AfterThen { expr, else_block, entry_states_start } => {
                let then_live = live;
                let end = entry_states_start + param_count;
                // Swap `states` (post-`then`) with the saved pre-branch snapshot so `else_block`
                // starts from the exact pre-branch state while `saved_states` holds post-`then`.
                if let Some(saved_slice) =
                    saved_states.as_mut_slice().get_mut(entry_states_start..end)
                {
                    states.as_mut_slice().swap_with_slice(saved_slice);
                }
                live = true;
                frames.push(FlowFrame::AfterElse {
                    expr,
                    then_live,
                    then_states_start: entry_states_start,
                });
                frames.push(FlowFrame::RunBlock { block: else_block, pc: 0 });
            }
            FlowFrame::AfterElse { expr, then_live, then_states_start } => {
                branch_depth = branch_depth.saturating_sub(1);
                let else_live = live;
                let end = then_states_start + param_count;
                match (then_live, else_live) {
                    (true, true) => {
                        for ix in 0..param_count {
                            let (Some(&lhs), Some(slot), Some(param_info)) = (
                                saved_states.get(then_states_start + ix),
                                states.get_mut(ix),
                                body.params.get(ix),
                            ) else {
                                continue;
                            };
                            let joined = join_states(lhs, *slot).map_err(|error| {
                                OutInitDiagnostic::Violation {
                                    expr,
                                    param: param_info.id,
                                    name: param_info.name,
                                    error,
                                }
                            })?;
                            *slot = joined;
                        }
                        live = true;
                    }
                    (true, false) => {
                        if let Some(then_slice) = saved_states.as_slice().get(then_states_start..end)
                        {
                            states.as_mut_slice().copy_from_slice(then_slice);
                        }
                        live = true;
                    }
                    (false, true) => {
                        live = true;
                    }
                    (false, false) => {
                        live = false;
                    }
                }
                saved_states.truncate(then_states_start);
            }
        }
    }

    if live {
        verify_normal_exit(body.params, states.as_slice(), body.exit_expr)?;
        normal_exits_verified = normal_exits_verified.saturating_add(1);
    }

    let checked_params = u32::try_from(param_count).unwrap_or(u32::MAX);
    Ok(InitProof {
        checked_params,
        normal_exits_verified,
        unwind_plans,
        _sealed: (),
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::{Ty, UintTy};
    use blaze_ty::out_ref_ty::{OutRefError, OutRefTy, UnwindDropPlan};

    use super::{
        OutBlockId, OutFlowBlock, OutFlowBody, OutFlowOp, OutInitDiagnostic, OutParam, OutParamId,
        UnwindSitePlan, check_out_ref_flow,
    };
    use crate::ids::{ExprId, Name};

    #[test]
    fn straight_line_single_init_read_and_escape_succeeds() {
        let h = heap();
        let p0 = OutParamId(0);
        let params = [OutParam {
            id: p0,
            name: Name::of("out"),
            ty: OutRefTy::Single(Ty::uint(UintTy::U64)),
        }];
        let entry_ops = [
            OutFlowOp::WriteFull { expr: ExprId(1), param: p0 },
            OutFlowOp::Read { expr: ExprId(2), param: p0 },
            OutFlowOp::Escape { expr: ExprId(3), param: p0 },
        ];
        let blocks = [OutFlowBlock { ops: &entry_ops }];
        let body = OutFlowBody {
            params: &params,
            blocks: &blocks,
            entry: OutBlockId(0),
            exit_expr: ExprId(4),
        };

        let res = check_out_ref_flow(&body, h.alloc());
        let Ok(proof) = res else {
            panic!("expected definite-init proof, got {res:?}");
        };
        assert_eq!(proof.checked_params(), 1);
        assert_eq!(proof.normal_exits_verified(), 1);
        assert!(proof.unwind_plans().is_empty());
    }

    #[test]
    fn branch_both_init_succeeds_and_one_branch_uninit_is_rejected() {
        let h = heap();
        let p0 = OutParamId(0);
        let name = Name::of("dst");
        let params = [OutParam { id: p0, name, ty: OutRefTy::Single(Ty::BOOL) }];

        // Both branches initialize `dst`.
        let entry_ops = [OutFlowOp::Branch {
            expr: ExprId(10),
            then_block: OutBlockId(1),
            else_block: OutBlockId(2),
        }];
        let then_ops = [OutFlowOp::WriteFull { expr: ExprId(11), param: p0 }];
        let else_ops = [OutFlowOp::WriteFull { expr: ExprId(12), param: p0 }];
        let blocks_ok = [
            OutFlowBlock { ops: &entry_ops },
            OutFlowBlock { ops: &then_ops },
            OutFlowBlock { ops: &else_ops },
        ];
        let body_ok = OutFlowBody {
            params: &params,
            blocks: &blocks_ok,
            entry: OutBlockId(0),
            exit_expr: ExprId(13),
        };
        let ok = check_out_ref_flow(&body_ok, h.alloc());
        assert!(ok.is_ok());

        // Only `then` initializes `dst`; `else` falls through uninitialized -> refused at join.
        let blocks_bad = [
            OutFlowBlock { ops: &entry_ops },
            OutFlowBlock { ops: &then_ops },
            OutFlowBlock { ops: &[] },
        ];
        let body_bad = OutFlowBody {
            params: &params,
            blocks: &blocks_bad,
            entry: OutBlockId(0),
            exit_expr: ExprId(13),
        };
        assert_eq!(
            check_out_ref_flow(&body_bad, h.alloc()).err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(10),
                param: p0,
                name,
                error: OutRefError::NotInitializedOnExit,
            })
        );
    }

    #[test]
    fn early_return_requires_init_while_diverging_unwind_records_drop_plan() {
        let h = heap();
        let p_slot = OutParamId(0);
        let p_slice = OutParamId(1);
        let elem = Ty::uint(UintTy::U32);
        let params = [
            OutParam { id: p_slot, name: Name::of("slot"), ty: OutRefTy::Single(elem) },
            OutParam { id: p_slice, name: Name::of("buf"), ty: OutRefTy::Slice(elem) },
        ];

        // Initialize `slot` and 3 elements of `buf`, then branch:
        // - `then` diverges via unwind (e.g. panic / `?`) -> must emit DropSingle + DropSlicePrefix(3)
        // - `else` finishes remaining 2 elements of `buf` (total 5) and returns normally.
        let entry_ops = [
            OutFlowOp::WriteFull { expr: ExprId(1), param: p_slot },
            OutFlowOp::WriteSlicePrefix { expr: ExprId(2), param: p_slice, count: 3 },
            OutFlowOp::Branch {
                expr: ExprId(3),
                then_block: OutBlockId(1),
                else_block: OutBlockId(2),
            },
            OutFlowOp::FinishSlice { expr: ExprId(6), param: p_slice, expected_len: 5 },
        ];
        let then_ops = [OutFlowOp::DivergeUnwind { expr: ExprId(4) }];
        let else_ops = [OutFlowOp::WriteSlicePrefix { expr: ExprId(5), param: p_slice, count: 2 }];
        let blocks = [
            OutFlowBlock { ops: &entry_ops },
            OutFlowBlock { ops: &then_ops },
            OutFlowBlock { ops: &else_ops },
        ];
        let body = OutFlowBody {
            params: &params,
            blocks: &blocks,
            entry: OutBlockId(0),
            exit_expr: ExprId(7),
        };

        let res = check_out_ref_flow(&body, h.alloc());
        let Ok(proof) = res else {
            panic!("expected proof with unwind plan, got {res:?}");
        };
        assert_eq!(proof.checked_params(), 2);
        assert_eq!(proof.normal_exits_verified(), 1);
        assert_eq!(
            proof.unwind_plans(),
            &[
                UnwindSitePlan {
                    expr: ExprId(4),
                    param: p_slot,
                    plan: UnwindDropPlan::DropSingle { elem_ty: elem },
                },
                UnwindSitePlan {
                    expr: ExprId(4),
                    param: p_slice,
                    plan: UnwindDropPlan::DropSlicePrefix { elem_ty: elem, count: 3 },
                },
            ]
        );

        // Early normal return while `buf` is still only partially initialized -> refused.
        let bad_then = [OutFlowOp::EarlyReturn { expr: ExprId(40) }];
        let bad_blocks = [
            OutFlowBlock { ops: &entry_ops },
            OutFlowBlock { ops: &bad_then },
            OutFlowBlock { ops: &else_ops },
        ];
        let bad_body = OutFlowBody {
            params: &params,
            blocks: &bad_blocks,
            entry: OutBlockId(0),
            exit_expr: ExprId(7),
        };
        assert_eq!(
            check_out_ref_flow(&bad_body, h.alloc()).err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(40),
                param: p_slice,
                name: Name::of("buf"),
                error: OutRefError::PartialSliceUninitOnExit,
            })
        );
    }

    #[test]
    fn rejects_read_before_init_double_init_and_uninit_escape() {
        let h = heap();
        let p0 = OutParamId(0);
        let name = Name::of("x");
        let params = [OutParam { id: p0, name, ty: OutRefTy::Single(Ty::CHAR) }];

        // Read before init.
        let read_ops = [OutFlowOp::Read { expr: ExprId(1), param: p0 }];
        let read_blocks = [OutFlowBlock { ops: &read_ops }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &read_blocks,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(2),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(1),
                param: p0,
                name,
                error: OutRefError::ReadBeforeInit,
            })
        );

        // Double init without drop.
        let double_ops = [
            OutFlowOp::WriteFull { expr: ExprId(10), param: p0 },
            OutFlowOp::WriteFull { expr: ExprId(11), param: p0 },
        ];
        let double_blocks = [OutFlowBlock { ops: &double_ops }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &double_blocks,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(12),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(11),
                param: p0,
                name,
                error: OutRefError::DoubleInitWithoutDrop,
            })
        );

        // Escape while uninit.
        let escape_ops = [OutFlowOp::Escape { expr: ExprId(20), param: p0 }];
        let escape_blocks = [OutFlowBlock { ops: &escape_ops }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &escape_blocks,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(21),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(20),
                param: p0,
                name,
                error: OutRefError::EscapesUninit,
            })
        );
    }

    #[test]
    fn unwind_edge_continuing_path_records_plan_and_still_proves_exit() {
        let h = heap();
        let p0 = OutParamId(0);
        let elem = Ty::uint(UintTy::U8);
        let params = [OutParam { id: p0, name: Name::of("bytes"), ty: OutRefTy::Slice(elem) }];

        let ops = [
            OutFlowOp::WriteSlicePrefix { expr: ExprId(1), param: p0, count: 2 },
            OutFlowOp::UnwindEdge { expr: ExprId(2) },
            OutFlowOp::WriteSlicePrefix { expr: ExprId(3), param: p0, count: 2 },
            OutFlowOp::FinishSlice { expr: ExprId(4), param: p0, expected_len: 4 },
            OutFlowOp::UnwindEdge { expr: ExprId(5) },
        ];
        let blocks = [OutFlowBlock { ops: &ops }];
        let body = OutFlowBody {
            params: &params,
            blocks: &blocks,
            entry: OutBlockId(0),
            exit_expr: ExprId(6),
        };

        let res = check_out_ref_flow(&body, h.alloc());
        let Ok(proof) = res else {
            panic!("expected proof, got {res:?}");
        };
        assert_eq!(
            proof.unwind_plans(),
            &[
                UnwindSitePlan {
                    expr: ExprId(2),
                    param: p0,
                    plan: UnwindDropPlan::DropSlicePrefix { elem_ty: elem, count: 2 },
                },
                UnwindSitePlan {
                    expr: ExprId(5),
                    param: p0,
                    plan: UnwindDropPlan::DropWholeSlice { elem_ty: elem },
                },
            ]
        );
    }
}
