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
    FieldInitMask, InitPathVerdict, InitState, MAX_TRACKED_FIELDS, OutRefError, OutRefTy,
    PlacementProof, UnwindDropPlan, check_escape, check_exit_state, check_read, check_read_field,
    join_states, transition_assign, transition_assign_field, transition_drop_in_place,
    transition_finish_slice, transition_move_out, transition_move_out_field, transition_write_field,
    transition_write_full, transition_write_slice_prefix,
};

use crate::body::{Expr, Pat, RhsEvaluation, Stmt, UnOp};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Limit, Stop};
use crate::ids::{ExprId, Name, PatId};
use crate::machine::Machine;
use crate::ty::{TyView, TypeCtx};
use crate::world::{AdtKind, World};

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
    /// Surface-language `*dst = val` assignment: raw init-write when `Uninit`/`MovedOut`, or
    /// drop-and-overwrite on the promoted `&mut T` view when already `Init`.
    Assign { expr: ExprId, param: OutParamId },
    /// Piecewise initialization of struct/tuple field `field` (out of `field_count` fields) via
    /// `callee(&out dst.a)`. Refuses double-init of an already-initialized field (even when whole
    /// `param` is already `Init`) and promotes to `InitState::Init` once all `field_count` fields
    /// are initialized.
    WriteField { expr: ExprId, param: OutParamId, field: u8, field_count: u8 },
    /// Surface-language `(*dst).field = val` / `dst.field = val` assignment: piecewise init when
    /// `Uninit`/`MovedOut`/`PartialFields` (still refusing double-init of an already-initialized
    /// field while partially initialized), or normal drop-and-overwrite on the promoted `&mut T`
    /// view when already `Init`.
    AssignField { expr: ExprId, param: OutParamId, field: u8, field_count: u8 },
    /// Reads or borrows field `field` of an `&out Struct`/`&out Tuple`; succeeds when `field` is
    /// already initialized even if sibling fields remain uninitialized.
    ReadField { expr: ExprId, param: OutParamId, field: u8 },
    /// Moves field `field` (out of `field_count`) out of an initialized `&out Struct`/`&out Tuple`.
    MoveOutField { expr: ExprId, param: OutParamId, field: u8, field_count: u8 },
    /// Initializes `count` contiguous elements at the frontier of `&out [T]`.
    WriteSlicePrefix { expr: ExprId, param: OutParamId, count: u32 },
    /// Proves that `expected_len` elements of `&out [T]` have been written (`PartialSlice` -> `Init`).
    FinishSlice { expr: ExprId, param: OutParamId, expected_len: u32 },
    /// Reads or borrows the value behind `param`; requires `InitState::Init`.
    Read { expr: ExprId, param: OutParamId },
    /// Moves a single sized value out of `param` (`Init` -> `MovedOut`).
    MoveOut { expr: ExprId, param: OutParamId },
    /// Explicitly drops an initialized or partially initialized `param` back to `Uninit`.
    DropInPlace { expr: ExprId, param: OutParamId },
    /// Escapes `param` (store/capture/return); requires `InitState::Init`.
    Escape { expr: ExprId, param: OutParamId },
    /// Two-way conditional branch whose live paths merge linearly via [`join_states`].
    Branch { expr: ExprId, then_block: OutBlockId, else_block: OutBlockId },
    /// Structured loop (`loop { ... }`): checks back-edge consistency with entry state and joins
    /// all reachable `Break` paths targeting this loop as the post-loop state.
    Loop { expr: ExprId, body: OutBlockId },
    /// Structured labeled block that is targeted by `break 'label`: joins fallthrough (if live)
    /// and all reachable `Break` paths targeting this block.
    LabeledBlock { expr: ExprId, body: OutBlockId },
    /// Breaks out of the enclosing loop/labeled block at `depth` (`0` = innermost).
    Break { expr: ExprId, depth: u32 },
    /// Continues the enclosing loop at `depth` (`0` = innermost), verifying back-edge state.
    Continue { expr: ExprId, depth: u32 },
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
/// leaves every `&out` parameter definitely initialized, carrying per-parameter Rule-74
/// [`PlacementProof`] witnesses and all unwind cleanup plans.
#[derive(Debug)]
pub struct InitProof<'a> {
    checked_params: u32,
    normal_exits_verified: u32,
    placements: Vec<(OutParamId, PlacementProof), Alloc<'a>>,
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

    /// Rule-74 zero-copy [`PlacementProof`] witnesses minted for each verified `&out` parameter.
    #[inline]
    pub fn placements(&self) -> &[(OutParamId, PlacementProof)] {
        self.placements.as_slice()
    }

    /// Looks up the sealed [`PlacementProof`] for `param`.
    #[inline]
    pub fn placement_for(&self, param: OutParamId) -> Option<PlacementProof> {
        self.placements.iter().find_map(|&(id, proof)| (id == param).then_some(proof))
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
    AfterScope { expr: ExprId, is_loop: bool },
}

#[derive(Clone, Copy, Debug)]
struct ScopeFrame {
    entry_states_start: usize,
    break_pool_mark: usize,
    break_states_start: Option<usize>,
    is_loop: bool,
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

// The field layout belongs to the parameter, even across branches or after a full mask
// normalizes to Init. A read carries only an index, so it constrains later counts too.
#[derive(Default)]
struct FieldShape {
    count: Option<u8>,
    min_count: u8,
    piecewise_count: Option<u8>,
}

impl FieldShape {
    fn observe(&mut self, field: u8, count: Option<u8>) -> bool {
        if field >= MAX_TRACKED_FIELDS {
            return false;
        }
        self.min_count = self.min_count.max(field + 1);
        if let Some(n) = count {
            if n > MAX_TRACKED_FIELDS || self.count.is_some_and(|old| old != n) {
                return false;
            }
            self.count = Some(n);
        }
        self.count.map_or(true, |n| self.min_count <= n)
    }
}

impl OutParam {
    // Unlike field writes, these read/move transitions in blaze-ty only see the state.
    // Init alone cannot establish that the target has fields or can be moved by value.
    fn single_access<T>(
        self,
        expr: ExprId,
        access: impl FnOnce() -> Result<T, OutRefError>,
    ) -> Result<T, OutInitDiagnostic> {
        let result = match self.ty {
            OutRefTy::Single(_) => access(),
            OutRefTy::Slice(_) => Err(OutRefError::ReadBeforeInit),
        };
        result.map_err(|error| OutInitDiagnostic::Violation {
            expr,
            param: self.id,
            name: self.name,
            error,
        })
    }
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
) -> Result<(), OutInitDiagnostic> {
    for (param, &state) in params.iter().zip(states.iter()) {
        // Check raw states before for_state normalizes masks or asserts target compatibility.
        if matches!(
            (param.ty, state),
            (OutRefTy::Slice(_), InitState::PartialFields(_) | InitState::MovedOut)
                | (OutRefTy::Single(_), InitState::PartialSlice { .. })
        ) {
            return Err(OutInitDiagnostic::Violation {
                expr,
                param: param.id,
                name: param.name,
                error: OutRefError::NotInitializedOnExit,
            });
        }
        let plan = UnwindDropPlan::for_state(param.ty, state);
        out.push(UnwindSitePlan { expr, param: param.id, plan });
    }
    Ok(())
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
    let mut fields: Vec<FieldShape, Alloc<'a>> = Vec::with_capacity_in(param_count, alloc);
    for p in body.params {
        states.push(p.ty.entry_state());
        fields.push(FieldShape::default());
    }
    let mut saved_states: Vec<InitState, Alloc<'a>> =
        Vec::with_capacity_in(param_count.saturating_mul(4), alloc);
    let mut break_states: Vec<InitState, Alloc<'a>> = Vec::new_in(alloc);
    let mut scope_stack: Vec<ScopeFrame, Alloc<'a>> = Vec::new_in(alloc);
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
                    OutFlowOp::Assign { expr, param } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let next = transition_assign(*slot).map_err(|error| {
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
                    OutFlowOp::WriteField { expr, param, field, field_count }
                    | OutFlowOp::AssignField { expr, param, field, field_count } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        let was_init = matches!(slot.normalize(), InitState::Init);
                        let next = if !fields[ix].observe(field, Some(field_count)) {
                            Err(OutRefError::DoubleInitWithoutDrop)
                        } else if matches!(op, OutFlowOp::WriteField { .. }) {
                            transition_write_field(param_info.ty, *slot, field, field_count)
                        } else {
                            transition_assign_field(param_info.ty, *slot, field, field_count)
                        }
                        .map_err(|error| OutInitDiagnostic::Violation {
                            expr,
                            param,
                            name: param_info.name,
                            error,
                        })?;
                        *slot = next;
                        if !was_init {
                            fields[ix].piecewise_count = Some(field_count);
                        }
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::ReadField { expr, param, field } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(&state)) =
                            (body.params.get(ix), states.get(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        param_info.single_access(expr, || {
                            if !fields[ix].observe(field, None) {
                                return Err(OutRefError::ReadBeforeInit);
                            }
                            check_read_field(state, field)
                        })?;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::MoveOutField { expr, param, field, field_count } => {
                        let ix = find_param_index(body.params, expr, param)?;
                        let (Some(param_info), Some(slot)) =
                            (body.params.get(ix), states.get_mut(ix))
                        else {
                            return Err(OutInitDiagnostic::UnknownParam { expr, param });
                        };
                        *slot = param_info.single_access(expr, || {
                            if !fields[ix].observe(field, Some(field_count)) {
                                return Err(OutRefError::ReadBeforeInit);
                            }
                            transition_move_out_field(*slot, field, field_count)
                        })?;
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
                        *slot = param_info.single_access(expr, || transition_move_out(*slot))?;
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
                    OutFlowOp::Loop { expr, body: loop_blk } => {
                        if branch_depth >= MAX_FLOW_DEPTH {
                            return Err(FlowDepthLimit { max_depth: MAX_FLOW_DEPTH }.into());
                        }
                        let _ = validate_block(body.blocks, loop_blk)?;
                        let entry_states_start = saved_states.len();
                        saved_states.extend_from_slice(states.as_slice());
                        let break_pool_mark = break_states.len();
                        scope_stack.push(ScopeFrame {
                            entry_states_start,
                            break_pool_mark,
                            break_states_start: None,
                            is_loop: true,
                        });
                        branch_depth += 1;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                        frames.push(FlowFrame::AfterScope { expr, is_loop: true });
                        frames.push(FlowFrame::RunBlock { block: loop_blk, pc: 0 });
                    }
                    OutFlowOp::LabeledBlock { expr, body: blk_id } => {
                        if branch_depth >= MAX_FLOW_DEPTH {
                            return Err(FlowDepthLimit { max_depth: MAX_FLOW_DEPTH }.into());
                        }
                        let _ = validate_block(body.blocks, blk_id)?;
                        let entry_states_start = saved_states.len();
                        let break_pool_mark = break_states.len();
                        scope_stack.push(ScopeFrame {
                            entry_states_start,
                            break_pool_mark,
                            break_states_start: None,
                            is_loop: false,
                        });
                        branch_depth += 1;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                        frames.push(FlowFrame::AfterScope { expr, is_loop: false });
                        frames.push(FlowFrame::RunBlock { block: blk_id, pc: 0 });
                    }
                    OutFlowOp::Break { expr, depth } => {
                        let target_idx = scope_stack
                            .len()
                            .checked_sub(1usize.saturating_add(depth as usize));
                        if let Some(sf) = target_idx.and_then(|idx| scope_stack.get_mut(idx)) {
                            if let Some(bs) = sf.break_states_start {
                                for ix in 0..param_count {
                                    let (Some(slot), Some(&cur), Some(param_info)) = (
                                        break_states.get_mut(bs + ix),
                                        states.get(ix),
                                        body.params.get(ix),
                                    ) else {
                                        continue;
                                    };
                                    let joined = join_states(*slot, cur).map_err(|error| {
                                        OutInitDiagnostic::Violation {
                                            expr,
                                            param: param_info.id,
                                            name: param_info.name,
                                            error,
                                        }
                                    })?;
                                    *slot = joined;
                                }
                            } else {
                                let start = break_states.len();
                                break_states.extend_from_slice(states.as_slice());
                                sf.break_states_start = Some(start);
                            }
                        } else {
                            verify_normal_exit(body.params, states.as_slice(), expr)?;
                        }
                        live = false;
                    }
                    OutFlowOp::Continue { expr, depth } => {
                        let target_idx = scope_stack
                            .len()
                            .checked_sub(1usize.saturating_add(depth as usize));
                        if let Some(sf) = target_idx.and_then(|idx| scope_stack.get(idx)).filter(|sf| sf.is_loop) {
                            for ix in 0..param_count {
                                let (Some(&entry_s), Some(&cur_s), Some(param_info)) = (
                                    saved_states.get(sf.entry_states_start + ix),
                                    states.get(ix),
                                    body.params.get(ix),
                                ) else {
                                    continue;
                                };
                                let _ = join_states(entry_s, cur_s).map_err(|error| {
                                    OutInitDiagnostic::Violation {
                                        expr,
                                        param: param_info.id,
                                        name: param_info.name,
                                        error,
                                    }
                                })?;
                            }
                        }
                        live = false;
                    }
                    OutFlowOp::EarlyReturn { expr } => {
                        verify_normal_exit(body.params, states.as_slice(), expr)?;
                        normal_exits_verified = normal_exits_verified.saturating_add(1);
                        live = false;
                    }
                    OutFlowOp::UnwindEdge { expr } => {
                        record_unwind_plans(body.params, states.as_slice(), expr, &mut unwind_plans)?;
                        frames.push(FlowFrame::RunBlock { block, pc: pc + 1 });
                    }
                    OutFlowOp::DivergeUnwind { expr } => {
                        record_unwind_plans(body.params, states.as_slice(), expr, &mut unwind_plans)?;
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
            FlowFrame::AfterScope { expr, is_loop } => {
                branch_depth = branch_depth.saturating_sub(1);
                let Some(sf) = scope_stack.pop() else {
                    continue;
                };
                if is_loop {
                    // Verify implicit loop back-edge agrees with loop-entry state.
                    if live {
                        for ix in 0..param_count {
                            let (Some(&entry_s), Some(&cur_s), Some(param_info)) = (
                                saved_states.get(sf.entry_states_start + ix),
                                states.get(ix),
                                body.params.get(ix),
                            ) else {
                                continue;
                            };
                            let _ = join_states(entry_s, cur_s).map_err(|error| {
                                OutInitDiagnostic::Violation {
                                    expr,
                                    param: param_info.id,
                                    name: param_info.name,
                                    error,
                                }
                            })?;
                        }
                    }
                    // Post-loop state is the join of all reachable `break` paths targeting this loop.
                    if let Some(bs) = sf.break_states_start {
                        let end = bs + param_count;
                        if let Some(bs_slice) = break_states.as_slice().get(bs..end) {
                            states.as_mut_slice().copy_from_slice(bs_slice);
                        }
                        live = true;
                    } else {
                        live = false;
                    }
                } else {
                    // Labeled block: join fallthrough (if live) with any `break 'lbl` paths.
                    match (live, sf.break_states_start) {
                        (true, Some(bs)) => {
                            for ix in 0..param_count {
                                let (Some(&brk_s), Some(slot), Some(param_info)) = (
                                    break_states.get(bs + ix),
                                    states.get_mut(ix),
                                    body.params.get(ix),
                                ) else {
                                    continue;
                                };
                                let joined = join_states(*slot, brk_s).map_err(|error| {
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
                        (false, Some(bs)) => {
                            let end = bs + param_count;
                            if let Some(bs_slice) = break_states.as_slice().get(bs..end) {
                                states.as_mut_slice().copy_from_slice(bs_slice);
                            }
                            live = true;
                        }
                        (true, None) => live = true,
                        (false, None) => live = false,
                    }
                }
                saved_states.truncate(sf.entry_states_start);
                break_states.truncate(sf.break_pool_mark);
            }
        }
    }

    if live {
        verify_normal_exit(body.params, states.as_slice(), body.exit_expr)?;
        normal_exits_verified = normal_exits_verified.saturating_add(1);
    }

    let mut placements: Vec<(OutParamId, PlacementProof), Alloc<'a>> =
        Vec::with_capacity_in(param_count, alloc);
    for (ix, param) in body.params.iter().enumerate() {
        let proof = match fields[ix].piecewise_count.and_then(FieldInitMask::all) {
            Some(full_mask) if param.ty.is_single() => {
                PlacementProof::certify_piecewise(param.ty, full_mask)
            }
            Some(_) | None => PlacementProof::certify(param.ty, InitState::Init),
        }
        .map_err(|error| OutInitDiagnostic::Violation {
            expr: body.exit_expr,
            param: param.id,
            name: param.name,
            error,
        })?;
        placements.push((param.id, proof));
    }

    let checked_params = u32::try_from(param_count).unwrap_or(u32::MAX);
    Ok(InitProof {
        checked_params,
        normal_exits_verified,
        placements,
        unwind_plans,
        _sealed: (),
    })
}

fn out_ref_error_rule(error: OutRefError) -> (&'static str, &'static str) {
    match error {
        OutRefError::NotInitializedOnExit => (
            "blaze.out_ref.not_initialized_on_exit",
            "`&out` parameter is not definitely initialized on all non-diverging exit paths",
        ),
        OutRefError::ReadBeforeInit => (
            "blaze.out_ref.read_before_init",
            "cannot read or borrow `&out` parameter before it is definitely initialized",
        ),
        OutRefError::DoubleInitWithoutDrop => (
            "blaze.out_ref.double_init",
            "cannot re-initialize `&out` parameter while partially initialized",
        ),
        OutRefError::PartialSliceUninitOnExit => (
            "blaze.out_ref.partial_slice_uninit",
            "`&out [T]` slice has an uninitialized tail on exit or mismatched prefix across branches",
        ),
        OutRefError::EscapesUninit => (
            "blaze.out_ref.escapes_uninit",
            "`&out` parameter cannot escape before it is definitely initialized",
        ),
    }
}

fn strip_parens(body: &crate::body::BodyView<'_>, mut expr: ExprId) -> ExprId {
    // Valid parenthesis chains are strictly shorter than the expression table.
    for _ in 0..body.exprs.len() {
        if let Some(&Expr::Paren(inner)) = body.exprs.get(expr.ix()) {
            expr = inner;
        } else {
            break;
        }
    }
    expr
}

fn lookup_out_param(map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>, pat: PatId) -> Option<OutParamId> {
    map.get(&pat).copied()
}

fn direct_out_param(
    body: &crate::body::BodyView<'_>,
    map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>,
    expr: ExprId,
) -> Option<OutParamId> {
    let e = strip_parens(body, expr);
    match body.exprs.get(e.ix()) {
        Some(&Expr::Local(pat)) => lookup_out_param(map, pat),
        Some(_) | None => None,
    }
}

fn deref_out_param(
    body: &crate::body::BodyView<'_>,
    map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>,
    expr: ExprId,
) -> Option<OutParamId> {
    let e = strip_parens(body, expr);
    match body.exprs.get(e.ix()) {
        Some(&Expr::Unary { op: UnOp::Deref, operand }) => direct_out_param(body, map, operand),
        Some(_) | None => None,
    }
}

fn index_out_param(
    body: &crate::body::BodyView<'_>,
    map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>,
    expr: ExprId,
) -> Option<(OutParamId, ExprId)> {
    let e = strip_parens(body, expr);
    match body.exprs.get(e.ix()) {
        Some(&Expr::Index { base, index }) => {
            direct_out_param(body, map, base)
                .or_else(|| deref_out_param(body, map, base))
                .map(|p| (p, index))
        }
        Some(_) | None => None,
    }
}

/// Recognizes a direct field projection `dst.a`, `(*dst).a`, `dst.0`, or `(*dst).0` on a tracked
/// struct/tuple/record `&out` parameter, returning `(param, field_idx, total_field_count)`.
fn field_of_out_param(
    body: &crate::body::BodyView<'_>,
    resolved_fields: &blaze_hash::HashMap<ExprId, u32, Alloc<'_>>,
    map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>,
    field_counts: &[Option<u8>],
    expr: ExprId,
) -> Option<(OutParamId, u8, u8)> {
    let e = strip_parens(body, expr);
    let (base, fallback_idx) = match body.exprs.get(e.ix()) {
        Some(&Expr::Field { base, .. }) => (base, None),
        Some(&Expr::TupleField { base, index }) => (base, Some(index)),
        Some(_) | None => return None,
    };
    let param = direct_out_param(body, map, base)
        .or_else(|| deref_out_param(body, map, base))?;
    let param_ix = usize::try_from(param.0).ok()?;
    let field_count = field_counts.get(param_ix).copied().flatten()?;
    let idx = resolved_fields.get(&e).copied().or(fallback_idx)?;
    let field = u8::try_from(idx).ok()?;
    if field < field_count {
        Some((param, field, field_count))
    } else {
        None
    }
}

enum LowerTask {
    Expr { block: OutBlockId, expr: ExprId },
    Op { block: OutBlockId, op: OutFlowOp },
    PopScope,
}

/// Iteratively collects all `&out` parameters referenced anywhere inside a closure or async block
/// body (bounded by `MAX_FLOW_STEPS`), so capturing an uninitialized `&out` param is rejected as
/// `EscapesUninit`.
fn collect_out_params_in_subtree(
    body: &crate::body::BodyView<'_>,
    pat_map: &blaze_hash::HashMap<PatId, OutParamId, Alloc<'_>>,
    root: ExprId,
    out: &mut Vec<OutParamId, Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<(), CheckError> {
    let mut stack: Vec<ExprId, Alloc<'_>> = Vec::with_capacity_in(16, alloc);
    stack.push(root);
    let mut captured: blaze_hash::HashSet<OutParamId, Alloc<'_>> = blaze_hash::HashSet::new_in(alloc);
    let mut steps = 0usize;
    while let Some(e) = stack.pop() {
        steps += 1;
        if steps > MAX_FLOW_STEPS {
            return Err(CheckError::Limit(Limit::Steps));
        }
        let node = body.expr(e)?;
        if let Expr::Local(pat) = node {
            if let Some(param) = lookup_out_param(pat_map, pat).filter(|p| captured.insert(*p)) {
                out.push(param);
            }
        } else {
            body.children(node, &mut stack)?;
        }
    }
    Ok(())
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Verifies definite initialization of every `&out T` and `&out [T]` parameter of this body
    /// by lowering its checked AST into an [`OutFlowBody`] and running [`check_out_ref_flow`].
    pub(crate) fn check_out_refs(&mut self) -> Result<(), Stop> {
        let mut params: Vec<OutParam, Alloc<'a>> = Vec::new_in(self.alloc);
        let mut pat_map = blaze_hash::HashMap::new_in(self.alloc);
        let mut param_field_counts: Vec<Option<u8>, Alloc<'a>> = Vec::new_in(self.alloc);

        for &pat in self.body.params {
            let Some(&raw_ty) = self.local_ty.get(pat.ix()) else {
                continue;
            };
            let ty = self.ty.shallow_resolve(raw_ty);
            let TyView::OutRef(inner) = self.view(ty) else {
                continue;
            };
            let inner = self.ty.shallow_resolve(inner);
            let view = self.view(inner);
            let (out_ty, field_count) = if let TyView::Slice(_) = view {
                (OutRefTy::Slice(blaze_ty::Ty::ERROR), None)
            } else if let TyView::Tuple(l) | TyView::Record(_, l) = view {
                let count = u8::try_from(self.ty.list_len(l))
                    .ok()
                    .filter(|&n| n > 0 && n <= MAX_TRACKED_FIELDS);
                (OutRefTy::Single(blaze_ty::Ty::ERROR), count)
            } else if let TyView::Adt(k, _) = view {
                let count = match self.reads.adt(k)? {
                    Some(adt) if adt.kind == AdtKind::Struct => adt
                        .variants
                        .first()
                        .and_then(|v| u8::try_from(v.fields.len).ok())
                        .filter(|&n| n > 0 && n <= MAX_TRACKED_FIELDS),
                    Some(_) | None => None,
                };
                (OutRefTy::Single(blaze_ty::Ty::ERROR), count)
            } else {
                (OutRefTy::Single(blaze_ty::Ty::ERROR), None)
            };
            let name = match self.body.pats.get(pat.ix()) {
                Some(&Pat::Bind { name, .. }) => name,
                Some(_) | None => Name::of("_out"),
            };
            let id = OutParamId(u32::try_from(params.len()).unwrap_or(u32::MAX));
            params.push(OutParam { id, name, ty: out_ty });
            pat_map.entry(pat).or_insert(id);
            param_field_counts.push(field_count);
        }

        if params.is_empty() {
            return Ok(());
        }

        // Preserve the first resolution for each field expression without rescanning
        // every field of the body for each access or forwarded argument.
        let mut resolved_fields = blaze_hash::HashMap::new_in(self.alloc);
        for &(expr, _, index) in self.fields.iter() {
            resolved_fields.entry(expr).or_insert(index);
        }

        let mut block_ops: Vec<Vec<OutFlowOp, Alloc<'a>>, Alloc<'a>> = Vec::new_in(self.alloc);
        block_ops.push(Vec::new_in(self.alloc));
        let entry = OutBlockId(0);

        // Pre-scan break targets via the body's `ExprArchetype::Break` bucket (zero full-body scan).
        let mut break_targets = blaze_hash::HashSet::new_in(self.alloc);
        for &e in self.expr_buckets.of(crate::expr_buckets::ExprArchetype::Break) {
            if let Expr::Break { target, .. } = self.body.exprs[e.ix()] {
                break_targets.insert(target);
            }
        }
        let mut active_scopes: Vec<(ExprId, Option<usize>), Alloc<'a>> = Vec::new_in(self.alloc);
        let mut levels = blaze_hash::HashMap::new_in(self.alloc);

        let mut tasks: Vec<LowerTask, Alloc<'a>> = Vec::with_capacity_in(32, self.alloc);
        tasks.push(LowerTask::Expr { block: entry, expr: self.body.root });

        let mut steps = 0usize;
        while let Some(task) = tasks.pop() {
            steps += 1;
            if steps > MAX_FLOW_STEPS {
                self.diag(
                    DiagCode::OutRefInit,
                    At::Expr(self.body.root),
                    About::Rule {
                        rule: "blaze.out_ref.step_limit",
                        says: "`&out` definite-initialization analysis exceeded its step budget",
                    },
                );
                return Ok(());
            }
            match task {
                LowerTask::PopScope => {
                    if let Some((id, previous)) = active_scopes.pop() {
                        if let Some(level) = previous {
                            levels.insert(id, level);
                        } else {
                            levels.remove(&id);
                        }
                    }
                }
                LowerTask::Op { block, op } => {
                    if let Some(ops) = block_ops.get_mut(block.0 as usize) {
                        ops.push(op);
                    }
                }
                LowerTask::Expr { block, expr } => {
                    let Some(&node) = self.body.exprs.get(expr.ix()) else {
                        continue;
                    };
                    let expr_ty = self
                        .expr_ty
                        .get(expr.ix())
                        .copied()
                        .map(|t| self.ty.shallow_resolve(t));
                    let is_never = expr_ty.is_some_and(|t| matches!(self.view(t), TyView::Never));

                    match node {
                        Expr::Paren(inner) => {
                            tasks.push(LowerTask::Expr { block, expr: inner });
                        }
                        Expr::Block { stmts, tail, .. } => {
                            let is_break_target = break_targets.contains(&expr);
                            let blk = if is_break_target {
                                let sub = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                                block_ops.push(Vec::new_in(self.alloc));
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::LabeledBlock { expr, body: sub },
                                });
                                let previous = levels.insert(expr, active_scopes.len());
                                active_scopes.push((expr, previous));
                                tasks.push(LowerTask::PopScope);
                                sub
                            } else {
                                block
                            };
                            if let Some(t) = tail {
                                tasks.push(LowerTask::Expr { block: blk, expr: t });
                            }
                            let stmt_ids = self.body.stmt_list(stmts)?;
                            for &sid in stmt_ids.iter().rev() {
                                match self.body.stmt(sid)? {
                                    Stmt::Let { init, else_, .. } => {
                                        if let Some(else_e) = else_ {
                                            let then_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                                            block_ops.push(Vec::new_in(self.alloc));
                                            let else_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                                            block_ops.push(Vec::new_in(self.alloc));
                                            tasks.push(LowerTask::Op {
                                                block: blk,
                                                op: OutFlowOp::Branch {
                                                    expr: else_e,
                                                    then_block: then_blk,
                                                    else_block: else_blk,
                                                },
                                            });
                                            tasks.push(LowerTask::Op {
                                                block: else_blk,
                                                op: OutFlowOp::DivergeUnwind { expr: else_e },
                                            });
                                            tasks.push(LowerTask::Expr { block: else_blk, expr: else_e });
                                        }
                                        if let Some(init_e) = init {
                                            tasks.push(LowerTask::Expr { block: blk, expr: init_e });
                                        }
                                    }
                                    Stmt::Expr { expr: se, .. } => {
                                        tasks.push(LowerTask::Expr { block: blk, expr: se });
                                    }
                                    Stmt::Item => {}
                                }
                            }
                        }
                        Expr::If { cond, then, else_ } => {
                            let then_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                            block_ops.push(Vec::new_in(self.alloc));
                            let else_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                            block_ops.push(Vec::new_in(self.alloc));
                            tasks.push(LowerTask::Op {
                                block,
                                op: OutFlowOp::Branch {
                                    expr,
                                    then_block: then_blk,
                                    else_block: else_blk,
                                },
                            });
                            if let Some(else_e) = else_ {
                                tasks.push(LowerTask::Expr { block: else_blk, expr: else_e });
                            }
                            tasks.push(LowerTask::Expr { block: then_blk, expr: then });
                            tasks.push(LowerTask::Expr { block, expr: cond });
                        }
                        Expr::Match { scrutinee, arms } => {
                            let arm_slice = self.body.arm_list(arms)?;
                            if arm_slice.is_empty() {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::DivergeUnwind { expr },
                                });
                            } else if arm_slice.len() == 1 {
                                let arm = arm_slice[0];
                                tasks.push(LowerTask::Expr { block, expr: arm.body });
                                if let Some(g) = arm.guard {
                                    tasks.push(LowerTask::Expr { block, expr: g });
                                }
                            } else {
                                // Chain arms into nested binary branches in source order.
                                let mut cur_blk = block;
                                for (idx, arm) in arm_slice.iter().enumerate() {
                                    let is_last = idx + 1 == arm_slice.len();
                                    if is_last {
                                        tasks.push(LowerTask::Expr { block: cur_blk, expr: arm.body });
                                        if let Some(g) = arm.guard {
                                            tasks.push(LowerTask::Expr { block: cur_blk, expr: g });
                                        }
                                    } else {
                                        let arm_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                                        block_ops.push(Vec::new_in(self.alloc));
                                        let rest_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                                        block_ops.push(Vec::new_in(self.alloc));
                                        tasks.push(LowerTask::Op {
                                            block: cur_blk,
                                            op: OutFlowOp::Branch {
                                                expr,
                                                then_block: arm_blk,
                                                else_block: rest_blk,
                                            },
                                        });
                                        tasks.push(LowerTask::Expr { block: arm_blk, expr: arm.body });
                                        if let Some(g) = arm.guard {
                                            tasks.push(LowerTask::Expr { block: arm_blk, expr: g });
                                        }
                                        cur_blk = rest_blk;
                                    }
                                }
                            }
                            tasks.push(LowerTask::Expr { block, expr: scrutinee });
                        }
                        Expr::Return { value } => {
                            tasks.push(LowerTask::Op { block, op: OutFlowOp::EarlyReturn { expr } });
                            if let Some(v) = value {
                                tasks.push(LowerTask::Expr { block, expr: v });
                            }
                        }
                        Expr::Assign { lhs, rhs } => {
                            if let Some(param) = deref_out_param(&self.body, &pat_map, lhs) {
                                // Evaluate RHS first so `*dst = *dst` reads before writing.
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Assign { expr, param } });
                                tasks.push(LowerTask::Expr { block, expr: rhs });
                            } else if let Some((param, field, field_count)) = field_of_out_param(
                                &self.body,
                                &resolved_fields,
                                &pat_map,
                                param_field_counts.as_slice(),
                                lhs,
                            ) {
                                // Surface field assignment (`dst.a = x` / `(*dst).a = x` / `dst.0 = x`):
                                // piecewise init when uninit/partial, or normal `&mut` field overwrite
                                // once `dst` is already fully initialized. Evaluate RHS first so
                                // `dst.a = dst.a` catches uninit read.
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::AssignField { expr, param, field, field_count },
                                });
                                tasks.push(LowerTask::Expr { block, expr: rhs });
                            } else if let Some((param, idx_e)) = index_out_param(&self.body, &pat_map, lhs) {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::WriteSlicePrefix { expr, param, count: 1 },
                                });
                                tasks.push(LowerTask::Expr { block, expr: idx_e });
                                tasks.push(LowerTask::Expr { block, expr: rhs });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: lhs });
                                tasks.push(LowerTask::Expr { block, expr: rhs });
                            }
                        }
                        Expr::AssignOp { lhs, rhs, .. } => {
                            // Compound assignment reads the target before writing it.
                            if let Some(param) = deref_out_param(&self.body, &pat_map, lhs) {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr: lhs, param } });
                            } else if let Some((param, field, _)) = field_of_out_param(
                                &self.body,
                                &resolved_fields,
                                &pat_map,
                                param_field_counts.as_slice(),
                                lhs,
                            ) {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::ReadField { expr: lhs, param, field },
                                });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: lhs });
                            }
                            tasks.push(LowerTask::Expr { block, expr: rhs });
                        }
                        Expr::Unary { op: UnOp::Deref, operand } => {
                            if let Some(param) = direct_out_param(&self.body, &pat_map, operand) {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr, param } });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: operand });
                            }
                        }
                        Expr::Unary { operand, .. } | Expr::Cast { operand, .. } => {
                            tasks.push(LowerTask::Expr { block, expr: operand });
                        }
                        Expr::Ref { operand, .. } | Expr::RawRef { operand, .. } => {
                            if let Some((param, field, _)) = field_of_out_param(
                                &self.body,
                                &resolved_fields,
                                &pat_map,
                                param_field_counts.as_slice(),
                                operand,
                            ) {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::ReadField { expr, param, field },
                                });
                            } else if let Some(param) = deref_out_param(&self.body, &pat_map, operand)
                                .or_else(|| direct_out_param(&self.body, &pat_map, operand))
                            {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr, param } });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: operand });
                            }
                        }
                        Expr::OutRef { operand } => {
                            // Direct call forwarding (`init(&out *dst)` / `init(&out dst.a)`) is
                            // handled in `Expr::Call` / `Expr::MethodCall` before recursing here.
                            // Any OTHER `&out *dst` / `&out dst` / `&out dst.a` (binding to an
                            // alias local, returning, storing in a tuple/struct) escapes `dst`
                            // and MUST require `dst` to already be initialized (`EscapesUninit`).
                            if let Some((param, _, _)) = field_of_out_param(
                                &self.body,
                                &resolved_fields,
                                &pat_map,
                                param_field_counts.as_slice(),
                                operand,
                            ) {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Escape { expr, param } });
                            } else if let Some(param) = deref_out_param(&self.body, &pat_map, operand)
                                .or_else(|| direct_out_param(&self.body, &pat_map, operand))
                            {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Escape { expr, param } });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: operand });
                            }
                        }
                        Expr::Local(pat) => {
                            if let Some(param) = lookup_out_param(&pat_map, pat) {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Escape { expr, param } });
                            }
                        }
                        Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                            if let Some((param, field, _)) = field_of_out_param(
                                &self.body,
                                &resolved_fields,
                                &pat_map,
                                param_field_counts.as_slice(),
                                expr,
                            ) {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::ReadField { expr, param, field },
                                });
                            } else if let Some(param) = direct_out_param(&self.body, &pat_map, base)
                                .or_else(|| deref_out_param(&self.body, &pat_map, base))
                            {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr, param } });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: base });
                            }
                        }
                        Expr::Index { base, index } => {
                            if let Some(param) = direct_out_param(&self.body, &pat_map, base)
                                .or_else(|| deref_out_param(&self.body, &pat_map, base))
                            {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr, param } });
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: base });
                            }
                            tasks.push(LowerTask::Expr { block, expr: index });
                        }
                        Expr::Call { callee, args } => {
                            let arg_ids = self.body.expr_list(args)?;
                            if is_never {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::DivergeUnwind { expr } });
                            } else {
                                // Any `&out` param or `&out dst.field` projection forwarded
                                // directly to a callee taking `&out` is initialized upon normal
                                // return of the call (while `UnwindEdge` captures pre-call state).
                                for &a in arg_ids.iter().rev() {
                                    let stripped = strip_parens(&self.body, a);
                                    let a_ty = self
                                        .expr_ty
                                        .get(a.ix())
                                        .copied()
                                        .map(|t| self.ty.shallow_resolve(t));
                                    let is_out_ty =
                                        a_ty.is_some_and(|t| matches!(self.view(t), TyView::OutRef(_)));
                                    let forwarded_field = if let Expr::OutRef { operand } = self.body.expr(stripped)? {
                                        field_of_out_param(
                                            &self.body,
                                            &resolved_fields,
                                            &pat_map,
                                            param_field_counts.as_slice(),
                                            operand,
                                        )
                                    } else {
                                        None
                                    };
                                    if let Some((param, field, field_count)) = forwarded_field {
                                        if is_out_ty {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::WriteField {
                                                    expr,
                                                    param,
                                                    field,
                                                    field_count,
                                                },
                                            });
                                        } else {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::ReadField { expr: a, param, field },
                                            });
                                        }
                                    } else if let Some(param) = direct_out_param(&self.body, &pat_map, a)
                                        .or_else(|| match self.body.exprs.get(stripped.ix()) {
                                            Some(&Expr::OutRef { operand }) => {
                                                deref_out_param(&self.body, &pat_map, operand)
                                                    .or_else(|| direct_out_param(&self.body, &pat_map, operand))
                                            }
                                            Some(_) | None => None,
                                        })
                                    {
                                        if is_out_ty {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::Assign { expr, param },
                                            });
                                        } else {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::Read { expr: a, param },
                                            });
                                        }
                                    }
                                }
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::UnwindEdge { expr } });
                            }
                            for &a in arg_ids.iter().rev() {
                                let stripped = strip_parens(&self.body, a);
                                let is_forwarded_out = direct_out_param(&self.body, &pat_map, a).is_some()
                                    || matches!(
                                        self.body.exprs.get(stripped.ix()),
                                        Some(&Expr::OutRef { operand })
                                            if deref_out_param(&self.body, &pat_map, operand).is_some()
                                                || direct_out_param(&self.body, &pat_map, operand).is_some()
                                                || field_of_out_param(
                                                    &self.body,
                                                    &resolved_fields,
                                                    &pat_map,
                                                    param_field_counts.as_slice(),
                                                    operand,
                                                )
                                                .is_some()
                                    );
                                if !is_forwarded_out {
                                    tasks.push(LowerTask::Expr { block, expr: a });
                                }
                            }
                            tasks.push(LowerTask::Expr { block, expr: callee });
                        }
                        Expr::MethodCall { receiver, name, args, .. } => {
                            let arg_ids = self.body.expr_list(args)?;
                            if is_never {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::DivergeUnwind { expr } });
                            } else {
                                for &a in arg_ids.iter().rev() {
                                    let stripped = strip_parens(&self.body, a);
                                    let a_ty = self
                                        .expr_ty
                                        .get(a.ix())
                                        .copied()
                                        .map(|t| self.ty.shallow_resolve(t));
                                    let is_out_ty =
                                        a_ty.is_some_and(|t| matches!(self.view(t), TyView::OutRef(_)));
                                    let forwarded_field = if let Expr::OutRef { operand } = self.body.expr(stripped)? {
                                        field_of_out_param(
                                            &self.body,
                                            &resolved_fields,
                                            &pat_map,
                                            param_field_counts.as_slice(),
                                            operand,
                                        )
                                    } else {
                                        None
                                    };
                                    if let Some((param, field, field_count)) = forwarded_field {
                                        if is_out_ty {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::WriteField {
                                                    expr,
                                                    param,
                                                    field,
                                                    field_count,
                                                },
                                            });
                                        } else {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::ReadField { expr: a, param, field },
                                            });
                                        }
                                    } else if let Some(param) = direct_out_param(&self.body, &pat_map, a)
                                        .or_else(|| match self.body.exprs.get(stripped.ix()) {
                                            Some(&Expr::OutRef { operand }) => {
                                                deref_out_param(&self.body, &pat_map, operand)
                                                    .or_else(|| direct_out_param(&self.body, &pat_map, operand))
                                            }
                                            Some(_) | None => None,
                                        })
                                    {
                                        if is_out_ty {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::Assign { expr, param },
                                            });
                                        } else {
                                            tasks.push(LowerTask::Op {
                                                block,
                                                op: OutFlowOp::Read { expr: a, param },
                                            });
                                        }
                                    }
                                }
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::UnwindEdge { expr } });
                            }
                            for &a in arg_ids.iter().rev() {
                                let stripped = strip_parens(&self.body, a);
                                let is_forwarded_out = direct_out_param(&self.body, &pat_map, a).is_some()
                                    || matches!(
                                        self.body.exprs.get(stripped.ix()),
                                        Some(&Expr::OutRef { operand })
                                            if deref_out_param(&self.body, &pat_map, operand).is_some()
                                                || direct_out_param(&self.body, &pat_map, operand).is_some()
                                                || field_of_out_param(
                                                    &self.body,
                                                    &resolved_fields,
                                                    &pat_map,
                                                    param_field_counts.as_slice(),
                                                    operand,
                                                )
                                                .is_some()
                                    );
                                if !is_forwarded_out {
                                    tasks.push(LowerTask::Expr { block, expr: a });
                                }
                            }
                            // Reading metadata `.len()` on `&out [T]` does not read uninit elements.
                            let is_slice_len = name == Name::of("len") && arg_ids.is_empty();
                            if let Some(param) = direct_out_param(&self.body, &pat_map, receiver) {
                                if !is_slice_len {
                                    tasks.push(LowerTask::Op { block, op: OutFlowOp::Read { expr, param } });
                                }
                            } else {
                                tasks.push(LowerTask::Expr { block, expr: receiver });
                            }
                        }
                        Expr::Binary { op, lhs, rhs } => {
                            match crate::body::rhs_evaluation(op) {
                                RhsEvaluation::Always => {
                                    tasks.push(LowerTask::Expr { block, expr: rhs });
                                }
                                when @ (RhsEvaluation::WhenTrue | RhsEvaluation::WhenFalse) => {
                                    let mut new_block = || -> Result<OutBlockId, CheckError> {
                                        let id = u32::try_from(block_ops.len())
                                            .map_err(|_| CheckError::Limit(Limit::Table))?;
                                        block_ops.push(Vec::new_in(self.alloc));
                                        Ok(OutBlockId(id))
                                    };
                                    let eval_blk = new_block()?;
                                    let skip_blk = new_block()?;
                                    let (then_block, else_block) = if when == RhsEvaluation::WhenTrue {
                                        (eval_blk, skip_blk)
                                    } else {
                                        (skip_blk, eval_blk)
                                    };
                                    tasks.push(LowerTask::Op {
                                        block,
                                        op: OutFlowOp::Branch { expr, then_block, else_block },
                                    });
                                    tasks.push(LowerTask::Expr { block: eval_blk, expr: rhs });
                                }
                            }
                            tasks.push(LowerTask::Expr { block, expr: lhs });
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } => {
                            let elem_ids = self.body.expr_list(elems)?;
                            for &el in elem_ids.iter().rev() {
                                tasks.push(LowerTask::Expr { block, expr: el });
                            }
                        }
                        Expr::Repeat { elem, .. } => {
                            tasks.push(LowerTask::Expr { block, expr: elem });
                        }
                        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                            if let Some(b) = base.expr() {
                                tasks.push(LowerTask::Expr { block, expr: b });
                            }
                            let f_inits = self.body.field_init_list(fields)?;
                            for fi in f_inits.iter().rev() {
                                tasks.push(LowerTask::Expr { block, expr: fi.expr });
                            }
                        }
                        Expr::Loop { body: loop_body } => {
                            let loop_blk = OutBlockId(u32::try_from(block_ops.len()).unwrap_or(u32::MAX));
                            block_ops.push(Vec::new_in(self.alloc));
                            tasks.push(LowerTask::Op {
                                block,
                                op: OutFlowOp::Loop { expr, body: loop_blk },
                            });
                            let previous = levels.insert(expr, active_scopes.len());
                            active_scopes.push((expr, previous));
                            tasks.push(LowerTask::PopScope);
                            tasks.push(LowerTask::Expr { block: loop_blk, expr: loop_body });
                        }
                        Expr::Break { value, target } => {
                            let depth = levels.get(&target)
                                .map(|&level| active_scopes.len() - 1 - level)
                                .and_then(|d| u32::try_from(d).ok())
                                .unwrap_or(0);
                            // LIFO order: push `Break` first, then `value`, so `value` (e.g.
                            // `break *dst`) is checked BEFORE control exits the loop!
                            tasks.push(LowerTask::Op { block, op: OutFlowOp::Break { expr, depth } });
                            if let Some(v) = value {
                                tasks.push(LowerTask::Expr { block, expr: v });
                            }
                        }
                        Expr::Continue { target } => {
                            let depth = levels.get(&target)
                                .map(|&level| active_scopes.len() - 1 - level)
                                .and_then(|d| u32::try_from(d).ok())
                                .unwrap_or(0);
                            tasks.push(LowerTask::Op { block, op: OutFlowOp::Continue { expr, depth } });
                        }
                        Expr::Closure { body: inner_body, .. } | Expr::AsyncBlock { body: inner_body, .. } => {
                            let mut captured: Vec<OutParamId, Alloc<'a>> = Vec::new_in(self.alloc);
                            collect_out_params_in_subtree(
                                &self.body,
                                &pat_map,
                                inner_body,
                                &mut captured,
                                self.alloc,
                            )?;
                            for &param in captured.iter().rev() {
                                tasks.push(LowerTask::Op {
                                    block,
                                    op: OutFlowOp::Escape { expr, param },
                                });
                            }
                        }
                        Expr::Let { init, .. } | Expr::Await(init) | Expr::Do(init) | Expr::Defer(init) => {
                            tasks.push(LowerTask::Expr { block, expr: init });
                        }
                        Expr::Missing | Expr::Lit(_) | Expr::Path(_) | Expr::Become { .. }
                        | Expr::FormatArgs { .. } | Expr::Underscore | Expr::OffsetOf { .. }
                        | Expr::ConstBlock { .. } | Expr::Asm { .. } => {
                            if is_never {
                                tasks.push(LowerTask::Op { block, op: OutFlowOp::DivergeUnwind { expr } });
                            }
                        }
                    }
                }
            }
        }

        let mut blocks_slice: Vec<OutFlowBlock<'_>, Alloc<'a>> =
            Vec::with_capacity_in(block_ops.len(), self.alloc);
        for ops in block_ops.iter() {
            blocks_slice.push(OutFlowBlock { ops: ops.as_slice() });
        }
        let flow_body = OutFlowBody {
            params: params.as_slice(),
            blocks: blocks_slice.as_slice(),
            entry,
            exit_expr: self.body.root,
        };
        if let Err(diag) = check_out_ref_flow(&flow_body, self.alloc) {
            let (at_expr, rule, says) = match diag {
                OutInitDiagnostic::Violation { expr, error, .. } => {
                    let (r, s) = out_ref_error_rule(error);
                    (expr, r, s)
                }
                OutInitDiagnostic::DepthLimit(_) => (
                    self.body.root,
                    "blaze.out_ref.depth_limit",
                    "`&out` definite-initialization analysis exceeded max branch depth",
                ),
                OutInitDiagnostic::StepLimit(_) => (
                    self.body.root,
                    "blaze.out_ref.step_limit",
                    "`&out` definite-initialization analysis exceeded max step budget",
                ),
                OutInitDiagnostic::ParamLimit(_) => (
                    self.body.root,
                    "blaze.out_ref.param_limit",
                    "function exceeded maximum number of `&out` parameters",
                ),
                OutInitDiagnostic::UnknownParam { expr, .. } => (
                    expr,
                    "blaze.out_ref.unknown_param",
                    "internal error: unknown `&out` parameter in definite-init flow",
                ),
                OutInitDiagnostic::DuplicateParam { .. } | OutInitDiagnostic::InvalidBlock { .. } => (
                    self.body.root,
                    "blaze.out_ref.internal",
                    "internal error: malformed `&out` definite-init flow",
                ),
            };
            self.diag(DiagCode::OutRefInit, At::Expr(at_expr), About::Rule { rule, says });
        }
        Ok(())
    }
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
    fn out_param_walk_distinguishes_a_deep_place_from_an_incomplete_capture_search() {
        use crate::body::Expr;
        use crate::fixture::Bb;
        use crate::ids::ItemKey;
        use crate::{CheckError, Limit};

        let alloc = heap().alloc();
        let mut b = Bb::new();
        let dst = b.param("dst");
        let mut map = blaze_hash::HashMap::new_in(alloc);
        map.insert(dst, OutParamId(0));
        let mut captured = blaze_own::Vec::new_in(alloc);
        let mut e = b.local(dst);
        for _ in 0..65 {
            e = b.e(Expr::Paren(e));
        }
        let view = b.view(ItemKey(42), e);
        assert_eq!(super::direct_out_param(&view, &map, e), Some(OutParamId(0)));
        super::collect_out_params_in_subtree(&view, &map, e, &mut captured, alloc).unwrap();
        assert_eq!(captured.as_slice(), &[OutParamId(0)]);
        captured.clear();
        let cycle = ExprId(0);
        let exprs = [Expr::Paren(cycle)];
        let cyclic = crate::BodyView { exprs: &exprs, root: cycle, ..view };
        assert_eq!(
            super::collect_out_params_in_subtree(&cyclic, &map, cycle, &mut captured, alloc),
            Err(CheckError::Limit(Limit::Steps))
        );
    }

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
    fn initialized_slice_rejects_fields_and_moves_at_the_operation_before_unwind() {
        let h = heap();
        let param = OutParamId(3);
        let name = Name::of("buf");
        let params = [OutParam { id: param, name, ty: OutRefTy::Slice(Ty::uint(UintTy::U32)) }];
        let expr = ExprId(2);
        let read = OutRefError::ReadBeforeInit;
        let write = OutRefError::DoubleInitWithoutDrop;
        for (op, error) in [
            (OutFlowOp::WriteField { expr, param, field: 0, field_count: 2 }, write),
            (OutFlowOp::AssignField { expr, param, field: 0, field_count: 2 }, write),
            (OutFlowOp::ReadField { expr, param, field: 0 }, read),
            // A one-field move used to manufacture MovedOut, two fields a partial mask.
            (OutFlowOp::MoveOutField { expr, param, field: 0, field_count: 1 }, read),
            (OutFlowOp::MoveOutField { expr, param, field: 0, field_count: 2 }, read),
            (OutFlowOp::MoveOut { expr, param }, read),
        ] {
            let ops = [
                OutFlowOp::WriteFull { expr: ExprId(1), param },
                op,
                OutFlowOp::UnwindEdge { expr: ExprId(3) },
                OutFlowOp::DivergeUnwind { expr: ExprId(4) },
            ];
            let body = OutFlowBody {
                params: &params,
                blocks: &[OutFlowBlock { ops: &ops }],
                entry: OutBlockId(0),
                exit_expr: ExprId(5),
            };
            assert_eq!(
                check_out_ref_flow(&body, h.alloc()).err(),
                Some(OutInitDiagnostic::Violation { expr, param, name, error }),
            );
        }
    }

    #[test]
    fn normalized_init_preserves_field_bounds_for_reads_and_unwind() {
        let h = heap();
        let param = OutParamId(0);
        let name = Name::of("pair");
        let params = [OutParam { id: param, name, ty: OutRefTy::Single(Ty::uint(UintTy::U32)) }];
        let expr = ExprId(3);
        for op in [
            OutFlowOp::ReadField { expr, param, field: 2 },
            // A smaller mask loses a live field. A larger mask drops a nonexistent one.
            OutFlowOp::MoveOutField { expr, param, field: 0, field_count: 1 },
            OutFlowOp::MoveOutField { expr, param, field: 0, field_count: 3 },
        ] {
            let ops = [
                OutFlowOp::WriteField { expr: ExprId(1), param, field: 0, field_count: 2 },
                OutFlowOp::WriteField { expr: ExprId(2), param, field: 1, field_count: 2 },
                op,
                OutFlowOp::DivergeUnwind { expr: ExprId(4) },
            ];
            let body = OutFlowBody {
                params: &params,
                blocks: &[OutFlowBlock { ops: &ops }],
                entry: OutBlockId(0),
                exit_expr: ExprId(5),
            };
            assert_eq!(
                check_out_ref_flow(&body, h.alloc()).err(),
                Some(OutInitDiagnostic::Violation {
                    expr, param, name, error: OutRefError::ReadBeforeInit,
                }),
            );
        }
    }

    #[test]
    fn slice_fill_and_single_moves_keep_their_own_cleanup_plans() {
        let h = heap();
        let buf = OutParamId(0);
        let pair = OutParamId(1);
        let elem_ty = Ty::uint(UintTy::U32);
        let params = [
            OutParam { id: buf, name: Name::of("buf"), ty: OutRefTy::Slice(elem_ty) },
            OutParam { id: pair, name: Name::of("pair"), ty: OutRefTy::Single(elem_ty) },
        ];
        let ops = [
            OutFlowOp::Assign { expr: ExprId(1), param: buf },
            OutFlowOp::Read { expr: ExprId(2), param: buf },
            OutFlowOp::WriteFull { expr: ExprId(3), param: pair },
            OutFlowOp::MoveOutField { expr: ExprId(4), param: pair, field: 0, field_count: 2 },
            OutFlowOp::UnwindEdge { expr: ExprId(5) },
            OutFlowOp::AssignField { expr: ExprId(6), param: pair, field: 0, field_count: 2 },
            OutFlowOp::MoveOut { expr: ExprId(7), param: pair },
            OutFlowOp::DropInPlace { expr: ExprId(8), param: buf },
            OutFlowOp::DivergeUnwind { expr: ExprId(9) },
        ];
        let body = OutFlowBody {
            params: &params,
            blocks: &[OutFlowBlock { ops: &ops }],
            entry: OutBlockId(0),
            exit_expr: ExprId(10),
        };
        let proof = check_out_ref_flow(&body, h.alloc()).unwrap();
        let mask = super::FieldInitMask::empty(2).unwrap().set_field(1).unwrap();
        assert_eq!(
            proof.unwind_plans(),
            &[
                UnwindSitePlan {
                    expr: ExprId(5), param: buf, plan: UnwindDropPlan::DropWholeSlice { elem_ty },
                },
                UnwindSitePlan {
                    expr: ExprId(5), param: pair, plan: UnwindDropPlan::DropFields { elem_ty, mask },
                },
                UnwindSitePlan { expr: ExprId(9), param: buf, plan: UnwindDropPlan::None },
                UnwindSitePlan { expr: ExprId(9), param: pair, plan: UnwindDropPlan::None },
            ],
        );
    }

    #[test]
    fn unwind_rejects_mismatched_states_before_normalization() {
        use super::{FieldInitMask, InitState};

        let h = heap();
        let mut plans = blaze_own::Vec::new_in(h.alloc());
        let elem = Ty::uint(UintTy::U32);
        let param = OutParamId(0);
        let name = Name::of("dst");
        let expr = ExprId(1);
        for (ty, state) in [
            (OutRefTy::Slice(elem), InitState::PartialFields(FieldInitMask::all(2).unwrap())),
            (OutRefTy::Slice(elem), InitState::MovedOut),
            (OutRefTy::Single(elem), InitState::PartialSlice { initialized_prefix: 0 }),
        ] {
            let params = [OutParam { id: param, name, ty }];
            assert_eq!(
                super::record_unwind_plans(&params, &[state], expr, &mut plans),
                Err(OutInitDiagnostic::Violation {
                    expr, param, name, error: OutRefError::NotInitializedOnExit,
                }),
            );
            assert!(plans.is_empty());
        }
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

    #[test]
    fn out_ref_init_requires_the_rhs_to_run() {
        use crate::body::{BinOp, Expr, IntSuffix, UnOp};
        use crate::diag::DiagCode;
        use crate::fixture::{Bb, Fx};
        use crate::ids::UintTy;
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::{Needs, Outcome, check};

        let mut fx = Fx::new();
        let u64_t = fx.ty(PNode::Uint(UintTy::U64));
        let out = fx.ty(PNode::OutRef(u64_t));
        let flag = fx.ty(PNode::Bool);
        let f = fx.func("init", 0, &[out, flag], flag, Default::default());
        fx.finish();

        for (op, may_skip) in [
            (Some(BinOp::And), true),
            (Some(BinOp::Or), true),
            (Some(BinOp::BitAnd), false),
            (None, false),
        ] {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let cond = b.param("b");
            let cond = b.local(cond);
            let operand = b.local(dst);
            let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand });
            let rhs = b.int_valued(Some(IntSuffix::Uint(UintTy::U64)), 1);
            let assign = b.e(Expr::Assign { lhs, rhs });
            let stmt = b.semi(assign);
            let root = if let Some(op) = op {
                let tail = b.bool();
                let rhs = b.block(&[stmt], Some(tail));
                b.bin(op, cond, rhs)
            } else {
                b.block(&[stmt], Some(cond))
            };

            let h = heap();
            let mut cx = InferCtx::new_in(h.alloc());
            let ck = match check(&b.view(f, root), &fx, &mut cx, &Needs::new_in(h.alloc()), h.alloc()) {
                Ok(Outcome::Done(ck)) => ck,
                Ok(Outcome::Need(n)) => panic!("unexpected world miss: {:?}", n.questions),
                Err(e) => panic!("unexpected check error: {e:?}"),
            };
            if may_skip {
                assert!(ck.diags.iter().any(|d| d.code == DiagCode::OutRefInit), "{op:?}");
            } else {
                assert!(ck.diags.is_empty(), "{op:?}: {:?}", ck.diags);
            }
        }
    }

    #[test]
    fn typeck_out_ref_definite_init_and_contracts_end_to_end() {
        use crate::body::{BinOp, Expr, IntSuffix, Lit, UnOp};
        use crate::diag::DiagCode;
        use crate::fixture::{Bb, Fx};
        use crate::ids::UintTy;
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let check_body = |fx: &Fx, bv: &crate::body::BodyView<'_>| -> std::vec::Vec<DiagCode> {
            let mut cx = InferCtx::new_in(heap().alloc());
            match check(bv, fx, &mut cx, &Needs::new_in(heap().alloc()), heap().alloc()) {
                Ok(Outcome::Done(ck)) => ck.diags.iter().map(|d| d.code).collect(),
                Ok(Outcome::Need(n)) => panic!("unexpected world miss: {:?}", n.questions),
                Err(e) => panic!("unexpected check error: {e:?}"),
            }
        };

        let mut fx = Fx::new();
        let u64_t = fx.ty(PNode::Uint(UintTy::U64));
        let bool_t = fx.ty(PNode::Bool);
        let unit_t = fx.unit();
        let out_u64 = fx.ty(PNode::OutRef(u64_t));
        let f_read = fx.func("bad_read", 0, &[out_u64], u64_t, Default::default());
        let f_branch = fx.func("branch_init", 0, &[out_u64, bool_t], unit_t, Default::default());
        let f_rewrite = fx.func("good_rewrite", 0, &[out_u64], u64_t, Default::default());
        let f_init = fx.func("init_u64", 0, &[out_u64], unit_t, Default::default());
        let f_caller = fx.func("caller", 0, &[], u64_t, Default::default());
        let f_contract = fx.func("inc", 0, &[u64_t], u64_t, Default::default());
        fx.finish();

        // 1. Reading `*dst` before initialization MUST fail with `DiagCode::OutRefInit`.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let p_dst = b.local(dst);
            let deref_read = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst });
            let p_dst2 = b.local(dst);
            let deref_lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst2 });
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let assign = b.e(Expr::Assign { lhs: deref_lhs, rhs: one });
            let s1 = b.semi(deref_read);
            let s2 = b.semi(assign);
            let p_dst3 = b.local(dst);
            let tail = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst3 });
            let root = b.block(&[s1, s2], Some(tail));
            let diags = check_body(&fx, &b.view(f_read, root));
            assert!(
                diags.contains(&DiagCode::OutRefInit),
                "uninit read of `*dst` must fail with OutRefInit, got: {diags:?}"
            );
        }

        // 2. Missing initialization on one branch (`if cond { *dst = 1; }`) MUST fail with `DiagCode::OutRefInit`.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let cond = b.param("cond");
            let c_e = b.local(cond);
            let p_dst = b.local(dst);
            let lhs = b.e(Expr::Unary { op: UnOp::Deref, operand: p_dst });
            let one = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let assign = b.e(Expr::Assign { lhs, rhs: one });
            let s = b.semi(assign);
            let then_b = b.block(&[s], None);
            let if_e = b.e(Expr::If { cond: c_e, then: then_b, else_: None });
            let diags = check_body(&fx, &b.view(f_branch, if_e));
            assert!(
                diags.contains(&DiagCode::OutRefInit),
                "partial branch init must fail with OutRefInit, got: {diags:?}"
            );
        }

        // 3. Full initialization on BOTH branches MUST succeed cleanly.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let cond = b.param("cond");
            let c_e = b.local(cond);
            let p1 = b.local(dst);
            let l1 = b.e(Expr::Unary { op: UnOp::Deref, operand: p1 });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: l1, rhs: v1 });
            let s1 = b.semi(a1);
            let then_b = b.block(&[s1], None);
            let p2 = b.local(dst);
            let l2 = b.e(Expr::Unary { op: UnOp::Deref, operand: p2 });
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a2 = b.e(Expr::Assign { lhs: l2, rhs: v2 });
            let s2 = b.semi(a2);
            let else_b = b.block(&[s2], None);
            let if_e = b.e(Expr::If { cond: c_e, then: then_b, else_: Some(else_b) });
            let diags = check_body(&fx, &b.view(f_branch, if_e));
            assert!(diags.is_empty(), "full init on all branches must succeed, got: {diags:?}");
        }

        // 4. Write, read, overwrite, read again MUST succeed cleanly.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let p1 = b.local(dst);
            let l1 = b.e(Expr::Unary { op: UnOp::Deref, operand: p1 });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: l1, rhs: v1 });
            let s1 = b.semi(a1);
            let p2 = b.local(dst);
            let r1 = b.e(Expr::Unary { op: UnOp::Deref, operand: p2 });
            let p3 = b.local(dst);
            let l2 = b.e(Expr::Unary { op: UnOp::Deref, operand: p3 });
            let a2 = b.e(Expr::Assign { lhs: l2, rhs: r1 });
            let s2 = b.semi(a2);
            let p4 = b.local(dst);
            let tail = b.e(Expr::Unary { op: UnOp::Deref, operand: p4 });
            let root = b.block(&[s1, s2], Some(tail));
            let diags = check_body(&fx, &b.view(f_rewrite, root));
            assert!(diags.is_empty(), "read & overwrite after init must succeed, got: {diags:?}");
        }

        // 5. Passing uninitialized local `let x: u64; init_u64(&out x); x` typechecks with zero `unsafe`.
        {
            let mut b = Bb::new();
            let x_ty = b.ty(PNode::Uint(UintTy::U64));
            let x_pat = b.bind("x");
            let let_x = b.let_uninit(x_pat, Some(x_ty));
            let x_e = b.local(x_pat);
            let out_x = b.e(Expr::OutRef { operand: x_e });
            let callee = b.path(&["init_u64"]);
            let call = b.call(callee, &[out_x]);
            let s_call = b.semi(call);
            let tail = b.local(x_pat);
            let root = b.block(&[let_x, s_call], Some(tail));
            let diags = check_body(&fx, &b.view(f_caller, root));
            assert!(diags.is_empty(), "passing `&out x` to `init_u64` must succeed, got: {diags:?}");
            let _ = f_init;
        }

        // 6. `requires(x < 100)` & `ensures(r > x)` typecheck as `bool`; non-bool `requires(x)` fails.
        {
            let mut b = Bb::new();
            let x = b.param("x");
            let r_pat = b.bind("r");
            let x1 = b.local(x);
            let c100 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let req = b.e(Expr::Binary { op: BinOp::Lt, lhs: x1, rhs: c100 });
            let r1 = b.local(r_pat);
            let x2 = b.local(x);
            let ens = b.e(Expr::Binary { op: BinOp::Gt, lhs: r1, rhs: x2 });
            let x3 = b.local(x);
            let c1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let body_e = b.e(Expr::Binary { op: BinOp::Add, lhs: x3, rhs: c1 });
            let reqs = [req];
            let enss = [ens];
            let mut bv = b.view(f_contract, body_e);
            bv.requires = &reqs;
            bv.ensures = &enss;
            bv.ensures_ret = Some(r_pat);
            let diags = check_body(&fx, &bv);
            assert!(diags.is_empty(), "valid requires/ensures must succeed, got: {diags:?}");

            // Negative control: non-bool `requires(x)` MUST produce a type mismatch error.
            let mut bv_bad = b.view(f_contract, body_e);
            let bad_reqs = [x1];
            bv_bad.requires = &bad_reqs;
            let bad_diags = check_body(&fx, &bv_bad);
            assert!(!bad_diags.is_empty(), "non-bool `requires(x)` must fail typechecking");
        }
    }

    #[test]
    fn piecewise_field_init_flow_double_init_missing_field_and_partial_unwind() {
        use blaze_ty::out_ref_ty::{FieldInitMask, PlacementKind};

        let h = heap();
        let p0 = OutParamId(0);
        let elem = Ty::uint(UintTy::U64);
        let name = Name::of("pair");
        let params = [OutParam { id: p0, name, ty: OutRefTy::Single(elem) }];

        // 1. Piecewise init of 3 fields with an unwind edge after fields {0, 2} are initialized:
        //    - UnwindDropPlan drops ONLY fields {0, 2} (never uninitialized field 1!).
        //    - Reading initialized field 0 before field 1 is written succeeds.
        //    - Writing final field 1 promotes to `Init` and mints `PlacementKind::PiecewiseFields { field_count: 3 }`.
        let ops_ok = [
            OutFlowOp::WriteField { expr: ExprId(1), param: p0, field: 2, field_count: 3 },
            OutFlowOp::WriteField { expr: ExprId(2), param: p0, field: 0, field_count: 3 },
            OutFlowOp::ReadField { expr: ExprId(3), param: p0, field: 0 },
            OutFlowOp::UnwindEdge { expr: ExprId(4) },
            OutFlowOp::WriteField { expr: ExprId(5), param: p0, field: 1, field_count: 3 },
            OutFlowOp::Read { expr: ExprId(6), param: p0 },
        ];
        let blocks_ok = [OutFlowBlock { ops: &ops_ok }];
        let proof = check_out_ref_flow(
            &OutFlowBody {
                params: &params,
                blocks: &blocks_ok,
                entry: OutBlockId(0),
                exit_expr: ExprId(7),
            },
            h.alloc(),
        )
        .expect("piecewise init of all 3 fields must succeed");
        let placement = proof.placement_for(p0).expect("must mint PlacementProof");
        assert_eq!(placement.kind(), PlacementKind::PiecewiseFields { field_count: 3 });
        assert!(placement.is_piecewise());
        assert!(placement.allows_direct_slot_lowering());

        let expected_mask = FieldInitMask::empty(3)
            .unwrap()
            .set_field(2)
            .unwrap()
            .set_field(0)
            .unwrap();
        assert_eq!(
            proof.unwind_plans(),
            &[UnwindSitePlan {
                expr: ExprId(4),
                param: p0,
                plan: UnwindDropPlan::DropFields { elem_ty: elem, mask: expected_mask },
            }]
        );

        // 2. Missing field 1 on normal exit is rejected with `NotInitializedOnExit`.
        let ops_missing = [
            OutFlowOp::WriteField { expr: ExprId(10), param: p0, field: 0, field_count: 3 },
            OutFlowOp::WriteField { expr: ExprId(11), param: p0, field: 2, field_count: 3 },
        ];
        let blocks_missing = [OutFlowBlock { ops: &ops_missing }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &blocks_missing,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(12),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(12),
                param: p0,
                name,
                error: OutRefError::NotInitializedOnExit,
            })
        );

        // 3. Double-init of field 0 is rejected with `DoubleInitWithoutDrop`.
        let ops_double = [
            OutFlowOp::WriteField { expr: ExprId(20), param: p0, field: 0, field_count: 2 },
            OutFlowOp::WriteField { expr: ExprId(21), param: p0, field: 0, field_count: 2 },
            OutFlowOp::WriteField { expr: ExprId(22), param: p0, field: 1, field_count: 2 },
        ];
        let blocks_double = [OutFlowBlock { ops: &ops_double }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &blocks_double,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(23),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(21),
                param: p0,
                name,
                error: OutRefError::DoubleInitWithoutDrop,
            })
        );

        // 4. Reading uninitialized field 1 while only field 0 is initialized -> `ReadBeforeInit`.
        let ops_bad_read = [
            OutFlowOp::WriteField { expr: ExprId(30), param: p0, field: 0, field_count: 2 },
            OutFlowOp::ReadField { expr: ExprId(31), param: p0, field: 1 },
            OutFlowOp::WriteField { expr: ExprId(32), param: p0, field: 1, field_count: 2 },
        ];
        let blocks_bad_read = [OutFlowBlock { ops: &ops_bad_read }];
        assert_eq!(
            check_out_ref_flow(
                &OutFlowBody {
                    params: &params,
                    blocks: &blocks_bad_read,
                    entry: OutBlockId(0),
                    exit_expr: ExprId(33),
                },
                h.alloc()
            )
            .err(),
            Some(OutInitDiagnostic::Violation {
                expr: ExprId(31),
                param: p0,
                name,
                error: OutRefError::ReadBeforeInit,
            })
        );
    }

    #[test]
    fn typeck_out_ref_piecewise_struct_and_tuple_field_init_end_to_end() {
        use crate::body::{Expr, IntSuffix, Lit};
        use crate::diag::DiagCode;
        use crate::fixture::{Bb, Fx};
        use crate::ids::UintTy;
        use crate::infer::InferCtx;
        use crate::portable::PNode;
        use crate::world::Needs;
        use crate::{Outcome, check};

        let check_body = |fx: &Fx, bv: &crate::body::BodyView<'_>| -> std::vec::Vec<DiagCode> {
            let mut cx = InferCtx::new_in(heap().alloc());
            match check(bv, fx, &mut cx, &Needs::new_in(heap().alloc()), heap().alloc()) {
                Ok(Outcome::Done(ck)) => ck.diags.iter().map(|d| d.code).collect(),
                Ok(Outcome::Need(n)) => panic!("unexpected world miss: {:?}", n.questions),
                Err(e) => panic!("unexpected check error: {e:?}"),
            }
        };

        let mut fx = Fx::new();
        let u64_t = fx.ty(PNode::Uint(UintTy::U64));
        let unit_t = fx.unit();
        let pair_adt = fx.strukt("Pair", 0, &[("a", u64_t), ("b", u64_t)]);
        let pair_t = fx.adt(pair_adt, &[]);
        let tup_t = fx.tuple(&[u64_t, u64_t]);
        let out_u64 = fx.ty(PNode::OutRef(u64_t));
        let out_pair = fx.ty(PNode::OutRef(pair_t));
        let out_tup = fx.ty(PNode::OutRef(tup_t));

        let f_init_u64 = fx.func("init_u64", 0, &[out_u64], unit_t, Default::default());
        let f_pair = fx.func("init_pair", 0, &[out_pair], unit_t, Default::default());
        let f_tup = fx.func("init_tup", 0, &[out_tup], unit_t, Default::default());
        fx.finish();
        let _ = f_init_u64;

        // 1. Piecewise struct init `dst.a = 1; dst.b = 2;` succeeds cleanly.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let fa = b.e(Expr::Field { base: d1, name: Name::of("a") });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: fa, rhs: v1 });
            let s1 = b.semi(a1);
            let d2 = b.local(dst);
            let fb = b.e(Expr::Field { base: d2, name: Name::of("b") });
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a2 = b.e(Expr::Assign { lhs: fb, rhs: v2 });
            let s2 = b.semi(a2);
            let root = b.block(&[s1, s2], None);
            let diags = check_body(&fx, &b.view(f_pair, root));
            assert!(diags.is_empty(), "piecewise struct init must succeed, got: {diags:?}");
        }

        // 2. Missing field `dst.a = 1;` (forgetting `dst.b`) MUST fail with `DiagCode::OutRefInit`.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let fa = b.e(Expr::Field { base: d1, name: Name::of("a") });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: fa, rhs: v1 });
            let s1 = b.semi(a1);
            let root = b.block(&[s1], None);
            let diags = check_body(&fx, &b.view(f_pair, root));
            assert!(
                diags.contains(&DiagCode::OutRefInit),
                "missing field in piecewise struct init must fail with OutRefInit, got: {diags:?}"
            );
        }

        // 3. Double-init `dst.a = 1; dst.a = 2; dst.b = 3;` MUST fail with `DiagCode::OutRefInit`.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let fa1 = b.e(Expr::Field { base: d1, name: Name::of("a") });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: fa1, rhs: v1 });
            let s1 = b.semi(a1);
            let d2 = b.local(dst);
            let fa2 = b.e(Expr::Field { base: d2, name: Name::of("a") });
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a2 = b.e(Expr::Assign { lhs: fa2, rhs: v2 });
            let s2 = b.semi(a2);
            let d3 = b.local(dst);
            let fb = b.e(Expr::Field { base: d3, name: Name::of("b") });
            let v3 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a3 = b.e(Expr::Assign { lhs: fb, rhs: v3 });
            let s3 = b.semi(a3);
            let root = b.block(&[s1, s2, s3], None);
            let diags = check_body(&fx, &b.view(f_pair, root));
            assert!(
                diags.contains(&DiagCode::OutRefInit),
                "double-init of same field must fail with OutRefInit, got: {diags:?}"
            );
        }

        // 4. Field projection forwarding `init_u64(&out dst.a); dst.b = dst.a;` succeeds cleanly!
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let fa = b.e(Expr::Field { base: d1, name: Name::of("a") });
            let out_fa = b.e(Expr::OutRef { operand: fa });
            let callee = b.path(&["init_u64"]);
            let c1 = b.call(callee, &[out_fa]);
            let s1 = b.semi(c1);
            let d2 = b.local(dst);
            let fb = b.e(Expr::Field { base: d2, name: Name::of("b") });
            let d3 = b.local(dst);
            let fa_read = b.e(Expr::Field { base: d3, name: Name::of("a") });
            let a2 = b.e(Expr::Assign { lhs: fb, rhs: fa_read });
            let s2 = b.semi(a2);
            let root = b.block(&[s1, s2], None);
            let diags = check_body(&fx, &b.view(f_pair, root));
            assert!(
                diags.is_empty(),
                "forwarding `&out dst.a` and reading initialized `dst.a` must succeed, got: {diags:?}"
            );
        }

        // 5. Reading uninitialized sibling `dst.a = dst.b; dst.b = 1;` MUST fail with `DiagCode::OutRefInit`.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let fa = b.e(Expr::Field { base: d1, name: Name::of("a") });
            let d2 = b.local(dst);
            let fb_read = b.e(Expr::Field { base: d2, name: Name::of("b") });
            let a1 = b.e(Expr::Assign { lhs: fa, rhs: fb_read });
            let s1 = b.semi(a1);
            let d3 = b.local(dst);
            let fb = b.e(Expr::Field { base: d3, name: Name::of("b") });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a2 = b.e(Expr::Assign { lhs: fb, rhs: v1 });
            let s2 = b.semi(a2);
            let root = b.block(&[s1, s2], None);
            let diags = check_body(&fx, &b.view(f_pair, root));
            assert!(
                diags.contains(&DiagCode::OutRefInit),
                "reading uninitialized sibling field must fail with OutRefInit, got: {diags:?}"
            );
        }

        // 6. Piecewise tuple init `dst.0 = 1; dst.1 = 2;` succeeds cleanly.
        {
            let mut b = Bb::new();
            let dst = b.param("dst");
            let d1 = b.local(dst);
            let f0 = b.e(Expr::TupleField { base: d1, index: 0 });
            let v1 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a1 = b.e(Expr::Assign { lhs: f0, rhs: v1 });
            let s1 = b.semi(a1);
            let d2 = b.local(dst);
            let f1 = b.e(Expr::TupleField { base: d2, index: 1 });
            let v2 = b.e(Expr::Lit(Lit::Int(Some(IntSuffix::Uint(UintTy::U64)))));
            let a2 = b.e(Expr::Assign { lhs: f1, rhs: v2 });
            let s2 = b.semi(a2);
            let root = b.block(&[s1, s2], None);
            let diags = check_body(&fx, &b.view(f_tup, root));
            assert!(diags.is_empty(), "piecewise tuple init must succeed, got: {diags:?}");
        }
    }
}
