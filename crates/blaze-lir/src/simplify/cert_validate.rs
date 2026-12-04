//! Symbolic Proof-Carrying LIR Translation Validator (`blaze_lir::simplify::cert_validate`).
//!
//! Lowers single-entry pure/arithmetic/bitwise/branching SSA LIR functions (`View<'_>`) directly
//! into Blaze's in-process Lean 4 CIC IR (`blaze_cert::cic_ir::CicFn`) and invokes the
//! proof-producing LCF solver (`blaze_cert::cic_solver::prove_refinement`) inside
//! `blaze_cert::lean_kernel::KernelEnv`:
//!
//! 1. **Falsify-First**: runs deterministic boundary + seeded SplitMix64 evaluation before proof
//!    synthesis, catching miscompilations immediately as [`LirCertOutcome::Refuted`].
//! 2. **Symbolic Universal Proof**: synthesizes a concrete CIC proof term proving
//!    `∀ args, Outcome.Refines (after args) (before args)` across ALL $2^{64k}$ inputs (not merely
//!    sampled values), verified by `KernelEnv::verify_theorem` with zero rogue axioms.
//! 3. **Fresh-Kernel `.export` Round-Trip**: optionally exports and re-checks the portable Lean 4
//!    `.export` certificate in a fresh `KernelEnv`, tagged with a deterministic BLAKE3 fingerprint.
//!
//! Any LIR operation outside the pure scalar DAG subset (memory, calls, floats, vectors, or loops
//! with back-edges) returns a typed [`CertLowerError`] / [`LirCertOutcome::Unsupported`] naming
//! the exact operation or block (Rule 3: no silent fallback).
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic, explicit allocator only.

use core::fmt::{self, Write as _};

use blaze_cert::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratCert, PredId,
    prove_bv,
};
use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicTy, CicUnOp};
use blaze_cert::cic_solver::{ProveOpts, ProveVerdict, prove_refinement};
use blaze_cert::pcc::{
    EffectManifest, PccEnvelope, VerifiedArtifact, blake3_bytes, seal_bitvec_lrat,
    verify_pcc_envelope,
};
use blaze_own::{AString, AVec, Alloc};

use crate::{
    Block, IntCond, Op, Scalar, Ty, View,
    arith::{iconst_value, wide_value},
    func::SigId,
    op::Target,
};

/// Upper bound on CFG block visits during DAG lowering to guarantee bounded progress (Rule 18).
const MAX_LOWER_VISITS: u32 = 256;

/// Upper bound on emitted `CicExpr` nodes during DAG lowering (Rule 18).
const MAX_EXPR_NODES: usize = 4_096;

/// Static parameter names (`p0`..`p63`) so `CicParam<'a>` borrows `'static` strings with zero
/// extra allocations.
const PARAM_NAMES: [&str; 64] = [
    "p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7",
    "p8", "p9", "p10", "p11", "p12", "p13", "p14", "p15",
    "p16", "p17", "p18", "p19", "p20", "p21", "p22", "p23",
    "p24", "p25", "p26", "p27", "p28", "p29", "p30", "p31",
    "p32", "p33", "p34", "p35", "p36", "p37", "p38", "p39",
    "p40", "p41", "p42", "p43", "p44", "p45", "p46", "p47",
    "p48", "p49", "p50", "p51", "p52", "p53", "p54", "p55",
    "p56", "p57", "p58", "p59", "p60", "p61", "p62", "p63",
];

/// Why a LIR [`View`] could not be lowered into a pure [`CicFn`] (Rule 3: explicit typed refusal).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CertLowerError {
    /// The LIR function has no blocks or no instructions.
    EmptyFunction,
    /// Instruction `inst` uses an operation outside the pure scalar DAG subset (e.g., memory, call).
    UnsupportedOp { op: Op, inst: usize },
    /// Value or signature uses a type outside `{i1, i8, i16, i32, i64, ()}`.
    UnsupportedType { ty: Ty },
    /// Function signature or `return` returns more than one scalar value.
    UnsupportedMultiReturn { count: usize },
    /// Control-flow graph contains a cycle / back-edge targeting `block`.
    LoopNotSupported { block: Block },
    /// Entry block has more parameters than [`PARAM_NAMES`] supports.
    TooManyParams { count: usize },
    /// Acyclic path expansion exceeded the bounded lowering budget.
    ComplexityLimitExceeded { limit: u32 },
    /// Input LIR violated structural invariants expected of a verified function.
    MalformedIr { inst: usize, reason: &'static str },
}

impl fmt::Display for CertLowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CertLowerError::EmptyFunction => f.write_str("empty LIR function has no entry block"),
            CertLowerError::UnsupportedOp { op, inst } => {
                write!(f, "unsupported LIR op `{}` at instruction {inst}", op.name())
            }
            CertLowerError::UnsupportedType { ty } => {
                write!(f, "unsupported LIR type `{ty}` for CIC translation validation")
            }
            CertLowerError::UnsupportedMultiReturn { count } => {
                write!(f, "multi-value return ({count} values) is unsupported for CIC validation")
            }
            CertLowerError::LoopNotSupported { block } => {
                write!(f, "loop back-edge to {block} is unsupported by acyclic DAG lowering")
            }
            CertLowerError::TooManyParams { count } => {
                write!(f, "function has {count} entry params (max {})", PARAM_NAMES.len())
            }
            CertLowerError::ComplexityLimitExceeded { limit } => {
                write!(f, "DAG lowering exceeded bounded complexity limit ({limit})")
            }
            CertLowerError::MalformedIr { inst, reason } => {
                write!(f, "malformed LIR at instruction {inst}: {reason}")
            }
        }
    }
}

impl core::error::Error for CertLowerError {}

/// Deterministic options for [`certify_lir_equivalence`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CertValidateOpts {
    /// Deterministic solver fuel budget.
    pub fuel: u32,
    /// Explicit PRNG seed for falsify-first sampling and solver tie-breaking (Rule 75).
    pub seed: u64,
    /// When `true`, export the proved theorem to Lean 4 `.export` format and re-check in a fresh
    /// `KernelEnv`.
    pub round_trip_export: bool,
    /// Number of seeded SplitMix64 falsify-first samples before proof synthesis.
    pub falsify_samples: u32,
}

impl CertValidateOpts {
    /// Fast deterministic default suitable for unit tests and incremental pass validation.
    pub const fn default_fast() -> Self {
        Self {
            fuel: 8_000,
            seed: 0x9e37_79b9_7f4a_7c15,
            round_trip_export: true,
            falsify_samples: 128,
        }
    }

    /// Converts these options to `blaze_cert::cic_solver::ProveOpts`.
    pub const fn to_prove_opts(self) -> ProveOpts {
        ProveOpts {
            fuel: self.fuel,
            seed: self.seed,
            check_vacuity: false,
            round_trip_export: self.round_trip_export,
            falsify_samples: self.falsify_samples,
        }
    }
}

impl Default for CertValidateOpts {
    fn default() -> Self {
        Self::default_fast()
    }
}

/// Kernel-verified symbolic translation validation certificate for a LIR pass.
#[derive(Debug)]
pub struct LirProofCert<'a> {
    pub pass_name: AString<'a>,
    pub export_text: AString<'a>,
    pub axioms: AVec<'a, AString<'a>>,
    pub proof_steps: u32,
    pub fuel_used: u32,
    pub round_trip_verified: bool,
    pub fingerprint: u64,
}

/// Result of [`certify_lir_equivalence`].
#[derive(Debug)]
pub enum LirCertOutcome<'a> {
    /// Equivalence/refinement proved symbolically across all inputs inside `KernelEnv`.
    Certified(LirProofCert<'a>),
    /// Miscompilation caught by falsification, vacuity check, or signature mismatch.
    Refuted { reason: AString<'a> },
    /// Falsification found no bug, but proof search exhausted `fuel` with open subgoals.
    Open { remaining_goals: AString<'a>, fuel_used: u32 },
    /// One of the functions uses an operation/CFG outside the pure scalar DAG subset.
    Unsupported { reason: AString<'a> },
}

impl LirCertOutcome<'_> {
    /// `true` iff the pass was symbolically certified inside `KernelEnv`.
    #[inline]
    pub fn is_certified(&self) -> bool {
        matches!(self, LirCertOutcome::Certified(_))
    }

    /// `true` iff a miscompilation counterexample or mismatch refuted the pass.
    #[inline]
    pub fn is_refuted(&self) -> bool {
        matches!(self, LirCertOutcome::Refuted { .. })
    }
}

#[inline]
const fn width_mask(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

#[inline]
fn lower_ty(ty: Ty) -> Result<CicTy, CertLowerError> {
    if !ty.is_scalar() {
        return Err(CertLowerError::UnsupportedType { ty });
    }
    match ty.elem() {
        Scalar::I1 => Ok(CicTy::Bool),
        Scalar::I8 => Ok(CicTy::Uint(8)),
        Scalar::I16 => Ok(CicTy::Uint(16)),
        Scalar::I32 => Ok(CicTy::Uint(32)),
        Scalar::I64 => Ok(CicTy::Uint(64)),
        _ => Err(CertLowerError::UnsupportedType { ty }),
    }
}

struct LowerCtx<'a> {
    cic: CicFn<'a>,
    val_env: AVec<'a, Option<CicExprId>>,
    visiting: AVec<'a, bool>,
    undo: AVec<'a, (usize, Option<CicExprId>)>,
    visits: u32,
    alloc: Alloc<'a>,
}

impl<'a> LowerCtx<'a> {
    #[inline]
    fn push(&mut self, expr: CicExpr) -> Result<CicExprId, CertLowerError> {
        if self.cic.exprs.len() >= MAX_EXPR_NODES {
            return Err(CertLowerError::ComplexityLimitExceeded {
                limit: u32::try_from(MAX_EXPR_NODES).unwrap_or(u32::MAX),
            });
        }
        Ok(self.cic.push_expr(expr))
    }

    #[inline]
    fn bind(&mut self, inst: usize, expr: CicExprId) {
        if let Some(slot) = self.val_env.get_mut(inst) {
            let prev = *slot;
            self.undo.push((inst, prev));
            *slot = Some(expr);
        }
    }

    #[inline]
    fn lookup(&self, inst: usize, at_inst: usize) -> Result<CicExprId, CertLowerError> {
        self.val_env
            .get(inst)
            .copied()
            .flatten()
            .ok_or(CertLowerError::MalformedIr {
                inst: at_inst,
                reason: "operand used before definition in DAG lowering",
            })
    }

    fn unwind(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((idx, prev)) = self.undo.pop()
                && let Some(slot) = self.val_env.get_mut(idx)
            {
                *slot = prev;
            }
        }
    }

    #[inline]
    fn mask_if_narrow(&mut self, expr: CicExprId, bits: u32) -> Result<CicExprId, CertLowerError> {
        if bits >= 64 {
            return Ok(expr);
        }
        let m = self.push(CicExpr::UintLit(width_mask(bits)))?;
        self.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: expr, rhs: m })
    }

    #[inline]
    fn mask_shift_amt(&mut self, amt: CicExprId, bits: u32) -> Result<CicExprId, CertLowerError> {
        if let Some(CicExpr::UintLit(k)) = self.cic.expr(amt)
            && k < u64::from(bits)
        {
            return Ok(amt);
        }
        let m = self.push(CicExpr::UintLit(u64::from(bits - 1)))?;
        self.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: amt, rhs: m })
    }
}

/// Lowers a single-entry pure scalar SSA DAG LIR [`View`] into a [`CicFn`].
///
/// Rejects loops, memory operations, calls, floats, vectors, and multi-value returns with a typed
/// [`CertLowerError`] (Rule 3: no silent fallback).
pub fn lower_lir_to_cic<'a>(
    name: &str,
    view: View<'_>,
    alloc: Alloc<'a>,
) -> Result<CicFn<'a>, CertLowerError> {
    if view.blocks() == 0 || view.is_empty() {
        return Err(CertLowerError::EmptyFunction);
    }
    let sig_idx = usize::try_from(view.head.sig).unwrap_or(usize::MAX);
    if sig_idx >= view.sigs.len() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "function signature index out of bounds",
        });
    }
    let sig = view.sig(SigId(view.head.sig));
    let ret_ty = match sig.rets.len() {
        0 => CicTy::Unit,
        1 => lower_ty(Ty(sig.rets[0].ty))?,
        count => return Err(CertLowerError::UnsupportedMultiReturn { count }),
    };

    let entry_params = view.params(Block(0));
    if entry_params.len() > PARAM_NAMES.len() {
        return Err(CertLowerError::TooManyParams { count: entry_params.len() });
    }

    let mut cic = CicFn::new_in(name, ret_ty, alloc);
    let mut val_env: AVec<'a, Option<CicExprId>> = AVec::with_capacity_in(view.len(), alloc);
    for _ in 0..view.len() {
        val_env.push(None);
    }
    for (idx, inst) in entry_params.enumerate() {
        let ty = lower_ty(Ty(view.tys[inst]))?;
        let pid = cic.add_param(PARAM_NAMES[idx], ty);
        let expr = cic.push_expr(CicExpr::Param(pid));
        val_env[inst] = Some(expr);
    }

    let mut visiting: AVec<'a, bool> = AVec::with_capacity_in(view.blocks(), alloc);
    for _ in 0..view.blocks() {
        visiting.push(false);
    }
    let undo: AVec<'a, (usize, Option<CicExprId>)> = AVec::new_in(alloc);

    let mut ctx = LowerCtx { cic, val_env, visiting, undo, visits: 0, alloc };
    let body = lower_block(view, Block(0), ret_ty, &mut ctx)?;
    ctx.cic.set_body(body);
    Ok(ctx.cic)
}

fn lower_target<'a>(
    view: View<'_>,
    target: Target<'_>,
    ret_ty: CicTy,
    at_inst: usize,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    if target.block.index() >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch target block index out of bounds",
        });
    }
    let params = view.params(target.block);
    if params.len() != target.args.len() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch argument count does not match target block param count",
        });
    }
    // Evaluate all incoming arguments in the predecessor environment before binding target params.
    let mut arg_exprs: AVec<'a, CicExprId> = AVec::with_capacity_in(target.args.len(), ctx.alloc);
    for arg in target.args.iter() {
        arg_exprs.push(ctx.lookup(arg.index(), at_inst)?);
    }
    let undo_mark = ctx.undo.len();
    for (p_inst, &arg_expr) in params.zip(arg_exprs.iter()) {
        ctx.bind(p_inst, arg_expr);
    }
    let res = lower_block(view, target.block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    res
}

fn lower_block<'a>(
    view: View<'_>,
    block: Block,
    ret_ty: CicTy,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let bi = block.index();
    if bi >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "block index out of bounds",
        });
    }
    if ctx.visiting[bi] {
        return Err(CertLowerError::LoopNotSupported { block });
    }
    ctx.visits = ctx.visits.saturating_add(1);
    if ctx.visits > MAX_LOWER_VISITS {
        return Err(CertLowerError::ComplexityLimitExceeded { limit: MAX_LOWER_VISITS });
    }
    ctx.visiting[bi] = true;
    let undo_mark = ctx.undo.len();
    let res = lower_block_inner(view, block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    ctx.visiting[bi] = false;
    res
}

fn wrap_assumes<'a>(
    assumes: &[CicExprId],
    mut body: CicExprId,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    for &cond in assumes.iter().rev() {
        let ub = ctx.push(CicExpr::Ub)?;
        body = ctx.push(CicExpr::Select { cond, then_val: body, else_val: ub })?;
    }
    Ok(body)
}

fn lower_block_inner<'a>(
    view: View<'_>,
    block: Block,
    ret_ty: CicTy,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let mut assumes: AVec<'a, CicExprId> = AVec::new_in(ctx.alloc);
    for inst in view.block(block) {
        let op = view.op(inst);
        match op {
            Op::Param => {}
            Op::Assume => {
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                assumes.push(cond);
            }
            Op::Iconst => {
                let ty = Ty(view.tys[inst]);
                let cic_ty = lower_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let raw = iconst_value(view.data[inst], width);
                let expr = if cic_ty == CicTy::Bool {
                    ctx.push(CicExpr::BoolLit((raw & 1) != 0))?
                } else {
                    ctx.push(CicExpr::UintLit(u64::try_from(raw).unwrap_or(0)))?
                };
                ctx.bind(inst, expr);
            }
            Op::IconstWide => {
                let ty = Ty(view.tys[inst]);
                let cic_ty = lower_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let mut ops = view.operands(inst);
                let raw = wide_value(ops.constant(), width);
                let expr = if cic_ty == CicTy::Bool {
                    ctx.push(CicExpr::BoolLit((raw & 1) != 0))?
                } else {
                    ctx.push(CicExpr::UintLit(u64::try_from(raw).unwrap_or(0)))?
                };
                ctx.bind(inst, expr);
            }
            Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr => {
                let expr = lower_binary(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            Op::Neg | Op::Not => {
                let expr = lower_unary(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            Op::Icmp => {
                let expr = lower_icmp(view, inst, ctx)?;
                ctx.bind(inst, expr);
            }
            Op::Select => {
                let ty = Ty(view.tys[inst]);
                let _ = lower_ty(ty)?;
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                let then_val = ctx.lookup(ops.value().index(), inst)?;
                let else_val = ctx.lookup(ops.value().index(), inst)?;
                let expr = ctx.push(CicExpr::Select { cond, then_val, else_val })?;
                ctx.bind(inst, expr);
            }
            Op::Zext | Op::Sext | Op::Trunc => {
                let expr = lower_convert(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            Op::Freeze => {
                let ty = Ty(view.tys[inst]);
                let _ = lower_ty(ty)?;
                let mut ops = view.operands(inst);
                let val = ctx.lookup(ops.value().index(), inst)?;
                ctx.bind(inst, val);
            }
            Op::Return => {
                let mut ops = view.operands(inst);
                let vals = ops.values();
                let res = match (vals.len(), ret_ty) {
                    (0, CicTy::Unit) => ctx.push(CicExpr::UintLit(0))?,
                    (1, _) => ctx.lookup(vals.get(0).index(), inst)?,
                    (count, _) => return Err(CertLowerError::UnsupportedMultiReturn { count }),
                };
                return wrap_assumes(&assumes, res, ctx);
            }
            Op::Trap => {
                let trap = ctx.push(CicExpr::Trap)?;
                return wrap_assumes(&assumes, trap, ctx);
            }
            Op::Unreachable => {
                let ub = ctx.push(CicExpr::Ub)?;
                return wrap_assumes(&assumes, ub, ctx);
            }
            Op::Jump => {
                let mut ops = view.operands(inst);
                let target = ops.target();
                let res = lower_target(view, target, ret_ty, inst, ctx)?;
                return wrap_assumes(&assumes, res, ctx);
            }
            Op::Br => {
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                let then_target = ops.target();
                let else_target = ops.target();
                let then_val = lower_target(view, then_target, ret_ty, inst, ctx)?;
                let else_val = lower_target(view, else_target, ret_ty, inst, ctx)?;
                let res = ctx.push(CicExpr::Select { cond, then_val, else_val })?;
                return wrap_assumes(&assumes, res, ctx);
            }
            Op::Switch => {
                let mut ops = view.operands(inst);
                let scrut_val = ops.value();
                let scrut_ty = view.ty(scrut_val);
                let scrut_cic_ty = lower_ty(scrut_ty)?;
                let scrut_width = scrut_ty.bits(view.head.ptr_bits);
                let scrut_expr = ctx.lookup(scrut_val.index(), inst)?;
                let default_target = ops.target();
                let cases = ops.cases(scrut_val);
                let mut case_list: AVec<'a, (u64, Target<'_>)> = AVec::new_in(ctx.alloc);
                for (words, tgt) in cases {
                    let k = u64::try_from(wide_value(words, scrut_width)).unwrap_or(0);
                    case_list.push((k, tgt));
                }
                let mut acc = lower_target(view, default_target, ret_ty, inst, ctx)?;
                for &(k, tgt) in case_list.iter().rev() {
                    let arm_val = lower_target(view, tgt, ret_ty, inst, ctx)?;
                    let lit = if scrut_cic_ty == CicTy::Bool {
                        ctx.push(CicExpr::BoolLit((k & 1) != 0))?
                    } else {
                        ctx.push(CicExpr::UintLit(k))?
                    };
                    let cond = ctx.push(CicExpr::BinOp {
                        op: CicBinOp::Eq,
                        lhs: scrut_expr,
                        rhs: lit,
                    })?;
                    acc = ctx.push(CicExpr::Select { cond, then_val: arm_val, else_val: acc })?;
                }
                return wrap_assumes(&assumes, acc, ctx);
            }
            _ => return Err(CertLowerError::UnsupportedOp { op, inst }),
        }
    }
    Err(CertLowerError::MalformedIr {
        inst: view.block(block).start,
        reason: "block ended without a terminator",
    })
}

fn lower_unary<'a>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let ty = Ty(view.tys[inst]);
    let cic_ty = lower_ty(ty)?;
    let bits = ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let arg = ctx.lookup(ops.value().index(), inst)?;
    match (op, cic_ty) {
        (Op::Not, CicTy::Bool) => ctx.push(CicExpr::UnOp { op: CicUnOp::Not, arg }),
        (Op::Neg, CicTy::Bool) => Ok(arg),
        (Op::Not, _) => {
            let raw = ctx.push(CicExpr::UnOp { op: CicUnOp::BitNot, arg })?;
            ctx.mask_if_narrow(raw, bits)
        }
        (Op::Neg, _) => {
            let raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg })?;
            ctx.mask_if_narrow(raw, bits)
        }
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

fn lower_binary<'a>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let ty = Ty(view.tys[inst]);
    let cic_ty = lower_ty(ty)?;
    let bits = ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let lhs = ctx.lookup(ops.value().index(), inst)?;
    let rhs = ctx.lookup(ops.value().index(), inst)?;

    if cic_ty == CicTy::Bool {
        return match op {
            Op::And | Op::Mul => ctx.push(CicExpr::BinOp { op: CicBinOp::And, lhs, rhs }),
            Op::Or => ctx.push(CicExpr::BinOp { op: CicBinOp::Or, lhs, rhs }),
            Op::Xor | Op::Add | Op::Sub => {
                ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs, rhs })
            }
            _ => Err(CertLowerError::UnsupportedOp { op, inst }),
        };
    }

    match op {
        Op::Add => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Add, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        Op::Sub => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Sub, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        Op::Mul => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Mul, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        Op::And => ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs, rhs }),
        Op::Or => ctx.push(CicExpr::BinOp { op: CicBinOp::BitOr, lhs, rhs }),
        Op::Xor => ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs, rhs }),
        Op::Shl => {
            let amt = ctx.mask_shift_amt(rhs, bits)?;
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Shl, lhs, rhs: amt })?;
            ctx.mask_if_narrow(raw, bits)
        }
        Op::Lshr => {
            let amt = ctx.mask_shift_amt(rhs, bits)?;
            ctx.push(CicExpr::BinOp { op: CicBinOp::Shr, lhs, rhs: amt })
        }
        Op::Ashr => {
            let amt = ctx.mask_shift_amt(rhs, bits)?;
            let lshr = ctx.push(CicExpr::BinOp { op: CicBinOp::Shr, lhs, rhs: amt })?;
            let sign_bit = ctx.push(CicExpr::UintLit(1u64 << (bits - 1)))?;
            let zero = ctx.push(CicExpr::UintLit(0))?;
            let sign_masked = ctx.push(CicExpr::BinOp {
                op: CicBinOp::BitAnd,
                lhs,
                rhs: sign_bit,
            })?;
            let is_neg = ctx.push(CicExpr::BinOp {
                op: CicBinOp::Ne,
                lhs: sign_masked,
                rhs: zero,
            })?;
            let mask_val = ctx.push(CicExpr::UintLit(width_mask(bits)))?;
            let shifted_mask = ctx.push(CicExpr::BinOp {
                op: CicBinOp::Shr,
                lhs: mask_val,
                rhs: amt,
            })?;
            let inv_mask = ctx.push(CicExpr::UnOp { op: CicUnOp::BitNot, arg: shifted_mask })?;
            let fill = ctx.mask_if_narrow(inv_mask, bits)?;
            let filled = ctx.push(CicExpr::BinOp { op: CicBinOp::BitOr, lhs: lshr, rhs: fill })?;
            ctx.push(CicExpr::Select { cond: is_neg, then_val: filled, else_val: lshr })
        }
        Op::Udiv => ctx.push(CicExpr::BinOp { op: CicBinOp::Div, lhs, rhs }),
        Op::Urem => ctx.push(CicExpr::BinOp { op: CicBinOp::Rem, lhs, rhs }),
        Op::Sdiv | Op::Srem => lower_signed_div_rem(op, lhs, rhs, bits, ctx),
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

fn lower_signed_div_rem<'a>(
    op: Op,
    lhs: CicExprId,
    rhs: CicExprId,
    bits: u32,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let sign_mask_u64 = 1u64 << (bits - 1);
    let all_ones_u64 = width_mask(bits);
    let zero = ctx.push(CicExpr::UintLit(0))?;
    let sign_bit = ctx.push(CicExpr::UintLit(sign_mask_u64))?;
    let neg_one = ctx.push(CicExpr::UintLit(all_ones_u64))?;

    let rhs_zero = ctx.push(CicExpr::BinOp { op: CicBinOp::Eq, lhs: rhs, rhs: zero })?;
    let lhs_min = ctx.push(CicExpr::BinOp { op: CicBinOp::Eq, lhs, rhs: sign_bit })?;
    let rhs_neg_one = ctx.push(CicExpr::BinOp { op: CicBinOp::Eq, lhs: rhs, rhs: neg_one })?;
    let is_overflow = ctx.push(CicExpr::BinOp {
        op: CicBinOp::And,
        lhs: lhs_min,
        rhs: rhs_neg_one,
    })?;

    let a_sign = ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs, rhs: sign_bit })?;
    let a_neg = ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs: a_sign, rhs: zero })?;
    let b_sign = ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: rhs, rhs: sign_bit })?;
    let b_neg = ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs: b_sign, rhs: zero })?;

    let neg_a_raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg: lhs })?;
    let neg_a = ctx.mask_if_narrow(neg_a_raw, bits)?;
    let abs_a = ctx.push(CicExpr::Select { cond: a_neg, then_val: neg_a, else_val: lhs })?;

    let neg_b_raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg: rhs })?;
    let neg_b = ctx.mask_if_narrow(neg_b_raw, bits)?;
    let abs_b = ctx.push(CicExpr::Select { cond: b_neg, then_val: neg_b, else_val: rhs })?;

    let trap = ctx.push(CicExpr::Trap)?;
    if op == Op::Sdiv {
        let q = ctx.push(CicExpr::BinOp { op: CicBinOp::Div, lhs: abs_a, rhs: abs_b })?;
        let neg_q_raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg: q })?;
        let neg_q = ctx.mask_if_narrow(neg_q_raw, bits)?;
        let diff_sign = ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs: a_neg, rhs: b_neg })?;
        let signed_q =
            ctx.push(CicExpr::Select { cond: diff_sign, then_val: neg_q, else_val: q })?;
        let bad = ctx.push(CicExpr::BinOp {
            op: CicBinOp::Or,
            lhs: rhs_zero,
            rhs: is_overflow,
        })?;
        ctx.push(CicExpr::Select { cond: bad, then_val: trap, else_val: signed_q })
    } else {
        let r = ctx.push(CicExpr::BinOp { op: CicBinOp::Rem, lhs: abs_a, rhs: abs_b })?;
        let neg_r_raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg: r })?;
        let neg_r = ctx.mask_if_narrow(neg_r_raw, bits)?;
        let signed_r = ctx.push(CicExpr::Select { cond: a_neg, then_val: neg_r, else_val: r })?;
        // Per LIR semantics (`arith.rs`): `MIN % -1` evaluates to `0`, only division by zero traps.
        let non_zero_res =
            ctx.push(CicExpr::Select { cond: is_overflow, then_val: zero, else_val: signed_r })?;
        ctx.push(CicExpr::Select { cond: rhs_zero, then_val: trap, else_val: non_zero_res })
    }
}

fn lower_icmp<'a>(
    view: View<'_>,
    inst: usize,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let mut ops = view.operands(inst);
    let cond = ops.int_cond();
    let lhs_v = ops.value();
    let rhs_v = ops.value();
    let op_ty = view.ty(lhs_v);
    let cic_ty = lower_ty(op_ty)?;
    let bits = op_ty.bits(view.head.ptr_bits);
    let lhs = ctx.lookup(lhs_v.index(), inst)?;
    let rhs = ctx.lookup(rhs_v.index(), inst)?;

    if cic_ty == CicTy::Bool {
        return match cond {
            IntCond::Eq => ctx.push(CicExpr::BinOp { op: CicBinOp::Eq, lhs, rhs }),
            IntCond::Ne => ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs, rhs }),
            // Unsigned i1: 0 < 1. Signed i1: 1 (-1) < 0.
            IntCond::Ult | IntCond::Sgt => {
                let not_l = ctx.push(CicExpr::UnOp { op: CicUnOp::Not, arg: lhs })?;
                ctx.push(CicExpr::BinOp { op: CicBinOp::And, lhs: not_l, rhs })
            }
            IntCond::Ule | IntCond::Sge => {
                ctx.push(CicExpr::BinOp { op: CicBinOp::Implies, lhs, rhs })
            }
            IntCond::Ugt | IntCond::Slt => {
                let not_r = ctx.push(CicExpr::UnOp { op: CicUnOp::Not, arg: rhs })?;
                ctx.push(CicExpr::BinOp { op: CicBinOp::And, lhs, rhs: not_r })
            }
            IntCond::Uge | IntCond::Sle => {
                ctx.push(CicExpr::BinOp { op: CicBinOp::Implies, lhs: rhs, rhs: lhs })
            }
        };
    }

    match cond {
        IntCond::Eq => ctx.push(CicExpr::BinOp { op: CicBinOp::Eq, lhs, rhs }),
        IntCond::Ne => ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs, rhs }),
        IntCond::Ult => ctx.push(CicExpr::BinOp { op: CicBinOp::Lt, lhs, rhs }),
        IntCond::Ule => ctx.push(CicExpr::BinOp { op: CicBinOp::Le, lhs, rhs }),
        IntCond::Ugt => ctx.push(CicExpr::BinOp { op: CicBinOp::Gt, lhs, rhs }),
        IntCond::Uge => ctx.push(CicExpr::BinOp { op: CicBinOp::Ge, lhs, rhs }),
        IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {
            // Exact order-preserving bijection between w-bit two's-complement and unsigned order:
            // toggle the sign bit `(1 << (bits - 1))` on both operands.
            let bias = ctx.push(CicExpr::UintLit(1u64 << (bits - 1)))?;
            let bl = ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs, rhs: bias })?;
            let br = ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs: rhs, rhs: bias })?;
            let cmp = match cond {
                IntCond::Slt => CicBinOp::Lt,
                IntCond::Sle => CicBinOp::Le,
                IntCond::Sgt => CicBinOp::Gt,
                _ => CicBinOp::Ge,
            };
            ctx.push(CicExpr::BinOp { op: cmp, lhs: bl, rhs: br })
        }
    }
}

fn lower_convert<'a>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut LowerCtx<'a>,
) -> Result<CicExprId, CertLowerError> {
    let dst_ty = Ty(view.tys[inst]);
    let dst_cic = lower_ty(dst_ty)?;
    let dst_bits = dst_ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let src_v = ops.value();
    let src_ty = view.ty(src_v);
    let src_cic = lower_ty(src_ty)?;
    let src_bits = src_ty.bits(view.head.ptr_bits);
    let src = ctx.lookup(src_v.index(), inst)?;

    match op {
        Op::Zext => {
            if src_cic == CicTy::Bool {
                let one = ctx.push(CicExpr::UintLit(1))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                ctx.push(CicExpr::Select { cond: src, then_val: one, else_val: zero })
            } else {
                ctx.mask_if_narrow(src, src_bits)
            }
        }
        Op::Trunc => {
            if dst_cic == CicTy::Bool {
                let one = ctx.push(CicExpr::UintLit(1))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                let lsb = ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: src, rhs: one })?;
                ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs: lsb, rhs: zero })
            } else {
                ctx.mask_if_narrow(src, dst_bits)
            }
        }
        Op::Sext => {
            if src_cic == CicTy::Bool {
                let all_ones = ctx.push(CicExpr::UintLit(width_mask(dst_bits)))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                ctx.push(CicExpr::Select { cond: src, then_val: all_ones, else_val: zero })
            } else if src_bits >= dst_bits {
                ctx.mask_if_narrow(src, dst_bits)
            } else {
                let src_mask_u64 = width_mask(src_bits);
                let ext_bits_u64 = width_mask(dst_bits) & !src_mask_u64;
                let low = ctx.mask_if_narrow(src, src_bits)?;
                let sign_bit = ctx.push(CicExpr::UintLit(1u64 << (src_bits - 1)))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                let sign_masked = ctx.push(CicExpr::BinOp {
                    op: CicBinOp::BitAnd,
                    lhs: low,
                    rhs: sign_bit,
                })?;
                let is_neg = ctx.push(CicExpr::BinOp {
                    op: CicBinOp::Ne,
                    lhs: sign_masked,
                    rhs: zero,
                })?;
                let ext = ctx.push(CicExpr::UintLit(ext_bits_u64))?;
                let extended =
                    ctx.push(CicExpr::BinOp { op: CicBinOp::BitOr, lhs: low, rhs: ext })?;
                ctx.push(CicExpr::Select { cond: is_neg, then_val: extended, else_val: low })
            }
        }
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

/// Computes a deterministic BLAKE3-derived 64-bit certificate fingerprint over `(pass_name,
/// export_text, solver_fingerprint)`.
fn cert_fingerprint(pass_name: &str, export_text: &str, solver_fp: u64) -> u64 {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze-lir-cert-v1:");
    hasher.update(pass_name.as_bytes());
    hasher.update(b":");
    hasher.update(export_text.as_bytes());
    hasher.update(&solver_fp.to_le_bytes());
    let digest = hasher.finalize();
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3],
        digest[4], digest[5], digest[6], digest[7],
    ])
}

fn attach_param_proofs<'a>(cic: &mut CicFn<'a>, proofs: &[super::semproof::ParamProof]) {
    for proof in proofs {
        let Some(param) = cic.params.get(proof.param_idx).copied() else {
            continue;
        };
        if !matches!(param.ty, CicTy::Uint(_)) {
            continue;
        }
        let Ok(pid) = u32::try_from(proof.param_idx) else {
            continue;
        };
        if proof.non_zero {
            let p = cic.push_expr(CicExpr::Param(pid));
            let z = cic.push_expr(CicExpr::UintLit(0));
            let nz = cic.push_expr(CicExpr::BinOp { op: CicBinOp::Ne, lhs: p, rhs: z });
            cic.add_requires(nz);
        }
        if let Some((lo, hi)) = proof.range
            && lo <= hi
        {
            let p = cic.push_expr(CicExpr::Param(pid));
            let lo_e = cic.push_expr(CicExpr::UintLit(lo));
            let ge = cic.push_expr(CicExpr::BinOp { op: CicBinOp::Ge, lhs: p, rhs: lo_e });
            let hi_e = cic.push_expr(CicExpr::UintLit(hi));
            let le = cic.push_expr(CicExpr::BinOp { op: CicBinOp::Le, lhs: p, rhs: hi_e });
            let in_range =
                cic.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: ge, rhs: le });
            cic.add_requires(in_range);
        }
    }
}

/// Proves semantic equivalence/refinement of `(before, after)` across ALL inputs inside
/// `blaze_cert::lean_kernel::KernelEnv`, optionally scoped to kernel-certified parameter facts.
pub(crate) fn certify_lir_equivalence_with_proofs<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    proofs: &[super::semproof::ParamProof],
    opts: CertValidateOpts,
    alloc: Alloc<'a>,
) -> LirCertOutcome<'a> {
    let mut before_cic = match lower_lir_to_cic("before", before, alloc) {
        Ok(f) => f,
        Err(err) => {
            let mut reason = AString::new_in(alloc);
            let _ = write!(&mut reason, "before: {err}");
            return LirCertOutcome::Unsupported { reason };
        }
    };
    let mut after_cic = match lower_lir_to_cic("after", after, alloc) {
        Ok(f) => f,
        Err(err) => {
            let mut reason = AString::new_in(alloc);
            let _ = write!(&mut reason, "after: {err}");
            return LirCertOutcome::Unsupported { reason };
        }
    };

    if before_cic.params.len() != after_cic.params.len() || before_cic.ret_ty != after_cic.ret_ty {
        let mut reason = AString::new_in(alloc);
        let _ = write!(
            &mut reason,
            "signature mismatch in pass `{pass_name}`: before ({} params -> {:?}) vs after ({} params -> {:?})",
            before_cic.params.len(),
            before_cic.ret_ty,
            after_cic.params.len(),
            after_cic.ret_ty,
        );
        return LirCertOutcome::Refuted { reason };
    }
    for (idx, (bp, ap)) in before_cic.params.iter().zip(after_cic.params.iter()).enumerate() {
        if bp.ty != ap.ty {
            let mut reason = AString::new_in(alloc);
            let _ = write!(
                &mut reason,
                "param {idx} type mismatch in pass `{pass_name}`: before {:?} vs after {:?}",
                bp.ty, ap.ty
            );
            return LirCertOutcome::Refuted { reason };
        }
    }

    if !proofs.is_empty() {
        match validate_pass_bv_lrat_with_proofs(
            pass_name,
            before,
            after,
            proofs,
            BvOpts {
                verify_fresh: opts.round_trip_export,
                ..BvOpts::default_fast()
            },
            alloc,
        ) {
            BvTranslationVerdict::Certified(bv_cert) => {
                let pcc_wire = blaze_cert::pcc::serialize_envelope(&bv_cert.envelope, alloc);
                let digest = bv_cert.verified.envelope_blake3();
                let raw_fp = u64::from_le_bytes([
                    digest[0], digest[1], digest[2], digest[3],
                    digest[4], digest[5], digest[6], digest[7],
                ]);
                let fp = cert_fingerprint(pass_name, pcc_wire.as_str(), raw_fp);
                return LirCertOutcome::Certified(LirProofCert {
                    pass_name: AString::from_str_in(pass_name, alloc),
                    export_text: pcc_wire,
                    axioms: AVec::new_in(alloc),
                    proof_steps: bv_cert.verified.checked_steps(),
                    fuel_used: bv_cert.lrat_cert.conflicts.max(1),
                    round_trip_verified: bv_cert.lrat_cert.fresh_verified,
                    fingerprint: fp,
                });
            }
            BvTranslationVerdict::Miscompiled(ce) => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(
                    &mut reason,
                    "pass `{pass_name}` refuted by exact bitvector solver: {:?}",
                    ce.bv_values.as_slice(),
                );
                return LirCertOutcome::Refuted { reason };
            }
            BvTranslationVerdict::BudgetExceeded { .. }
            | BvTranslationVerdict::Refused { .. } => {}
        }
        attach_param_proofs(&mut before_cic, proofs);
        attach_param_proofs(&mut after_cic, proofs);
    }

    match prove_refinement(pass_name, &before_cic, &after_cic, opts.to_prove_opts(), alloc) {
        ProveVerdict::Proved(cert) => {
            let fp = cert_fingerprint(pass_name, cert.export_text.as_str(), cert.fingerprint);
            LirCertOutcome::Certified(LirProofCert {
                pass_name: AString::from_str_in(pass_name, alloc),
                export_text: cert.export_text,
                axioms: cert.axioms,
                proof_steps: cert.proof_steps,
                fuel_used: cert.fuel_used,
                round_trip_verified: cert.round_trip_verified,
                fingerprint: fp,
            })
        }
        ProveVerdict::Refuted(cex) => {
            let mut reason = AString::new_in(alloc);
            let _ = write!(
                &mut reason,
                "pass `{pass_name}` refuted: {} (inputs={:?}, output={:?})",
                cex.reason,
                cex.inputs.as_slice(),
                cex.output,
            );
            LirCertOutcome::Refuted { reason }
        }
        ProveVerdict::Vacuous { reason } => LirCertOutcome::Refuted { reason },
        ProveVerdict::Open { remaining_goals, fuel_used } => {
            LirCertOutcome::Open { remaining_goals, fuel_used }
        }
        ProveVerdict::Refused { reason } => LirCertOutcome::Unsupported { reason },
    }
}

/// Symbolically certifies semantic equivalence/refinement of `(before, after)` across ALL
/// $2^{64k}$ inputs inside `blaze_cert::lean_kernel::KernelEnv`.
///
/// Falsifies first, then synthesizes a kernel-checked CIC proof term, audits axioms, and
/// optionally round-trips the `.export` certificate in a fresh `KernelEnv`.
pub fn certify_lir_equivalence<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    opts: CertValidateOpts,
    alloc: Alloc<'a>,
) -> LirCertOutcome<'a> {
    certify_lir_equivalence_with_proofs(pass_name, before, after, &[], opts, alloc)
}

// =================================================================================================
// Exact 2's-Complement Bitvector CDCL+LRAT Translation Validation + BLAZE-PCC-V1 Sealing
// =================================================================================================

/// Cryptographically sealed, LRAT-verified exact 2's-complement bitvector translation validation
/// certificate for a LIR optimization pass (`BLAZE-PCC-V1`).
#[derive(Debug)]
pub struct BvTranslationCert<'a> {
    pub pass_name: AString<'a>,
    pub before_blake3: [u8; 32],
    pub after_blake3: [u8; 32],
    pub lrat_cert: LratCert<'a>,
    pub envelope: PccEnvelope<'a>,
    pub verified: VerifiedArtifact<'a>,
}

/// Result of exact 2's-complement bitvector CDCL+LRAT translation validation
/// ([`validate_pass_bv_lrat`]).
#[derive(Debug)]
pub enum BvTranslationVerdict<'a> {
    /// Pass proved equivalent across all bit patterns, LRAT-checked, and sealed into a
    /// [`VerifiedArtifact`].
    Certified(BvTranslationCert<'a>),
    /// Pass miscompiled: concrete bitvector/boolean assignment where `before` and `after` disagree.
    Miscompiled(BvCounterexample<'a>),
    /// Bounded CDCL conflict budget exceeded without proving or refuting.
    BudgetExceeded { conflicts: u32 },
    /// Input function or signature is outside the pure scalar bitvector DAG subset, or
    /// bit-blasting / PCC verification refused it with a named reason.
    Refused { reason: AString<'a> },
}

impl BvTranslationVerdict<'_> {
    /// `true` iff the pass was bitvector-certified and PCC-sealed into a [`VerifiedArtifact`].
    #[inline]
    pub fn is_certified(&self) -> bool {
        matches!(self, BvTranslationVerdict::Certified(_))
    }

    /// `true` iff CDCL found a concrete counterexample refuting the pass.
    #[inline]
    pub fn is_miscompiled(&self) -> bool {
        matches!(self, BvTranslationVerdict::Miscompiled(_))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BvScalarTy {
    Unit,
    Bool,
    Bits(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BvVal {
    Unit,
    Bool(PredId),
    Bv { id: BvId, width: u8, known_const: Option<u64> },
}

#[derive(Clone, Copy, Debug)]
struct BvOutcome {
    val: BvVal,
    /// `Some(p)` iff execution traps when `p` holds; `None` means statically trap-free.
    trap: Option<PredId>,
    /// `Some(p)` iff execution reaches UB / violated `assume` when `p` holds; `None` means UB-free.
    ub: Option<PredId>,
}

#[inline]
fn lower_bv_ty(ty: Ty) -> Result<BvScalarTy, CertLowerError> {
    if !ty.is_scalar() {
        return Err(CertLowerError::UnsupportedType { ty });
    }
    match ty.elem() {
        Scalar::I1 => Ok(BvScalarTy::Bool),
        Scalar::I8 => Ok(BvScalarTy::Bits(8)),
        Scalar::I16 => Ok(BvScalarTy::Bits(16)),
        Scalar::I32 => Ok(BvScalarTy::Bits(32)),
        Scalar::I64 => Ok(BvScalarTy::Bits(64)),
        _ => Err(CertLowerError::UnsupportedType { ty }),
    }
}

fn lower_bv_ret_ty(view: View<'_>) -> Result<BvScalarTy, CertLowerError> {
    if view.blocks() == 0 || view.is_empty() {
        return Err(CertLowerError::EmptyFunction);
    }
    let sig_idx = usize::try_from(view.head.sig).unwrap_or(usize::MAX);
    if sig_idx >= view.sigs.len() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "function signature index out of bounds",
        });
    }
    let sig = view.sig(SigId(view.head.sig));
    match sig.rets.len() {
        0 => Ok(BvScalarTy::Unit),
        1 => lower_bv_ty(Ty(sig.rets[0].ty)),
        count => Err(CertLowerError::UnsupportedMultiReturn { count }),
    }
}

struct BvLowerCtx<'a, 'b> {
    bv: &'b mut BvBuilder<'a>,
    val_env: AVec<'a, Option<BvVal>>,
    visiting: AVec<'a, bool>,
    undo: AVec<'a, (usize, Option<BvVal>)>,
    visits: u32,
    nodes: usize,
    alloc: Alloc<'a>,
}

impl<'a, 'b> BvLowerCtx<'a, 'b> {
    #[inline]
    fn bump_node(&mut self) -> Result<(), CertLowerError> {
        if self.nodes >= MAX_EXPR_NODES {
            return Err(CertLowerError::ComplexityLimitExceeded {
                limit: u32::try_from(MAX_EXPR_NODES).unwrap_or(u32::MAX),
            });
        }
        self.nodes += 1;
        Ok(())
    }

    #[inline]
    fn bind(&mut self, inst: usize, val: BvVal) {
        if let Some(slot) = self.val_env.get_mut(inst) {
            let prev = *slot;
            self.undo.push((inst, prev));
            *slot = Some(val);
        }
    }

    #[inline]
    fn lookup(&self, inst: usize, at_inst: usize) -> Result<BvVal, CertLowerError> {
        self.val_env
            .get(inst)
            .copied()
            .flatten()
            .ok_or(CertLowerError::MalformedIr {
                inst: at_inst,
                reason: "operand used before definition in bitvector DAG lowering",
            })
    }

    fn unwind(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((idx, prev)) = self.undo.pop()
                && let Some(slot) = self.val_env.get_mut(idx)
            {
                *slot = prev;
            }
        }
    }

    fn dummy_val(&mut self, ty: BvScalarTy) -> Result<BvVal, CertLowerError> {
        self.bump_node()?;
        match ty {
            BvScalarTy::Unit => Ok(BvVal::Unit),
            BvScalarTy::Bool => {
                let p = self.bv.pred_const(false);
                Ok(BvVal::Bool(p))
            }
            BvScalarTy::Bits(w) => {
                let id = self.bv.bv_const(0, w);
                Ok(BvVal::Bv { id, width: w, known_const: Some(0) })
            }
        }
    }
}

#[inline]
fn opt_pred_or(bv: &mut BvBuilder<'_>, a: Option<PredId>, b: Option<PredId>) -> Option<PredId> {
    match (a, b) {
        (None, None) => None,
        (Some(p), None) | (None, Some(p)) => Some(p),
        (Some(x), Some(y)) => {
            if x == y {
                Some(x)
            } else {
                Some(bv.pred_or(x, y))
            }
        }
    }
}

#[inline]
fn pred_ite(bv: &mut BvBuilder<'_>, cond: PredId, t: PredId, e: PredId) -> PredId {
    if t == e {
        return t;
    }
    let then_part = bv.pred_and(cond, t);
    let not_cond = bv.pred_not(cond);
    let else_part = bv.pred_and(not_cond, e);
    bv.pred_or(then_part, else_part)
}

#[inline]
fn opt_pred_ite(
    bv: &mut BvBuilder<'_>,
    cond: PredId,
    t: Option<PredId>,
    e: Option<PredId>,
) -> Option<PredId> {
    match (t, e) {
        (None, None) => None,
        (Some(tp), None) => Some(bv.pred_and(cond, tp)),
        (None, Some(ep)) => {
            let not_c = bv.pred_not(cond);
            Some(bv.pred_and(not_c, ep))
        }
        (Some(tp), Some(ep)) => Some(pred_ite(bv, cond, tp, ep)),
    }
}

fn bv_val_ite(
    bv: &mut BvBuilder<'_>,
    cond: PredId,
    then_val: BvVal,
    else_val: BvVal,
    at_inst: usize,
) -> Result<BvVal, CertLowerError> {
    match (then_val, else_val) {
        (BvVal::Unit, BvVal::Unit) => Ok(BvVal::Unit),
        (BvVal::Bool(t), BvVal::Bool(e)) => Ok(BvVal::Bool(pred_ite(bv, cond, t, e))),
        (
            BvVal::Bv { id: t, width: tw, known_const: tk },
            BvVal::Bv { id: e, width: ew, known_const: ek },
        ) if tw == ew => {
            if t == e {
                Ok(BvVal::Bv { id: t, width: tw, known_const: tk })
            } else {
                let res = bv.bv_ite(cond, t, e);
                let kc = if tk == ek { tk } else { None };
                Ok(BvVal::Bv { id: res, width: tw, known_const: kc })
            }
        }
        _ => Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "select/branch arms have mismatched bitvector types",
        }),
    }
}

fn merge_bv_outcomes(
    bv: &mut BvBuilder<'_>,
    cond: PredId,
    then_out: BvOutcome,
    else_out: BvOutcome,
    at_inst: usize,
) -> Result<BvOutcome, CertLowerError> {
    let val = bv_val_ite(bv, cond, then_out.val, else_out.val, at_inst)?;
    let trap = opt_pred_ite(bv, cond, then_out.trap, else_out.trap);
    let ub = opt_pred_ite(bv, cond, then_out.ub, else_out.ub);
    Ok(BvOutcome { val, trap, ub })
}

fn finish_block_outcome(
    bv: &mut BvBuilder<'_>,
    block_trap: Option<PredId>,
    block_ub: Option<PredId>,
    term: BvOutcome,
) -> BvOutcome {
    let gated_term_trap = match (block_ub, term.trap) {
        (_, None) => None,
        (None, Some(t)) => Some(t),
        (Some(u), Some(t)) => {
            let not_u = bv.pred_not(u);
            Some(bv.pred_and(not_u, t))
        }
    };
    let gated_term_ub = match (block_trap, term.ub) {
        (_, None) => None,
        (None, Some(u)) => Some(u),
        (Some(t), Some(u)) => {
            let not_t = bv.pred_not(t);
            Some(bv.pred_and(not_t, u))
        }
    };
    let trap = opt_pred_or(bv, block_trap, gated_term_trap);
    let ub = opt_pred_or(bv, block_ub, gated_term_ub);
    BvOutcome { val: term.val, trap, ub }
}

fn lower_view_into_bv<'a>(
    view: View<'_>,
    ret_ty: BvScalarTy,
    shared_params: &[BvVal],
    bv: &mut BvBuilder<'a>,
    alloc: Alloc<'a>,
) -> Result<BvOutcome, CertLowerError> {
    let mut val_env: AVec<'a, Option<BvVal>> = AVec::with_capacity_in(view.len(), alloc);
    for _ in 0..view.len() {
        val_env.push(None);
    }
    for (p_inst, &param_val) in view.params(Block(0)).zip(shared_params.iter()) {
        val_env[p_inst] = Some(param_val);
    }
    let mut visiting: AVec<'a, bool> = AVec::with_capacity_in(view.blocks(), alloc);
    for _ in 0..view.blocks() {
        visiting.push(false);
    }
    let undo: AVec<'a, (usize, Option<BvVal>)> = AVec::new_in(alloc);
    let mut ctx = BvLowerCtx { bv, val_env, visiting, undo, visits: 0, nodes: 0, alloc };
    lower_bv_block(view, Block(0), ret_ty, &mut ctx)
}

fn lower_bv_target<'a, 'b>(
    view: View<'_>,
    target: Target<'_>,
    ret_ty: BvScalarTy,
    at_inst: usize,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvOutcome, CertLowerError> {
    if target.block.index() >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch target block index out of bounds",
        });
    }
    let params = view.params(target.block);
    if params.len() != target.args.len() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch argument count does not match target block param count",
        });
    }
    let mut arg_vals: AVec<'a, BvVal> = AVec::with_capacity_in(target.args.len(), ctx.alloc);
    for arg in target.args.iter() {
        arg_vals.push(ctx.lookup(arg.index(), at_inst)?);
    }
    let undo_mark = ctx.undo.len();
    for (p_inst, &arg_val) in params.zip(arg_vals.iter()) {
        ctx.bind(p_inst, arg_val);
    }
    let res = lower_bv_block(view, target.block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    res
}

fn lower_bv_block<'a, 'b>(
    view: View<'_>,
    block: Block,
    ret_ty: BvScalarTy,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvOutcome, CertLowerError> {
    let bi = block.index();
    if bi >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "block index out of bounds",
        });
    }
    if ctx.visiting[bi] {
        return Err(CertLowerError::LoopNotSupported { block });
    }
    ctx.visits = ctx.visits.saturating_add(1);
    if ctx.visits > MAX_LOWER_VISITS {
        return Err(CertLowerError::ComplexityLimitExceeded { limit: MAX_LOWER_VISITS });
    }
    ctx.visiting[bi] = true;
    let undo_mark = ctx.undo.len();
    let res = lower_bv_block_inner(view, block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    ctx.visiting[bi] = false;
    res
}

fn lower_bv_block_inner<'a, 'b>(
    view: View<'_>,
    block: Block,
    ret_ty: BvScalarTy,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvOutcome, CertLowerError> {
    let mut block_trap: Option<PredId> = None;
    let mut block_ub: Option<PredId> = None;

    for inst in view.block(block) {
        let op = view.op(inst);
        match op {
            Op::Param => {}
            Op::Assume => {
                ctx.bump_node()?;
                let mut ops = view.operands(inst);
                let BvVal::Bool(cond) = ctx.lookup(ops.value().index(), inst)? else {
                    return Err(CertLowerError::MalformedIr {
                        inst,
                        reason: "assume condition must have i1 type",
                    });
                };
                let not_cond = ctx.bv.pred_not(cond);
                let gated_ub = match block_trap {
                    None => not_cond,
                    Some(t) => {
                        let not_t = ctx.bv.pred_not(t);
                        ctx.bv.pred_and(not_t, not_cond)
                    }
                };
                block_ub = opt_pred_or(ctx.bv, block_ub, Some(gated_ub));
            }
            Op::Iconst => {
                ctx.bump_node()?;
                let ty = Ty(view.tys[inst]);
                let bv_ty = lower_bv_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let raw = iconst_value(view.data[inst], width);
                let val = match bv_ty {
                    BvScalarTy::Bool => {
                        let p = ctx.bv.pred_const((raw & 1) != 0);
                        BvVal::Bool(p)
                    }
                    BvScalarTy::Bits(w) => {
                        let v = u64::try_from(raw).unwrap_or(0);
                        let masked = v & width_mask(u32::from(w));
                        let id = ctx.bv.bv_const(masked, w);
                        BvVal::Bv { id, width: w, known_const: Some(masked) }
                    }
                    BvScalarTy::Unit => return Err(CertLowerError::UnsupportedType { ty }),
                };
                ctx.bind(inst, val);
            }
            Op::IconstWide => {
                ctx.bump_node()?;
                let ty = Ty(view.tys[inst]);
                let bv_ty = lower_bv_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let mut ops = view.operands(inst);
                let raw = wide_value(ops.constant(), width);
                let val = match bv_ty {
                    BvScalarTy::Bool => {
                        let p = ctx.bv.pred_const((raw & 1) != 0);
                        BvVal::Bool(p)
                    }
                    BvScalarTy::Bits(w) => {
                        let v = u64::try_from(raw).unwrap_or(0);
                        let masked = v & width_mask(u32::from(w));
                        let id = ctx.bv.bv_const(masked, w);
                        BvVal::Bv { id, width: w, known_const: Some(masked) }
                    }
                    BvScalarTy::Unit => return Err(CertLowerError::UnsupportedType { ty }),
                };
                ctx.bind(inst, val);
            }
            Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Udiv
            | Op::Sdiv
            | Op::Urem
            | Op::Srem
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax => {
                let (val, op_trap) = lower_bv_binary(view, inst, op, ctx)?;
                if let Some(t) = op_trap {
                    let gated_trap = match block_ub {
                        None => t,
                        Some(u) => {
                            let not_u = ctx.bv.pred_not(u);
                            ctx.bv.pred_and(not_u, t)
                        }
                    };
                    block_trap = opt_pred_or(ctx.bv, block_trap, Some(gated_trap));
                }
                ctx.bind(inst, val);
            }
            Op::Neg | Op::Not => {
                let val = lower_bv_unary(view, inst, op, ctx)?;
                ctx.bind(inst, val);
            }
            Op::Icmp => {
                let val = lower_bv_icmp(view, inst, ctx)?;
                ctx.bind(inst, val);
            }
            Op::Select => {
                ctx.bump_node()?;
                let ty = Ty(view.tys[inst]);
                let _ = lower_bv_ty(ty)?;
                let mut ops = view.operands(inst);
                let BvVal::Bool(cond) = ctx.lookup(ops.value().index(), inst)? else {
                    return Err(CertLowerError::MalformedIr {
                        inst,
                        reason: "select condition must have i1 type",
                    });
                };
                let then_val = ctx.lookup(ops.value().index(), inst)?;
                let else_val = ctx.lookup(ops.value().index(), inst)?;
                let val = bv_val_ite(ctx.bv, cond, then_val, else_val, inst)?;
                ctx.bind(inst, val);
            }
            Op::Zext | Op::Sext | Op::Trunc => {
                let val = lower_bv_convert(view, inst, op, ctx)?;
                ctx.bind(inst, val);
            }
            Op::Freeze => {
                let ty = Ty(view.tys[inst]);
                let _ = lower_bv_ty(ty)?;
                let mut ops = view.operands(inst);
                let val = ctx.lookup(ops.value().index(), inst)?;
                ctx.bind(inst, val);
            }
            Op::Bitcast => {
                let dst_ty = lower_bv_ty(Ty(view.tys[inst]))?;
                let mut ops = view.operands(inst);
                let src_v = ops.value();
                let src_ty = lower_bv_ty(view.ty(src_v))?;
                if dst_ty != src_ty {
                    return Err(CertLowerError::UnsupportedOp { op, inst });
                }
                let val = ctx.lookup(src_v.index(), inst)?;
                ctx.bind(inst, val);
            }
            Op::Return => {
                let mut ops = view.operands(inst);
                let vals = ops.values();
                let val = match (vals.len(), ret_ty) {
                    (0, BvScalarTy::Unit) => BvVal::Unit,
                    (1, _) => ctx.lookup(vals.get(0).index(), inst)?,
                    (count, _) => return Err(CertLowerError::UnsupportedMultiReturn { count }),
                };
                let term = BvOutcome { val, trap: None, ub: None };
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term));
            }
            Op::Trap => {
                let dummy = ctx.dummy_val(ret_ty)?;
                let t = ctx.bv.pred_const(true);
                let term = BvOutcome { val: dummy, trap: Some(t), ub: None };
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term));
            }
            Op::Unreachable => {
                let dummy = ctx.dummy_val(ret_ty)?;
                let u = ctx.bv.pred_const(true);
                let term = BvOutcome { val: dummy, trap: None, ub: Some(u) };
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term));
            }
            Op::Jump => {
                let mut ops = view.operands(inst);
                let target = ops.target();
                let term = lower_bv_target(view, target, ret_ty, inst, ctx)?;
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term));
            }
            Op::Br => {
                ctx.bump_node()?;
                let mut ops = view.operands(inst);
                let BvVal::Bool(cond) = ctx.lookup(ops.value().index(), inst)? else {
                    return Err(CertLowerError::MalformedIr {
                        inst,
                        reason: "branch condition must have i1 type",
                    });
                };
                let then_target = ops.target();
                let else_target = ops.target();
                let then_out = lower_bv_target(view, then_target, ret_ty, inst, ctx)?;
                let else_out = lower_bv_target(view, else_target, ret_ty, inst, ctx)?;
                let term = merge_bv_outcomes(ctx.bv, cond, then_out, else_out, inst)?;
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term));
            }
            Op::Switch => {
                ctx.bump_node()?;
                let mut ops = view.operands(inst);
                let scrut_val = ops.value();
                let scrut_ty = view.ty(scrut_val);
                let _ = lower_bv_ty(scrut_ty)?;
                let scrut_width = scrut_ty.bits(view.head.ptr_bits);
                let scrut = ctx.lookup(scrut_val.index(), inst)?;
                let default_target = ops.target();
                let cases = ops.cases(scrut_val);
                let mut case_list: AVec<'a, (u64, Target<'_>)> = AVec::new_in(ctx.alloc);
                for (words, tgt) in cases {
                    let k = u64::try_from(wide_value(words, scrut_width)).unwrap_or(0);
                    case_list.push((k, tgt));
                }
                let mut acc = lower_bv_target(view, default_target, ret_ty, inst, ctx)?;
                for &(k, tgt) in case_list.iter().rev() {
                    ctx.bump_node()?;
                    let arm = lower_bv_target(view, tgt, ret_ty, inst, ctx)?;
                    let cond = match scrut {
                        BvVal::Bool(p) => {
                            if (k & 1) != 0 {
                                p
                            } else {
                                ctx.bv.pred_not(p)
                            }
                        }
                        BvVal::Bv { id, width, .. } => {
                            let lit = ctx.bv.bv_const(k, width);
                            ctx.bv.cmp(BvCmp::Eq, id, lit)
                        }
                        BvVal::Unit => {
                            return Err(CertLowerError::MalformedIr {
                                inst,
                                reason: "switch scrutinee cannot be unit",
                            });
                        }
                    };
                    acc = merge_bv_outcomes(ctx.bv, cond, arm, acc, inst)?;
                }
                return Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, acc));
            }
            _ => return Err(CertLowerError::UnsupportedOp { op, inst }),
        }
    }
    Err(CertLowerError::MalformedIr {
        inst: view.block(block).start,
        reason: "block ended without a terminator",
    })
}

fn lower_bv_unary<'a, 'b>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvVal, CertLowerError> {
    ctx.bump_node()?;
    let ty = Ty(view.tys[inst]);
    let bv_ty = lower_bv_ty(ty)?;
    let mut ops = view.operands(inst);
    let arg = ctx.lookup(ops.value().index(), inst)?;
    match (op, bv_ty, arg) {
        (Op::Not, BvScalarTy::Bool, BvVal::Bool(p)) => Ok(BvVal::Bool(ctx.bv.pred_not(p))),
        (Op::Neg, BvScalarTy::Bool, BvVal::Bool(p)) => Ok(BvVal::Bool(p)),
        (Op::Not, BvScalarTy::Bits(w), BvVal::Bv { id, width, .. }) if w == width => {
            let res = ctx.bv.bv_un(BvUnOp::Not, id);
            Ok(BvVal::Bv { id: res, width: w, known_const: None })
        }
        (Op::Neg, BvScalarTy::Bits(w), BvVal::Bv { id, width, .. }) if w == width => {
            let res = ctx.bv.bv_un(BvUnOp::Neg, id);
            Ok(BvVal::Bv { id: res, width: w, known_const: None })
        }
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

fn mask_bv_shift_amt(
    bv: &mut BvBuilder<'_>,
    rhs_id: BvId,
    rhs_const: Option<u64>,
    width: u8,
) -> BvId {
    let shift_mask = u64::from(width - 1);
    if let Some(k) = rhs_const {
        bv.bv_const(k & shift_mask, width)
    } else {
        let mask_id = bv.bv_const(shift_mask, width);
        bv.bv_bin(BvBinOp::BitAnd, rhs_id, mask_id)
    }
}

fn lower_bv_binary<'a, 'b>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<(BvVal, Option<PredId>), CertLowerError> {
    ctx.bump_node()?;
    let ty = Ty(view.tys[inst]);
    let bv_ty = lower_bv_ty(ty)?;
    let mut ops = view.operands(inst);
    let lhs = ctx.lookup(ops.value().index(), inst)?;
    let rhs = ctx.lookup(ops.value().index(), inst)?;

    if bv_ty == BvScalarTy::Bool {
        let (BvVal::Bool(a), BvVal::Bool(b)) = (lhs, rhs) else {
            return Err(CertLowerError::MalformedIr {
                inst,
                reason: "boolean binary op expects i1 operands",
            });
        };
        let p = match op {
            Op::And | Op::Mul => ctx.bv.pred_and(a, b),
            Op::Or => ctx.bv.pred_or(a, b),
            Op::Xor | Op::Add | Op::Sub => ctx.bv.pred_xor(a, b),
            Op::Shl | Op::Lshr | Op::Ashr => a,
            _ => return Err(CertLowerError::UnsupportedOp { op, inst }),
        };
        return Ok((BvVal::Bool(p), None));
    }

    let BvScalarTy::Bits(w) = bv_ty else {
        return Err(CertLowerError::UnsupportedType { ty });
    };
    let (
        BvVal::Bv { id: a, width: aw, .. },
        BvVal::Bv { id: b, width: bw, known_const: b_const },
    ) = (lhs, rhs)
    else {
        return Err(CertLowerError::MalformedIr {
            inst,
            reason: "integer binary op expects bitvector operands",
        });
    };
    if aw != w || bw != w {
        return Err(CertLowerError::MalformedIr {
            inst,
            reason: "binary op operand widths do not match result width",
        });
    }

    match op {
        Op::Add => {
            let id = ctx.bv.bv_bin(BvBinOp::Add, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Sub => {
            let id = ctx.bv.bv_bin(BvBinOp::Sub, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Mul => {
            let id = ctx.bv.bv_bin(BvBinOp::Mul, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::And => {
            let id = ctx.bv.bv_bin(BvBinOp::BitAnd, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Or => {
            let id = ctx.bv.bv_bin(BvBinOp::BitOr, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Xor => {
            let id = ctx.bv.bv_bin(BvBinOp::BitXor, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Shl => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::Shl, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Lshr => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::LShr, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Ashr => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::AShr, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Umin => {
            let lt = ctx.bv.cmp(BvCmp::Ult, a, b);
            let id = ctx.bv.bv_ite(lt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Umax => {
            let gt = ctx.bv.cmp(BvCmp::Ugt, a, b);
            let id = ctx.bv.bv_ite(gt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Smin => {
            let lt = ctx.bv.cmp(BvCmp::Slt, a, b);
            let id = ctx.bv.bv_ite(lt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Smax => {
            let gt = ctx.bv.cmp(BvCmp::Sgt, a, b);
            let id = ctx.bv.bv_ite(gt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        Op::Udiv | Op::Urem => {
            let bv_op = if op == Op::Udiv { BvBinOp::UDiv } else { BvBinOp::URem };
            let trap = match b_const {
                Some(k) if k != 0 => None,
                _ => {
                    let zero = ctx.bv.bv_const(0, w);
                    Some(ctx.bv.cmp(BvCmp::Eq, b, zero))
                }
            };
            let id = ctx.bv.bv_bin(bv_op, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, trap))
        }
        Op::Sdiv | Op::Srem => lower_bv_signed_div_rem(op, a, b, b_const, w, ctx),
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

fn lower_bv_signed_div_rem<'a, 'b>(
    op: Op,
    a: BvId,
    b: BvId,
    b_const: Option<u64>,
    width: u8,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<(BvVal, Option<PredId>), CertLowerError> {
    ctx.bump_node()?;
    let zero = ctx.bv.bv_const(0, width);
    let a_neg = ctx.bv.cmp(BvCmp::Slt, a, zero);
    let b_neg = ctx.bv.cmp(BvCmp::Slt, b, zero);
    let neg_a = ctx.bv.bv_un(BvUnOp::Neg, a);
    let abs_a = ctx.bv.bv_ite(a_neg, neg_a, a);
    let neg_b = ctx.bv.bv_un(BvUnOp::Neg, b);
    let abs_b = ctx.bv.bv_ite(b_neg, neg_b, b);

    let all_ones = width_mask(u32::from(width));
    let rhs_zero = match b_const {
        Some(k) if k != 0 => None,
        _ => Some(ctx.bv.cmp(BvCmp::Eq, b, zero)),
    };

    if op == Op::Sdiv {
        let q = ctx.bv.bv_bin(BvBinOp::UDiv, abs_a, abs_b);
        let neg_q = ctx.bv.bv_un(BvUnOp::Neg, q);
        let diff_sign = ctx.bv.pred_xor(a_neg, b_neg);
        let signed_q = ctx.bv.bv_ite(diff_sign, neg_q, q);
        let overflow = match b_const {
            Some(k) if k != all_ones => None,
            _ => {
                let min_bits = 1u64 << (u32::from(width) - 1);
                let min_v = ctx.bv.bv_const(min_bits, width);
                let neg_one = ctx.bv.bv_const(all_ones, width);
                let is_min = ctx.bv.cmp(BvCmp::Eq, a, min_v);
                let is_neg_one = ctx.bv.cmp(BvCmp::Eq, b, neg_one);
                Some(ctx.bv.pred_and(is_min, is_neg_one))
            }
        };
        let trap = opt_pred_or(ctx.bv, rhs_zero, overflow);
        Ok((BvVal::Bv { id: signed_q, width, known_const: None }, trap))
    } else {
        let r = ctx.bv.bv_bin(BvBinOp::URem, abs_a, abs_b);
        let neg_r = ctx.bv.bv_un(BvUnOp::Neg, r);
        let signed_r = ctx.bv.bv_ite(a_neg, neg_r, r);
        Ok((BvVal::Bv { id: signed_r, width, known_const: None }, rhs_zero))
    }
}

fn lower_bv_icmp<'a, 'b>(
    view: View<'_>,
    inst: usize,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvVal, CertLowerError> {
    ctx.bump_node()?;
    let mut ops = view.operands(inst);
    let cond = ops.int_cond();
    let lhs_v = ops.value();
    let rhs_v = ops.value();
    let op_ty = view.ty(lhs_v);
    let bv_ty = lower_bv_ty(op_ty)?;
    let lhs = ctx.lookup(lhs_v.index(), inst)?;
    let rhs = ctx.lookup(rhs_v.index(), inst)?;

    if bv_ty == BvScalarTy::Bool {
        let (BvVal::Bool(a), BvVal::Bool(b)) = (lhs, rhs) else {
            return Err(CertLowerError::MalformedIr {
                inst,
                reason: "boolean icmp expects i1 operands",
            });
        };
        let p = match cond {
            IntCond::Eq => ctx.bv.pred_iff(a, b),
            IntCond::Ne => ctx.bv.pred_xor(a, b),
            IntCond::Ult | IntCond::Sgt => {
                let not_a = ctx.bv.pred_not(a);
                ctx.bv.pred_and(not_a, b)
            }
            IntCond::Ule | IntCond::Sge => ctx.bv.pred_implies(a, b),
            IntCond::Ugt | IntCond::Slt => {
                let not_b = ctx.bv.pred_not(b);
                ctx.bv.pred_and(a, not_b)
            }
            IntCond::Uge | IntCond::Sle => ctx.bv.pred_implies(b, a),
        };
        return Ok(BvVal::Bool(p));
    }

    let (BvVal::Bv { id: a, width: aw, .. }, BvVal::Bv { id: b, width: bw, .. }) = (lhs, rhs)
    else {
        return Err(CertLowerError::MalformedIr {
            inst,
            reason: "integer icmp expects bitvector operands",
        });
    };
    if aw != bw {
        return Err(CertLowerError::MalformedIr {
            inst,
            reason: "icmp operands have mismatched bitvector widths",
        });
    }
    let bv_cmp = match cond {
        IntCond::Eq => BvCmp::Eq,
        IntCond::Ne => BvCmp::Ne,
        IntCond::Ult => BvCmp::Ult,
        IntCond::Ule => BvCmp::Ule,
        IntCond::Ugt => BvCmp::Ugt,
        IntCond::Uge => BvCmp::Uge,
        IntCond::Slt => BvCmp::Slt,
        IntCond::Sle => BvCmp::Sle,
        IntCond::Sgt => BvCmp::Sgt,
        IntCond::Sge => BvCmp::Sge,
    };
    let p = ctx.bv.cmp(bv_cmp, a, b);
    Ok(BvVal::Bool(p))
}

fn lower_bv_convert<'a, 'b>(
    view: View<'_>,
    inst: usize,
    op: Op,
    ctx: &mut BvLowerCtx<'a, 'b>,
) -> Result<BvVal, CertLowerError> {
    ctx.bump_node()?;
    let dst_ty = lower_bv_ty(Ty(view.tys[inst]))?;
    let mut ops = view.operands(inst);
    let src_v = ops.value();
    let _ = lower_bv_ty(view.ty(src_v))?;
    let src = ctx.lookup(src_v.index(), inst)?;

    match (op, src, dst_ty) {
        (Op::Zext, BvVal::Bool(p), BvScalarTy::Bits(dst_w)) => {
            let one = ctx.bv.bv_const(1, dst_w);
            let zero = ctx.bv.bv_const(0, dst_w);
            let id = ctx.bv.bv_ite(p, one, zero);
            Ok(BvVal::Bv { id, width: dst_w, known_const: None })
        }
        (Op::Zext, BvVal::Bv { id, width: src_w, known_const }, BvScalarTy::Bits(dst_w)) => {
            if dst_w > src_w {
                let res = ctx.bv.bv_zext(id, dst_w);
                Ok(BvVal::Bv { id: res, width: dst_w, known_const })
            } else if dst_w == src_w {
                Ok(BvVal::Bv { id, width: dst_w, known_const })
            } else {
                let res = ctx.bv.bv_trunc(id, dst_w);
                let kc = known_const.map(|k| k & width_mask(u32::from(dst_w)));
                Ok(BvVal::Bv { id: res, width: dst_w, known_const: kc })
            }
        }
        (Op::Sext, BvVal::Bool(p), BvScalarTy::Bits(dst_w)) => {
            let all_ones = ctx.bv.bv_const(width_mask(u32::from(dst_w)), dst_w);
            let zero = ctx.bv.bv_const(0, dst_w);
            let id = ctx.bv.bv_ite(p, all_ones, zero);
            Ok(BvVal::Bv { id, width: dst_w, known_const: None })
        }
        (Op::Sext, BvVal::Bv { id, width: src_w, .. }, BvScalarTy::Bits(dst_w)) => {
            if dst_w > src_w {
                let res = ctx.bv.bv_sext(id, dst_w);
                Ok(BvVal::Bv { id: res, width: dst_w, known_const: None })
            } else if dst_w == src_w {
                Ok(BvVal::Bv { id, width: dst_w, known_const: None })
            } else {
                let res = ctx.bv.bv_trunc(id, dst_w);
                Ok(BvVal::Bv { id: res, width: dst_w, known_const: None })
            }
        }
        (Op::Trunc, BvVal::Bv { id, width: src_w, .. }, BvScalarTy::Bool) => {
            let one = ctx.bv.bv_const(1, src_w);
            let lsb = ctx.bv.bv_bin(BvBinOp::BitAnd, id, one);
            let zero = ctx.bv.bv_const(0, src_w);
            let p = ctx.bv.cmp(BvCmp::Ne, lsb, zero);
            Ok(BvVal::Bool(p))
        }
        (Op::Trunc, BvVal::Bv { id, width: src_w, known_const }, BvScalarTy::Bits(dst_w)) => {
            if dst_w < src_w {
                let res = ctx.bv.bv_trunc(id, dst_w);
                let kc = known_const.map(|k| k & width_mask(u32::from(dst_w)));
                Ok(BvVal::Bv { id: res, width: dst_w, known_const: kc })
            } else if dst_w == src_w {
                Ok(BvVal::Bv { id, width: dst_w, known_const })
            } else {
                let res = ctx.bv.bv_zext(id, dst_w);
                Ok(BvVal::Bv { id: res, width: dst_w, known_const })
            }
        }
        (Op::Trunc, BvVal::Bool(p), BvScalarTy::Bool) => Ok(BvVal::Bool(p)),
        _ => Err(CertLowerError::UnsupportedOp { op, inst }),
    }
}

fn build_bv_refinement_goal(
    bv: &mut BvBuilder<'_>,
    before_out: BvOutcome,
    after_out: BvOutcome,
) -> Option<PredId> {
    let vals_eq = match (before_out.val, after_out.val) {
        (BvVal::Unit, BvVal::Unit) => bv.pred_const(true),
        (BvVal::Bool(b), BvVal::Bool(a)) => bv.pred_iff(b, a),
        (BvVal::Bv { id: b, width: bw, .. }, BvVal::Bv { id: a, width: aw, .. }) if bw == aw => {
            bv.cmp(BvCmp::Eq, b, a)
        }
        _ => return None,
    };

    if before_out.ub.is_none()
        && after_out.ub.is_none()
        && before_out.trap.is_none()
        && after_out.trap.is_none()
    {
        return Some(vals_eq);
    }

    let trap_eq = match (before_out.trap, after_out.trap) {
        (None, None) => None,
        (Some(bt), None) => Some(bv.pred_not(bt)),
        (None, Some(at)) => Some(bv.pred_not(at)),
        (Some(bt), Some(at)) => Some(bv.pred_iff(bt, at)),
    };
    let val_cond = match before_out.trap {
        None => vals_eq,
        Some(bt) => {
            let not_bt = bv.pred_not(bt);
            bv.pred_implies(not_bt, vals_eq)
        }
    };
    let mut body = match trap_eq {
        None => val_cond,
        Some(te) => bv.pred_and(te, val_cond),
    };
    if let Some(au) = after_out.ub {
        let not_au = bv.pred_not(au);
        body = bv.pred_and(not_au, body);
    }
    let goal = match before_out.ub {
        None => body,
        Some(bu) => {
            let not_bu = bv.pred_not(bu);
            bv.pred_implies(not_bu, body)
        }
    };
    Some(goal)
}

/// Validates exact 2's-complement bitvector equivalence/refinement of `(before, after)` using
/// Blaze's in-process bit-blaster, CDCL+LRAT SAT solver, independent TCB LRAT checker, and
/// `BLAZE-PCC-V1` cryptographic envelope sealing ([`VerifiedArtifact`]).
///
/// Lowers both `before` and `after` pure scalar SSA DAG LIR views into a single shared
/// [`BvBuilder`] with identical parameter variables (exact `i1`/`i8`/`i16`/`i32`/`i64` widths),
/// proves equivalence across all bit patterns, seals the LRAT proof binding canonical BLAKE3
/// digests of `before` and `after` with [`EffectManifest::pure_total`], and runs
/// [`verify_pcc_envelope`] to mint a Rule-74 [`VerifiedArtifact`].
pub fn validate_pass_bv_lrat<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> BvTranslationVerdict<'a> {
    validate_pass_bv_lrat_with_proofs(pass_name, before, after, &[], opts, alloc)
}

pub(crate) fn validate_pass_bv_lrat_with_proofs<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    proofs: &[super::semproof::ParamProof],
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> BvTranslationVerdict<'a> {
    let before_ret_ty = match lower_bv_ret_ty(before) {
        Ok(ty) => ty,
        Err(err) => {
            let mut reason = AString::new_in(alloc);
            let _ = write!(&mut reason, "before: {err}");
            return BvTranslationVerdict::Refused { reason };
        }
    };
    let after_ret_ty = match lower_bv_ret_ty(after) {
        Ok(ty) => ty,
        Err(err) => {
            let mut reason = AString::new_in(alloc);
            let _ = write!(&mut reason, "after: {err}");
            return BvTranslationVerdict::Refused { reason };
        }
    };

    let before_params = before.params(Block(0));
    let after_params = after.params(Block(0));
    if before_params.len() != after_params.len() || before_ret_ty != after_ret_ty {
        let mut reason = AString::new_in(alloc);
        let _ = write!(
            &mut reason,
            "signature mismatch in pass `{pass_name}`: before ({} params -> {:?}) vs after ({} params -> {:?})",
            before_params.len(),
            before_ret_ty,
            after_params.len(),
            after_ret_ty,
        );
        return BvTranslationVerdict::Refused { reason };
    }
    if before_params.len() > PARAM_NAMES.len() {
        let mut reason = AString::new_in(alloc);
        let _ = write!(
            &mut reason,
            "pass `{pass_name}`: {}",
            CertLowerError::TooManyParams { count: before_params.len() }
        );
        return BvTranslationVerdict::Refused { reason };
    }

    let mut bv = BvBuilder::new_in(alloc);
    let mut shared_params: AVec<'a, BvVal> = AVec::with_capacity_in(before_params.len(), alloc);
    for (idx, (b_inst, a_inst)) in before_params.zip(after_params).enumerate() {
        let b_ty = match lower_bv_ty(Ty(before.tys[b_inst])) {
            Ok(t) => t,
            Err(err) => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(&mut reason, "before param {idx}: {err}");
                return BvTranslationVerdict::Refused { reason };
            }
        };
        let a_ty = match lower_bv_ty(Ty(after.tys[a_inst])) {
            Ok(t) => t,
            Err(err) => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(&mut reason, "after param {idx}: {err}");
                return BvTranslationVerdict::Refused { reason };
            }
        };
        if b_ty != a_ty {
            let mut reason = AString::new_in(alloc);
            let _ = write!(
                &mut reason,
                "param {idx} type mismatch in pass `{pass_name}`: before {:?} vs after {:?}",
                b_ty, a_ty
            );
            return BvTranslationVerdict::Refused { reason };
        }
        let pname = PARAM_NAMES[idx];
        let pval = match b_ty {
            BvScalarTy::Bool => BvVal::Bool(bv.add_bool_var(pname)),
            BvScalarTy::Bits(w) => {
                let id = bv.add_bv_var(pname, w);
                BvVal::Bv { id, width: w, known_const: None }
            }
            BvScalarTy::Unit => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(&mut reason, "param {idx} in pass `{pass_name}` cannot be unit");
                return BvTranslationVerdict::Refused { reason };
            }
        };
        shared_params.push(pval);
    }

    for proof in proofs {
        let Some(&BvVal::Bv { id, width, .. }) = shared_params.as_slice().get(proof.param_idx) else {
            continue;
        };
        if proof.non_zero {
            let z = bv.bv_const(0, width);
            let nz = bv.cmp(BvCmp::Ne, id, z);
            bv.add_assume(nz);
        }
        if let Some((lo, hi)) = proof.range
            && lo <= hi
        {
            let lo_c = bv.bv_const(lo, width);
            let hi_c = bv.bv_const(hi, width);
            let ge = bv.cmp(BvCmp::Uge, id, lo_c);
            let le = bv.cmp(BvCmp::Ule, id, hi_c);
            bv.add_assume(ge);
            bv.add_assume(le);
        }
    }

    let before_out =
        match lower_view_into_bv(before, before_ret_ty, shared_params.as_slice(), &mut bv, alloc) {
            Ok(o) => o,
            Err(err) => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(&mut reason, "before: {err}");
                return BvTranslationVerdict::Refused { reason };
            }
        };
    let after_out =
        match lower_view_into_bv(after, after_ret_ty, shared_params.as_slice(), &mut bv, alloc) {
            Ok(o) => o,
            Err(err) => {
                let mut reason = AString::new_in(alloc);
                let _ = write!(&mut reason, "after: {err}");
                return BvTranslationVerdict::Refused { reason };
            }
        };

    let Some(goal) = build_bv_refinement_goal(&mut bv, before_out, after_out) else {
        let mut reason = AString::new_in(alloc);
        let _ = write!(
            &mut reason,
            "pass `{pass_name}`: return value representation mismatch between before and after"
        );
        return BvTranslationVerdict::Refused { reason };
    };
    bv.set_goal(goal);

    match prove_bv(&bv, opts, alloc) {
        BvVerdict::Proved(lrat_cert) => {
            let mut before_text = AString::new_in(alloc);
            let _ = crate::print::write(before, &mut before_text);
            let mut after_text = AString::new_in(alloc);
            let _ = crate::print::write(after, &mut after_text);
            let before_blake3 = blake3_bytes(before_text.as_bytes());
            let after_blake3 = blake3_bytes(after_text.as_bytes());
            let effects = EffectManifest::pure_total();
            let envelope = seal_bitvec_lrat(
                pass_name,
                effects,
                before_text.as_bytes(),
                after_text.as_bytes(),
                lrat_cert.cnf_text.as_str(),
                lrat_cert.lrat_text.as_str(),
                alloc,
            );
            match verify_pcc_envelope(&envelope, &effects, alloc) {
                Ok(verified) => BvTranslationVerdict::Certified(BvTranslationCert {
                    pass_name: AString::from_str_in(pass_name, alloc),
                    before_blake3,
                    after_blake3,
                    lrat_cert,
                    envelope,
                    verified,
                }),
                Err(err) => {
                    let mut reason = AString::new_in(alloc);
                    let _ = write!(&mut reason, "pcc verification failed for `{pass_name}`: {err}");
                    BvTranslationVerdict::Refused { reason }
                }
            }
        }
        BvVerdict::Refuted(ce) => BvTranslationVerdict::Miscompiled(ce),
        BvVerdict::BudgetExceeded { conflicts } => {
            BvTranslationVerdict::BudgetExceeded { conflicts }
        }
        BvVerdict::Refused { reason } => BvTranslationVerdict::Refused { reason },
    }
}

#[cfg(test)]
mod tests {
    use blaze_cert::lean_kernel::DEFAULT_ALLOWED_AXIOMS;
    use blaze_own::{Erased, testing::TestHeap};

    use super::*;
    use crate::{
        BlockKind, Flags, Func, Value,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::Conv,
    };

    fn build_fn(
        params: &[Ty],
        ret: Ty,
        body: impl FnOnce(&mut Builder<TestHeap, Full>, &[Value]),
    ) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let mut sig_params: blaze_own::Vec<Param, TestHeap> =
            blaze_own::Vec::with_capacity_in(params.len(), TestHeap);
        for &ty in params {
            sig_params.push(Param::of(ty));
        }
        let sig = b.sig(Conv::C, Variadic::No, &sig_params, &[Param::of(ret)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut pvals: blaze_own::Vec<Value, TestHeap> =
            blaze_own::Vec::with_capacity_in(params.len(), TestHeap);
        for &ty in params {
            pvals.push(b.param(ty));
        }
        body(&mut b, &pvals);
        b.finish_checked().expect("valid LIR test function")
    }

    fn assert_certified_clean(outcome: &LirCertOutcome<'_>, label: &str) {
        match outcome {
            LirCertOutcome::Certified(cert) => {
                assert!(
                    cert.round_trip_verified,
                    "{label}: fresh-kernel .export round-trip must succeed"
                );
                assert!(
                    !cert.export_text.is_empty(),
                    "{label}: .export certificate text must be non-empty"
                );
                assert_ne!(cert.fingerprint, 0, "{label}: BLAKE3 fingerprint must be non-zero");
                for ax in cert.axioms.iter() {
                    assert!(
                        DEFAULT_ALLOWED_AXIOMS.contains(&ax.as_str()),
                        "{label}: rogue axiom `{ax}` must not appear"
                    );
                }
            }
            other => panic!("{label}: expected Certified, got {other:?}"),
        }
    }

    #[test]
    fn certifies_add_zero_identity_i64_all_2_64_inputs() {
        let before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let z = b.iconst(Ty::I64, 0);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], z);
            b.ret(&[sum]);
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[0]]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "add_zero_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "x + 0 -> x");
    }

    #[test]
    fn certifies_xor_self_zero_i64_all_2_64_inputs() {
        let before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let r = b.binary(Op::Xor, Flags::NONE, p[0], p[0]);
            b.ret(&[r]);
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, _| {
            let z = b.iconst(Ty::I64, 0);
            b.ret(&[z]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "xor_self_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "x ^ x -> 0");
    }

    #[test]
    fn certifies_mul_one_identity_i64_all_2_64_inputs() {
        let before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let one = b.iconst(Ty::I64, 1);
            let prod = b.binary(Op::Mul, Flags::NONE, p[0], one);
            b.ret(&[prod]);
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[0]]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "mul_one_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "x * 1 -> x");
    }

    #[test]
    fn certifies_add_commutativity_i64_all_2_128_inputs() {
        let before = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[0], p[1]);
            b.ret(&[sum]);
        });
        let after = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[1], p[0]);
            b.ret(&[sum]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "add_comm_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "x + y -> y + x");
    }

    #[test]
    fn certifies_select_same_arms_i64() {
        let before = build_fn(&[Ty::I1, Ty::I64], Ty::I64, |b, p| {
            let s = b.select(Flags::NONE, p[0], p[1], p[1]);
            b.ret(&[s]);
        });
        let after = build_fn(&[Ty::I1, Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[1]]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "select_same_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "select(c, a, a) -> a");
    }

    #[test]
    fn certifies_constant_folding_i64() {
        let before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let k20 = b.iconst(Ty::I64, 20);
            let k22 = b.iconst(Ty::I64, 22);
            let k42 = b.binary(Op::Add, Flags::NONE, k20, k22);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], k42);
            b.ret(&[sum]);
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let k42 = b.iconst(Ty::I64, 42);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], k42);
            b.ret(&[sum]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "const_fold_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "x + (20 + 22) -> x + 42");
    }

    #[test]
    fn certifies_unreachable_ub_refinement_i64() {
        // `unreachable` (UB) refined to `return x` across all 2^64 inputs.
        let before = build_fn(&[Ty::I64], Ty::I64, |b, _p| {
            b.unreachable();
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[0]]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "ub_refinement_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "unreachable -> return x");
    }

    #[test]
    fn certifies_diamond_cfg_if_conversion_to_select_i64() {
        // Diamond CFG with block args on join block converted to `Op::Select`.
        let mut bb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = bb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        bb.set_signature(sig);
        let [entry, left, right, join] = [(); 4].map(|_| bb.create_block(BlockKind::Normal));
        bb.begin(entry);
        let c = bb.param(Ty::I1);
        let a = bb.param(Ty::I64);
        let d = bb.param(Ty::I64);
        bb.br(Flags::NONE, c, (left, &[]), (right, &[]));
        bb.begin(left);
        bb.jump((join, &[a]));
        bb.begin(right);
        bb.jump((join, &[d]));
        bb.begin(join);
        let merged = bb.param(Ty::I64);
        bb.ret(&[merged]);
        let before = bb.finish_checked().unwrap();

        let after = build_fn(&[Ty::I1, Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let s = b.select(Flags::NONE, p[0], p[1], p[2]);
            b.ret(&[s]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "ifconv_diamond_i64",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert_certified_clean(&outcome, "diamond CFG -> select");
    }

    #[test]
    fn refutes_planted_miscompilation_add_one_to_add_two() {
        let before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let k1 = b.iconst(Ty::I64, 1);
            let r = b.binary(Op::Add, Flags::NONE, p[0], k1);
            b.ret(&[r]);
        });
        let after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let k2 = b.iconst(Ty::I64, 2);
            let r = b.binary(Op::Add, Flags::NONE, p[0], k2);
            b.ret(&[r]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "planted_bug_add",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert!(outcome.is_refuted(), "x + 1 -> x + 2 must be refuted, got {outcome:?}");
    }

    #[test]
    fn refutes_planted_miscompilation_sub_commuted() {
        let before = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let r = b.binary(Op::Sub, Flags::NONE, p[0], p[1]);
            b.ret(&[r]);
        });
        let after = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let r = b.binary(Op::Sub, Flags::NONE, p[1], p[0]);
            b.ret(&[r]);
        });

        let erased = Erased::new(TestHeap);
        let outcome = certify_lir_equivalence(
            "planted_bug_sub_comm",
            before.view(),
            after.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert!(outcome.is_refuted(), "x - y -> y - x must be refuted, got {outcome:?}");
    }

    #[test]
    fn refuses_unsupported_memory_and_loop_with_typed_error() {
        // Memory load is outside pure scalar DAG subset (Rule 3: explicit refusal, no fallback).
        let mut mb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let msig = mb.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        mb.set_signature(msig);
        let entry = mb.create_block(BlockKind::Normal);
        mb.begin(entry);
        let ptr = mb.param(Ty::PTR);
        let v = mb.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
        mb.ret(&[v]);
        let mem_fn = mb.finish_checked().unwrap();

        let erased = Erased::new(TestHeap);
        let mem_res = lower_lir_to_cic("mem", mem_fn.view(), erased.handle());
        assert!(
            matches!(mem_res, Err(CertLowerError::UnsupportedType { .. })),
            "pointer param must be refused with UnsupportedType"
        );

        // Loop back-edge must be refused with LoopNotSupported.
        let mut lb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let lsig = lb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        lb.set_signature(lsig);
        let [l_entry, l_hdr, l_exit] = [(); 3].map(|_| lb.create_block(BlockKind::Normal));
        lb.begin(l_entry);
        let x = lb.param(Ty::I64);
        lb.jump((l_hdr, &[x]));
        lb.begin(l_hdr);
        let i = lb.param(Ty::I64);
        let z = lb.iconst(Ty::I64, 0);
        let done = lb.icmp(IntCond::Eq, i, z);
        let one = lb.iconst(Ty::I64, 1);
        let next = lb.binary(Op::Sub, Flags::NONE, i, one);
        lb.br(Flags::NONE, done, (l_exit, &[]), (l_hdr, &[next]));
        lb.begin(l_exit);
        lb.ret(&[i]);
        let loop_fn = lb.finish_checked().unwrap();

        let loop_res = lower_lir_to_cic("loop", loop_fn.view(), erased.handle());
        assert!(
            matches!(loop_res, Err(CertLowerError::LoopNotSupported { .. })),
            "back-edge loop must be refused with LoopNotSupported"
        );

        let outcome = certify_lir_equivalence(
            "loop_pass",
            loop_fn.view(),
            loop_fn.view(),
            CertValidateOpts::default_fast(),
            erased.handle(),
        );
        assert!(
            matches!(outcome, LirCertOutcome::Unsupported { .. }),
            "loop pass must return LirCertOutcome::Unsupported, got {outcome:?}"
        );
    }

    fn assert_bv_pcc_certified<'a>(
        verdict: &BvTranslationVerdict<'a>,
        label: &str,
        alloc: Alloc<'a>,
    ) {
        match verdict {
            BvTranslationVerdict::Certified(cert) => {
                assert!(
                    cert.lrat_cert.fresh_verified,
                    "{label}: fresh independent LRAT check must pass"
                );
                assert!(
                    cert.verified.checked_steps() > 0,
                    "{label}: VerifiedArtifact must report > 0 checked LRAT steps"
                );
                assert_eq!(
                    cert.verified.kind(),
                    blaze_cert::pcc::CertKind::BitVecLrat,
                    "{label}: PCC kind must be BitVecLrat"
                );
                assert_eq!(
                    cert.verified.effects(),
                    EffectManifest::pure_total(),
                    "{label}: PCC effects must be pure_total"
                );
                assert_eq!(
                    cert.before_blake3, cert.envelope.spec_blake3,
                    "{label}: before_blake3 must bind envelope.spec_blake3"
                );
                assert_eq!(
                    cert.after_blake3, cert.envelope.impl_blake3,
                    "{label}: after_blake3 must bind envelope.impl_blake3"
                );
                assert_eq!(
                    cert.before_blake3,
                    cert.verified.spec_blake3(),
                    "{label}: before_blake3 must bind verified.spec_blake3()"
                );
                assert_eq!(
                    cert.after_blake3,
                    cert.verified.impl_blake3(),
                    "{label}: after_blake3 must bind verified.impl_blake3()"
                );
                let wire = blaze_cert::pcc::serialize_envelope(&cert.envelope, alloc);
                let effects = EffectManifest::pure_total();
                let round_tripped =
                    blaze_cert::pcc::verify_pcc_wire(wire.as_str(), &effects, alloc)
                        .expect("serialized BLAZE-PCC-V1 envelope must verify from wire");
                assert!(
                    round_tripped.checked_steps() > 0,
                    "{label}: wire-verified artifact must report > 0 checked steps"
                );
            }
            other => panic!("{label}: expected BvTranslationVerdict::Certified, got {other:?}"),
        }
    }

    #[test]
    fn bv_lrat_certifies_64bit_wrapping_simplify_passes_with_pcc() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        let opts = BvOpts::default_fast();

        // 1. 64-bit wrapping additive cancellation: `(x + y) - y -> x`.
        let add_sub_before = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let sum = b.binary(Op::Add, Flags::NONE, p[0], p[1]);
            let diff = b.binary(Op::Sub, Flags::NONE, sum, p[1]);
            b.ret(&[diff]);
        });
        let add_sub_after = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[0]]);
        });
        let v1 = validate_pass_bv_lrat(
            "add_sub_cancel_i64",
            add_sub_before.view(),
            add_sub_after.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v1, "(x + y) - y -> x (i64)", alloc);

        // 2. 64-bit XOR involution: `(x ^ y) ^ y -> x`.
        let xor_cancel_before = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            let t = b.binary(Op::Xor, Flags::NONE, p[0], p[1]);
            let r = b.binary(Op::Xor, Flags::NONE, t, p[1]);
            b.ret(&[r]);
        });
        let xor_cancel_after = build_fn(&[Ty::I64, Ty::I64], Ty::I64, |b, p| {
            b.ret(&[p[0]]);
        });
        let v2 = validate_pass_bv_lrat(
            "xor_cancel_i64",
            xor_cancel_before.view(),
            xor_cancel_after.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v2, "(x ^ y) ^ y -> x (i64)", alloc);

        // 3. Real `aegraph_optimize` pass: `x + 0 -> x` over 64-bit integers.
        let add_zero_before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let z = b.iconst(Ty::I64, 0);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], z);
            b.ret(&[sum]);
        });
        let add_zero_opt = crate::simplify::aegraph_optimize(add_zero_before.view(), TestHeap)
            .expect("aegraph_optimize must succeed on x + 0");
        let v3 = validate_pass_bv_lrat(
            "aegraph_add_zero_i64",
            add_zero_before.view(),
            add_zero_opt.func.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v3, "aegraph(x + 0) -> x (i64)", alloc);

        // 4. Real `aegraph_optimize` pass: `x ^ x -> 0` over 64-bit integers.
        let xor_self_before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let r = b.binary(Op::Xor, Flags::NONE, p[0], p[0]);
            b.ret(&[r]);
        });
        let xor_self_opt = crate::simplify::aegraph_optimize(xor_self_before.view(), TestHeap)
            .expect("aegraph_optimize must succeed on x ^ x");
        let v4 = validate_pass_bv_lrat(
            "aegraph_xor_self_i64",
            xor_self_before.view(),
            xor_self_opt.func.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v4, "aegraph(x ^ x) -> 0 (i64)", alloc);

        // 5. 64-bit wrapping strength reduction: `x * 2 -> x << 1` and `x * 2 -> x + x`.
        let mul2_before = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let two = b.iconst(Ty::I64, 2);
            let prod = b.binary(Op::Mul, Flags::NONE, p[0], two);
            b.ret(&[prod]);
        });
        let shl1_after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let one = b.iconst(Ty::I64, 1);
            let shifted = b.binary(Op::Shl, Flags::NONE, p[0], one);
            b.ret(&[shifted]);
        });
        let add_self_after = build_fn(&[Ty::I64], Ty::I64, |b, p| {
            let doubled = b.binary(Op::Add, Flags::NONE, p[0], p[0]);
            b.ret(&[doubled]);
        });
        let v5 = validate_pass_bv_lrat(
            "mul2_to_shl1_i64",
            mul2_before.view(),
            shl1_after.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v5, "x * 2 -> x << 1 (i64)", alloc);

        let v6 = validate_pass_bv_lrat(
            "mul2_to_add_self_i64",
            mul2_before.view(),
            add_self_after.view(),
            opts,
            alloc,
        );
        assert_bv_pcc_certified(&v6, "x * 2 -> x + x (i64)", alloc);
    }

    #[test]
    fn bv_lrat_catches_u32_wrapping_overflow_miscompile() {
        // `before`: `(x + 1) >u x` over 32-bit unsigned integers (false ONLY at x == u32::MAX).
        let before = build_fn(&[Ty::I32], Ty::I1, |b, p| {
            let one = b.iconst(Ty::I32, 1);
            let sum = b.binary(Op::Add, Flags::NONE, p[0], one);
            let gt = b.icmp(IntCond::Ugt, sum, p[0]);
            b.ret(&[gt]);
        });
        // `after`: bogus optimization folding `(x + 1) >u x` to `true`.
        let after = build_fn(&[Ty::I32], Ty::I1, |b, _p| {
            let t = b.iconst(Ty::I1, 1);
            b.ret(&[t]);
        });

        let erased = Erased::new(TestHeap);
        let verdict = validate_pass_bv_lrat(
            "bogus_u32_wrap_gt",
            before.view(),
            after.view(),
            BvOpts::default_fast(),
            erased.handle(),
        );
        match verdict {
            BvTranslationVerdict::Miscompiled(ce) => {
                assert_eq!(ce.bv_values.len(), 1, "expected 1 bitvector parameter in counterexample");
                let (_, width, val) = &ce.bv_values[0];
                assert_eq!(*width, 32, "counterexample parameter must be 32-bit");
                assert_eq!(
                    *val,
                    u64::from(u32::MAX),
                    "exact wrapping counterexample must be 0xFFFF_FFFF (u32::MAX)"
                );
            }
            other => panic!(
                "expected BvTranslationVerdict::Miscompiled with x == 0xFFFF_FFFF, got {other:?}"
            ),
        }
    }

    #[test]
    fn bv_lrat_catches_udiv_zero_trap_elimination_and_refuses_loops() {
        // Dropping a trapping `udiv(0, x)` to `0` is a miscompilation at `x == 0`.
        let div_before = build_fn(&[Ty::I8], Ty::I8, |b, p| {
            let z = b.iconst(Ty::I8, 0);
            let q = b.binary(Op::Udiv, Flags::NONE, z, p[0]);
            b.ret(&[q]);
        });
        let div_after = build_fn(&[Ty::I8], Ty::I8, |b, _p| {
            let z = b.iconst(Ty::I8, 0);
            b.ret(&[z]);
        });

        let erased = Erased::new(TestHeap);
        let verdict = validate_pass_bv_lrat(
            "bogus_drop_udiv_trap",
            div_before.view(),
            div_after.view(),
            BvOpts::default_fast(),
            erased.handle(),
        );
        match verdict {
            BvTranslationVerdict::Miscompiled(ce) => {
                assert_eq!(ce.bv_values.len(), 1);
                assert_eq!(ce.bv_values[0].1, 8);
                assert_eq!(ce.bv_values[0].2, 0, "counterexample must be x == 0");
            }
            other => panic!("dropping udiv(0, x) trap must be Miscompiled, got {other:?}"),
        }

        // Loop back-edge must be explicitly Refused (Rule 3: no silent fallback).
        let mut lb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let lsig = lb.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        lb.set_signature(lsig);
        let [l_entry, l_hdr, l_exit] = [(); 3].map(|_| lb.create_block(BlockKind::Normal));
        lb.begin(l_entry);
        let x = lb.param(Ty::I64);
        lb.jump((l_hdr, &[x]));
        lb.begin(l_hdr);
        let i = lb.param(Ty::I64);
        let z = lb.iconst(Ty::I64, 0);
        let done = lb.icmp(IntCond::Eq, i, z);
        let one = lb.iconst(Ty::I64, 1);
        let next = lb.binary(Op::Sub, Flags::NONE, i, one);
        lb.br(Flags::NONE, done, (l_exit, &[]), (l_hdr, &[next]));
        lb.begin(l_exit);
        lb.ret(&[i]);
        let loop_fn = lb.finish_checked().unwrap();

        let loop_verdict = validate_pass_bv_lrat(
            "loop_bv_refuse",
            loop_fn.view(),
            loop_fn.view(),
            BvOpts::default_fast(),
            erased.handle(),
        );
        assert!(
            matches!(loop_verdict, BvTranslationVerdict::Refused { .. }),
            "loop back-edge must return BvTranslationVerdict::Refused, got {loop_verdict:?}"
        );
    }
}
