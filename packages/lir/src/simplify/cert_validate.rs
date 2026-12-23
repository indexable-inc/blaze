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

use core::fmt;

use blaze_cert::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvUnOp, BvVerdict, LratCert, PredId,
    prove_bv,
};
use blaze_cert::cic_ir::{CicBinOp, CicExpr, CicExprId, CicFn, CicTy, CicUnOp};
use blaze_cert::cic_solver::{ProofCertificate, ProveOpts, ProveVerdict, prove_refinement};
use blaze_cert::pcc::{
    EffectManifest, PccEnvelope, VerifiedArtifact, blake3_bytes, seal_bitvec_lrat,
    seal_coinductive_lrat, verify_pcc_envelope,
};
use blaze_cert::Guarded;
use blaze_own::{Alloc, LinearGuard};
use blaze_own::cap::{String, Vec};

use super::cert_text;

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
    pub pass_name: Guarded<'a, String>,
    pub export_text: Guarded<'a, String>,
    pub(super) axioms: Option<Guarded<'a, Vec<Guarded<'a, String>>>>,
    pub proof_steps: u32,
    pub fuel_used: u32,
    pub round_trip_verified: bool,
    pub fingerprint: u64,
}

impl<'a> LirProofCert<'a> {
    pub(super) fn from_kernel(cert: ProofCertificate<'a>) -> Self {
        Self {
            pass_name: cert.theorem_name,
            export_text: cert.export_text,
            axioms: Some(cert.axioms),
            proof_steps: cert.proof_steps,
            fuel_used: cert.fuel_used,
            round_trip_verified: cert.round_trip_verified,
            fingerprint: cert.fingerprint,
        }
    }

    /// Exact bitvector proofs have no kernel axioms.
    pub fn axioms(&self) -> &[Guarded<'a, String>] {
        match &self.axioms {
            Some(names) => names.as_slice(),
            None => &[],
        }
    }
}

/// Result of [`certify_lir_equivalence`].
#[derive(Debug)]
pub enum LirCertOutcome<'a> {
    /// Equivalence/refinement proved symbolically across all inputs inside `KernelEnv`.
    Certified(LirProofCert<'a>),
    /// Miscompilation caught by falsification, vacuity check, or signature mismatch.
    Refuted { reason: Guarded<'a, String> },
    /// Falsification found no bug, but proof search exhausted `fuel` with open subgoals.
    Open { remaining_goals: Guarded<'a, String>, fuel_used: u32 },
    /// One of the functions uses an operation/CFG outside the pure scalar DAG subset.
    Unsupported { reason: Guarded<'a, String> },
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
        Scalar::None | Scalar::I128 | Scalar::F16 | Scalar::F32 | Scalar::F64
        | Scalar::F128 | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => {
            Err(CertLowerError::UnsupportedType { ty })
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CertUnary {
    Not, Neg,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CertBinary {
    Add, Sub, Mul, And, Or, Xor, Shl, Lshr, Ashr, Udiv, Urem, Sdiv, Srem, Umin, Umax, Smin, Smax,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CertConvert {
    Zext, Sext, Trunc,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CertTerm {
    Return, Trap, Unreachable, Jump, Br, Switch,
}

/// A single, exhaustive boundary for the two proof languages. Their instruction
/// subsets differ, but neither models semantic promises or mandatory flag effects.
enum CertOp {
    Param,
    Assume,
    Iconst,
    IconstWide,
    Icmp,
    Select,
    Freeze,
    Bitcast,
    Unary(CertUnary),
    Binary(CertBinary),
    Convert(CertConvert),
    Term(CertTerm),
}

// Dense instruction and block tables include unreachable code. Allow a full
// expression budget per visit, but reject larger tables before reserving.
fn check_lower_scratch(view: View<'_>) -> Result<(), CertLowerError> {
    let limit = MAX_EXPR_NODES.saturating_mul(usize::try_from(MAX_LOWER_VISITS).unwrap_or(usize::MAX));
    if view.len().max(view.blocks()) > limit {
        return Err(CertLowerError::ComplexityLimitExceeded {
            limit: u32::try_from(limit).unwrap_or(u32::MAX),
        });
    }
    Ok(())
}

fn cert_ty(view: View<'_>, inst: usize) -> Result<Ty, CertLowerError> {
    view.tys.get(inst).copied().map(Ty).ok_or(CertLowerError::MalformedIr {
        inst,
        reason: "instruction type index out of bounds",
    })
}

fn cert_op(view: View<'_>, inst: usize) -> Result<CertOp, CertLowerError> {
    let op = view.op(inst);
    let hints = op.info().flags.of_kind(crate::FlagKind::Hint);
    if view.flags(inst).without(hints) != crate::Flags::NONE {
        return Err(CertLowerError::UnsupportedOp { op, inst });
    }
    Ok(match op {
        Op::Param => CertOp::Param,
        Op::Assume => CertOp::Assume,
        Op::Iconst => CertOp::Iconst,
        Op::IconstWide => CertOp::IconstWide,
        Op::Icmp => CertOp::Icmp,
        Op::Select => CertOp::Select,
        Op::Freeze => CertOp::Freeze,
        Op::Bitcast => CertOp::Bitcast,
        Op::Not => CertOp::Unary(CertUnary::Not),
        Op::Neg => CertOp::Unary(CertUnary::Neg),
        Op::Add => CertOp::Binary(CertBinary::Add),
        Op::Sub => CertOp::Binary(CertBinary::Sub),
        Op::Mul => CertOp::Binary(CertBinary::Mul),
        Op::And => CertOp::Binary(CertBinary::And),
        Op::Or => CertOp::Binary(CertBinary::Or),
        Op::Xor => CertOp::Binary(CertBinary::Xor),
        Op::Shl => CertOp::Binary(CertBinary::Shl),
        Op::Lshr => CertOp::Binary(CertBinary::Lshr),
        Op::Ashr => CertOp::Binary(CertBinary::Ashr),
        Op::Udiv => CertOp::Binary(CertBinary::Udiv),
        Op::Urem => CertOp::Binary(CertBinary::Urem),
        Op::Sdiv => CertOp::Binary(CertBinary::Sdiv),
        Op::Srem => CertOp::Binary(CertBinary::Srem),
        Op::Umin => CertOp::Binary(CertBinary::Umin),
        Op::Umax => CertOp::Binary(CertBinary::Umax),
        Op::Smin => CertOp::Binary(CertBinary::Smin),
        Op::Smax => CertOp::Binary(CertBinary::Smax),
        Op::Zext => CertOp::Convert(CertConvert::Zext),
        Op::Sext => CertOp::Convert(CertConvert::Sext),
        Op::Trunc => CertOp::Convert(CertConvert::Trunc),
        Op::Return => CertOp::Term(CertTerm::Return),
        Op::Trap => CertOp::Term(CertTerm::Trap),
        Op::Unreachable => CertOp::Term(CertTerm::Unreachable),
        Op::Jump => CertOp::Term(CertTerm::Jump),
        Op::Br => CertOp::Term(CertTerm::Br),
        Op::Switch => CertOp::Term(CertTerm::Switch),
        Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Rotl | Op::Rotr
        | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat
        | Op::SsubSat | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
        | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz
        | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Fpext | Op::Fptrunc
        | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Fadd | Op::Fsub
        | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor
        | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
        | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr
        | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive
        | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
        | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg
        | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax
        | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
        | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
        | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project
        | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Resume
        | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
        | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
        | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
        | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave
        | Op::StackRestore => {
            return Err(CertLowerError::UnsupportedOp { op, inst });
        }
    })
}

/// A completed tail includes only this block and its successors. The caller
/// still applies its own traps and assumptions. In verified SSA, external
/// operands dominate their uses, so only block parameters can introduce new
/// path-dependent bindings. Give every parameterized entry a fresh scope,
/// inherited by its parameter-free descendants and restored on unwind.
#[derive(Clone, Copy)]
enum Tail<T> {
    Fresh,
    Visiting,
    Done { scope: u32, value: T },
}

struct TailMemo<'s, T> {
    blocks: &'s mut [Tail<T>],
    visits: u32,
    scope: u32,
}

impl<T: Copy> TailMemo<'_, T> {
    fn enter(&mut self, block: Block, has_params: bool) -> Result<Option<T>, CertLowerError> {
        let slot = self.blocks.get_mut(block.index()).ok_or(CertLowerError::MalformedIr {
            inst: 0,
            reason: "tail block index out of bounds",
        })?;
        if matches!(*slot, Tail::Visiting) {
            return Err(CertLowerError::LoopNotSupported { block });
        }
        if self.visits >= MAX_LOWER_VISITS {
            return Err(CertLowerError::ComplexityLimitExceeded { limit: MAX_LOWER_VISITS });
        }
        self.visits += 1;
        if has_params {
            self.scope = self.visits;
        }
        if let Tail::Done { scope, value } = *slot {
            if scope == self.scope {
                return Ok(Some(value));
            }
        }
        *slot = Tail::Visiting;
        Ok(None)
    }

    fn finish(
        &mut self,
        block: Block,
        parent: u32,
        result: Result<T, CertLowerError>,
    ) -> Result<T, CertLowerError> {
        *self.blocks.get_mut(block.index()).ok_or(CertLowerError::MalformedIr {
            inst: 0,
            reason: "tail block index out of bounds",
        })? = match result {
            Ok(value) => Tail::Done { scope: self.scope, value },
            Err(_) => Tail::Fresh,
        };
        self.scope = parent;
        result
    }
}

struct LowerCtx<'a, 's> {
    cic: CicFn<'a>,
    val_env: &'s mut [Option<CicExprId>],
    tails: TailMemo<'s, CicExprId>,
    undo: &'s mut Vec<(usize, Option<CicExprId>)>,
    alloc: Alloc<'a>,
}

impl<'a> LowerCtx<'a, '_> {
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
            with alloc = self.alloc { self.undo.push((inst, prev)); }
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
            if let Some((idx, prev)) = self.undo.pop() {
                if let Some(slot) = self.val_env.get_mut(idx) {
                    *slot = prev;
                }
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
        if let Some(CicExpr::UintLit(k)) = self.cic.expr(amt) {
            if k < u64::from(bits) {
                return Ok(amt);
            }
        }
        let m = self.push(CicExpr::UintLit(u64::from(bits - 1)))?;
        self.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: amt, rhs: m })
    }
}

/// Lowers a single-entry pure scalar SSA DAG LIR [`View`] into a [`CicFn`].
///
/// Rejects loops, memory operations, calls, floats, vectors, division, remainder,
/// unmodeled semantic flags and multi-value returns with a typed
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
    let ret_ty = match sig.rets {
        [] => CicTy::Unit,
        [ret] => lower_ty(Ty(ret.ty))?,
        rets => return Err(CertLowerError::UnsupportedMultiReturn { count: rets.len() }),
    };

    let entry_params = view.params(Block(0));
    if entry_params.len() > PARAM_NAMES.len() {
        return Err(CertLowerError::TooManyParams { count: entry_params.len() });
    }

    let mut cic = CicFn::new_in(name, ret_ty, alloc);
    check_lower_scratch(view)?;
    let mut val_env = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(view.len()) },
            move |v: Vec<Option<CicExprId>>| with alloc = scratch_alloc { v.free() },
        )
    };
    for _ in 0..view.len() {
        with alloc = alloc { val_env.push(None) };
    }
    for (inst, name) in entry_params.zip(PARAM_NAMES) {
        let ty = lower_ty(cert_ty(view, inst)?)?;
        let pid = cic.add_param(name, ty);
        let expr = cic.push_expr(CicExpr::Param(pid));
        *val_env.as_mut_slice().get_mut(inst).ok_or(CertLowerError::MalformedIr {
            inst,
            reason: "parameter index out of bounds",
        })? = Some(expr);
    }

    let mut tails = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(view.blocks()) },
            move |v: Vec<Tail<CicExprId>>| with alloc = scratch_alloc { v.free() },
        )
    };
    for _ in 0..view.blocks() {
        with alloc = alloc { tails.push(Tail::Fresh) };
    }
    let mut undo = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<(usize, Option<CicExprId>)>| with alloc = scratch_alloc { v.free() },
        )
    };

    let mut ctx = LowerCtx {
        cic,
        val_env: &mut val_env,
        tails: TailMemo { blocks: &mut tails, visits: 0, scope: 0 },
        undo: &mut undo,
        alloc,
    };
    let body = lower_block(view, Block(0), ret_ty, &mut ctx)?;
    ctx.cic.set_body(body);
    Ok(ctx.cic)
}

fn lower_target<'a>(
    view: View<'_>,
    target: Target<'_>,
    ret_ty: CicTy,
    at_inst: usize,
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    if target.block.index() >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch target block index out of bounds",
        });
    }
    let params = view.params(target.block);
    if params.end > view.len() || params.len() != target.args.len() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch argument count does not match target block param count",
        });
    }
    // Evaluate all incoming arguments in the predecessor environment before binding target params.
    let mut arg_exprs = {
        let scratch_alloc = ctx.alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(target.args.len()) },
            move |v: Vec<CicExprId>| with alloc = scratch_alloc { v.free() },
        )
    };
    for arg in target.args.iter() {
        with alloc = ctx.alloc { arg_exprs.push(ctx.lookup(arg.index(), at_inst)?) };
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
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    let bi = block.index();
    if bi >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "block index out of bounds",
        });
    }
    let parent = ctx.tails.scope;
    if let Some(value) = ctx.tails.enter(block, view.params(block).len() != 0)? {
        return Ok(value);
    }
    let undo_mark = ctx.undo.len();
    let res = lower_block_inner(view, block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    ctx.tails.finish(block, parent, res)
}

fn wrap_assumes<'a>(
    assumes: &[CicExprId],
    mut body: CicExprId,
    ctx: &mut LowerCtx<'a, '_>,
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
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    let mut assumes = {
        let scratch_alloc = ctx.alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<CicExprId>| with alloc = scratch_alloc { v.free() },
        )
    };
    for inst in view.block(block) {
        match cert_op(view, inst)? {
            CertOp::Param => {}
            CertOp::Assume => {
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                with alloc = ctx.alloc { assumes.push(cond) };
            }
            CertOp::Iconst => {
                let ty = cert_ty(view, inst)?;
                let cic_ty = lower_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let raw = iconst_value(*view.data.get(inst).ok_or(CertLowerError::MalformedIr {
                    inst,
                    reason: "constant data index out of bounds",
                })?, width);
                let expr = if cic_ty == CicTy::Bool {
                    ctx.push(CicExpr::BoolLit((raw & 1) != 0))?
                } else {
                    ctx.push(CicExpr::UintLit(u64::try_from(raw).unwrap_or(0)))?
                };
                ctx.bind(inst, expr);
            }
            CertOp::IconstWide => {
                let ty = cert_ty(view, inst)?;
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
            CertOp::Binary(op) => {
                let expr = lower_binary(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            CertOp::Unary(op) => {
                let expr = lower_unary(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            CertOp::Icmp => {
                let expr = lower_icmp(view, inst, ctx)?;
                ctx.bind(inst, expr);
            }
            CertOp::Select => {
                let ty = cert_ty(view, inst)?;
                lower_ty(ty)?;
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                let then_val = ctx.lookup(ops.value().index(), inst)?;
                let else_val = ctx.lookup(ops.value().index(), inst)?;
                let expr = ctx.push(CicExpr::Select { cond, then_val, else_val })?;
                ctx.bind(inst, expr);
            }
            CertOp::Convert(op) => {
                let expr = lower_convert(view, inst, op, ctx)?;
                ctx.bind(inst, expr);
            }
            CertOp::Freeze => {
                let ty = cert_ty(view, inst)?;
                lower_ty(ty)?;
                let mut ops = view.operands(inst);
                let val = ctx.lookup(ops.value().index(), inst)?;
                ctx.bind(inst, val);
            }
            CertOp::Term(CertTerm::Return) => {
                let mut ops = view.operands(inst);
                let vals = ops.values();
                let res = match vals.len() {
                    0 if ret_ty == CicTy::Unit => ctx.push(CicExpr::UintLit(0))?,
                    1 => ctx.lookup(vals.get(0).index(), inst)?,
                    count => return Err(CertLowerError::UnsupportedMultiReturn { count }),
                };
                return wrap_assumes(&assumes, res, ctx);
            }
            CertOp::Term(CertTerm::Trap) => {
                // CIC has only one trap constructor. Reserve it for code zero.
                if view.operands(inst).imm() != 0 {
                    return Err(CertLowerError::UnsupportedOp { op: Op::Trap, inst });
                }
                let trap = ctx.push(CicExpr::Trap)?;
                return wrap_assumes(&assumes, trap, ctx);
            }
            CertOp::Term(CertTerm::Unreachable) => {
                let ub = ctx.push(CicExpr::Ub)?;
                return wrap_assumes(&assumes, ub, ctx);
            }
            CertOp::Term(CertTerm::Jump) => {
                let mut ops = view.operands(inst);
                let target = ops.target();
                let res = lower_target(view, target, ret_ty, inst, ctx)?;
                return wrap_assumes(&assumes, res, ctx);
            }
            CertOp::Term(CertTerm::Br) => {
                let mut ops = view.operands(inst);
                let cond = ctx.lookup(ops.value().index(), inst)?;
                let then_target = ops.target();
                let else_target = ops.target();
                let then_val = lower_target(view, then_target, ret_ty, inst, ctx)?;
                let else_val = lower_target(view, else_target, ret_ty, inst, ctx)?;
                let res = ctx.push(CicExpr::Select { cond, then_val, else_val })?;
                return wrap_assumes(&assumes, res, ctx);
            }
            CertOp::Term(CertTerm::Switch) => {
                let mut ops = view.operands(inst);
                let scrut_val = ops.value();
                let scrut_ty = view.ty(scrut_val);
                let scrut_cic_ty = lower_ty(scrut_ty)?;
                let scrut_width = scrut_ty.bits(view.head.ptr_bits);
                let scrut_expr = ctx.lookup(scrut_val.index(), inst)?;
                let default_target = ops.target();
                let cases = ops.cases(scrut_val);
                let mut case_list = {
        let scratch_alloc = ctx.alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<(u64, Target<'_>)>| with alloc = scratch_alloc { v.free() },
        )
    };
                for (words, tgt) in cases {
                    let k = u64::try_from(wide_value(words, scrut_width)).unwrap_or(0);
                    with alloc = ctx.alloc { case_list.push((k, tgt)) };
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
            CertOp::Bitcast => return Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst }),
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
    op: CertUnary,
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    let ty = cert_ty(view, inst)?;
    let cic_ty = lower_ty(ty)?;
    let bits = ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let arg = ctx.lookup(ops.value().index(), inst)?;
    match (op, cic_ty) {
        (CertUnary::Not, CicTy::Bool) => ctx.push(CicExpr::UnOp { op: CicUnOp::Not, arg }),
        (CertUnary::Neg, CicTy::Bool) => Ok(arg),
        (CertUnary::Not, CicTy::Uint(_)) => {
            let raw = ctx.push(CicExpr::UnOp { op: CicUnOp::BitNot, arg })?;
            ctx.mask_if_narrow(raw, bits)
        }
        (CertUnary::Neg, CicTy::Uint(_)) => {
            let raw = ctx.push(CicExpr::UnOp { op: CicUnOp::Neg, arg })?;
            ctx.mask_if_narrow(raw, bits)
        }
        (CertUnary::Not | CertUnary::Neg, CicTy::Nat | CicTy::Int(_) | CicTy::Unit) => {
            Err(CertLowerError::UnsupportedType { ty })
        }
    }
}

fn lower_binary<'a>(
    view: View<'_>,
    inst: usize,
    op: CertBinary,
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    let ty = cert_ty(view, inst)?;
    let cic_ty = lower_ty(ty)?;
    let bits = ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let lhs = ctx.lookup(ops.value().index(), inst)?;
    let rhs = ctx.lookup(ops.value().index(), inst)?;

    if cic_ty == CicTy::Bool {
        return match op {
            CertBinary::And | CertBinary::Mul => ctx.push(CicExpr::BinOp { op: CicBinOp::And, lhs, rhs }),
            CertBinary::Or => ctx.push(CicExpr::BinOp { op: CicBinOp::Or, lhs, rhs }),
            CertBinary::Xor | CertBinary::Add | CertBinary::Sub => {
                ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs, rhs })
            }
            CertBinary::Shl | CertBinary::Lshr | CertBinary::Ashr
            | CertBinary::Udiv | CertBinary::Urem | CertBinary::Sdiv | CertBinary::Srem
            | CertBinary::Umin | CertBinary::Umax | CertBinary::Smin | CertBinary::Smax => {
                Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst })
            }
        };
    }

    match op {
        CertBinary::Add => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Add, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        CertBinary::Sub => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Sub, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        CertBinary::Mul => {
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Mul, lhs, rhs })?;
            ctx.mask_if_narrow(raw, bits)
        }
        CertBinary::And => ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs, rhs }),
        CertBinary::Or => ctx.push(CicExpr::BinOp { op: CicBinOp::BitOr, lhs, rhs }),
        CertBinary::Xor => ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs, rhs }),
        CertBinary::Shl => {
            let amt = ctx.mask_shift_amt(rhs, bits)?;
            let raw = ctx.push(CicExpr::BinOp { op: CicBinOp::Shl, lhs, rhs: amt })?;
            ctx.mask_if_narrow(raw, bits)
        }
        CertBinary::Lshr => {
            let amt = ctx.mask_shift_amt(rhs, bits)?;
            ctx.push(CicExpr::BinOp { op: CicBinOp::Shr, lhs, rhs: amt })
        }
        CertBinary::Ashr => {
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
        // CIC expression values can be discarded or selected lazily. A division or
        // remainder must trap eagerly even when its SSA result is never demanded.
        CertBinary::Udiv | CertBinary::Urem | CertBinary::Sdiv | CertBinary::Srem
        | CertBinary::Umin | CertBinary::Umax | CertBinary::Smin | CertBinary::Smax => {
            Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst })
        }
    }
}

fn lower_icmp<'a>(
    view: View<'_>,
    inst: usize,
    ctx: &mut LowerCtx<'a, '_>,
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

    let cmp = match cond {
        IntCond::Eq => CicBinOp::Eq,
        IntCond::Ne => CicBinOp::Ne,
        IntCond::Ult | IntCond::Slt => CicBinOp::Lt,
        IntCond::Ule | IntCond::Sle => CicBinOp::Le,
        IntCond::Ugt | IntCond::Sgt => CicBinOp::Gt,
        IntCond::Uge | IntCond::Sge => CicBinOp::Ge,
    };
    // Toggle both sign bits to map signed order to unsigned order.
    let (lhs, rhs) = if matches!(cond, IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge) {
        let bias = ctx.push(CicExpr::UintLit(1u64 << (bits - 1)))?;
        let bl = ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs, rhs: bias })?;
        let br = ctx.push(CicExpr::BinOp { op: CicBinOp::BitXor, lhs: rhs, rhs: bias })?;
        (bl, br)
    } else {
        (lhs, rhs)
    };
    ctx.push(CicExpr::BinOp { op: cmp, lhs, rhs })
}

fn lower_convert<'a>(
    view: View<'_>,
    inst: usize,
    op: CertConvert,
    ctx: &mut LowerCtx<'a, '_>,
) -> Result<CicExprId, CertLowerError> {
    let dst_ty = cert_ty(view, inst)?;
    let dst_cic = lower_ty(dst_ty)?;
    let dst_bits = dst_ty.bits(view.head.ptr_bits);
    let mut ops = view.operands(inst);
    let src_v = ops.value();
    let src_ty = view.ty(src_v);
    let src_cic = lower_ty(src_ty)?;
    let src_bits = src_ty.bits(view.head.ptr_bits);
    let src = ctx.lookup(src_v.index(), inst)?;

    match op {
        CertConvert::Zext => {
            if src_cic == CicTy::Bool {
                let one = ctx.push(CicExpr::UintLit(1))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                ctx.push(CicExpr::Select { cond: src, then_val: one, else_val: zero })
            } else {
                ctx.mask_if_narrow(src, src_bits)
            }
        }
        CertConvert::Trunc => {
            if dst_cic == CicTy::Bool {
                let one = ctx.push(CicExpr::UintLit(1))?;
                let zero = ctx.push(CicExpr::UintLit(0))?;
                let lsb = ctx.push(CicExpr::BinOp { op: CicBinOp::BitAnd, lhs: src, rhs: one })?;
                ctx.push(CicExpr::BinOp { op: CicBinOp::Ne, lhs: lsb, rhs: zero })
            } else {
                ctx.mask_if_narrow(src, dst_bits)
            }
        }
        CertConvert::Sext => {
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
    let [a, b, c, d, e, f, g, h, ..] = digest;
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

fn attach_param_proofs<'a>(cic: &mut CicFn<'a>, proofs: &[super::semproof::ParamProof]) {
    for proof in proofs {
        let Some(param) = cic.params.get(proof.param_idx).copied() else {
            continue;
        };
        let CicTy::Uint(width) = param.ty else {
            continue;
        };
        let Ok(pid) = u32::try_from(proof.param_idx) else {
            continue;
        };
        if proof.non_zero {
            let p = cic.push_expr(CicExpr::Param(pid));
            let z = cic.push_expr(CicExpr::UintLit(0));
            let nz = cic.push_expr(CicExpr::BinOp { op: CicBinOp::Ne, lhs: p, rhs: z });
            cic.add_requires(nz);
        }
        if let Some((lo, hi)) = proof.range {
            if lo > hi || hi > width_mask(u32::from(width)) {
                continue;
            }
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
            let reason = cert_text(alloc, format_args!("before: {err}"));
            return LirCertOutcome::Unsupported { reason };
        }
    };
    let mut after_cic = match lower_lir_to_cic("after", after, alloc) {
        Ok(f) => f,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("after: {err}"));
            return LirCertOutcome::Unsupported { reason };
        }
    };

    if !super::semproof::compatible_signatures(before, after)
        || before_cic.params.len() != after_cic.params.len()
        || before_cic.ret_ty != after_cic.ret_ty
    {
        let reason = cert_text(alloc, format_args!(
            "signature mismatch in pass `{pass_name}`: before ({} params -> {:?}) vs after ({} params -> {:?})",
            before_cic.params.len(),
            before_cic.ret_ty,
            after_cic.params.len(),
            after_cic.ret_ty,
        ));
        return LirCertOutcome::Refuted { reason };
    }
    for (idx, (bp, ap)) in before_cic.params.iter().zip(after_cic.params.iter()).enumerate() {
        if bp.ty != ap.ty {
            let reason = cert_text(alloc, format_args!(
                "param {idx} type mismatch in pass `{pass_name}`: before {:?} vs after {:?}",
                bp.ty, ap.ty
            ));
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
                let pcc_wire = with alloc = alloc { blaze_cert::pcc::serialize_envelope(&bv_cert.envelope) };
                let digest = bv_cert.verified.envelope_blake3();
                let [a, b, c, d, e, f, g, h, ..] = digest;
                let raw_fp = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
                let fp = cert_fingerprint(pass_name, pcc_wire.as_str(), raw_fp);
                return LirCertOutcome::Certified(LirProofCert {
                    pass_name: bv_cert.pass_name,
                    export_text: pcc_wire,
                    axioms: None,
                    proof_steps: bv_cert.verified.checked_steps(),
                    fuel_used: bv_cert.lrat_cert.conflicts.max(1),
                    round_trip_verified: bv_cert.lrat_cert.fresh_verified,
                    fingerprint: fp,
                });
            }
            BvTranslationVerdict::Miscompiled(ce) => {
                let reason = cert_text(alloc, format_args!(
                    "pass `{pass_name}` refuted by exact bitvector solver: {:?}",
                    ce.bv_values.as_slice(),
                ));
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
                pass_name: with alloc = alloc { Guarded::from_str(pass_name) },
                fingerprint: fp,
                ..LirProofCert::from_kernel(cert)
            })
        }
        ProveVerdict::Refuted(cex) => {
            let reason = cert_text(alloc, format_args!(
                "pass `{pass_name}` refuted: {} (inputs={:?}, output={:?})",
                cex.reason.as_str(),
                cex.inputs.as_slice(),
                cex.output,
            ));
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
    pub pass_name: Guarded<'a, String>,
    pub before_blake3: [u8; 32],
    pub after_blake3: [u8; 32],
    /// For canonical single-backedge loop TV (`CertKind::CoinductiveLrat`), holds the base-case
    /// (preheader entry) LRAT certificate; `None` for acyclic DAG passes (`CertKind::BitVecLrat`).
    pub init_lrat_cert: Option<LratCert<'a>>,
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
    Refused { reason: Guarded<'a, String> },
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
struct BvTrap {
    when: PredId,
    // Explicit trap codes occupy the u32 domain. Arithmetic faults are disjoint.
    reason: BvId,
}

const DIV_ZERO: u64 = 1 << 32;
const DIV_OVERFLOW: u64 = DIV_ZERO + 1;

impl BvTrap {
    fn first(bv: &mut BvBuilder<'_>, a: Option<Self>, b: Option<Self>) -> Option<Self> {
        match (a, b) {
            (None, other) | (other, None) => other,
            (Some(a), Some(b)) => Some(Self {
                when: bv.pred_or(a.when, b.when),
                reason: bv.bv_ite(a.when, a.reason, b.reason),
            }),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct BvOutcome {
    val: BvVal,
    /// The first observable trap, or None if statically trap-free.
    trap: Option<BvTrap>,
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
        Scalar::None | Scalar::I128 | Scalar::F16 | Scalar::F32 | Scalar::F64
        | Scalar::F128 | Scalar::Ptr | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => {
            Err(CertLowerError::UnsupportedType { ty })
        }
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
    match sig.rets {
        [] => Ok(BvScalarTy::Unit),
        [ret] => lower_bv_ty(Ty(ret.ty)),
        rets => Err(CertLowerError::UnsupportedMultiReturn { count: rets.len() }),
    }
}

struct BvLowerCtx<'a, 'b, 's> {
    bv: &'b mut BvBuilder<'a>,
    val_env: &'s mut [Option<BvVal>],
    tails: TailMemo<'s, BvOutcome>,
    undo: &'s mut Vec<(usize, Option<BvVal>)>,
    nodes: usize,
    alloc: Alloc<'a>,
}

impl<'a, 'b> BvLowerCtx<'a, 'b, '_> {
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
            with alloc = self.alloc { self.undo.push((inst, prev)); }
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
            if let Some((idx, prev)) = self.undo.pop() {
                if let Some(slot) = self.val_env.get_mut(idx) {
                    *slot = prev;
                }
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
        (BvVal::Unit, BvVal::Bool(_) | BvVal::Bv { .. })
        | (BvVal::Bool(_), BvVal::Unit | BvVal::Bv { .. })
        | (BvVal::Bv { .. }, BvVal::Unit | BvVal::Bool(_) | BvVal::Bv { .. }) => Err(CertLowerError::MalformedIr {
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
    let trap = match (then_out.trap, else_out.trap) {
        (None, None) => None,
        (Some(t), None) => Some(BvTrap { when: bv.pred_and(cond, t.when), ..t }),
        (None, Some(e)) => {
            let not_cond = bv.pred_not(cond);
            Some(BvTrap { when: bv.pred_and(not_cond, e.when), ..e })
        }
        (Some(t), Some(e)) => Some(BvTrap {
            when: pred_ite(bv, cond, t.when, e.when),
            reason: bv.bv_ite(cond, t.reason, e.reason),
        }),
    };
    let ub = opt_pred_ite(bv, cond, then_out.ub, else_out.ub);
    Ok(BvOutcome { val, trap, ub })
}

fn finish_block_outcome(
    bv: &mut BvBuilder<'_>,
    block_trap: Option<BvTrap>,
    block_ub: Option<PredId>,
    term: BvOutcome,
) -> BvOutcome {
    let gated_term_trap = match (block_ub, term.trap) {
        (None | Some(_), None) => None,
        (None, Some(t)) => Some(t),
        (Some(u), Some(t)) => {
            let not_u = bv.pred_not(u);
            Some(BvTrap { when: bv.pred_and(not_u, t.when), ..t })
        }
    };
    let gated_term_ub = match (block_trap, term.ub) {
        (None | Some(_), None) => None,
        (None, Some(u)) => Some(u),
        (Some(t), Some(u)) => {
            let not_t = bv.pred_not(t.when);
            Some(bv.pred_and(not_t, u))
        }
    };
    let trap = BvTrap::first(bv, block_trap, gated_term_trap);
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
    check_lower_scratch(view)?;
    let mut val_env = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(view.len()) },
            move |v: Vec<Option<BvVal>>| with alloc = scratch_alloc { v.free() },
        )
    };
    for _ in 0..view.len() {
        with alloc = alloc { val_env.push(None) };
    }
    for (p_inst, &param_val) in view.params(Block(0)).zip(shared_params.iter()) {
        *val_env.as_mut_slice().get_mut(p_inst).ok_or(CertLowerError::MalformedIr {
            inst: p_inst,
            reason: "parameter index out of bounds",
        })? = Some(param_val);
    }
    let mut tails = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(view.blocks()) },
            move |v: Vec<Tail<BvOutcome>>| with alloc = scratch_alloc { v.free() },
        )
    };
    for _ in 0..view.blocks() {
        with alloc = alloc { tails.push(Tail::Fresh) };
    }
    let mut undo = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<(usize, Option<BvVal>)>| with alloc = scratch_alloc { v.free() },
        )
    };
    let mut ctx = BvLowerCtx {
        bv,
        val_env: &mut val_env,
        tails: TailMemo { blocks: &mut tails, visits: 0, scope: 0 },
        undo: &mut undo,
        nodes: 0,
        alloc,
    };
    lower_bv_block(view, Block(0), ret_ty, &mut ctx)
}

fn lower_bv_target<'a, 'b>(
    view: View<'_>,
    target: Target<'_>,
    ret_ty: BvScalarTy,
    at_inst: usize,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BvOutcome, CertLowerError> {
    if target.block.index() >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch target block index out of bounds",
        });
    }
    let params = view.params(target.block);
    if params.end > view.len() || params.len() != target.args.len() {
        return Err(CertLowerError::MalformedIr {
            inst: at_inst,
            reason: "branch argument count does not match target block param count",
        });
    }
    let mut arg_vals = {
        let scratch_alloc = ctx.alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(target.args.len()) },
            move |v: Vec<BvVal>| with alloc = scratch_alloc { v.free() },
        )
    };
    for arg in target.args.iter() {
        with alloc = ctx.alloc { arg_vals.push(ctx.lookup(arg.index(), at_inst)?) };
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
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BvOutcome, CertLowerError> {
    let bi = block.index();
    if bi >= view.blocks() {
        return Err(CertLowerError::MalformedIr {
            inst: 0,
            reason: "block index out of bounds",
        });
    }
    let parent = ctx.tails.scope;
    if let Some(value) = ctx.tails.enter(block, view.params(block).len() != 0)? {
        return Ok(value);
    }
    let undo_mark = ctx.undo.len();
    let res = lower_bv_block_inner(view, block, ret_ty, ctx);
    ctx.unwind(undo_mark);
    ctx.tails.finish(block, parent, res)
}

struct BlockBodyState {
    term: CertTerm,
    term_inst: usize,
    trap: Option<BvTrap>,
    ub: Option<PredId>,
}

fn lower_bv_block_prefix<'a, 'b>(
    view: View<'_>,
    block: Block,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BlockBodyState, CertLowerError> {
    let mut block_trap: Option<BvTrap> = None;
    let mut block_ub: Option<PredId> = None;

    for inst in view.block(block) {
        match cert_op(view, inst)? {
            CertOp::Param => {}
            CertOp::Assume => {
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
                        let not_t = ctx.bv.pred_not(t.when);
                        ctx.bv.pred_and(not_t, not_cond)
                    }
                };
                block_ub = opt_pred_or(ctx.bv, block_ub, Some(gated_ub));
            }
            CertOp::Iconst => {
                ctx.bump_node()?;
                let ty = cert_ty(view, inst)?;
                let bv_ty = lower_bv_ty(ty)?;
                let width = ty.bits(view.head.ptr_bits);
                let raw = iconst_value(*view.data.get(inst).ok_or(CertLowerError::MalformedIr {
                    inst,
                    reason: "constant data index out of bounds",
                })?, width);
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
            CertOp::IconstWide => {
                ctx.bump_node()?;
                let ty = cert_ty(view, inst)?;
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
            CertOp::Binary(op) => {
                let (val, op_trap) = lower_bv_binary(view, inst, op, ctx)?;
                if let Some(t) = op_trap {
                    let gated_trap = match block_ub {
                        None => t,
                        Some(u) => {
                            let not_u = ctx.bv.pred_not(u);
                            BvTrap { when: ctx.bv.pred_and(not_u, t.when), ..t }
                        }
                    };
                    block_trap = BvTrap::first(ctx.bv, block_trap, Some(gated_trap));
                }
                ctx.bind(inst, val);
            }
            CertOp::Unary(op) => {
                let val = lower_bv_unary(view, inst, op, ctx)?;
                ctx.bind(inst, val);
            }
            CertOp::Icmp => {
                let val = lower_bv_icmp(view, inst, ctx)?;
                ctx.bind(inst, val);
            }
            CertOp::Select => {
                ctx.bump_node()?;
                let ty = cert_ty(view, inst)?;
                lower_bv_ty(ty)?;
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
            CertOp::Convert(op) => {
                let val = lower_bv_convert(view, inst, op, ctx)?;
                ctx.bind(inst, val);
            }
            CertOp::Freeze => {
                let ty = cert_ty(view, inst)?;
                lower_bv_ty(ty)?;
                let mut ops = view.operands(inst);
                let val = ctx.lookup(ops.value().index(), inst)?;
                ctx.bind(inst, val);
            }
            CertOp::Bitcast => {
                let dst_ty = lower_bv_ty(cert_ty(view, inst)?)?;
                let mut ops = view.operands(inst);
                let src_v = ops.value();
                let src_ty = lower_bv_ty(view.ty(src_v))?;
                if dst_ty != src_ty {
                    return Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst });
                }
                let val = ctx.lookup(src_v.index(), inst)?;
                ctx.bind(inst, val);
            }
            CertOp::Term(term) => {
                return Ok(BlockBodyState {
                    term, term_inst: inst, trap: block_trap, ub: block_ub,
                });
            }
        }
    }
    Err(CertLowerError::MalformedIr {
        inst: view.block(block).start,
        reason: "block ended without a terminator",
    })
}

fn lower_bv_block_inner<'a, 'b>(
    view: View<'_>,
    block: Block,
    ret_ty: BvScalarTy,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BvOutcome, CertLowerError> {
    let state = lower_bv_block_prefix(view, block, ctx)?;
    let inst = state.term_inst;
    let block_trap = state.trap;
    let block_ub = state.ub;
    match state.term {
        CertTerm::Return => {
            let mut ops = view.operands(inst);
            let vals = ops.values();
            let val = match vals.len() {
                0 if ret_ty == BvScalarTy::Unit => BvVal::Unit,
                1 => ctx.lookup(vals.get(0).index(), inst)?,
                count => return Err(CertLowerError::UnsupportedMultiReturn { count }),
            };
            let term = BvOutcome { val, trap: None, ub: None };
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term))
        }
        CertTerm::Trap => {
            let dummy = ctx.dummy_val(ret_ty)?;
            let t = BvTrap {
                when: ctx.bv.pred_const(true),
                reason: ctx.bv.bv_const(u64::from(view.operands(inst).imm()), 64),
            };
            let term = BvOutcome { val: dummy, trap: Some(t), ub: None };
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term))
        }
        CertTerm::Unreachable => {
            let dummy = ctx.dummy_val(ret_ty)?;
            let u = ctx.bv.pred_const(true);
            let term = BvOutcome { val: dummy, trap: None, ub: Some(u) };
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term))
        }
        CertTerm::Jump => {
            let mut ops = view.operands(inst);
            let target = ops.target();
            let term = lower_bv_target(view, target, ret_ty, inst, ctx)?;
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term))
        }
        CertTerm::Br => {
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
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, term))
        }
        CertTerm::Switch => {
            ctx.bump_node()?;
            let mut ops = view.operands(inst);
            let scrut_val = ops.value();
            let scrut_ty = view.ty(scrut_val);
            lower_bv_ty(scrut_ty)?;
            let scrut_width = scrut_ty.bits(view.head.ptr_bits);
            let scrut = ctx.lookup(scrut_val.index(), inst)?;
            let default_target = ops.target();
            let cases = ops.cases(scrut_val);
            let mut case_list = {
        let scratch_alloc = ctx.alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<(u64, Target<'_>)>| with alloc = scratch_alloc { v.free() },
        )
    };
            for (words, tgt) in cases {
                let k = u64::try_from(wide_value(words, scrut_width)).unwrap_or(0);
                with alloc = ctx.alloc { case_list.push((k, tgt)) };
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
            Ok(finish_block_outcome(ctx.bv, block_trap, block_ub, acc))
        }
    }
}

fn lower_bv_unary<'a, 'b>(
    view: View<'_>,
    inst: usize,
    op: CertUnary,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BvVal, CertLowerError> {
    ctx.bump_node()?;
    let ty = cert_ty(view, inst)?;
    let bv_ty = lower_bv_ty(ty)?;
    let mut ops = view.operands(inst);
    let arg = ctx.lookup(ops.value().index(), inst)?;
    match (bv_ty, arg) {
        (BvScalarTy::Bool, BvVal::Bool(p)) => Ok(BvVal::Bool(match op {
            CertUnary::Not => ctx.bv.pred_not(p),
            CertUnary::Neg => p,
        })),
        (BvScalarTy::Bits(w), BvVal::Bv { id, width, .. }) if w == width => {
            let un = match op {
                CertUnary::Not => BvUnOp::Not,
                CertUnary::Neg => BvUnOp::Neg,
            };
            let res = ctx.bv.bv_un(un, id);
            Ok(BvVal::Bv { id: res, width: w, known_const: None })
        }
        (BvScalarTy::Unit, BvVal::Unit | BvVal::Bool(_) | BvVal::Bv { .. })
        | (BvScalarTy::Bool, BvVal::Unit | BvVal::Bv { .. })
        | (BvScalarTy::Bits(_), BvVal::Unit | BvVal::Bool(_) | BvVal::Bv { .. }) => {
            Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst })
        }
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
    op: CertBinary,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<(BvVal, Option<BvTrap>), CertLowerError> {
    ctx.bump_node()?;
    let ty = cert_ty(view, inst)?;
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
            CertBinary::And | CertBinary::Mul => ctx.bv.pred_and(a, b),
            CertBinary::Or => ctx.bv.pred_or(a, b),
            CertBinary::Xor | CertBinary::Add | CertBinary::Sub => ctx.bv.pred_xor(a, b),
            CertBinary::Shl | CertBinary::Lshr | CertBinary::Ashr => a,
            CertBinary::Udiv | CertBinary::Urem | CertBinary::Sdiv | CertBinary::Srem
            | CertBinary::Umin | CertBinary::Umax | CertBinary::Smin | CertBinary::Smax => {
                return Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst });
            }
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
        CertBinary::Add => {
            let id = ctx.bv.bv_bin(BvBinOp::Add, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Sub => {
            let id = ctx.bv.bv_bin(BvBinOp::Sub, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Mul => {
            let id = ctx.bv.bv_bin(BvBinOp::Mul, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::And => {
            let id = ctx.bv.bv_bin(BvBinOp::BitAnd, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Or => {
            let id = ctx.bv.bv_bin(BvBinOp::BitOr, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Xor => {
            let id = ctx.bv.bv_bin(BvBinOp::BitXor, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Shl => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::Shl, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Lshr => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::LShr, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Ashr => {
            let amt = mask_bv_shift_amt(ctx.bv, b, b_const, w);
            let id = ctx.bv.bv_bin(BvBinOp::AShr, a, amt);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Umin => {
            let lt = ctx.bv.cmp(BvCmp::Ult, a, b);
            let id = ctx.bv.bv_ite(lt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Umax => {
            let gt = ctx.bv.cmp(BvCmp::Ugt, a, b);
            let id = ctx.bv.bv_ite(gt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Smin => {
            let lt = ctx.bv.cmp(BvCmp::Slt, a, b);
            let id = ctx.bv.bv_ite(lt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Smax => {
            let gt = ctx.bv.cmp(BvCmp::Sgt, a, b);
            let id = ctx.bv.bv_ite(gt, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, None))
        }
        CertBinary::Udiv | CertBinary::Urem => {
            let bv_op = if op == CertBinary::Udiv { BvBinOp::UDiv } else { BvBinOp::URem };
            let trap = match b_const {
                Some(k) if k != 0 => None,
                Some(_) | None => {
                    let zero = ctx.bv.bv_const(0, w);
                    Some(BvTrap {
                        when: ctx.bv.cmp(BvCmp::Eq, b, zero),
                        reason: ctx.bv.bv_const(DIV_ZERO, 64),
                    })
                }
            };
            let id = ctx.bv.bv_bin(bv_op, a, b);
            Ok((BvVal::Bv { id, width: w, known_const: None }, trap))
        }
        CertBinary::Sdiv | CertBinary::Srem => lower_bv_signed_div_rem(op, a, b, b_const, w, ctx),
    }
}

fn lower_bv_signed_div_rem<'a, 'b>(
    op: CertBinary,
    a: BvId,
    b: BvId,
    b_const: Option<u64>,
    width: u8,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<(BvVal, Option<BvTrap>), CertLowerError> {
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
        Some(_) | None => Some(BvTrap {
            when: ctx.bv.cmp(BvCmp::Eq, b, zero),
            reason: ctx.bv.bv_const(DIV_ZERO, 64),
        }),
    };

    if op == CertBinary::Sdiv {
        let q = ctx.bv.bv_bin(BvBinOp::UDiv, abs_a, abs_b);
        let neg_q = ctx.bv.bv_un(BvUnOp::Neg, q);
        let diff_sign = ctx.bv.pred_xor(a_neg, b_neg);
        let signed_q = ctx.bv.bv_ite(diff_sign, neg_q, q);
        let overflow = match b_const {
            Some(k) if k != all_ones => None,
            Some(_) | None => {
                let min_bits = 1u64 << (u32::from(width) - 1);
                let min_v = ctx.bv.bv_const(min_bits, width);
                let neg_one = ctx.bv.bv_const(all_ones, width);
                let is_min = ctx.bv.cmp(BvCmp::Eq, a, min_v);
                let is_neg_one = ctx.bv.cmp(BvCmp::Eq, b, neg_one);
                Some(BvTrap {
                    when: ctx.bv.pred_and(is_min, is_neg_one),
                    reason: ctx.bv.bv_const(DIV_OVERFLOW, 64),
                })
            }
        };
        let trap = BvTrap::first(ctx.bv, rhs_zero, overflow);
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
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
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
    op: CertConvert,
    ctx: &mut BvLowerCtx<'a, 'b, '_>,
) -> Result<BvVal, CertLowerError> {
    ctx.bump_node()?;
    let dst_ty = lower_bv_ty(cert_ty(view, inst)?)?;
    let mut ops = view.operands(inst);
    let src_v = ops.value();
    lower_bv_ty(view.ty(src_v))?;
    let src = ctx.lookup(src_v.index(), inst)?;

    match (op, src, dst_ty) {
        (CertConvert::Zext, BvVal::Bool(p), BvScalarTy::Bits(dst_w)) => {
            let one = ctx.bv.bv_const(1, dst_w);
            let zero = ctx.bv.bv_const(0, dst_w);
            let id = ctx.bv.bv_ite(p, one, zero);
            Ok(BvVal::Bv { id, width: dst_w, known_const: None })
        }
        (CertConvert::Zext, BvVal::Bv { id, width: src_w, known_const }, BvScalarTy::Bits(dst_w)) => {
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
        (CertConvert::Sext, BvVal::Bool(p), BvScalarTy::Bits(dst_w)) => {
            let all_ones = ctx.bv.bv_const(width_mask(u32::from(dst_w)), dst_w);
            let zero = ctx.bv.bv_const(0, dst_w);
            let id = ctx.bv.bv_ite(p, all_ones, zero);
            Ok(BvVal::Bv { id, width: dst_w, known_const: None })
        }
        (CertConvert::Sext, BvVal::Bv { id, width: src_w, .. }, BvScalarTy::Bits(dst_w)) => {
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
        (CertConvert::Trunc, BvVal::Bv { id, width: src_w, .. }, BvScalarTy::Bool) => {
            let one = ctx.bv.bv_const(1, src_w);
            let lsb = ctx.bv.bv_bin(BvBinOp::BitAnd, id, one);
            let zero = ctx.bv.bv_const(0, src_w);
            let p = ctx.bv.cmp(BvCmp::Ne, lsb, zero);
            Ok(BvVal::Bool(p))
        }
        (CertConvert::Trunc, BvVal::Bv { id, width: src_w, known_const }, BvScalarTy::Bits(dst_w)) => {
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
        (CertConvert::Trunc, BvVal::Bool(p), BvScalarTy::Bool) => Ok(BvVal::Bool(p)),
        (CertConvert::Zext | CertConvert::Sext | CertConvert::Trunc,
            BvVal::Unit, BvScalarTy::Unit | BvScalarTy::Bool | BvScalarTy::Bits(_))
        | (CertConvert::Zext | CertConvert::Sext | CertConvert::Trunc,
            BvVal::Bool(_) | BvVal::Bv { .. }, BvScalarTy::Unit)
        | (CertConvert::Zext | CertConvert::Sext,
            BvVal::Bool(_) | BvVal::Bv { .. }, BvScalarTy::Bool)
        | (CertConvert::Trunc, BvVal::Bool(_), BvScalarTy::Bits(_)) => {
            Err(CertLowerError::UnsupportedOp { op: view.op(inst), inst })
        }
    }
}

fn build_bv_refinement_goal(
    bv: &mut BvBuilder<'_>,
    before_out: BvOutcome,
    after_out: BvOutcome,
) -> Option<PredId> {
    let vals_eq = bv_val_eq(bv, before_out.val, after_out.val)?;

    Some(build_trap_ub_guarded_goal(
        bv, before_out.trap, before_out.ub, after_out.trap, after_out.ub, vals_eq,
    ))
}

/// Maximum number of canonical loop header phis supported by `validate_canonical_loop_bv_lrat`.
const MAX_LOOP_PHIS: usize = 16;

/// Static loop-phi label (`phi0`..`phi15`) for canonical single-backedge loop translation
/// validation (`validate_canonical_loop_bv_lrat`).
const fn phi_label(idx: usize) -> Option<&'static str> {
    match idx {
        0 => Some("phi0"),
        1 => Some("phi1"),
        2 => Some("phi2"),
        3 => Some("phi3"),
        4 => Some("phi4"),
        5 => Some("phi5"),
        6 => Some("phi6"),
        7 => Some("phi7"),
        8 => Some("phi8"),
        9 => Some("phi9"),
        10 => Some("phi10"),
        11 => Some("phi11"),
        12 => Some("phi12"),
        13 => Some("phi13"),
        14 => Some("phi14"),
        15 => Some("phi15"),
        16.. => None,
    }
}

#[derive(Clone, Copy, Debug)]
struct CanonicalLoopInfo {
    preheader: Block,
    header: Block,
    back_is_then: bool,
    pre_jump_inst: usize,
    hdr_br_inst: usize,
}

#[derive(Clone, Copy, Debug)]
struct OsrAuxSpec {
    iv_idx: usize,
    iv_is_inc: bool,
    delta_inst: usize,
    width: u8,
}

struct PreheaderLowered {
    trap: Option<BvTrap>,
    ub: Option<PredId>,
}

struct LoopStepLowered {
    pre_trap: Option<BvTrap>,
    pre_ub: Option<PredId>,
    hdr_trap: Option<BvTrap>,
    hdr_ub: Option<PredId>,
    back_cond: PredId,
    exit_out: BvOutcome,
    extra_val: Option<BvVal>,
}

#[inline]
fn bv_val_eq(bv: &mut BvBuilder<'_>, a: BvVal, b: BvVal) -> Option<PredId> {
    match (a, b) {
        (BvVal::Unit, BvVal::Unit) => Some(bv.pred_const(true)),
        (BvVal::Bool(pa), BvVal::Bool(pb)) => Some(bv.pred_iff(pa, pb)),
        (BvVal::Bv { id: ia, width: wa, .. }, BvVal::Bv { id: ib, width: wb, .. }) if wa == wb => {
            Some(bv.cmp(BvCmp::Eq, ia, ib))
        }
        (BvVal::Unit, BvVal::Bool(_) | BvVal::Bv { .. })
        | (BvVal::Bool(_), BvVal::Unit | BvVal::Bv { .. })
        | (BvVal::Bv { .. }, BvVal::Unit | BvVal::Bool(_) | BvVal::Bv { .. }) => None,
    }
}

#[inline]
fn pred_and_all(bv: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    let Some((&first, rest)) = preds.split_first() else {
        return bv.pred_const(true);
    };
    let mut acc = first;
    for &p in rest {
        acc = bv.pred_and(acc, p);
    }
    acc
}

fn build_trap_ub_guarded_goal(
    bv: &mut BvBuilder<'_>,
    before_trap: Option<BvTrap>,
    before_ub: Option<PredId>,
    after_trap: Option<BvTrap>,
    after_ub: Option<PredId>,
    body_when_no_trap: PredId,
) -> PredId {
    if before_ub.is_none()
        && after_ub.is_none()
        && before_trap.is_none()
        && after_trap.is_none()
    {
        return body_when_no_trap;
    }
    let trap_eq = match (before_trap, after_trap) {
        (None, None) => None,
        (Some(bt), None) => Some(bv.pred_not(bt.when)),
        (None, Some(at)) => Some(bv.pred_not(at.when)),
        (Some(bt), Some(at)) => {
            let same_path = bv.pred_iff(bt.when, at.when);
            let same_reason = bv.cmp(BvCmp::Eq, bt.reason, at.reason);
            let guarded = bv.pred_implies(bt.when, same_reason);
            Some(bv.pred_and(same_path, guarded))
        }
    };
    let val_cond = match before_trap {
        None => body_when_no_trap,
        Some(bt) => {
            let not_bt = bv.pred_not(bt.when);
            bv.pred_implies(not_bt, body_when_no_trap)
        }
    };
    let mut body = match trap_eq {
        None => val_cond,
        Some(te) => bv.pred_and(te, val_cond),
    };
    if let Some(au) = after_ub {
        let not_au = bv.pred_not(au);
        body = bv.pred_and(not_au, body);
    }
    match before_ub {
        None => body,
        Some(bu) => {
            let not_bu = bv.pred_not(bu);
            bv.pred_implies(not_bu, body)
        }
    }
}

fn const_u64_in_view(view: View<'_>, inst: usize) -> Option<u64> {
    let ty = Ty(*view.tys.get(inst)?);
    let BvScalarTy::Bits(w) = lower_bv_ty(ty).ok()? else {
        return None;
    };
    let v = super::decode::IntMode::Narrow.const_u64(&view, inst)?;
    Some(v & width_mask(u32::from(w)))
}

/// Recognizes a canonical single-backedge counted loop:
/// `preheader (Block(0)) --Jump(init_args)--> header (1-block body, >=1 phis) --Br--> {header, exit}`.
///
/// Any irreducible, multi-header, multi-block, or nested loop returns `None` (or is caught by
/// `visiting` during exit-DAG lowering) and is loudly refused with `LoopNotSupported`.
fn match_canonical_single_backedge_loop(view: View<'_>) -> Option<CanonicalLoopInfo> {
    if view.blocks() < 3 {
        return None;
    }
    let preheader = Block(0);
    let pre_range = view.block(preheader);
    if pre_range.is_empty() {
        return None;
    }
    let pre_jump_inst = pre_range.end - 1;
    if view.op(pre_jump_inst) != Op::Jump {
        return None;
    }
    let mut pre_ops = view.operands(pre_jump_inst);
    let jump_tgt = pre_ops.target();
    let header = jump_tgt.block;
    if header == preheader || header.index() >= view.blocks() {
        return None;
    }
    let hdr_params = view.params(header);
    if hdr_params.is_empty() || hdr_params.len() != jump_tgt.args.len() {
        return None;
    }

    let hdr_range = view.block(header);
    if hdr_range.is_empty() {
        return None;
    }
    let hdr_br_inst = hdr_range.end - 1;
    if view.op(hdr_br_inst) != Op::Br {
        return None;
    }
    let mut hdr_ops = view.operands(hdr_br_inst);
    let _cond = hdr_ops.value();
    let then_tgt = hdr_ops.target();
    let else_tgt = hdr_ops.target();
    let (back_is_then, back_tgt, exit_tgt) =
        if then_tgt.block == header && else_tgt.block != header {
            (true, then_tgt, else_tgt)
        } else if else_tgt.block == header && then_tgt.block != header {
            (false, else_tgt, then_tgt)
        } else {
            return None;
        };
    let exit = exit_tgt.block;
    if exit == preheader || exit == header || exit.index() >= view.blocks() {
        return None;
    }
    if back_tgt.args.len() != hdr_params.len() || exit_tgt.args.len() != view.params(exit).len() {
        return None;
    }
    Some(CanonicalLoopInfo { preheader, header, back_is_then, pre_jump_inst, hdr_br_inst })
}

/// Detects an Operator Strength Reduction (OSR) extra derived-IV phi in `after` (`after_phis ==
/// before_phis + 1`) stepped by `aux + delta` where `delta` is loop-invariant and `before` has a
/// matching unit-step induction variable (`iv + 1` or `iv - 1`). The candidate affine relation
/// `aux == init_aux + steps(iv, init_iv) * delta` is completely untrusted and independently proved
/// for both Base Case and Inductive Step by `bv_lrat` + zero-TCB LRAT.
fn detect_osr_aux(
    before: View<'_>,
    bl: CanonicalLoopInfo,
    after: View<'_>,
    al: CanonicalLoopInfo,
) -> Option<OsrAuxSpec> {
    let b_params = before.params(bl.header);
    let a_params = after.params(al.header);
    let k = b_params.len();
    if a_params.len() != k + 1 {
        return None;
    }
    let aux_param_inst = a_params.start + k;
    let BvScalarTy::Bits(aux_w) = lower_bv_ty(Ty(*after.tys.get(aux_param_inst)?)).ok()? else {
        return None;
    };

    let mut a_ops = after.operands(al.hdr_br_inst);
    a_ops.value();
    let a_then = a_ops.target();
    let a_else = a_ops.target();
    let a_back = if al.back_is_then { a_then } else { a_else };
    let aux_next_inst = a_back.args.iter().nth(k)?.index();
    if after.op(aux_next_inst) != Op::Add {
        return None;
    }
    let mut add_ops = after.operands(aux_next_inst);
    let add_lhs = add_ops.value().index();
    let add_rhs = add_ops.value().index();
    let delta_inst = if add_lhs == aux_param_inst {
        add_rhs
    } else if add_rhs == aux_param_inst {
        add_lhs
    } else {
        return None;
    };
    let delta_in_pre = after.block(al.preheader).contains(&delta_inst);
    let delta_is_const = const_u64_in_view(after, delta_inst).is_some();
    if !delta_in_pre && !delta_is_const {
        return None;
    }
    if lower_bv_ty(Ty(*after.tys.get(delta_inst)?)).ok()? != BvScalarTy::Bits(aux_w) {
        return None;
    }

    let mut b_ops = before.operands(bl.hdr_br_inst);
    b_ops.value();
    let b_then = b_ops.target();
    let b_else = b_ops.target();
    let b_back = if bl.back_is_then { b_then } else { b_else };

    for (iv_idx, (iv_param_inst, iv_next_val)) in b_params.zip(b_back.args.iter()).enumerate() {
        if lower_bv_ty(Ty(*before.tys.get(iv_param_inst)?)).ok() != Some(BvScalarTy::Bits(aux_w)) {
            continue;
        }
        let iv_next_inst = iv_next_val.index();
        let op = before.op(iv_next_inst);
        if op != Op::Add && op != Op::Sub {
            continue;
        }
        let mut iv_ops = before.operands(iv_next_inst);
        let lhs = iv_ops.value().index();
        let rhs = iv_ops.value().index();
        let step_inst = if lhs == iv_param_inst {
            rhs
        } else if op == Op::Add && rhs == iv_param_inst {
            lhs
        } else {
            continue;
        };
        if const_u64_in_view(before, step_inst) == Some(1) {
            return Some(OsrAuxSpec { iv_idx, iv_is_inc: op == Op::Add, delta_inst, width: aux_w });
        }
    }
    None
}

fn bv_sub_opt(bv: &mut BvBuilder<'_>, lhs: BvVal, rhs: BvVal) -> Option<(BvId, u8)> {
    let (BvVal::Bv { id: a, width: wa, .. }, BvVal::Bv { id: b, width: wb, known_const: kb }) =
        (lhs, rhs)
    else {
        return None;
    };
    if wa != wb {
        return None;
    }
    if kb == Some(0) { Some((a, wa)) } else { Some((bv.bv_bin(BvBinOp::Sub, a, b), wa)) }
}

fn bv_add_opt(bv: &mut BvBuilder<'_>, lhs: BvVal, rhs_id: BvId, rhs_w: u8) -> Option<BvId> {
    let BvVal::Bv { id: a, width: wa, known_const: ka } = lhs else {
        return None;
    };
    if wa != rhs_w {
        return None;
    }
    if ka == Some(0) { Some(rhs_id) } else { Some(bv.bv_bin(BvBinOp::Add, a, rhs_id)) }
}

fn build_osr_invariant(
    bv: &mut BvBuilder<'_>,
    iv_val: BvVal,
    init_iv: BvVal,
    init_aux: BvVal,
    aux_val: BvVal,
    delta_val: BvVal,
    iv_is_inc: bool,
) -> Option<PredId> {
    let (steps_id, w) = if iv_is_inc {
        bv_sub_opt(bv, iv_val, init_iv)?
    } else {
        bv_sub_opt(bv, init_iv, iv_val)?
    };
    let BvVal::Bv { id: delta_id, width: dw, .. } = delta_val else {
        return None;
    };
    let BvVal::Bv { id: aux_id, width: aw, .. } = aux_val else {
        return None;
    };
    if dw != w || aw != w {
        return None;
    }
    let prod = bv.bv_bin(BvBinOp::Mul, steps_id, delta_id);
    let expected = bv_add_opt(bv, init_aux, prod, w)?;
    Some(bv.cmp(BvCmp::Eq, aux_id, expected))
}

fn lower_canonical_preheader<'a>(
    view: View<'_>,
    info: CanonicalLoopInfo,
    shared_params: &[BvVal],
    bv: &mut BvBuilder<'a>,
    init_vals: &mut Vec<BvVal>,
) -> Result<PreheaderLowered, CertLowerError> using alloc: Alloc<'a> {
    check_lower_scratch(view)?;
    let mut val_env = crate::guard_vec(Vec::with_capacity(view.len()), alloc);
    for _ in 0..view.len() {
        val_env.push(None);
    }
    for (p_inst, &param_val) in view.params(info.preheader).zip(shared_params.iter()) {
        *val_env.as_mut_slice().get_mut(p_inst).ok_or(CertLowerError::MalformedIr {
            inst: p_inst,
            reason: "parameter index out of bounds",
        })? = Some(param_val);
    }
    let mut tails = crate::guard_vec(Vec::with_capacity(view.blocks()), alloc);
    for _ in 0..view.blocks() {
        tails.push(Tail::Fresh);
    }
    let mut undo = crate::guard_vec(Vec::new(), alloc);
    let mut ctx = BvLowerCtx {
        bv,
        val_env: &mut val_env,
        tails: TailMemo { blocks: &mut tails, visits: 0, scope: 0 },
        undo: &mut undo,
        nodes: 0,
        alloc,
    };
    let pre_state = lower_bv_block_prefix(view, info.preheader, &mut ctx)?;
    if pre_state.term_inst != info.pre_jump_inst || view.op(pre_state.term_inst) != Op::Jump {
        return Err(CertLowerError::MalformedIr {
            inst: pre_state.term_inst,
            reason: "canonical loop preheader must end in Op::Jump",
        });
    }
    let mut ops = view.operands(pre_state.term_inst);
    let jump_tgt = ops.target();
    init_vals.reserve_exact(jump_tgt.args.len());
    for arg in jump_tgt.args.iter() {
        init_vals.push(ctx.lookup(arg.index(), pre_state.term_inst)?);
    }
    Ok(PreheaderLowered { trap: pre_state.trap, ub: pre_state.ub })
}

fn lower_canonical_step<'a>(
    view: View<'_>,
    info: CanonicalLoopInfo,
    ret_ty: BvScalarTy,
    shared_params: &[BvVal],
    sym_phis: &[BvVal],
    extra_lookup_inst: Option<usize>,
    bv: &mut BvBuilder<'a>,
    init_vals: &mut Vec<BvVal>,
    next_vals: &mut Vec<BvVal>,
) -> Result<LoopStepLowered, CertLowerError> using alloc: Alloc<'a> {
    check_lower_scratch(view)?;
    let mut val_env = crate::guard_vec(Vec::with_capacity(view.len()), alloc);
    for _ in 0..view.len() {
        val_env.push(None);
    }
    for (p_inst, &param_val) in view.params(info.preheader).zip(shared_params.iter()) {
        *val_env.as_mut_slice().get_mut(p_inst).ok_or(CertLowerError::MalformedIr {
            inst: p_inst,
            reason: "parameter index out of bounds",
        })? = Some(param_val);
    }
    let mut tails = crate::guard_vec(Vec::with_capacity(view.blocks()), alloc);
    for _ in 0..view.blocks() {
        tails.push(Tail::Fresh);
    }
    let mut undo = crate::guard_vec(Vec::new(), alloc);
    let mut ctx = BvLowerCtx {
        bv,
        val_env: &mut val_env,
        tails: TailMemo { blocks: &mut tails, visits: 0, scope: 0 },
        undo: &mut undo,
        nodes: 0,
        alloc,
    };

    // 1. Lower preheader so loop-invariant definitions live in `ctx.val_env`.
    let pre_state = lower_bv_block_prefix(view, info.preheader, &mut ctx)?;
    if pre_state.term_inst != info.pre_jump_inst || view.op(pre_state.term_inst) != Op::Jump {
        return Err(CertLowerError::MalformedIr {
            inst: pre_state.term_inst,
            reason: "canonical loop preheader must end in Op::Jump",
        });
    }
    let mut pre_ops = view.operands(pre_state.term_inst);
    let jump_tgt = pre_ops.target();
    init_vals.reserve_exact(jump_tgt.args.len());
    for arg in jump_tgt.args.iter() {
        init_vals.push(ctx.lookup(arg.index(), pre_state.term_inst)?);
    }

    // 2. Bind loop-header phis to symbolic state vector and lower one iteration of `header`.
    let hdr_params = view.params(info.header);
    if hdr_params.len() != sym_phis.len() {
        return Err(CertLowerError::MalformedIr {
            inst: info.hdr_br_inst,
            reason: "symbolic loop phi count mismatch",
        });
    }
    for (p_inst, &phi_val) in hdr_params.zip(sym_phis.iter()) {
        ctx.bind(p_inst, phi_val);
    }
    let hdr_state = lower_bv_block_prefix(view, info.header, &mut ctx)?;
    if hdr_state.term_inst != info.hdr_br_inst || view.op(hdr_state.term_inst) != Op::Br {
        return Err(CertLowerError::MalformedIr {
            inst: hdr_state.term_inst,
            reason: "canonical loop header must end in Op::Br",
        });
    }
    let mut hdr_ops = view.operands(hdr_state.term_inst);
    let BvVal::Bool(raw_cond) = ctx.lookup(hdr_ops.value().index(), hdr_state.term_inst)? else {
        return Err(CertLowerError::MalformedIr {
            inst: hdr_state.term_inst,
            reason: "loop branch condition must have i1 type",
        });
    };
    let then_tgt = hdr_ops.target();
    let else_tgt = hdr_ops.target();
    let (back_cond, back_tgt, exit_tgt) = if info.back_is_then {
        (raw_cond, then_tgt, else_tgt)
    } else {
        (ctx.bv.pred_not(raw_cond), else_tgt, then_tgt)
    };
    next_vals.reserve_exact(back_tgt.args.len());
    for arg in back_tgt.args.iter() {
        next_vals.push(ctx.lookup(arg.index(), hdr_state.term_inst)?);
    }
    let extra_val = match extra_lookup_inst {
        Some(ei) => Some(ctx.lookup(ei, hdr_state.term_inst)?),
        None => None,
    };

    // 3. Lower the exit DAG while marking `preheader` and `header` as `visiting` so any nested
    //    or unstructured back-edge from the exit path is loudly refused with `LoopNotSupported`.
    *ctx.tails.blocks.get_mut(info.preheader.index()).ok_or(CertLowerError::MalformedIr {
        inst: info.hdr_br_inst,
        reason: "loop preheader index out of bounds",
    })? = Tail::Visiting;
    *ctx.tails.blocks.get_mut(info.header.index()).ok_or(CertLowerError::MalformedIr {
        inst: info.hdr_br_inst,
        reason: "loop header index out of bounds",
    })? = Tail::Visiting;
    // The memo is local to this step and is discarded after exit lowering.
    let exit_out = lower_bv_target(view, exit_tgt, ret_ty, hdr_state.term_inst, &mut ctx)?;

    Ok(LoopStepLowered {
        pre_trap: pre_state.trap,
        pre_ub: pre_state.ub,
        hdr_trap: hdr_state.trap,
        hdr_ub: hdr_state.ub,
        back_cond,
        exit_out,
        extra_val,
    })
}

fn init_shared_entry_params<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    proofs: &[super::semproof::ParamProof],
    bv: &mut BvBuilder<'a>,
    shared_params: &mut Vec<BvVal>,
) -> Result<(), Guarded<'a, String>> using alloc: Alloc<'a> {
    let before_params = before.params(Block(0));
    let after_params = after.params(Block(0));
    if before_params.len() != after_params.len() || before_params.len() > PARAM_NAMES.len() {
        return Err(cert_text(alloc, format_args!("invalid entry parameter counts in pass `{pass_name}`")));
    }
    shared_params.reserve_exact(before_params.len());
    for (idx, ((b_inst, a_inst), pname)) in before_params.zip(after_params).zip(PARAM_NAMES).enumerate() {
        let b_ty = match cert_ty(before, b_inst).and_then(lower_bv_ty) {
            Ok(t) => t,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("before param {idx}: {err}"));
                return Err(reason);
            }
        };
        let a_ty = match cert_ty(after, a_inst).and_then(lower_bv_ty) {
            Ok(t) => t,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("after param {idx}: {err}"));
                return Err(reason);
            }
        };
        if b_ty != a_ty {
            let reason = cert_text(alloc, format_args!(
                "param {idx} type mismatch in pass `{pass_name}`: before {:?} vs after {:?}",
                b_ty, a_ty
            ));
            return Err(reason);
        }
        let pval = match b_ty {
            BvScalarTy::Bool => BvVal::Bool(bv.add_bool_var(pname)),
            BvScalarTy::Bits(w) => {
                let id = bv.add_bv_var(pname, w);
                BvVal::Bv { id, width: w, known_const: None }
            }
            BvScalarTy::Unit => {
                let reason = cert_text(alloc, format_args!(
                    "param {idx} in pass `{pass_name}` cannot be unit"
                ));
                return Err(reason);
            }
        };
        shared_params.push(pval);
    }

    for proof in proofs {
        let Some(&BvVal::Bv { id, width, .. }) = shared_params.as_slice().get(proof.param_idx)
        else {
            continue;
        };
        if proof.non_zero {
            let z = bv.bv_const(0, width);
            let nz = bv.cmp(BvCmp::Ne, id, z);
            bv.add_assume(nz);
        }
        if let Some((lo, hi)) = proof.range {
            if lo > hi || hi > width_mask(u32::from(width)) {
                continue;
            }
            let lo_c = bv.bv_const(lo, width);
            let hi_c = bv.bv_const(hi, width);
            let ge = bv.cmp(BvCmp::Uge, id, lo_c);
            let le = bv.cmp(BvCmp::Ule, id, hi_c);
            bv.add_assume(ge);
            bv.add_assume(le);
        }
    }
    Ok(())
}

/// Canonical single-backedge loop-idiom Translation Validation scaffold (Trivet Sep '26):
/// proves loop-invariant hoisting and strength-reduction transforms via two independent `bv_lrat`
/// obligations sealed into a `CertKind::CoinductiveLrat` `BLAZE-PCC-V1` envelope:
///
/// 1. **Base Case (Preheader Entry):** preheader trap/UB equivalence + identical initial
///    induction-variable and loop-carried accumulator values on entry to `header`.
/// 2. **Inductive Step (1 Symbolic Iteration):** for all entry parameters and all symbolic loop
///    states `S`, one iteration preserves trap/UB behavior, back-edge/exit branch decision,
///    next-iteration state vector `S'` (and optional OSR derived-IV affine invariant), and exit
///    return-value refinement.
fn validate_canonical_loop_bv_lrat<'a>(
    pass_name: &str,
    before: View<'_>,
    after: View<'_>,
    bl: CanonicalLoopInfo,
    al: CanonicalLoopInfo,
    ret_ty: BvScalarTy,
    proofs: &[super::semproof::ParamProof],
    opts: BvOpts,
    alloc: Alloc<'a>,
) -> BvTranslationVerdict<'a> {
    let b_hdr_params = before.params(bl.header);
    let a_hdr_params = after.params(al.header);
    let k = b_hdr_params.len();
    if k > MAX_LOOP_PHIS {
        let reason = cert_text(alloc, format_args!(
            "canonical loop `{pass_name}` has {k} header phis (max {MAX_LOOP_PHIS})",
        ));
        return BvTranslationVerdict::Refused { reason };
    }

    let osr_spec = if a_hdr_params.len() == k {
        None
    } else if a_hdr_params.len() == k + 1 {
        match detect_osr_aux(before, bl, after, al) {
            Some(spec) => Some(spec),
            None => {
                let reason = cert_text(alloc, format_args!(
                    "canonical loop `{pass_name}` extra header phi does not match linear OSR pattern"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
        }
    } else {
        let reason = cert_text(alloc, format_args!(
            "canonical loop `{pass_name}` phi count mismatch: before {k} vs after {}",
            a_hdr_params.len()
        ));
        return BvTranslationVerdict::Refused { reason };
    };

    let mut phi_tys = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(k) },
            move |v: Vec<BvScalarTy>| with alloc = scratch_alloc { v.free() },
        )
    };
    for (idx, (b_pi, a_pi)) in b_hdr_params.zip(a_hdr_params.take(k)).enumerate() {
        let b_ty = match cert_ty(before, b_pi).and_then(lower_bv_ty) {
            Ok(t) => t,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("before loop phi {idx}: {err}"));
                return BvTranslationVerdict::Refused { reason };
            }
        };
        let a_ty = match cert_ty(after, a_pi).and_then(lower_bv_ty) {
            Ok(t) => t,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("after loop phi {idx}: {err}"));
                return BvTranslationVerdict::Refused { reason };
            }
        };
        if b_ty != a_ty || b_ty == BvScalarTy::Unit {
            let reason = cert_text(alloc, format_args!(
                "canonical loop `{pass_name}` phi {idx} type mismatch: before {:?} vs after {:?}",
                b_ty, a_ty
            ));
            return BvTranslationVerdict::Refused { reason };
        }
        with alloc = alloc { phi_tys.push(b_ty) };
    }

    // -------------------------------------------------------------------------
    // Obligation 1: Base Case (Preheader Entry State Equivalence)
    // -------------------------------------------------------------------------
    let mut base_bv = BvBuilder::new_in(alloc);
    let mut base_params = crate::guard_vec(Vec::new(), alloc);
    let params = with alloc = alloc {
        init_shared_entry_params(pass_name, before, after, proofs, &mut base_bv, &mut base_params)
    };
    if let Err(reason) = params {
        return BvTranslationVerdict::Refused { reason };
    }
    let mut b_base_init = crate::guard_vec(Vec::new(), alloc);
    let pre = with alloc = alloc {
        lower_canonical_preheader(before, bl, base_params.as_slice(), &mut base_bv, &mut b_base_init)
    };
    let b_pre = match pre {
        Ok(p) => p,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("before preheader: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };
    let mut a_base_init = crate::guard_vec(Vec::new(), alloc);
    let pre = with alloc = alloc {
        lower_canonical_preheader(after, al, base_params.as_slice(), &mut base_bv, &mut a_base_init)
    };
    let a_pre = match pre {
        Ok(p) => p,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("after preheader: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };

    let mut init_eqs = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(k) },
            move |v: Vec<PredId>| with alloc = scratch_alloc { v.free() },
        )
    };
    for j in 0..k {
        let Some(eq) = b_base_init.as_slice().get(j).zip(a_base_init.as_slice().get(j))
            .and_then(|(&lhs, &rhs)| bv_val_eq(&mut base_bv, lhs, rhs)) else {
            let reason = cert_text(alloc, format_args!(
                "canonical loop `{pass_name}` initial phi {j} representation mismatch"
            ));
            return BvTranslationVerdict::Refused { reason };
        };
        with alloc = alloc { init_eqs.push(eq) };
    }
    let base_body = pred_and_all(&mut base_bv, init_eqs.as_slice());
    let base_goal = build_trap_ub_guarded_goal(
        &mut base_bv,
        b_pre.trap,
        b_pre.ub,
        a_pre.trap,
        a_pre.ub,
        base_body,
    );
    base_bv.set_goal(base_goal);

    let base_cert = match prove_bv(&base_bv, opts, alloc) {
        BvVerdict::Proved(cert) => cert,
        BvVerdict::Refuted(ce) => return BvTranslationVerdict::Miscompiled(ce),
        BvVerdict::BudgetExceeded { conflicts } => {
            return BvTranslationVerdict::BudgetExceeded { conflicts };
        }
        BvVerdict::Refused { reason } => return BvTranslationVerdict::Refused { reason },
    };

    // -------------------------------------------------------------------------
    // Obligation 2: Inductive Step (1 Symbolic Iteration Lockstep Equivalence)
    // -------------------------------------------------------------------------
    let mut step_bv = BvBuilder::new_in(alloc);
    let mut step_params = crate::guard_vec(Vec::new(), alloc);
    let params = with alloc = alloc {
        init_shared_entry_params(pass_name, before, after, proofs, &mut step_bv, &mut step_params)
    };
    if let Err(reason) = params {
        return BvTranslationVerdict::Refused { reason };
    }

    let mut sym_phis = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(k) },
            move |v: Vec<BvVal>| with alloc = scratch_alloc { v.free() },
        )
    };
    for (j, &ty) in phi_tys.as_slice().iter().enumerate() {
        let Some(phi_name) = phi_label(j) else {
            return BvTranslationVerdict::Refused {
                reason: with alloc = alloc { Guarded::from_str("canonical loop phi index exceeds max") },
            };
        };
        let pval = match ty {
            BvScalarTy::Bool => BvVal::Bool(step_bv.add_bool_var(phi_name)),
            BvScalarTy::Bits(w) => {
                let id = step_bv.add_bv_var(phi_name, w);
                BvVal::Bv { id, width: w, known_const: None }
            }
            BvScalarTy::Unit => {
                let reason = cert_text(alloc, format_args!(
                    "canonical loop `{pass_name}` phi {j} cannot be unit"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
        };
        with alloc = alloc { sym_phis.push(pval) };
    }

    let mut after_sym_phis = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(k + 1) },
            move |v: Vec<BvVal>| with alloc = scratch_alloc { v.free() },
        )
    };
    for &p in sym_phis.as_slice() {
        with alloc = alloc { after_sym_phis.push(p) };
    }
    let aux_sym = if let Some(spec) = osr_spec {
        let id = step_bv.add_bv_var("aux_phi", spec.width);
        let val = BvVal::Bv { id, width: spec.width, known_const: None };
        with alloc = alloc { after_sym_phis.push(val) };
        Some(val)
    } else {
        None
    };

    let mut b_init = crate::guard_vec(Vec::new(), alloc);
    let mut b_next = crate::guard_vec(Vec::new(), alloc);
    let step = with alloc = alloc {
        lower_canonical_step(
            before,
            bl,
            ret_ty,
            step_params.as_slice(),
            sym_phis.as_slice(),
            None,
            &mut step_bv,
            &mut b_init,
            &mut b_next,
        )
    };
    let b_step = match step {
        Ok(s) => s,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("before loop step: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };
    let mut a_init = crate::guard_vec(Vec::new(), alloc);
    let mut a_next = crate::guard_vec(Vec::new(), alloc);
    let step = with alloc = alloc {
        lower_canonical_step(
            after,
            al,
            ret_ty,
            step_params.as_slice(),
            after_sym_phis.as_slice(),
            osr_spec.map(|s| s.delta_inst),
            &mut step_bv,
            &mut a_init,
            &mut a_next,
        )
    };
    let a_step = match step {
        Ok(s) => s,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("after loop step: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };

    if let Some(u) = b_step.pre_ub {
        let not_u = step_bv.pred_not(u);
        step_bv.add_assume(not_u);
    }
    if let Some(t) = b_step.pre_trap {
        let not_t = step_bv.pred_not(t.when);
        step_bv.add_assume(not_t);
    }

    let mut next_eqs = {
        let scratch_alloc = alloc;
        LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(k + 1) },
            move |v: Vec<PredId>| with alloc = scratch_alloc { v.free() },
        )
    };
    for j in 0..k {
        let Some(eq) = b_next.as_slice().get(j).zip(a_next.as_slice().get(j))
            .and_then(|(&lhs, &rhs)| bv_val_eq(&mut step_bv, lhs, rhs)) else {
            let reason = cert_text(alloc, format_args!(
                "canonical loop `{pass_name}` next phi {j} representation mismatch"
            ));
            return BvTranslationVerdict::Refused { reason };
        };
        with alloc = alloc { next_eqs.push(eq) };
    }

    if let (Some(spec), Some(aux_cur), Some(delta_val)) = (osr_spec, aux_sym, a_step.extra_val) {
        let (Some(&iv), Some(&iv_init), Some(&aux_init), Some(&iv_next), Some(&aux_next)) = (
            sym_phis.as_slice().get(spec.iv_idx),
            b_init.as_slice().get(spec.iv_idx),
            a_init.as_slice().get(k),
            b_next.as_slice().get(spec.iv_idx),
            a_next.as_slice().get(k),
        ) else {
            let reason = cert_text(alloc, format_args!("canonical loop `{pass_name}` missing OSR phi"));
            return BvTranslationVerdict::Refused { reason };
        };
        let Some(inv_cur) = build_osr_invariant(
            &mut step_bv,
            iv,
            iv_init,
            aux_init,
            aux_cur,
            delta_val,
            spec.iv_is_inc,
        ) else {
            let reason = cert_text(alloc, format_args!(
                "canonical loop `{pass_name}` OSR invariant width mismatch"
            ));
            return BvTranslationVerdict::Refused { reason };
        };
        step_bv.add_assume(inv_cur);

        let Some(inv_next) = build_osr_invariant(
            &mut step_bv,
            iv_next,
            iv_init,
            aux_init,
            aux_next,
            delta_val,
            spec.iv_is_inc,
        ) else {
            let reason = cert_text(alloc, format_args!(
                "canonical loop `{pass_name}` OSR next-state invariant width mismatch"
            ));
            return BvTranslationVerdict::Refused { reason };
        };
        with alloc = alloc { next_eqs.push(inv_next) };
    }

    let cond_eq = step_bv.pred_iff(b_step.back_cond, a_step.back_cond);
    let next_all = pred_and_all(&mut step_bv, next_eqs.as_slice());
    let cont_ok = step_bv.pred_implies(b_step.back_cond, next_all);
    let Some(exit_refines) = build_bv_refinement_goal(&mut step_bv, b_step.exit_out, a_step.exit_out)
    else {
        let reason = cert_text(alloc, format_args!(
            "canonical loop `{pass_name}` exit return value representation mismatch"
        ));
        return BvTranslationVerdict::Refused { reason };
    };
    let not_back = step_bv.pred_not(b_step.back_cond);
    let exit_ok = step_bv.pred_implies(not_back, exit_refines);
    let step_body = pred_and_all(&mut step_bv, &[cond_eq, cont_ok, exit_ok]);
    let step_goal = build_trap_ub_guarded_goal(
        &mut step_bv,
        b_step.hdr_trap,
        b_step.hdr_ub,
        a_step.hdr_trap,
        a_step.hdr_ub,
        step_body,
    );
    step_bv.set_goal(step_goal);

    match prove_bv(&step_bv, opts, alloc) {
        BvVerdict::Proved(step_cert) => {
            let mut before_text = super::cap_str_writer(alloc, 0);
            if crate::print::write(before, &mut before_text).is_err() {
                let reason = cert_text(alloc, format_args!(
                    "pass `{pass_name}`: failed to serialize pre-pass LIR for certification"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
            let mut after_text = super::cap_str_writer(alloc, 0);
            if crate::print::write(after, &mut after_text).is_err() {
                let reason = cert_text(alloc, format_args!(
                    "pass `{pass_name}`: failed to serialize post-pass LIR for certification"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
            let before_blake3 = blake3_bytes(before_text.as_str().as_bytes());
            let after_blake3 = blake3_bytes(after_text.as_str().as_bytes());
            let effects = EffectManifest::pure_total();
            let envelope = seal_coinductive_lrat(
                pass_name,
                effects,
                before_text.as_str().as_bytes(),
                after_text.as_str().as_bytes(),
                base_cert.cnf_text.as_str(),
                base_cert.lrat_text.as_str(),
                step_cert.cnf_text.as_str(),
                step_cert.lrat_text.as_str(),
                alloc,
            );
            match verify_pcc_envelope(&envelope, &effects, alloc) {
                Ok(verified) => BvTranslationVerdict::Certified(BvTranslationCert {
                    pass_name: with alloc = alloc { Guarded::from_str(pass_name) },
                    before_blake3,
                    after_blake3,
                    init_lrat_cert: Some(base_cert),
                    lrat_cert: step_cert,
                    envelope,
                    verified,
                }),
                Err(err) => {
                    let reason = cert_text(alloc, format_args!(
                        "pcc verification failed for `{pass_name}`: {}", err.as_str()
                    ));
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

/// Validates exact 2's-complement bitvector equivalence/refinement of `(before, after)` using
/// Blaze's in-process bit-blaster, CDCL+LRAT SAT solver, independent TCB LRAT checker, and
/// `BLAZE-PCC-V1` cryptographic envelope sealing ([`VerifiedArtifact`]).
///
/// Handles both pure scalar SSA DAG functions (`CertKind::BitVecLrat`) and canonical
/// single-backedge counted loops (`preheader -> header -> exit`, proved via base case + inductive
/// step and sealed as `CertKind::CoinductiveLrat`). Unstructured, multi-block, nested, or
/// irreducible loops are loudly refused with `LoopNotSupported`.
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
            let reason = cert_text(alloc, format_args!("before: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };
    let after_ret_ty = match lower_bv_ret_ty(after) {
        Ok(ty) => ty,
        Err(err) => {
            let reason = cert_text(alloc, format_args!("after: {err}"));
            return BvTranslationVerdict::Refused { reason };
        }
    };

    let before_params = before.params(Block(0));
    let after_params = after.params(Block(0));
    if !super::semproof::compatible_signatures(before, after)
        || before_params.len() != after_params.len()
        || before_ret_ty != after_ret_ty
    {
        let reason = cert_text(alloc, format_args!(
            "signature mismatch in pass `{pass_name}`: before ({} params -> {:?}) vs after ({} params -> {:?})",
            before_params.len(),
            before_ret_ty,
            after_params.len(),
            after_ret_ty,
        ));
        return BvTranslationVerdict::Refused { reason };
    }
    if before_params.len() > PARAM_NAMES.len() {
        let reason = cert_text(alloc, format_args!(
            "pass `{pass_name}`: {}",
            CertLowerError::TooManyParams { count: before_params.len() }
        ));
        return BvTranslationVerdict::Refused { reason };
    }

    if let (Some(bl), Some(al)) = (
        match_canonical_single_backedge_loop(before),
        match_canonical_single_backedge_loop(after),
    ) {
        return validate_canonical_loop_bv_lrat(
            pass_name,
            before,
            after,
            bl,
            al,
            before_ret_ty,
            proofs,
            opts,
            alloc,
        );
    }

    let mut bv = BvBuilder::new_in(alloc);
    let mut shared_params = crate::guard_vec(Vec::new(), alloc);
    let params = with alloc = alloc {
        init_shared_entry_params(pass_name, before, after, proofs, &mut bv, &mut shared_params)
    };
    if let Err(reason) = params {
        return BvTranslationVerdict::Refused { reason };
    }

    let before_out =
        match lower_view_into_bv(before, before_ret_ty, shared_params.as_slice(), &mut bv, alloc) {
            Ok(o) => o,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("before: {err}"));
                return BvTranslationVerdict::Refused { reason };
            }
        };
    let after_out =
        match lower_view_into_bv(after, after_ret_ty, shared_params.as_slice(), &mut bv, alloc) {
            Ok(o) => o,
            Err(err) => {
                let reason = cert_text(alloc, format_args!("after: {err}"));
                return BvTranslationVerdict::Refused { reason };
            }
        };

    let Some(goal) = build_bv_refinement_goal(&mut bv, before_out, after_out) else {
        let reason = cert_text(alloc, format_args!(
            "pass `{pass_name}`: return value representation mismatch between before and after"
        ));
        return BvTranslationVerdict::Refused { reason };
    };
    bv.set_goal(goal);

    match prove_bv(&bv, opts, alloc) {
        BvVerdict::Proved(lrat_cert) => {
            let mut before_text = super::cap_str_writer(alloc, 0);
            if crate::print::write(before, &mut before_text).is_err() {
                let reason = cert_text(alloc, format_args!(
                    "pass `{pass_name}`: failed to serialize pre-pass LIR for certification"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
            let mut after_text = super::cap_str_writer(alloc, 0);
            if crate::print::write(after, &mut after_text).is_err() {
                let reason = cert_text(alloc, format_args!(
                    "pass `{pass_name}`: failed to serialize post-pass LIR for certification"
                ));
                return BvTranslationVerdict::Refused { reason };
            }
            let before_blake3 = blake3_bytes(before_text.as_str().as_bytes());
            let after_blake3 = blake3_bytes(after_text.as_str().as_bytes());
            let effects = EffectManifest::pure_total();
            let envelope = seal_bitvec_lrat(
                pass_name,
                effects,
                before_text.as_str().as_bytes(),
                after_text.as_str().as_bytes(),
                lrat_cert.cnf_text.as_str(),
                lrat_cert.lrat_text.as_str(),
                alloc,
            );
            match verify_pcc_envelope(&envelope, &effects, alloc) {
                Ok(verified) => BvTranslationVerdict::Certified(BvTranslationCert {
                    pass_name: with alloc = alloc { Guarded::from_str(pass_name) },
                    before_blake3,
                    after_blake3,
                    init_lrat_cert: None,
                    lrat_cert,
                    envelope,
                    verified,
                }),
                Err(err) => {
                    let reason = cert_text(alloc, format_args!(
                        "pcc verification failed for `{pass_name}`: {}", err.as_str()
                    ));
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

    use super::{
        Alloc, BvOpts, BvTranslationVerdict, CertLowerError, CertValidateOpts, EffectManifest,
        IntCond, LirCertOutcome, Op, Ty, certify_lir_equivalence, lower_lir_to_cic,
        validate_pass_bv_lrat,
    };
    use crate::{
        BlockKind, Flags, Func, Value,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        func::Conv,
        tests::must_ok_msg,
    };

    fn build_fn(
        params: &[Ty],
        ret: Ty,
        body: impl FnOnce(&mut Builder<TestHeap, Full>, &[Value]),
    ) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let allocator = Erased::new(TestHeap);
        let alloc = allocator.handle();
        let mut sig_params = crate::simplify::scratch_vec(params.len(), alloc);
        for &ty in params {
            with alloc = alloc { sig_params.push(Param::of(ty)) };
        }
        let sig = b.sig(Conv::C, Variadic::No, &sig_params, &[Param::of(ret)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut pvals = crate::simplify::scratch_vec(params.len(), alloc);
        for &ty in params {
            with alloc = alloc { pvals.push(b.param(ty)) };
        }
        body(&mut b, &pvals);
        must_ok_msg(b.finish_checked(), "valid LIR test function")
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
                for ax in cert.axioms().iter() {
                    assert!(
                        DEFAULT_ALLOWED_AXIOMS.contains(&ax.as_str()),
                        "{label}: rogue axiom `{}` must not appear", ax.as_str()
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
        let before = must_ok_msg(bb.finish_checked(), "valid LIR test function");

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
        let mem_fn = must_ok_msg(mb.finish_checked(), "valid LIR test function");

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
        let loop_fn = must_ok_msg(lb.finish_checked(), "valid LIR test function");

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
                let wire = with alloc = alloc { blaze_cert::pcc::serialize_envelope(&cert.envelope) };
                let effects = EffectManifest::pure_total();
                let round_tripped = must_ok_msg(
                    blaze_cert::pcc::verify_pcc_wire(wire.as_str(), &effects, alloc),
                    "serialized BLAZE-PCC-V1 envelope must verify from wire",
                );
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
        let add_zero_opt = must_ok_msg(
            crate::simplify::aegraph_optimize(
                add_zero_before.view(),
                crate::simplify::AegraphOpts::new(true),
                alloc,
            ),
            "aegraph_optimize must succeed on x + 0",
        );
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
        let xor_self_opt = must_ok_msg(
            crate::simplify::aegraph_optimize(
                xor_self_before.view(),
                crate::simplify::AegraphOpts::new(true),
                alloc,
            ),
            "aegraph_optimize must succeed on x ^ x",
        );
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

        // Irreducible multi-entry loop (`entry -> br(c, h1, h2); h1 <-> h2`) MUST still be
        // explicitly Refused (Rule 3: no silent fallback on unstructured/irreducible loops).
        let mut lb = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let lsig = lb.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        lb.set_signature(lsig);
        let [l_entry, h1, h2, l_exit] = [(); 4].map(|_| lb.create_block(BlockKind::Normal));
        lb.begin(l_entry);
        let cond = lb.param(Ty::I1);
        let x = lb.param(Ty::I64);
        lb.br(Flags::NONE, cond, (h1, &[x]), (h2, &[x]));
        lb.begin(h1);
        let a = lb.param(Ty::I64);
        let z1 = lb.iconst(Ty::I64, 0);
        let done1 = lb.icmp(IntCond::Eq, a, z1);
        let one1 = lb.iconst(Ty::I64, 1);
        let next1 = lb.binary(Op::Sub, Flags::NONE, a, one1);
        lb.br(Flags::NONE, done1, (l_exit, &[a]), (h2, &[next1]));
        lb.begin(h2);
        let b_val = lb.param(Ty::I64);
        let z2 = lb.iconst(Ty::I64, 0);
        let done2 = lb.icmp(IntCond::Eq, b_val, z2);
        let one2 = lb.iconst(Ty::I64, 1);
        let next2 = lb.binary(Op::Sub, Flags::NONE, b_val, one2);
        lb.br(Flags::NONE, done2, (l_exit, &[b_val]), (h1, &[next2]));
        lb.begin(l_exit);
        let ret_v = lb.param(Ty::I64);
        lb.ret(&[ret_v]);
        let irred_loop_fn = must_ok_msg(lb.finish_checked(), "valid LIR test function");

        let loop_verdict = validate_pass_bv_lrat(
            "irreducible_loop_bv_refuse",
            irred_loop_fn.view(),
            irred_loop_fn.view(),
            BvOpts::default_fast(),
            erased.handle(),
        );
        assert!(
            matches!(loop_verdict, BvTranslationVerdict::Refused { .. }),
            "irreducible loop must return BvTranslationVerdict::Refused, got {loop_verdict:?}"
        );
    }

    #[test]
    fn bv_lrat_certifies_canonical_single_backedge_loop_strength_reduction_and_osr() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        let opts = BvOpts::default_fast();

        // 1. Canonical counted single-backedge loop: LICM (`k + k -> k << 1` hoisted to preheader)
        //    + in-body strength reduction (`i * 4 -> i << 2`).
        let before = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let k = b.param(Ty::I64);
            let z0 = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let done = b.icmp(IntCond::Eq, i, n);
            let inv = b.binary(Op::Add, Flags::NONE, k, k);
            let c4 = b.iconst(Ty::I64, 4);
            let scaled = b.binary(Op::Mul, Flags::NONE, i, c4);
            let term = b.binary(Op::Add, Flags::NONE, scaled, inv);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, term);
            let one = b.iconst(Ty::I64, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next]));

            b.begin(exit);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop before")
        };

        let after_sr_licm = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let k = b.param(Ty::I64);
            let z0 = b.iconst(Ty::I64, 0);
            let c1 = b.iconst(Ty::I64, 1);
            let inv_hoisted = b.binary(Op::Shl, Flags::NONE, k, c1);
            b.jump((hdr, &[z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let done = b.icmp(IntCond::Eq, i, n);
            let c2 = b.iconst(Ty::I64, 2);
            let scaled = b.binary(Op::Shl, Flags::NONE, i, c2);
            let term = b.binary(Op::Add, Flags::NONE, scaled, inv_hoisted);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, term);
            let one = b.iconst(Ty::I64, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next]));

            b.begin(exit);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop after SR+LICM")
        };

        let v1 = validate_pass_bv_lrat(
            "loop_sr_licm_i64",
            before.view(),
            after_sr_licm.view(),
            opts,
            alloc,
        );
        match &v1 {
            BvTranslationVerdict::Certified(cert) => {
                assert_eq!(cert.verified.kind(), blaze_cert::pcc::CertKind::CoinductiveLrat);
                let Some(init_cert) = cert.init_lrat_cert.as_ref() else {
                    panic!("loop TV must carry base-case LRAT cert");
                };
                assert!(init_cert.fresh_verified);
                assert!(cert.lrat_cert.fresh_verified);
                assert!(cert.verified.checked_steps() >= 2);
                let wire = with alloc = alloc { blaze_cert::pcc::serialize_envelope(&cert.envelope) };
                let rt = must_ok_msg(
                    blaze_cert::pcc::verify_pcc_wire(
                        wire.as_str(),
                        &EffectManifest::pure_total(),
                        alloc,
                    ),
                    "CoinductiveLrat loop PCC wire must verify cleanly",
                );
                assert_eq!(rt.kind(), blaze_cert::pcc::CertKind::CoinductiveLrat);
            }
            other => panic!("valid loop SR+LICM must certify, got {other:?}"),
        }

        // 2. Classic Operator Strength Reduction (OSR): replaces `i * 4` with an extra loop-carried
        //    induction variable `aux = 0; aux += 4`.
        let after_osr = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let k = b.param(Ty::I64);
            let z0 = b.iconst(Ty::I64, 0);
            let inv = b.binary(Op::Add, Flags::NONE, k, k);
            b.jump((hdr, &[z0, z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let aux = b.param(Ty::I64);
            let done = b.icmp(IntCond::Eq, i, n);
            let term = b.binary(Op::Add, Flags::NONE, aux, inv);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, term);
            let one = b.iconst(Ty::I64, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            let c4 = b.iconst(Ty::I64, 4);
            let aux_next = b.binary(Op::Add, Flags::NONE, aux, c4);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next, aux_next]));

            b.begin(exit);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop after OSR")
        };

        let v2 = validate_pass_bv_lrat(
            "loop_osr_aux_iv_i64",
            before.view(),
            after_osr.view(),
            opts,
            alloc,
        );
        match &v2 {
            BvTranslationVerdict::Certified(cert) => {
                assert_eq!(cert.verified.kind(), blaze_cert::pcc::CertKind::CoinductiveLrat);
                assert!(cert.init_lrat_cert.as_ref().is_some_and(|c| c.fresh_verified));
                assert!(cert.lrat_cert.fresh_verified);
                assert!(cert.verified.checked_steps() >= 2);
            }
            other => panic!("valid OSR loop transform must certify, got {other:?}"),
        }
    }

    #[test]
    fn bv_lrat_refutes_planted_buggy_loop_transform_with_counterexample() {
        let erased = Erased::new(TestHeap);
        let alloc = erased.handle();
        let opts = BvOpts::default_fast();

        let before = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I32);
            let z0 = b.iconst(Ty::I32, 0);
            b.jump((hdr, &[z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let done = b.icmp(IntCond::Eq, i, n);
            let c4 = b.iconst(Ty::I32, 4);
            let scaled = b.binary(Op::Mul, Flags::NONE, i, c4);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, scaled);
            let one = b.iconst(Ty::I32, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next]));

            b.begin(exit);
            let out = b.param(Ty::I32);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop before")
        };

        // Planted Bug 1: wrong shift amount (`i * 4` miscompiled to `i << 1`).
        let buggy_sr = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I32);
            let z0 = b.iconst(Ty::I32, 0);
            b.jump((hdr, &[z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let done = b.icmp(IntCond::Eq, i, n);
            let c1 = b.iconst(Ty::I32, 1);
            let scaled = b.binary(Op::Shl, Flags::NONE, i, c1);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, scaled);
            let one = b.iconst(Ty::I32, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next]));

            b.begin(exit);
            let out = b.param(Ty::I32);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop buggy SR")
        };

        match validate_pass_bv_lrat("planted_buggy_loop_sr", before.view(), buggy_sr.view(), opts, alloc) {
            BvTranslationVerdict::Miscompiled(ce) => {
                assert!(
                    !ce.bv_values.is_empty(),
                    "planted buggy loop SR must yield a concrete bitvector counterexample"
                );
            }
            other => panic!("planted buggy loop SR must be Miscompiled, got {other:?}"),
        }

        // Planted Bug 2: wrong OSR stride (`aux += 8` instead of `aux += 4`).
        let buggy_osr = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let [entry, hdr, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I32);
            let z0 = b.iconst(Ty::I32, 0);
            b.jump((hdr, &[z0, z0, z0]));

            b.begin(hdr);
            let i = b.param(Ty::I32);
            let acc = b.param(Ty::I32);
            let aux = b.param(Ty::I32);
            let done = b.icmp(IntCond::Eq, i, n);
            let acc_next = b.binary(Op::Add, Flags::NONE, acc, aux);
            let one = b.iconst(Ty::I32, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            let c8 = b.iconst(Ty::I32, 8);
            let aux_next = b.binary(Op::Add, Flags::NONE, aux, c8);
            b.br(Flags::NONE, done, (exit, &[acc]), (hdr, &[i_next, acc_next, aux_next]));

            b.begin(exit);
            let out = b.param(Ty::I32);
            b.ret(&[out]);
            must_ok_msg(b.finish_checked(), "valid canonical loop buggy OSR")
        };

        match validate_pass_bv_lrat("planted_buggy_loop_osr", before.view(), buggy_osr.view(), opts, alloc) {
            BvTranslationVerdict::Miscompiled(ce) => {
                assert!(
                    !ce.bv_values.is_empty(),
                    "planted buggy loop OSR must yield a concrete bitvector counterexample"
                );
            }
            other => panic!("planted buggy loop OSR must be Miscompiled, got {other:?}"),
        }
    }
}
