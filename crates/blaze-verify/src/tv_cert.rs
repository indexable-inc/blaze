//! Zero-TCB Lean 4 Translation-Validation certificate emitter (`BlazeSemantics.TransVal`)
//! and verified contract-to-`Op::Assume` proof-hint lowering for `blaze_lir::simplify`'s BCE/DCE passes.
//!
//! - `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` — zero heap allocations,
//!   zero recursion, deterministic BLAKE3 certificate digests, and loud typed errors (Rule 3).
//! - [`emit_transval_cert`]: emits deterministic Lean 4 `BlazeSemantics.TransVal` certificates
//!   capturing `(before_air, after_air, aarch64_words, reg_map)` and referencing
//!   `BlazeSemantics.TransVal.validateAirPass_sound` &
//!   `BlazeSemantics.TransVal.validateLowering_raw_words_sound`.
//! - [`lower_contract_to_assume_hints`] / [`verify_contract_and_lower_assumes`]: lowers
//!   verified `requires`/`ensures` contracts gated by unforgeable [`AssumeWitness`] tokens
//!   (Rule 74 `verify-once`) into canonical `Op::Assume` proof hints for `blaze_lir::simplify`'s
//!   bounds-check and dead-branch elimination passes.

#![blaze::sans_io]

use core::fmt::{self, Write};

use blaze_own::{Alloc, BrandedAlloc, LinearGuard};

use crate::ir::{
    CmpOp, Expr, ExprId, FnContract, IntSort, Pred, PredId, StepBudget, VarId, VerifyError, VerifyIr,
};
use crate::solver::{AssumeWitness, ProofDigest, Verdict, verify_contract};

const DOMAIN_TV_CERT_DIGEST: &str = "blaze-verify v1 transval-cert";
const MAX_EMIT_STACK: usize = 128;
const MAX_PRED_STACK: usize = 128;
const MAX_AARCH64_GPR: u8 = 30;
const DEFAULT_FALLBACK_REG: u8 = 10;

/// Content-addressed BLAKE3 digest uniquely identifying one emitted translation-validation
/// certificate `(fn_name, before_air, after_air, aarch64_words, reg_map, live_in, ret_reg)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TvCertDigest(pub [u8; 32]);

impl TvCertDigest {
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Integer width matching `BlazeSemantics.Air.Width`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum TvWidth {
    W8 = 0,
    W16 = 1,
    W32 = 2,
    W64 = 3,
}

impl TvWidth {
    const fn wire_tag(self) -> u8 {
        match self {
            Self::W8 => 0,
            Self::W16 => 1,
            Self::W32 => 2,
            Self::W64 => 3,
        }
    }

    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::W8 => ".w8",
            Self::W16 => ".w16",
            Self::W32 => ".w32",
            Self::W64 => ".w64",
        }
    }
}

/// Integer comparison predicate matching `BlazeLir.IntCond` and `BlazeSemantics.Air`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum TvIntCond {
    Eq = 0,
    Ne = 1,
    Ult = 2,
    Ule = 3,
    Ugt = 4,
    Uge = 5,
    Slt = 6,
    Sle = 7,
    Sgt = 8,
    Sge = 9,
}

impl TvIntCond {
    const fn wire_tag(self) -> u8 {
        match self {
            Self::Eq => 0,
            Self::Ne => 1,
            Self::Ult => 2,
            Self::Ule => 3,
            Self::Ugt => 4,
            Self::Uge => 5,
            Self::Slt => 6,
            Self::Sle => 7,
            Self::Sgt => 8,
            Self::Sge => 9,
        }
    }

    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Eq => ".eq",
            Self::Ne => ".ne",
            Self::Ult => ".ult",
            Self::Ule => ".ule",
            Self::Ugt => ".ugt",
            Self::Uge => ".uge",
            Self::Slt => ".slt",
            Self::Sle => ".sle",
            Self::Sgt => ".sgt",
            Self::Sge => ".sge",
        }
    }

    #[inline]
    pub const fn swap(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Ult => Self::Ugt,
            Self::Ule => Self::Uge,
            Self::Ugt => Self::Ult,
            Self::Uge => Self::Ule,
            Self::Slt => Self::Sgt,
            Self::Sle => Self::Sge,
            Self::Sgt => Self::Slt,
            Self::Sge => Self::Sle,
        }
    }
}

/// Unary AIR operator matching `BlazeSemantics.Air.UnOp`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TvUnOp {
    Not,
    Neg,
    Zext(TvWidth),
    Trunc(TvWidth),
}

/// Binary AIR operator matching `BlazeSemantics.Air.BinOp`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum TvBinOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Udiv = 3,
    Urem = 4,
    And = 5,
    Or = 6,
    Xor = 7,
    Shl = 8,
    Lshr = 9,
    Ashr = 10,
    AddNuw = 11,
    SubNuw = 12,
}

impl TvBinOp {
    const fn wire_tag(self) -> u8 {
        match self {
            Self::Add => 0,
            Self::Sub => 1,
            Self::Mul => 2,
            Self::Udiv => 3,
            Self::Urem => 4,
            Self::And => 5,
            Self::Or => 6,
            Self::Xor => 7,
            Self::Shl => 8,
            Self::Lshr => 9,
            Self::Ashr => 10,
            Self::AddNuw => 11,
            Self::SubNuw => 12,
        }
    }

    #[inline]
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Add => ".add",
            Self::Sub => ".sub",
            Self::Mul => ".mul",
            Self::Udiv => ".udiv",
            Self::Urem => ".urem",
            Self::And => ".and",
            Self::Or => ".or",
            Self::Xor => ".xor",
            Self::Shl => ".shl",
            Self::Lshr => ".lshr",
            Self::Ashr => ".ashr",
            Self::AddNuw => ".addNuw",
            Self::SubNuw => ".subNuw",
        }
    }
}

/// Dense typed handle into a [`TvAirBlock::exprs`] arena slice.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct TvExprId(pub u32);

/// Flat-arena expression node matching `BlazeSemantics.Air.AirExpr`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TvExprNode {
    Var(u32),
    Const(u64),
    UnOp { op: TvUnOp, arg: TvExprId },
    BinOp { op: TvBinOp, lhs: TvExprId, rhs: TvExprId },
    Cmp { cond: TvIntCond, lhs: TvExprId, rhs: TvExprId },
    Select { cond: TvExprId, true_val: TvExprId, false_val: TvExprId },
    Assume { cond: TvExprId, body: TvExprId },
}

/// Straight-line AIR instruction matching `BlazeSemantics.Air.AirInst`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TvAirInst {
    Assign { dst: u32, rhs: TvExprId },
    Load64 { dst: u32, addr: TvExprId },
    Store64 { addr: TvExprId, val: TvExprId },
    Assume { cond: TvExprId },
    CheckedBounds { idx: TvExprId, len: TvExprId },
}

/// Basic-block terminator matching `BlazeSemantics.Air.AirTerm`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TvAirTerm {
    Ret(TvExprId),
    Jmp(u32),
    Br { cond: TvExprId, then_blk: u32, else_blk: u32 },
}

/// Flat-arena AIR basic block matching `BlazeSemantics.Air.AirBlock`.
#[derive(Clone, Copy, Debug)]
pub struct TvAirBlock<'a> {
    pub exprs: &'a [TvExprNode],
    pub insts: &'a [TvAirInst],
    pub term: TvAirTerm,
}

/// Single SSA-value-to-AArch64-GPR binding (`ValId -> Reg`, `reg <= 30`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RegMapEntry {
    pub val_id: u32,
    pub reg: u8,
}

/// Complete translation-validation certificate payload exported to `BlazeSemantics.TransVal`.
#[derive(Clone, Copy, Debug)]
pub struct TvCertificate<'a> {
    pub fn_name: &'a str,
    pub before_air: TvAirBlock<'a>,
    pub after_air: TvAirBlock<'a>,
    pub aarch64_words: &'a [u32],
    pub reg_map: &'a [RegMapEntry],
    pub live_in: &'a [u32],
    pub ret_reg: u8,
    pub proof_digest: Option<ProofDigest>,
}

/// Deterministic emission summary returned by [`emit_transval_cert`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TvCertReport {
    pub digest: TvCertDigest,
    pub bytes_written: usize,
    pub before_inst_count: usize,
    pub after_inst_count: usize,
    pub aarch64_word_count: usize,
}

/// Typed error returned by translation-validation certificate emission or contract lowering.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TvCertError {
    WitnessMismatch,
    MissingRegister { val_id: u32 },
    AliasedLiveRegister { reg: u8 },
    InvalidFnName,
    InvalidExprId { id: TvExprId, count: usize },
    CyclicExprDag { id: TvExprId },
    InvalidRegister { reg: u8 },
    DuplicateRegMapVal { val_id: u32 },
    ExprDepthExceeded { limit: usize },
    BufferLimitExceeded { limit: usize },
    HintBufferTooSmall { limit: usize },
    ExprBufferTooSmall { limit: usize },
    WriteFailed,
    StepBudgetExhausted { used: u32, limit: u32 },
    IrError(VerifyError),
}

impl fmt::Display for TvCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl From<VerifyError> for TvCertError {
    fn from(err: VerifyError) -> Self {
        Self::IrError(err)
    }
}

struct BoundedWriter<'a, W: Write> {
    inner: &'a mut W,
    written: usize,
    max_bytes: usize,
    overflowed: bool,
}

impl<'a, W: Write> BoundedWriter<'a, W> {
    #[inline]
    fn new(inner: &'a mut W, max_bytes: usize) -> Self {
        Self { inner, written: 0, max_bytes, overflowed: false }
    }

    #[inline]
    fn finish(self) -> Result<usize, TvCertError> {
        if self.overflowed {
            Err(TvCertError::BufferLimitExceeded { limit: self.max_bytes })
        } else {
            Ok(self.written)
        }
    }
}

impl<W: Write> Write for BoundedWriter<'_, W> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let Some(next) = self.written.checked_add(s.len()) else {
            self.overflowed = true;
            return Err(fmt::Error);
        };
        if next > self.max_bytes {
            self.overflowed = true;
            return Err(fmt::Error);
        }
        self.inner.write_str(s)?;
        self.written = next;
        Ok(())
    }
}

fn validate_fn_name(name: &str) -> Result<(), TvCertError> {
    let bytes = name.as_bytes();
    let (&first, rest) = bytes.split_first().ok_or(TvCertError::InvalidFnName)?;
    if bytes.len() > 128 || !(first.is_ascii_alphabetic() || first == b'_') {
        return Err(TvCertError::InvalidFnName);
    }
    for &b in rest {
        if !(b.is_ascii_alphanumeric() || b == b'_') {
            return Err(TvCertError::InvalidFnName);
        }
    }
    Ok(())
}

impl TvExprId {
    fn index(self, count: usize) -> Result<usize, TvCertError> {
        let invalid = TvCertError::InvalidExprId { id: self, count };
        let index = usize::try_from(self.0).map_err(|_| invalid)?;
        if index >= count {
            return Err(invalid);
        }
        Ok(index)
    }
}

fn validate_block(block: &TvAirBlock<'_>) -> Result<(), TvCertError> {
    let count = block.exprs.len();
    // Enforce strict topological ordering (child index < parent index) to guarantee acyclicity
    // with zero recursion and O(N) single-pass validation.
    for (idx, node) in block.exprs.iter().enumerate() {
        let check_child = |child: TvExprId| -> Result<(), TvCertError> {
            let ci = child.index(count)?;
            if ci >= idx {
                return Err(TvCertError::CyclicExprDag { id: child });
            }
            Ok(())
        };
        match *node {
            TvExprNode::Var(_) | TvExprNode::Const(_) => {}
            TvExprNode::UnOp { arg, .. } => check_child(arg)?,
            TvExprNode::BinOp { lhs, rhs, .. } | TvExprNode::Cmp { lhs, rhs, .. } => {
                check_child(lhs)?;
                check_child(rhs)?;
            }
            TvExprNode::Select { cond, true_val, false_val } => {
                check_child(cond)?;
                check_child(true_val)?;
                check_child(false_val)?;
            }
            TvExprNode::Assume { cond, body } => {
                check_child(cond)?;
                check_child(body)?;
            }
        }
    }
    let check_ref = |id: TvExprId| id.index(count).map(|_| ());
    for inst in block.insts {
        match *inst {
            TvAirInst::Assign { rhs, .. } => check_ref(rhs)?,
            TvAirInst::Load64 { addr, .. } => check_ref(addr)?,
            TvAirInst::Store64 { addr, val } => {
                check_ref(addr)?;
                check_ref(val)?;
            }
            TvAirInst::Assume { cond } => check_ref(cond)?,
            TvAirInst::CheckedBounds { idx, len } => {
                check_ref(idx)?;
                check_ref(len)?;
            }
        }
    }
    match block.term {
        TvAirTerm::Ret(v) => check_ref(v)?,
        TvAirTerm::Jmp(_) => {}
        TvAirTerm::Br { cond, .. } => check_ref(cond)?,
    }
    Ok(())
}

fn cert_count(count: usize) -> Result<u32, TvCertError> {
    u32::try_from(count).map_err(|_| TvCertError::BufferLimitExceeded {
        limit: usize::try_from(u32::MAX).unwrap_or(usize::MAX),
    })
}

fn validate_certificate(cert: &TvCertificate<'_>) -> Result<(), TvCertError> {
    validate_fn_name(cert.fn_name)?;
    for count in [
        cert.before_air.exprs.len(), cert.after_air.exprs.len(),
        cert.before_air.insts.len(), cert.after_air.insts.len(),
        cert.aarch64_words.len(), cert.reg_map.len(), cert.live_in.len(),
    ] {
        cert_count(count)?;
    }
    if cert.ret_reg > MAX_AARCH64_GPR {
        return Err(TvCertError::InvalidRegister { reg: cert.ret_reg });
    }
    let mut entries = cert.reg_map.iter();
    while let Some(entry) = entries.next() {
        if entry.reg > MAX_AARCH64_GPR {
            return Err(TvCertError::InvalidRegister { reg: entry.reg });
        }
        for other in entries.as_slice() {
            if other.val_id == entry.val_id {
                return Err(TvCertError::DuplicateRegMapVal { val_id: entry.val_id });
            }
        }
    }
    validate_block(&cert.before_air)?;
    validate_block(&cert.after_air)?;
    let mut live_regs = [false; 31];
    for &val_id in cert.live_in {
        let entry = cert.reg_map.iter().find(|entry| entry.val_id == val_id)
            .ok_or(TvCertError::MissingRegister { val_id })?;
        let live = live_regs.get_mut(usize::from(entry.reg))
            .ok_or(TvCertError::InvalidRegister { reg: entry.reg })?;
        if *live {
            return Err(TvCertError::AliasedLiveRegister { reg: entry.reg });
        }
        *live = true;
    }
    for node in cert.after_air.exprs {
        if let TvExprNode::Var(val_id) = *node {
            if !cert.reg_map.iter().any(|entry| entry.val_id == val_id) {
                return Err(TvCertError::MissingRegister { val_id });
            }
        }
    }
    Ok(())
}

/// Computes the deterministic domain-separated BLAKE3 digest of a validated [`TvCertificate`].
pub fn compute_tv_cert_digest(cert: &TvCertificate<'_>) -> Result<TvCertDigest, TvCertError> {
    validate_certificate(cert)?;
    let mut h = blaze_blake3::Hasher::new_derive_key(DOMAIN_TV_CERT_DIGEST);
    let name_bytes = cert.fn_name.as_bytes();
    h.update(&cert_count(name_bytes.len())?.to_le_bytes());
    h.update(name_bytes);
    hash_block(&mut h, &cert.before_air)?;
    hash_block(&mut h, &cert.after_air)?;
    h.update(&cert_count(cert.aarch64_words.len())?.to_le_bytes());
    for &w in cert.aarch64_words {
        h.update(&w.to_le_bytes());
    }
    h.update(&cert_count(cert.reg_map.len())?.to_le_bytes());
    for entry in cert.reg_map {
        h.update(&entry.val_id.to_le_bytes());
        h.update(&[entry.reg]);
    }
    h.update(&cert_count(cert.live_in.len())?.to_le_bytes());
    for &v in cert.live_in {
        h.update(&v.to_le_bytes());
    }
    h.update(&[cert.ret_reg]);
    match cert.proof_digest {
        Some(pd) => {
            h.update(&[1u8]);
            h.update(pd.as_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    Ok(TvCertDigest(h.finalize()))
}

fn hash_block(h: &mut blaze_blake3::Hasher, block: &TvAirBlock<'_>) -> Result<(), TvCertError> {
    h.update(&cert_count(block.exprs.len())?.to_le_bytes());
    for node in block.exprs {
        match *node {
            TvExprNode::Var(v) => {
                h.update(&[1u8]);
                h.update(&v.to_le_bytes());
            }
            TvExprNode::Const(c) => {
                h.update(&[2u8]);
                h.update(&c.to_le_bytes());
            }
            TvExprNode::UnOp { op, arg } => {
                h.update(&[3u8]);
                match op {
                    TvUnOp::Not => {
                        h.update(&[0u8, 0u8]);
                    }
                    TvUnOp::Neg => {
                        h.update(&[1u8, 0u8]);
                    }
                    TvUnOp::Zext(w) => {
                        h.update(&[2u8, w.wire_tag()]);
                    }
                    TvUnOp::Trunc(w) => {
                        h.update(&[3u8, w.wire_tag()]);
                    }
                }
                h.update(&arg.0.to_le_bytes());
            }
            TvExprNode::BinOp { op, lhs, rhs } => {
                h.update(&[4u8, op.wire_tag()]);
                h.update(&lhs.0.to_le_bytes());
                h.update(&rhs.0.to_le_bytes());
            }
            TvExprNode::Cmp { cond, lhs, rhs } => {
                h.update(&[5u8, cond.wire_tag()]);
                h.update(&lhs.0.to_le_bytes());
                h.update(&rhs.0.to_le_bytes());
            }
            TvExprNode::Select { cond, true_val, false_val } => {
                h.update(&[6u8]);
                h.update(&cond.0.to_le_bytes());
                h.update(&true_val.0.to_le_bytes());
                h.update(&false_val.0.to_le_bytes());
            }
            TvExprNode::Assume { cond, body } => {
                h.update(&[7u8]);
                h.update(&cond.0.to_le_bytes());
                h.update(&body.0.to_le_bytes());
            }
        }
    }
    h.update(&cert_count(block.insts.len())?.to_le_bytes());
    for inst in block.insts {
        match *inst {
            TvAirInst::Assign { dst, rhs } => {
                h.update(&[10u8]);
                h.update(&dst.to_le_bytes());
                h.update(&rhs.0.to_le_bytes());
            }
            TvAirInst::Load64 { dst, addr } => {
                h.update(&[11u8]);
                h.update(&dst.to_le_bytes());
                h.update(&addr.0.to_le_bytes());
            }
            TvAirInst::Store64 { addr, val } => {
                h.update(&[12u8]);
                h.update(&addr.0.to_le_bytes());
                h.update(&val.0.to_le_bytes());
            }
            TvAirInst::Assume { cond } => {
                h.update(&[13u8]);
                h.update(&cond.0.to_le_bytes());
            }
            TvAirInst::CheckedBounds { idx, len } => {
                h.update(&[14u8]);
                h.update(&idx.0.to_le_bytes());
                h.update(&len.0.to_le_bytes());
            }
        }
    }
    match block.term {
        TvAirTerm::Ret(v) => {
            h.update(&[20u8]);
            h.update(&v.0.to_le_bytes());
        }
        TvAirTerm::Jmp(b) => {
            h.update(&[21u8]);
            h.update(&b.to_le_bytes());
        }
        TvAirTerm::Br { cond, then_blk, else_blk } => {
            h.update(&[22u8]);
            h.update(&cond.0.to_le_bytes());
            h.update(&then_blk.to_le_bytes());
            h.update(&else_blk.to_le_bytes());
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum ExprEmitFrame {
    Eval(TvExprId),
    Literal(&'static str),
}

fn emit_expr_iterative<W: Write>(
    exprs: &[TvExprNode],
    root: TvExprId,
    w: &mut BoundedWriter<'_, W>,
) -> Result<(), TvCertError> {
    let mut stack = [ExprEmitFrame::Literal(""); MAX_EMIT_STACK];
    let mut sp: usize = 0;

    let push = |stack: &mut [ExprEmitFrame; MAX_EMIT_STACK],
                sp: &mut usize,
                frame: ExprEmitFrame|
     -> Result<(), TvCertError> {
        *stack.get_mut(*sp)
            .ok_or(TvCertError::ExprDepthExceeded { limit: MAX_EMIT_STACK })? = frame;
        *sp = sp.checked_add(1).ok_or(TvCertError::ExprDepthExceeded { limit: MAX_EMIT_STACK })?;
        Ok(())
    };

    push(&mut stack, &mut sp, ExprEmitFrame::Eval(root))?;

    while let Some(top) = sp.checked_sub(1) {
        sp = top;
        match *stack.get(sp).ok_or(TvCertError::ExprDepthExceeded { limit: MAX_EMIT_STACK })? {
            ExprEmitFrame::Literal(lit) => {
                w.write_str(lit).map_err(|_| map_write_err(w))?;
            }
            ExprEmitFrame::Eval(id) => {
                let node = *exprs
                    .get(id.index(exprs.len())?)
                    .ok_or(TvCertError::InvalidExprId { id, count: exprs.len() })?;
                match node {
                    TvExprNode::Var(v) => {
                        write!(w, "(.var {v})").map_err(|_| map_write_err(w))?;
                    }
                    TvExprNode::Const(c) => {
                        write!(w, "(.const {c}#64)").map_err(|_| map_write_err(w))?;
                    }
                    TvExprNode::UnOp { op, arg } => {
                        match op {
                            TvUnOp::Not => {
                                w.write_str("(.unop .not ").map_err(|_| map_write_err(w))?;
                            }
                            TvUnOp::Neg => {
                                w.write_str("(.unop .neg ").map_err(|_| map_write_err(w))?;
                            }
                            TvUnOp::Zext(width) => {
                                write!(w, "(.unop (.zext {}) ", width.lean_ctor())
                                    .map_err(|_| map_write_err(w))?;
                            }
                            TvUnOp::Trunc(width) => {
                                write!(w, "(.unop (.trunc {}) ", width.lean_ctor())
                                    .map_err(|_| map_write_err(w))?;
                            }
                        }
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(")"))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(arg))?;
                    }
                    TvExprNode::BinOp { op, lhs, rhs } => {
                        write!(w, "(.binop {} ", op.lean_ctor()).map_err(|_| map_write_err(w))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(")"))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(rhs))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(" "))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(lhs))?;
                    }
                    TvExprNode::Cmp { cond, lhs, rhs } => {
                        write!(w, "(.cmp {} ", cond.lean_ctor()).map_err(|_| map_write_err(w))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(")"))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(rhs))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(" "))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(lhs))?;
                    }
                    TvExprNode::Select { cond, true_val, false_val } => {
                        w.write_str("(.select ").map_err(|_| map_write_err(w))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(")"))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(false_val))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(" "))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(true_val))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(" "))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(cond))?;
                    }
                    TvExprNode::Assume { cond, body } => {
                        w.write_str("(.assume ").map_err(|_| map_write_err(w))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(")"))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(body))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Literal(" "))?;
                        push(&mut stack, &mut sp, ExprEmitFrame::Eval(cond))?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[inline]
fn map_write_err<W: Write>(w: &BoundedWriter<'_, W>) -> TvCertError {
    if w.overflowed {
        TvCertError::BufferLimitExceeded { limit: w.max_bytes }
    } else {
        TvCertError::WriteFailed
    }
}

fn emit_block_def<W: Write>(
    def_name: &str,
    block: &TvAirBlock<'_>,
    w: &mut BoundedWriter<'_, W>,
) -> Result<(), TvCertError> {
    writeln!(w, "def {def_name} : AirBlock :=").map_err(|_| map_write_err(w))?;
    if block.insts.is_empty() {
        writeln!(w, "  {{ insts := []").map_err(|_| map_write_err(w))?;
    } else {
        writeln!(w, "  {{ insts :=").map_err(|_| map_write_err(w))?;
        for (idx, inst) in block.insts.iter().enumerate() {
            let prefix = if idx == 0 { "      [ " } else { "      , " };
            w.write_str(prefix).map_err(|_| map_write_err(w))?;
            match *inst {
                TvAirInst::Assign { dst, rhs } => {
                    write!(w, ".assign {dst} ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, rhs, w)?;
                }
                TvAirInst::Load64 { dst, addr } => {
                    write!(w, ".load64 {dst} ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, addr, w)?;
                }
                TvAirInst::Store64 { addr, val } => {
                    w.write_str(".store64 ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, addr, w)?;
                    w.write_str(" ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, val, w)?;
                }
                TvAirInst::Assume { cond } => {
                    w.write_str(".assume ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, cond, w)?;
                }
                TvAirInst::CheckedBounds { idx, len } => {
                    w.write_str(".checkedBounds ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, idx, w)?;
                    w.write_str(" ").map_err(|_| map_write_err(w))?;
                    emit_expr_iterative(block.exprs, len, w)?;
                }
            }
            if idx.checked_add(1) == Some(block.insts.len()) {
                writeln!(w, " ]").map_err(|_| map_write_err(w))?;
            } else {
                writeln!(w).map_err(|_| map_write_err(w))?;
            }
        }
    }
    w.write_str("  , term := ").map_err(|_| map_write_err(w))?;
    match block.term {
        TvAirTerm::Ret(v) => {
            w.write_str(".ret ").map_err(|_| map_write_err(w))?;
            emit_expr_iterative(block.exprs, v, w)?;
        }
        TvAirTerm::Jmp(b) => {
            write!(w, ".jmp {b}").map_err(|_| map_write_err(w))?;
        }
        TvAirTerm::Br { cond, then_blk, else_blk } => {
            w.write_str(".br ").map_err(|_| map_write_err(w))?;
            emit_expr_iterative(block.exprs, cond, w)?;
            write!(w, " {then_blk} {else_blk}").map_err(|_| map_write_err(w))?;
        }
    }
    writeln!(w, " }}").map_err(|_| map_write_err(w))?;
    Ok(())
}

fn write_hex_digest<W: Write>(bytes: &[u8; 32], w: &mut BoundedWriter<'_, W>) -> Result<(), TvCertError> {
    for &b in bytes {
        write!(w, "{b:02x}").map_err(|_| map_write_err(w))?;
    }
    Ok(())
}

/// Emits a deterministic, self-contained Lean 4 `BlazeSemantics.TransVal` translation-validation
/// certificate for `(before_air, after_air, aarch64_words, reg_map)` into `out`.
///
/// Enforces `max_bytes`, validates DAG acyclicity and AArch64 GPR bounds (`<= 30`), and performs
/// zero heap allocations and zero recursion.
pub fn emit_transval_cert<W: Write>(
    cert: &TvCertificate<'_>,
    max_bytes: usize,
    out: &mut W,
) -> Result<TvCertReport, TvCertError> {
    let digest = compute_tv_cert_digest(cert)?;
    let mut w = BoundedWriter::new(out, max_bytes);

    writeln!(w, "import BlazeSemantics.TransVal").map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;
    w.write_str("-- @generated Blaze Translation-Validation Certificate (digest: ")
        .map_err(|_| map_write_err(&w))?;
    write_hex_digest(digest.as_bytes(), &mut w)?;
    writeln!(w, ")").map_err(|_| map_write_err(&w))?;
    if let Some(pd) = cert.proof_digest {
        w.write_str("-- contract proof digest: ").map_err(|_| map_write_err(&w))?;
        write_hex_digest(pd.as_bytes(), &mut w)?;
        writeln!(w).map_err(|_| map_write_err(&w))?;
    }
    writeln!(w, "namespace BlazeSemantics.TransVal.Cert_{}", cert.fn_name)
        .map_err(|_| map_write_err(&w))?;
    writeln!(w, "open BlazeSemantics.Air").map_err(|_| map_write_err(&w))?;
    writeln!(w, "open BlazeSemantics.AArch64").map_err(|_| map_write_err(&w))?;
    writeln!(w, "open BlazeSemantics.TransVal").map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;

    emit_block_def("beforeAir", &cert.before_air, &mut w)?;
    writeln!(w).map_err(|_| map_write_err(&w))?;
    emit_block_def("afterAir", &cert.after_air, &mut w)?;
    writeln!(w).map_err(|_| map_write_err(&w))?;

    // Emit deterministic `RegMap` function.
    writeln!(w, "def regMap : RegMap").map_err(|_| map_write_err(&w))?;
    for entry in cert.reg_map {
        writeln!(w, "  | {} => {}#5", entry.val_id, entry.reg).map_err(|_| map_write_err(&w))?;
    }
    writeln!(w, "  | _ => {}#5", DEFAULT_FALLBACK_REG).map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;

    // Emit live-in list.
    w.write_str("def liveIn : List ValId := [").map_err(|_| map_write_err(&w))?;
    for (idx, &v) in cert.live_in.iter().enumerate() {
        if idx > 0 {
            w.write_str(", ").map_err(|_| map_write_err(&w))?;
        }
        write!(w, "{v}").map_err(|_| map_write_err(&w))?;
    }
    writeln!(w, "]").map_err(|_| map_write_err(&w))?;
    writeln!(w, "def retReg : BlazeSemantics.AArch64.Reg := {}#5", cert.ret_reg)
        .map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;

    // Emit raw 32-bit AArch64 machine words.
    w.write_str("def aarch64Words : List (BitVec 32) := [").map_err(|_| map_write_err(&w))?;
    for (idx, &word) in cert.aarch64_words.iter().enumerate() {
        if idx > 0 {
            w.write_str(", ").map_err(|_| map_write_err(&w))?;
        }
        write!(w, "0x{word:08x}#32").map_err(|_| map_write_err(&w))?;
    }
    writeln!(w, "]").map_err(|_| map_write_err(&w))?;
    writeln!(
        w,
        "def decodedAsm : Option (List BlazeSemantics.AArch64.Inst) := aarch64Words.mapM BlazeSemantics.AArch64.decode"
    )
    .map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;

    // Emit zero-TCB Lean 4 validation obligations referencing `TransVal.lean` master theorems.
    writeln!(w, "theorem air_pass_verified : BlockRefines beforeAir afterAir :=")
        .map_err(|_| map_write_err(&w))?;
    writeln!(w, "  validateAirPass_sound beforeAir afterAir (by decide)")
        .map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;
    writeln!(w, "def loweringCheck : Bool :=").map_err(|_| map_write_err(&w))?;
    writeln!(w, "  match decodedAsm with").map_err(|_| map_write_err(&w))?;
    writeln!(w, "  | some asm => asm.all BlazeSemantics.AArch64.isStraightLine && validateLowering afterAir asm regMap retReg liveIn")
        .map_err(|_| map_write_err(&w))?;
    writeln!(w, "  | none => false").map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;
    writeln!(w, "theorem lowering_verified : loweringCheck = true := by decide")
        .map_err(|_| map_write_err(&w))?;
    writeln!(w).map_err(|_| map_write_err(&w))?;
    writeln!(w, "end BlazeSemantics.TransVal.Cert_{}", cert.fn_name)
        .map_err(|_| map_write_err(&w))?;

    let bytes_written = w.finish()?;
    Ok(TvCertReport {
        digest,
        bytes_written,
        before_inst_count: cert.before_air.insts.len(),
        after_inst_count: cert.after_air.insts.len(),
        aarch64_word_count: cert.aarch64_words.len(),
    })
}

// ---------------------------------------------------------------------------
// Verified Contract (`requires` / `ensures`) -> `Op::Assume` Proof Hints
// ---------------------------------------------------------------------------

/// Program scope where a lowered `Op::Assume` proof hint is sound to emit.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum AssumeScope {
    /// Holds on function entry from a verified `requires` precondition.
    EntryRequires = 0,
    /// Holds immediately after a call from a verified callee's `ensures` postcondition.
    PostCallEnsures = 1,
}

/// Canonical atomic predicate ready to lower directly into `Op::Assume(Op::Icmp(..))`
/// for `blaze_lir::simplify`'s BCE/DCE passes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AssumeAtom {
    /// `Var(lhs) <cond> Var(rhs)` -> `Op::Assume(Op::Icmp(cond, lhs, rhs))`.
    VarCmpVar { cond: TvIntCond, lhs: VarId, rhs: VarId },
    /// `Var(lhs) <cond> Const(rhs)` -> `Op::Assume(Op::Icmp(cond, lhs, iconst(rhs)))`.
    VarCmpConst { cond: TvIntCond, lhs: VarId, rhs: i128 },
    /// `Var(idx) <u Len(arr)` -> directly unlocks `assume_bce_elim` (Rule 28) & loop BCE!
    IdxBelowLen { idx: VarId, arr: VarId },
    /// `Var(idx) <=u Len(arr)` -> slice/loop trip-count bound hint.
    IdxLeLen { idx: VarId, arr: VarId },
    /// `Var(lhs) <cond> Var(rhs) + offset` -> affine difference-logic hint for SCEV/BCE.
    VarCmpVarOffset { cond: TvIntCond, lhs: VarId, rhs: VarId, offset: i128 },
}

/// Proof-carrying `Op::Assume` lowering hint bound to an unforgeable [`AssumeWitness`].
///
/// Fields are private so callers cannot forge or mutate a witness-bound assumption after creation
/// (Rule 74 `verify-once`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AssumeHint {
    scope: AssumeScope,
    atom: AssumeAtom,
    witness: AssumeWitness,
}

impl AssumeHint {
    #[inline]
    pub const fn scope(&self) -> AssumeScope {
        self.scope
    }

    #[inline]
    pub const fn atom(&self) -> AssumeAtom {
        self.atom
    }

    #[inline]
    pub const fn witness(&self) -> AssumeWitness {
        self.witness
    }
}

/// Summary returned by [`lower_pred_to_assume_hints`] and [`lower_contract_to_assume_hints`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AssumeLowerReport {
    pub emitted: usize,
    pub skipped_non_atomic: usize,
    pub steps_used: u32,
}

#[inline]
fn sort_fits_u64(sort: IntSort) -> bool {
    match sort {
        IntSort::U64 | IntSort::Bool => true,
        IntSort::Range { min, max } => min >= 0 && max <= i128::from(u64::MAX),
        IntSort::Nat | IntSort::Int | IntSort::I64 => false,
    }
}

#[inline]
fn sort_fits_i64(sort: IntSort) -> bool {
    match sort {
        IntSort::I64 | IntSort::Bool => true,
        IntSort::Range { min, max } => min >= i128::from(i64::MIN) && max <= i128::from(i64::MAX),
        IntSort::U64 | IntSort::Nat | IntSort::Int => false,
    }
}

#[inline]
const fn sort_is_non_negative(sort: IntSort) -> bool {
    match sort {
        IntSort::Nat | IntSort::U64 | IntSort::Bool => true,
        IntSort::Range { min, .. } => min >= 0,
        IntSort::Int | IntSort::I64 => false,
    }
}

/// Picks a sound 64-bit comparison polarity (`Some(true)` = unsigned, `Some(false)` = signed)
/// only when BOTH sorts fit in the same 64-bit domain (`u64` or `i64`); rejects mixed `U64`/`I64`
/// or unbounded sorts (`Int`/`Nat`) to prevent silent wrap/sign unsoundness.
#[inline]
fn common_cmp_unsigned(a: IntSort, b: IntSort) -> Option<bool> {
    if sort_fits_u64(a) && sort_fits_u64(b) {
        Some(true)
    } else if sort_fits_i64(a) && sort_fits_i64(b) {
        Some(false)
    } else {
        None
    }
}

#[inline]
fn var_const_cmp_unsigned(sort: IntSort, c: i128) -> Option<bool> {
    if sort_fits_u64(sort) && c >= 0 && c <= i128::from(u64::MAX) {
        Some(true)
    } else if sort_fits_i64(sort) && c >= i128::from(i64::MIN) && c <= i128::from(i64::MAX) {
        Some(false)
    } else {
        None
    }
}

#[inline]
const fn cmp_to_tv_cond(op: CmpOp, unsigned: bool) -> TvIntCond {
    match (op, unsigned) {
        (CmpOp::Eq, _) => TvIntCond::Eq,
        (CmpOp::Ne, _) => TvIntCond::Ne,
        (CmpOp::Lt, true) => TvIntCond::Ult,
        (CmpOp::Le, true) => TvIntCond::Ule,
        (CmpOp::Gt, true) => TvIntCond::Ugt,
        (CmpOp::Ge, true) => TvIntCond::Uge,
        (CmpOp::Lt, false) => TvIntCond::Slt,
        (CmpOp::Le, false) => TvIntCond::Sle,
        (CmpOp::Gt, false) => TvIntCond::Sgt,
        (CmpOp::Ge, false) => TvIntCond::Sge,
    }
}

#[inline]
const fn swap_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Eq,
        CmpOp::Ne => CmpOp::Ne,
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

fn lower_atomic_cmp(
    ir: &VerifyIr<'_>,
    scope: AssumeScope,
    op: CmpOp,
    lhs: ExprId,
    rhs: ExprId,
) -> Result<Option<AssumeAtom>, TvCertError> {
    // Assignment and loop havoc can invalidate every entry range. Only equality
    // survives reduction of arbitrary post-state integers to 64-bit words.
    if scope == AssumeScope::PostCallEnsures && op != CmpOp::Eq {
        return Ok(None);
    }
    let left = ir.expr(lhs)?;
    let right = ir.expr(rhs)?;
    let (a, op, term) = if let Expr::Var(a) = left {
        (a, op, right)
    } else if let Expr::Var(a) = right {
        (a, swap_cmp(op), left)
    } else {
        return Ok(None);
    };
    let sort = ir.var_info(a)?.sort;
    match term {
        Expr::Var(b) => {
            let Some(unsigned) = common_cmp_unsigned(sort, ir.var_info(b)?.sort) else {
                return Ok(None);
            };
            Ok(Some(AssumeAtom::VarCmpVar { cond: cmp_to_tv_cond(op, unsigned), lhs: a, rhs: b }))
        }
        Expr::Const(c) => {
            let Some(unsigned) = var_const_cmp_unsigned(sort, c) else {
                return Ok(None);
            };
            Ok(Some(AssumeAtom::VarCmpConst {
                cond: cmp_to_tv_cond(op, unsigned),
                lhs: a,
                rhs: c,
            }))
        }
        Expr::Len(arr) => {
            if !sort_is_non_negative(sort) {
                return Ok(None);
            }
            match op {
                CmpOp::Lt => Ok(Some(AssumeAtom::IdxBelowLen { idx: a, arr })),
                CmpOp::Le => Ok(Some(AssumeAtom::IdxLeLen { idx: a, arr })),
                CmpOp::Eq | CmpOp::Ne | CmpOp::Gt | CmpOp::Ge => Ok(None),
            }
        }
        Expr::Add(x, y) => lower_var_cmp_affine(ir, op, a, x, y, false),
        Expr::Sub(x, y) => lower_var_cmp_affine(ir, op, a, x, y, true),
        Expr::Neg(_) | Expr::Mul(..) | Expr::Ite { .. } | Expr::Bool(_) | Expr::App { .. } => Ok(None),
    }
}

fn lower_var_cmp_affine(
    ir: &VerifyIr<'_>,
    op: CmpOp,
    lhs: VarId,
    x: ExprId,
    y: ExprId,
    is_sub: bool,
) -> Result<Option<AssumeAtom>, TvCertError> {
    let xe = ir.expr(x)?;
    let ye = ir.expr(y)?;
    let (rhs, offset) = if let (Expr::Var(b), Expr::Const(k)) = (xe, ye) {
        if is_sub {
            let Some(offset) = k.checked_neg() else { return Ok(None) };
            (b, offset)
        } else {
            (b, k)
        }
    } else if let (Expr::Const(k), Expr::Var(b)) = (xe, ye) {
        if is_sub {
            return Ok(None);
        }
        (b, k)
    } else {
        return Ok(None);
    };
    let rhs_sort = ir.var_info(rhs)?.sort;
    let Some(unsigned) = common_cmp_unsigned(ir.var_info(lhs)?.sort, rhs_sort)
    else {
        return Ok(None);
    };
    // The comparison is mathematical. Do not publish a word-sized hint if
    // adding the offset can wrap at either end of the declared range.
    let (Some(lo), Some(hi)) = rhs_sort.bounds() else { return Ok(None) };
    let domain = if unsigned { IntSort::U64 } else { IntSort::I64 };
    if !lo.checked_add(offset).is_some_and(|v| domain.contains(v))
        || !hi.checked_add(offset).is_some_and(|v| domain.contains(v))
    {
        return Ok(None);
    }
    Ok(Some(AssumeAtom::VarCmpVarOffset {
        cond: cmp_to_tv_cond(op, unsigned),
        lhs,
        rhs,
        offset,
    }))
}

/// Lowers a verified predicate `pred` into zero-allocation `Op::Assume` hints inside `out`.
///
/// Flattens conjunctions (`And`, De Morgan `Not(Or)`, `Not(Implies)`) iteratively with zero
/// recursion and zero heap allocations. Requires an unforgeable [`AssumeWitness`].
pub fn lower_pred_to_assume_hints(
    ir: &VerifyIr<'_>,
    pred: PredId,
    scope: AssumeScope,
    witness: AssumeWitness,
    out: &mut [Option<AssumeHint>],
) -> Result<AssumeLowerReport, TvCertError> {
    let mut budget = StepBudget::new(ir.limits().max_steps);
    let result = lower_pred_into(ir, pred, scope, witness, out, &mut budget);
    remaining_hints(out, result.as_ref().map_or(0, |report| report.emitted))?.fill(None);
    result
}

fn remaining_hints(
    out: &mut [Option<AssumeHint>],
    emitted: usize,
) -> Result<&mut [Option<AssumeHint>], TvCertError> {
    let limit = out.len();
    out.get_mut(emitted..).ok_or(TvCertError::HintBufferTooSmall { limit })
}

fn lower_pred_into(
    ir: &VerifyIr<'_>,
    pred: PredId,
    scope: AssumeScope,
    witness: AssumeWitness,
    out: &mut [Option<AssumeHint>],
    budget: &mut StepBudget,
) -> Result<AssumeLowerReport, TvCertError> {
    let expected = match scope {
        AssumeScope::EntryRequires => witness.requires,
        AssumeScope::PostCallEnsures => witness.ensures,
    };
    if expected != Some(ProofDigest::predicate(ir, pred)?) {
        return Err(TvCertError::WitnessMismatch);
    }
    let mut stack = [(pred, false); MAX_PRED_STACK];
    let mut sp = 1usize;
    let depth_error = TvCertError::ExprDepthExceeded { limit: MAX_PRED_STACK };

    let mut emitted = 0usize;
    let mut skipped_non_atomic = 0usize;

    while let Some(top) = sp.checked_sub(1) {
        sp = top;
        let (pid, negated) = *stack.get(sp).ok_or(depth_error)?;
        let mut push = |frame| -> Result<(), TvCertError> {
            *stack.get_mut(sp).ok_or(depth_error)? = frame;
            sp = sp.checked_add(1).ok_or(depth_error)?;
            Ok(())
        };
        // A shared predicate DAG can expand past u32::MAX visits even at shallow depth.
        budget.charge(1).map_err(|(used, limit)| TvCertError::StepBudgetExhausted {
            used: used.saturating_add(1),
            limit,
        })?;
        match (ir.pred(pid)?, negated) {
            (Pred::True, false) | (Pred::False, true) => {}
            (Pred::False, false) | (Pred::True, true) => {
                skipped_non_atomic = skipped_non_atomic.saturating_add(1);
            }
            (Pred::Not(inner), neg) => push((inner, !neg))?,
            (Pred::And(a, b), false) => {
                push((b, false))?;
                push((a, false))?;
            }
            (Pred::Or(a, b), true) => {
                push((b, true))?;
                push((a, true))?;
            }
            (Pred::Implies(a, b), true) => {
                push((b, true))?;
                push((a, false))?;
            }
            (Pred::Cmp { op, lhs, rhs }, neg) => {
                let eff_op = if neg { op.negate() } else { op };
                match lower_atomic_cmp(ir, scope, eff_op, lhs, rhs)? {
                    Some(atom) => {
                        let limit = out.len();
                        *out.get_mut(emitted).ok_or(TvCertError::HintBufferTooSmall { limit })? =
                            Some(AssumeHint { scope, atom, witness });
                        emitted = emitted.checked_add(1).ok_or(TvCertError::HintBufferTooSmall { limit })?;
                    }
                    None => {
                        skipped_non_atomic = skipped_non_atomic.saturating_add(1);
                    }
                }
            }
            (Pred::Or(_, _), false)
            | (Pred::And(_, _), true)
            | (Pred::Implies(_, _), false) => {
                skipped_non_atomic = skipped_non_atomic.saturating_add(1);
            }
        }
    }

    Ok(AssumeLowerReport { emitted, skipped_non_atomic, steps_used: budget.used() })
}

/// Lowers both `contract.requires` ([`AssumeScope::EntryRequires`]) and `contract.ensures`
/// ([`AssumeScope::PostCallEnsures`]) into `Op::Assume` proof hints for `blaze_lir::simplify`.
pub fn lower_contract_to_assume_hints(
    ir: &VerifyIr<'_>,
    contract: &FnContract,
    witness: AssumeWitness,
    out: &mut [Option<AssumeHint>],
) -> Result<AssumeLowerReport, TvCertError> {
    let result = (|| {
        let signature = crate::proof_db::SpecDigest::from_ir_contract(
            ir, contract.requires, contract.ensures,
        )?;
        if witness.contract != Some(signature) {
            return Err(TvCertError::WitnessMismatch);
        }
        let mut budget = StepBudget::new(ir.limits().max_steps);
        let req = lower_pred_into(
            ir, contract.requires, AssumeScope::EntryRequires, witness, out, &mut budget,
        )?;
        let ens = lower_pred_into(
            ir, contract.ensures, AssumeScope::PostCallEnsures, witness,
            remaining_hints(out, req.emitted)?, &mut budget,
        )?;
        // Each visit charges the shared budget before incrementing either count.
        Ok(AssumeLowerReport {
            emitted: req.emitted.checked_add(ens.emitted).ok_or(TvCertError::HintBufferTooSmall { limit: out.len() })?,
            skipped_non_atomic: req.skipped_non_atomic.saturating_add(ens.skipped_non_atomic),
            steps_used: budget.used(),
        })
    })();
    remaining_hints(out, result.as_ref().map_or(0, |report| report.emitted))?.fill(None);
    result
}

/// End-to-end live verifier + `Op::Assume` lowering pipeline: verifies `contract` with
/// `blaze-verify`'s deductive solver and, if [`Verdict::Proved`], immediately lowers its
/// `requires`/`ensures` clauses into proof-carrying [`AssumeHint`]s for `blaze_lir::simplify` BCE/DCE.
pub fn verify_contract_and_lower_assumes<'id>(
    ir: &mut VerifyIr<'id>,
    contract: &FnContract,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
    out: &mut [Option<AssumeHint>],
) -> Result<(Verdict<'id>, Option<AssumeLowerReport>), TvCertError> {
    let verdict = verify_contract(ir, contract, alloc).map_err(|err| {
        out.fill(None);
        TvCertError::IrError(err)
    })?;
    let verdict = LinearGuard::new(verdict, |v: Verdict<'id>| v.free(alloc));
    let report = match &*verdict {
        Verdict::Proved(proof) => {
            let witness = proof.assume_witness();
            Some(lower_contract_to_assume_hints(ir, contract, witness, out)?)
        }
        Verdict::Counterexample { .. } | Verdict::Unknown { .. } => {
            out.fill(None);
            None
        }
    };
    Ok((LinearGuard::dismiss(verdict), report))
}

/// Lowers one [`AssumeHint`] directly into `TvExprNode`s + `TvAirInst::Assume` for inclusion
/// inside a `BlazeSemantics.TransVal` certificate block.
pub fn assume_hint_to_tv_inst(
    hint: &AssumeHint,
    var_to_val: impl Fn(VarId) -> u32,
    len_to_val: impl Fn(VarId) -> u32,
    exprs_out: &mut [TvExprNode],
    expr_len: &mut usize,
) -> Result<Option<TvAirInst>, TvCertError> {
    let mut push_expr = |node: TvExprNode| -> Result<TvExprId, TvCertError> {
        let limit = exprs_out.len();
        let slot = exprs_out.get_mut(*expr_len).ok_or(TvCertError::ExprBufferTooSmall { limit })?;
        let id = TvExprId(u32::try_from(*expr_len).map_err(|_| TvCertError::ExprBufferTooSmall {
            limit: usize::try_from(u32::MAX).unwrap_or(usize::MAX),
        })?);
        *slot = node;
        *expr_len = expr_len.checked_add(1).ok_or(TvCertError::ExprBufferTooSmall { limit })?;
        Ok(id)
    };

    let cond = match hint.atom {
        AssumeAtom::VarCmpVar { cond, lhs, rhs } => {
            let l = push_expr(TvExprNode::Var(var_to_val(lhs)))?;
            let r = push_expr(TvExprNode::Var(var_to_val(rhs)))?;
            push_expr(TvExprNode::Cmp { cond, lhs: l, rhs: r })?
        }
        AssumeAtom::VarCmpConst { cond, lhs, rhs } => {
            let Ok(c_u64) = u64::try_from(rhs) else {
                return Ok(None);
            };
            let l = push_expr(TvExprNode::Var(var_to_val(lhs)))?;
            let r = push_expr(TvExprNode::Const(c_u64))?;
            push_expr(TvExprNode::Cmp { cond, lhs: l, rhs: r })?
        }
        AssumeAtom::IdxBelowLen { idx, arr } => {
            let l = push_expr(TvExprNode::Var(var_to_val(idx)))?;
            let r = push_expr(TvExprNode::Var(len_to_val(arr)))?;
            push_expr(TvExprNode::Cmp { cond: TvIntCond::Ult, lhs: l, rhs: r })?
        }
        AssumeAtom::IdxLeLen { idx, arr } => {
            let l = push_expr(TvExprNode::Var(var_to_val(idx)))?;
            let r = push_expr(TvExprNode::Var(len_to_val(arr)))?;
            push_expr(TvExprNode::Cmp { cond: TvIntCond::Ule, lhs: l, rhs: r })?
        }
        AssumeAtom::VarCmpVarOffset { cond, lhs, rhs, offset } => {
            // Mathematical `rhs + offset` cannot be lowered to wrapping 64-bit AIR arithmetic
            // when `offset != 0` without a separate non-overflow proof; refuse non-zero offsets.
            if offset != 0 {
                return Ok(None);
            }
            let l = push_expr(TvExprNode::Var(var_to_val(lhs)))?;
            let r = push_expr(TvExprNode::Var(var_to_val(rhs)))?;
            push_expr(TvExprNode::Cmp { cond, lhs: l, rhs: r })?
        }
    };

    Ok(Some(TvAirInst::Assume { cond }))
}

#[cfg(test)]
mod tests {
    use super::{
        AssumeAtom, AssumeHint, AssumeScope, RegMapEntry, TvAirBlock, TvAirInst, TvAirTerm,
        TvBinOp, TvCertError, TvCertificate, TvExprId, TvExprNode, TvIntCond, TvUnOp,
        assume_hint_to_tv_inst, emit_transval_cert, lower_atomic_cmp, verify_contract_and_lower_assumes,
    };
    use core::fmt::{self, Write};
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard};

    use crate::ir::{CmpOp, IntSort, VerifyError, VerifyIr, VerifyLimits};

    struct FixedStrBuf<const N: usize> {
        buf: [u8; N],
        len: usize,
    }

    impl<const N: usize> FixedStrBuf<N> {
        const fn new() -> Self {
            Self { buf: [0u8; N], len: 0 }
        }

        fn as_str(&self) -> &str {
            match core::str::from_utf8(&self.buf[..self.len]) {
                Ok(text) => text,
                Err(error) => panic!("invalid certificate UTF-8: {error}"),
            }
        }
    }

    impl<const N: usize> Write for FixedStrBuf<N> {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            let bytes = s.as_bytes();
            if self.len + bytes.len() > N {
                return Err(fmt::Error);
            }
            self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
            self.len += bytes.len();
            Ok(())
        }
    }

    #[test]
    fn emit_transval_cert_is_deterministic_and_matches_lean_schema() {
        // Single-step `mul_pow2_to_shl`: Before: v2 := v0 * 8; ret v2 -> After: v2 := v0 << 3; ret v2
        let before_exprs = [
            TvExprNode::Var(0),
            TvExprNode::Const(8),
            TvExprNode::BinOp { op: TvBinOp::Mul, lhs: TvExprId(0), rhs: TvExprId(1) },
            TvExprNode::Var(2),
        ];
        let before_insts = [TvAirInst::Assign { dst: 2, rhs: TvExprId(2) }];
        let after_exprs = [
            TvExprNode::Var(0),
            TvExprNode::Const(3),
            TvExprNode::BinOp { op: TvBinOp::Shl, lhs: TvExprId(0), rhs: TvExprId(1) },
            TvExprNode::Var(2),
        ];
        let after_insts = [TvAirInst::Assign { dst: 2, rhs: TvExprId(2) }];
        let words = [0xd280_0069u32, 0x9ac9_2002u32];
        let reg_map = [RegMapEntry { val_id: 0, reg: 0 }, RegMapEntry { val_id: 2, reg: 2 }];
        let live_in = [0u32];

        let cert = TvCertificate {
            fn_name: "scale8",
            before_air: TvAirBlock {
                exprs: &before_exprs,
                insts: &before_insts,
                term: TvAirTerm::Ret(TvExprId(3)),
            },
            after_air: TvAirBlock {
                exprs: &after_exprs,
                insts: &after_insts,
                term: TvAirTerm::Ret(TvExprId(3)),
            },
            aarch64_words: &words,
            reg_map: &reg_map,
            live_in: &live_in,
            ret_reg: 2,
            proof_digest: None,
        };

        let mut buf1 = FixedStrBuf::<4096>::new();
        let mut buf2 = FixedStrBuf::<4096>::new();
        let Ok(r1) = emit_transval_cert(&cert, 4096, &mut buf1) else {
            panic!("failed to emit cert 1");
        };
        let Ok(r2) = emit_transval_cert(&cert, 4096, &mut buf2) else {
            panic!("failed to emit cert 2");
        };

        assert_eq!(r1, r2);
        assert_eq!(buf1.as_str(), buf2.as_str());
        assert!(buf1.as_str().contains("import BlazeSemantics.TransVal"));
        assert!(buf1.as_str().contains("validateAirPass_sound beforeAir afterAir (by decide)"));
        assert!(buf1.as_str().contains("theorem lowering_verified : loweringCheck = true := by decide"));
        assert!(buf1.as_str().contains("0xd2800069#32, 0x9ac92002#32"));
        assert!(buf1.as_str().contains("(.binop .shl (.var 0) (.const 3#64))"));
    }

    #[test]
    fn emit_transval_cert_rejects_xzr_and_cyclic_exprs() {
        let bad_exprs = [TvExprNode::UnOp { op: TvUnOp::Not, arg: TvExprId(0) }];
        let bad_block = TvAirBlock {
            exprs: &bad_exprs,
            insts: &[],
            term: TvAirTerm::Ret(TvExprId(0)),
        };
        let cert = TvCertificate {
            fn_name: "bad_cycle",
            before_air: bad_block,
            after_air: bad_block,
            aarch64_words: &[],
            reg_map: &[],
            live_in: &[],
            ret_reg: 0,
            proof_digest: None,
        };
        let mut buf = FixedStrBuf::<1024>::new();
        assert_eq!(
            emit_transval_cert(&cert, 1024, &mut buf),
            Err(TvCertError::CyclicExprDag { id: TvExprId(0) })
        );

        let ok_exprs = [TvExprNode::Var(0)];
        let ok_block =
            TvAirBlock { exprs: &ok_exprs, insts: &[], term: TvAirTerm::Ret(TvExprId(0)) };
        let bad_reg_cert = TvCertificate {
            fn_name: "bad_reg",
            before_air: ok_block,
            after_air: ok_block,
            aarch64_words: &[],
            reg_map: &[RegMapEntry { val_id: 0, reg: 31 }],
            live_in: &[0],
            ret_reg: 0,
            proof_digest: None,
        };
        assert_eq!(
            emit_transval_cert(&bad_reg_cert, 1024, &mut buf),
            Err(TvCertError::InvalidRegister { reg: 31 })
        );
    }

    #[test]
    fn assume_hints_require_word_bounds_at_the_point_of_use() {
        let erased = Erased::new(Counting::new(TestHeap));
        let scratch = Alloc::of(&erased);
        let built = BrandedAlloc::scope(scratch, |alloc| -> Result<(), VerifyError> {
            let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                v.free(alloc);
            });
            let i = ir.add_var("i", IntSort::U64, alloc)?;
            let n = ir.add_var("n", IntSort::U64, alloc)?;
            let idx = ir.var(i, alloc)?;
            let len = ir.var(n, alloc)?;
            let one = ir.const_int(1, alloc)?;
            let plus = ir.add(len, one, alloc)?;
            let minus = ir.sub(len, one, alloc)?;
            for rhs in [plus, minus] {
                assert_eq!(
                    lower_atomic_cmp(&ir, AssumeScope::EntryRequires, CmpOp::Lt, idx, rhs),
                    Ok(None),
                );
            }

            // The mathematical postcondition holds, but -1 <u 1 is false.
            let negative = ir.const_int(-1, alloc)?;
            let body = ir.assign(i, negative, alloc)?;
            let req = ir.lt(idx, len, alloc)?;
            let ens = ir.lt(idx, one, alloc)?;
            let contract = ir.make_contract("set_negative", req, ens, body, alloc)?;
            let mut hints = [None; 2];
            let Ok((verdict, Some(report))) = verify_contract_and_lower_assumes(
                &mut ir, &contract, alloc, &mut hints,
            ) else { panic!("expected proved contract with lowered hints") };
            assert_eq!(report.emitted, 1);
            assert_eq!(hints[0].map(|hint| hint.scope()), Some(AssumeScope::EntryRequires));
            assert!(hints[1].is_none());
            verdict.free(alloc);

            let both = ir.and(req, req, alloc)?;
            let contract = ir.make_contract("two_requires", both, ens, body, alloc)?;
            assert!(matches!(
                verify_contract_and_lower_assumes(&mut ir, &contract, alloc, &mut hints[..1]),
                Err(TvCertError::HintBufferTooSmall { limit: 1 })
            ));
            assert!(hints[0].is_none());
            Ok(())
        });
        assert_eq!(built, Ok(()));
        erased.inner().assert_empty();
    }

    #[test]
    fn verify_contract_and_lower_assumes_produces_bce_hints_and_tv_assume_inst() {
        let erased = Erased::new(Counting::new(TestHeap));
        let scratch = Alloc::of(&erased);
        let built = BrandedAlloc::scope(scratch, |alloc| -> Result<(), VerifyError> {
            let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                v.free(alloc);
            });
            let i = ir.add_var("i", IntSort::Nat, alloc)?;
            let arr = ir.add_var("arr", IntSort::Nat, alloc)?;
            let e_i = ir.var(i, alloc)?;
            let e_len = ir.len(arr, alloc)?;
            let req = ir.cmp(CmpOp::Lt, e_i, e_len, alloc)?;
            let ens = ir.pred_true(alloc)?;
            let check = ir.index_check(e_i, e_len, 1, alloc)?;
            let contract = ir.make_contract("safe_get", req, ens, check, alloc)?;

            let mut hints: [Option<AssumeHint>; 8] = [None; 8];

            let Ok((verdict, report_opt)) =
                verify_contract_and_lower_assumes(&mut ir, &contract, alloc, &mut hints)
            else { panic!("failed to lower verified contract") };
            assert!(verdict.is_proved());
            let Some(report) = report_opt else {
                panic!("proved contract must emit assume hints");
            };
            assert_eq!(report.emitted, 1);
            let Some(h0) = hints[0] else {
                panic!("missing first assume hint");
            };
            assert_eq!(h0.scope(), AssumeScope::EntryRequires);
            assert_eq!(h0.atom(), AssumeAtom::IdxBelowLen { idx: i, arr });

            // Bridge lowered AssumeHint directly into a `BlazeSemantics.TransVal` AirInst::Assume.
            let mut tv_exprs = [TvExprNode::Const(0); 8];
            let mut tv_len = 0usize;
            let Ok(Some(inst)) = assume_hint_to_tv_inst(
                &h0,
                |v| v.0,
                |a| a.0 + 10,
                &mut tv_exprs,
                &mut tv_len,
            ) else { panic!("expected atomic hint to lower to TvAirInst") };
            assert_eq!(inst, TvAirInst::Assume { cond: TvExprId(2) });
            assert_eq!(tv_exprs[2], TvExprNode::Cmp {
                cond: TvIntCond::Ult,
                lhs: TvExprId(0),
                rhs: TvExprId(1),
            });

            verdict.free(alloc);
            Ok(())
        });
        assert_eq!(built, Ok(()));
        erased.inner().assert_empty();
    }
}
