//! Library-based symbolic automatic differentiation (`ReverseGrad`, `ForwardJvp`) and interval
//! analysis (`IntervalBounds`) built as first-class whole-function pure SSA IR transforms
//! (`PureIr -> PureIr`, `PURE_IR_VERSION = 1`).
//!
//! # Architecture & Relationship to `packages/gpu-emit/src/diff.rs`
//! - `packages/gpu-emit/src/diff.rs` differentiates shaped `f32` tensor/kernel `ComputeGraph`s
//!   (`MatMul`, `Softmax`, `FusedFlashAttention`, `Reduce`) for GPU MSL/WGSL shader emission.
//! - `bstd::autodiff` operates on scalar whole-function [`PureIr`] SSA graphs (`F32`/`F64`/`I64`/`Bool`)
//!   with a versioned `PureIrV1` schema and canonical `BZPI01` binary interchange
//!   ([`encode_pure_ir_v1`] / [`decode_pure_ir_v1`]). [`eval_pure_ir`] evaluates these graphs directly.
//! - Every [`PureTransform`] output is verified by [`verify_pure_ir`] inside
//!   [`apply_pure_transform`] BEFORE any lowering or execution, and returns an
//!   [`OwnedVerifiedPureIr`] that composes cleanly for higher-order differentiation
//!   (e.g., `ReverseGrad` over `ReverseGrad` for exact Hessians / 2nd derivatives).

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(custom_inner_attributes, register_tool)]
#![register_tool(blaze)]
#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_int as int;
use blaze_safety::{IntNarrowExt, WireSlice};

/// Stable schema version of [`PureIr`].
pub const PURE_IR_VERSION: u32 = 1;

/// Canonical 6-byte magic header for the versioned `PureIrV1` binary interchange format.
pub const PURE_IR_WIRE_MAGIC: [u8; 6] = *b"BZPI01";

/// Scalar SSA types supported by `PureIrV1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum PureTy {
    F32 = 0,
    F64 = 1,
    I64 = 2,
    Bool = 3,
}

impl PureTy {
    fn wire_tag(self) -> u8 {
        match self {
            Self::F32 => 0,
            Self::F64 => 1,
            Self::I64 => 2,
            Self::Bool => 3,
        }
    }

    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    #[inline]
    pub const fn is_numeric(self) -> bool {
        matches!(self, Self::F32 | Self::F64 | Self::I64)
    }

    #[inline]
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::F32),
            1 => Some(Self::F64),
            2 => Some(Self::I64),
            3 => Some(Self::Bool),
            4..=u8::MAX => None,
        }
    }
}

/// Typed SSA value identifier indexing [`PureIr::nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct PureValId(pub u32);

impl PureValId {
    #[inline]
    pub const fn index(self) -> usize {
        int::idx(self.0)
    }
}

/// Orthogonal pure SSA operations in `PureIrV1` (zero side effects, zero mutation, zero I/O).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureOp {
    Param(u32),
    ConstF32(u32),
    ConstF64(u64),
    ConstI64(i64),
    ConstBool(bool),
    Add(PureValId, PureValId),
    Sub(PureValId, PureValId),
    Mul(PureValId, PureValId),
    Div(PureValId, PureValId),
    Neg(PureValId),
    Abs(PureValId),
    Select {
        cond: PureValId,
        then_val: PureValId,
        else_val: PureValId,
    },
    CmpLt(PureValId, PureValId),
    Exp(PureValId),
    Ln(PureValId),
    Sin(PureValId),
    Cos(PureValId),
    Sqrt(PureValId),
    PowI {
        base: PureValId,
        exp: i32,
    },
}

/// One typed SSA node in a [`PureIr`] function body.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PureNode {
    pub ty: PureTy,
    pub op: PureOp,
}

/// Minimal, versioned, whole-function pure SSA graph (`PURE_IR_VERSION = 1`).
#[derive(PartialEq, Eq)]
pub struct PureIr {
    pub version: u32,
    pub params: Vec<PureTy>,
    pub nodes: Vec<PureNode>,
    pub returns: Vec<PureValId>,
}

impl fmt::Debug for PureIr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PureIr")
            .field("version", &self.version)
            .field("params", &self.params.as_slice())
            .field("nodes", &self.nodes.as_slice())
            .field("returns", &self.returns.as_slice())
            .finish()
    }
}

impl DropWith<Alloc<'_>> for PureIr {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.params.drop_with(alloc);
        self.nodes.drop_with(alloc);
        self.returns.drop_with(alloc);
    }
}

impl Default for PureIr {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl PureIr {
    #[inline]
    pub const fn new() -> Self {
        Self {
            version: PURE_IR_VERSION,
            params: Vec::new(),
            nodes: Vec::new(),
            returns: Vec::new(),
        }
    }

    pub fn add_param(&mut self, ty: PureTy) -> PureValId using alloc: Alloc<'_> {
        assert!(self.nodes.len() < int::idx(u32::MAX), "PureIr node count overflow");
        assert!(self.params.len() < int::idx(u32::MAX), "PureIr parameter count overflow");
        let param_idx = self.params.len().trunc_u32();
        self.params.push(ty);
        self.push(ty, PureOp::Param(param_idx))
    }

    #[inline]
    pub fn push(&mut self, ty: PureTy, op: PureOp) -> PureValId using alloc: Alloc<'_> {
        assert!(self.nodes.len() < int::idx(u32::MAX), "PureIr node count overflow");
        let id = self.nodes.len().trunc_u32();
        self.nodes.push(PureNode { ty, op });
        PureValId(id)
    }

    #[inline]
    pub fn const_f64(&mut self, value: f64) -> PureValId using alloc: Alloc<'_> {
        self.push(PureTy::F64, PureOp::ConstF64(value.to_bits()))
    }

    #[inline]
    pub fn const_f32(&mut self, value: f32) -> PureValId using alloc: Alloc<'_> {
        self.push(PureTy::F32, PureOp::ConstF32(value.to_bits()))
    }

    #[inline]
    pub fn const_i64(&mut self, value: i64) -> PureValId using alloc: Alloc<'_> {
        self.push(PureTy::I64, PureOp::ConstI64(value))
    }

    #[inline]
    pub fn const_bool(&mut self, value: bool) -> PureValId using alloc: Alloc<'_> {
        self.push(PureTy::Bool, PureOp::ConstBool(value))
    }

    pub fn set_returns(&mut self, returns: &[PureValId]) using alloc: Alloc<'_> {
        self.returns.clear();
        self.returns.extend_from_slice(returns);
    }

    #[inline]
    pub fn push_return(&mut self, value: PureValId) using alloc: Alloc<'_> {
        self.returns.push(value);
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            version: self.version,
            params: self.params.clone_in(),
            nodes: self.nodes.clone_in(),
            returns: self.returns.clone_in(),
        }
    }
}

/// Typed verification error returned by [`verify_pure_ir`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PureIrError {
    UnsupportedVersion { expected: u32, actual: u32 },
    EmptyReturns,
    NodeCountOverflow,
    InvalidParam { node: u32, param: u32, param_count: usize },
    OutOfBoundsRef { node: u32, target: u32, node_count: usize },
    CycleOrSelfRef { node: u32, target: u32 },
    OutOfOrderRef { node: u32, target: u32 },
    TypeMismatch { node: u32, expected: PureTy, actual: PureTy },
    NonNumericOperand { node: u32, actual: PureTy },
    NonFloatOperand { node: u32, actual: PureTy },
    InvalidReturn { return_index: usize, target: u32, node_count: usize },
}

impl fmt::Display for PureIrError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnsupportedVersion { expected, actual } => {
                write!(f, "pure ir: unsupported version {actual} (expected {expected})")
            }
            Self::EmptyReturns => f.write_str("pure ir: function must have at least one return"),
            Self::NodeCountOverflow => f.write_str("pure ir: parameter, node or return count exceeds u32::MAX"),
            Self::InvalidParam { node, param, param_count } => write!(
                f,
                "pure ir: node {node} references out-of-range param {param} (params: {param_count})"
            ),
            Self::OutOfBoundsRef { node, target, node_count } => write!(
                f,
                "pure ir: node {node} references out-of-bounds value {target} (nodes: {node_count})"
            ),
            Self::CycleOrSelfRef { node, target } => {
                write!(f, "pure ir: node {node} forms a self-reference or cycle via {target}")
            }
            Self::OutOfOrderRef { node, target } => {
                write!(f, "pure ir: node {node} references forward SSA value {target}")
            }
            Self::TypeMismatch { node, expected, actual } => write!(
                f,
                "pure ir: node {node} type mismatch (expected {expected:?}, got {actual:?})"
            ),
            Self::NonNumericOperand { node, actual } => {
                write!(f, "pure ir: node {node} requires numeric type, got {actual:?}")
            }
            Self::NonFloatOperand { node, actual } => {
                write!(f, "pure ir: node {node} requires float type, got {actual:?}")
            }
            Self::InvalidReturn { return_index, target, node_count } => write!(
                f,
                "pure ir: return[{return_index}] targets invalid node {target} (nodes: {node_count})"
            ),
        }
    }
}

impl core::error::Error for PureIrError {}

/// Non-forgeable borrowed proof token witnessing that a [`PureIr`] passed [`verify_pure_ir`].
#[derive(Clone, Copy, Debug)]
pub struct VerifiedPureIr<'a> {
    ir: &'a PureIr,
}

impl<'a> VerifiedPureIr<'a> {
    #[inline]
    pub const fn as_ir(&self) -> &'a PureIr {
        self.ir
    }
}

/// Owned, verified [`PureIr`] carrying its verification proof by construction.
#[derive(Debug, PartialEq, Eq)]
pub struct OwnedVerifiedPureIr {
    ir: PureIr,
}

impl OwnedVerifiedPureIr {
    #[inline]
    pub const fn verified(&self) -> VerifiedPureIr<'_> {
        VerifiedPureIr { ir: &self.ir }
    }

    #[inline]
    pub const fn as_ir(&self) -> &PureIr {
        &self.ir
    }

    #[inline]
    pub fn into_ir(self) -> PureIr {
        self.ir
    }
}

impl DropWith<Alloc<'_>> for OwnedVerifiedPureIr {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.ir.drop_with(alloc);
    }
}

#[inline]
fn check_ssa_ref(nodes: &[PureNode], node_idx: usize, target: PureValId) -> Result<PureTy, PureIrError> {
    let node = node_idx.trunc_u32();
    let tid = target.index();
    if tid >= nodes.len() {
        return Err(PureIrError::OutOfBoundsRef { node, target: target.0, node_count: nodes.len() });
    }
    if tid == node_idx {
        return Err(PureIrError::CycleOrSelfRef { node, target: target.0 });
    }
    if tid > node_idx {
        return Err(PureIrError::OutOfOrderRef { node, target: target.0 });
    }
    Ok(nodes[tid].ty)
}

#[inline]
fn expect_ty(node: u32, expected: PureTy, actual: PureTy) -> Result<(), PureIrError> {
    if actual == expected {
        Ok(())
    } else {
        Err(PureIrError::TypeMismatch { node, expected, actual })
    }
}

/// Verifies a [`PureIr`] graph in O(N) time and O(1) space, rejecting out-of-order SSA refs,
/// cycles/self-refs, type mismatches, invalid return indices, or unsupported versions.
pub fn verify_pure_ir(ir: &PureIr) -> Result<VerifiedPureIr<'_>, PureIrError> {
    if ir.version != PURE_IR_VERSION {
        return Err(PureIrError::UnsupportedVersion {
            expected: PURE_IR_VERSION,
            actual: ir.version,
        });
    }
    if ir.returns.is_empty() {
        return Err(PureIrError::EmptyReturns);
    }
    // The infallible BZPI01 encoder writes all three counts as u32.
    if ir.nodes.len() > int::idx(u32::MAX)
        || ir.params.len() > int::idx(u32::MAX)
        || ir.returns.len() > int::idx(u32::MAX)
    {
        return Err(PureIrError::NodeCountOverflow);
    }

    let nodes = ir.nodes.as_slice();
    let params = ir.params.as_slice();

    for (idx, &PureNode { ty, op }) in nodes.iter().enumerate() {
        let node = idx.trunc_u32();
        match op {
            PureOp::Param(p) => {
                let Some(&param_ty) = params.get(int::idx(p)) else {
                    return Err(PureIrError::InvalidParam {
                        node,
                        param: p,
                        param_count: params.len(),
                    });
                };
                expect_ty(node, param_ty, ty)?;
            }
            PureOp::ConstF32(_) => expect_ty(node, PureTy::F32, ty)?,
            PureOp::ConstF64(_) => expect_ty(node, PureTy::F64, ty)?,
            PureOp::ConstI64(_) => expect_ty(node, PureTy::I64, ty)?,
            PureOp::ConstBool(_) => expect_ty(node, PureTy::Bool, ty)?,
            PureOp::Add(a, b) | PureOp::Sub(a, b) | PureOp::Mul(a, b) | PureOp::Div(a, b) => {
                if !ty.is_numeric() {
                    return Err(PureIrError::NonNumericOperand { node, actual: ty });
                }
                let ta = check_ssa_ref(nodes, idx, a)?;
                let tb = check_ssa_ref(nodes, idx, b)?;
                expect_ty(node, ty, ta)?;
                expect_ty(node, ty, tb)?;
            }
            PureOp::Neg(a) | PureOp::Abs(a) => {
                if !ty.is_numeric() {
                    return Err(PureIrError::NonNumericOperand { node, actual: ty });
                }
                let ta = check_ssa_ref(nodes, idx, a)?;
                expect_ty(node, ty, ta)?;
            }
            PureOp::Select { cond, then_val, else_val } => {
                let tc = check_ssa_ref(nodes, idx, cond)?;
                expect_ty(node, PureTy::Bool, tc)?;
                let tt = check_ssa_ref(nodes, idx, then_val)?;
                let te = check_ssa_ref(nodes, idx, else_val)?;
                expect_ty(node, ty, tt)?;
                expect_ty(node, ty, te)?;
            }
            PureOp::CmpLt(a, b) => {
                expect_ty(node, PureTy::Bool, ty)?;
                let ta = check_ssa_ref(nodes, idx, a)?;
                if !ta.is_numeric() {
                    return Err(PureIrError::NonNumericOperand { node, actual: ta });
                }
                let tb = check_ssa_ref(nodes, idx, b)?;
                expect_ty(node, ta, tb)?;
            }
            PureOp::Exp(a)
            | PureOp::Ln(a)
            | PureOp::Sin(a)
            | PureOp::Cos(a)
            | PureOp::Sqrt(a)
            | PureOp::PowI { base: a, exp: _ } => {
                if !ty.is_float() {
                    return Err(PureIrError::NonFloatOperand { node, actual: ty });
                }
                let ta = check_ssa_ref(nodes, idx, a)?;
                expect_ty(node, ty, ta)?;
            }
        }
    }

    for (return_index, &PureValId(target)) in ir.returns.iter().enumerate() {
        if int::idx(target) >= nodes.len() {
            return Err(PureIrError::InvalidReturn {
                return_index,
                target,
                node_count: nodes.len(),
            });
        }
    }

    Ok(VerifiedPureIr { ir })
}

/// First-class whole-function pure SSA IR transform (`VerifiedPureIr -> PureIr`).
pub trait PureTransform {
    type Error;

    fn transform(&self, input: &VerifiedPureIr<'_>) -> Result<PureIr, Self::Error>
    using alloc: Alloc<'_>;
}

/// Lossless union error returned by [`apply_pure_transform`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransformError<E> {
    Transform(E),
    Verify(PureIrError),
}

impl<E: fmt::Display> fmt::Display for TransformError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transform(err) => write!(f, "pure transform failed: {err}"),
            Self::Verify(err) => write!(f, "pure transform produced invalid IR: {err}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for TransformError<E> {}

/// Runs `transform` on a verified [`PureIr`] and **always** verifies its output via
/// [`verify_pure_ir`].
pub fn apply_pure_transform<T: PureTransform>(
    input: &VerifiedPureIr<'_>,
    transform: &T,
) -> Result<OwnedVerifiedPureIr, TransformError<T::Error>>
using alloc: Alloc<'_> {
    let raw = transform.transform(input).map_err(TransformError::Transform)?;
    let raw = LinearGuard::new(raw, |ir: PureIr| ir.drop_with(alloc));
    verify_pure_ir(&raw).map_err(TransformError::Verify)?;
    Ok(OwnedVerifiedPureIr { ir: LinearGuard::dismiss(raw) })
}

// ============================================================================
// Canonical `BZPI01` Binary Interchange Codec
// ============================================================================

/// Typed error returned by [`decode_pure_ir_v1`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PureIrWireError {
    BadMagic,
    UnsupportedVersion { expected: u32, actual: u32 },
    Truncated,
    TrailingBytes,
    InvalidTypeTag(u8),
    InvalidOpTag(u8),
    InvalidBoolByte(u8),
    CountExceedsLimit { field: &'static str, count: u32, max: u32 },
    Verify(PureIrError),
}

impl fmt::Display for PureIrWireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::BadMagic => f.write_str("pure ir wire: bad magic header (expected BZPI01)"),
            Self::UnsupportedVersion { expected, actual } => {
                write!(f, "pure ir wire: unsupported version {actual} (expected {expected})")
            }
            Self::Truncated => f.write_str("pure ir wire: unexpected end of buffer"),
            Self::TrailingBytes => f.write_str("pure ir wire: trailing unconsumed bytes"),
            Self::InvalidTypeTag(b) => write!(f, "pure ir wire: invalid type tag {b}"),
            Self::InvalidOpTag(b) => write!(f, "pure ir wire: invalid opcode tag {b}"),
            Self::InvalidBoolByte(b) => write!(f, "pure ir wire: invalid bool byte {b}"),
            Self::CountExceedsLimit { field, count, max } => {
                write!(f, "pure ir wire: {field} count {count} exceeds cap {max}")
            }
            Self::Verify(err) => write!(f, "pure ir wire: {err}"),
        }
    }
}

impl core::error::Error for PureIrWireError {}

const WIRE_MAX_PARAMS: u32 = 4096;
const WIRE_MAX_NODES: u32 = 1_000_000;
const WIRE_MAX_RETURNS: u32 = 4096;

/// Encodes a verified [`PureIr`] into the deterministic `BZPI01` wire format read by [`decode_pure_ir_v1`].
pub fn encode_pure_ir_v1(verified: &VerifiedPureIr<'_>) -> Vec<u8> using alloc: Alloc<'_> {
    let ir = verified.as_ir();
    // A worst-case size estimate may exceed the address space even when the
    // actual encoding fits. In that case grow the buffer as records arrive.
    let est = ir.nodes.len().checked_mul(14)
        .and_then(|n| n.checked_add(ir.params.len()))
        .and_then(|n| n.checked_add(ir.returns.len().checked_mul(4)?))
        .and_then(|n| n.checked_add(6 + 4 + 12))
        .filter(|&n| isize::try_from(n).is_ok());
    let mut out = Vec::with_capacity(est.unwrap_or(0));
    out.extend_from_slice(&PURE_IR_WIRE_MAGIC);
    out.extend_from_slice(&ir.version.to_le_bytes());
    out.extend_from_slice(&ir.params.len().trunc_u32().to_le_bytes());
    out.extend_from_slice(&ir.nodes.len().trunc_u32().to_le_bytes());
    out.extend_from_slice(&ir.returns.len().trunc_u32().to_le_bytes());
    for &ty in ir.params.iter() {
        out.push(ty.wire_tag());
    }
    for &PureNode { ty, op } in ir.nodes.iter() {
        out.push(ty.wire_tag());
        match op {
            PureOp::Param(p) => {
                out.push(0);
                out.extend_from_slice(&p.to_le_bytes());
            }
            PureOp::ConstF32(bits) => {
                out.push(1);
                out.extend_from_slice(&bits.to_le_bytes());
            }
            PureOp::ConstF64(bits) => {
                out.push(2);
                out.extend_from_slice(&bits.to_le_bytes());
            }
            PureOp::ConstI64(v) => {
                out.push(3);
                out.extend_from_slice(&v.to_le_bytes());
            }
            PureOp::ConstBool(b) => {
                out.push(4);
                out.push(u8::from(b));
            }
            PureOp::Add(a, b) => {
                out.push(5);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            PureOp::Sub(a, b) => {
                out.push(6);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            PureOp::Mul(a, b) => {
                out.push(7);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            PureOp::Div(a, b) => {
                out.push(8);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            PureOp::Neg(a) => {
                out.push(9);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Abs(a) => {
                out.push(10);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Select { cond, then_val, else_val } => {
                out.push(11);
                out.extend_from_slice(&cond.0.to_le_bytes());
                out.extend_from_slice(&then_val.0.to_le_bytes());
                out.extend_from_slice(&else_val.0.to_le_bytes());
            }
            PureOp::CmpLt(a, b) => {
                out.push(12);
                out.extend_from_slice(&a.0.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
            }
            PureOp::Exp(a) => {
                out.push(13);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Ln(a) => {
                out.push(14);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Sin(a) => {
                out.push(15);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Cos(a) => {
                out.push(16);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::Sqrt(a) => {
                out.push(17);
                out.extend_from_slice(&a.0.to_le_bytes());
            }
            PureOp::PowI { base, exp } => {
                out.push(18);
                out.extend_from_slice(&base.0.to_le_bytes());
                out.extend_from_slice(&exp.to_le_bytes());
            }
        }
    }
    for &PureValId(ret) in ir.returns.iter() {
        out.extend_from_slice(&ret.to_le_bytes());
    }
    out
}

struct PureIrReader<'a>(WireSlice<'a>);

impl PureIrReader<'_> {
    #[inline]
    fn u8(&mut self) -> Result<u8, PureIrWireError> {
        self.0.take_u8().ok_or(PureIrWireError::Truncated)
    }

    #[inline]
    fn u32(&mut self) -> Result<u32, PureIrWireError> {
        self.0.take_u32_le().ok_or(PureIrWireError::Truncated)
    }

    #[inline]
    fn i32(&mut self) -> Result<i32, PureIrWireError> {
        Ok(i32::from_le_bytes(self.0.take_array().ok_or(PureIrWireError::Truncated)?))
    }

    #[inline]
    fn u64(&mut self) -> Result<u64, PureIrWireError> {
        self.0.take_u64_le().ok_or(PureIrWireError::Truncated)
    }

    #[inline]
    fn i64(&mut self) -> Result<i64, PureIrWireError> {
        Ok(i64::from_le_bytes(self.0.take_array().ok_or(PureIrWireError::Truncated)?))
    }

    #[inline]
    fn val_id(&mut self) -> Result<PureValId, PureIrWireError> {
        Ok(PureValId(self.u32()?))
    }
}

/// Decodes and verifies a `BZPI01` binary buffer into an [`OwnedVerifiedPureIr`].
pub fn decode_pure_ir_v1(bytes: &[u8]) -> Result<OwnedVerifiedPureIr, PureIrWireError>
using alloc: Alloc<'_> {
    let mut r = PureIrReader(WireSlice::new(bytes));
    if r.0.take_array::<6>().ok_or(PureIrWireError::Truncated)? != PURE_IR_WIRE_MAGIC {
        return Err(PureIrWireError::BadMagic);
    }
    let version = r.u32()?;
    if version != PURE_IR_VERSION {
        return Err(PureIrWireError::UnsupportedVersion {
            expected: PURE_IR_VERSION,
            actual: version,
        });
    }
    let n_params = r.u32()?;
    if n_params > WIRE_MAX_PARAMS {
        return Err(PureIrWireError::CountExceedsLimit {
            field: "params",
            count: n_params,
            max: WIRE_MAX_PARAMS,
        });
    }
    let n_nodes = r.u32()?;
    if n_nodes > WIRE_MAX_NODES {
        return Err(PureIrWireError::CountExceedsLimit {
            field: "nodes",
            count: n_nodes,
            max: WIRE_MAX_NODES,
        });
    }
    let n_returns = r.u32()?;
    if n_returns > WIRE_MAX_RETURNS {
        return Err(PureIrWireError::CountExceedsLimit {
            field: "returns",
            count: n_returns,
            max: WIRE_MAX_RETURNS,
        });
    }

    let mut ir = LinearGuard::new(PureIr::new(), |ir: PureIr| ir.drop_with(alloc));
    ir.version = version;
    ir.params.reserve(
        r.0.checked_reserve_count(int::idx(n_params), 1).ok_or(PureIrWireError::Truncated)?,
    );
    for _ in 0..n_params {
        let tag = r.u8()?;
        let ty = PureTy::from_byte(tag).ok_or(PureIrWireError::InvalidTypeTag(tag))?;
        ir.params.push(ty);
    }

    // The shortest node is a type tag, a ConstBool tag and one value byte.
    ir.nodes.reserve(
        r.0.checked_reserve_count(int::idx(n_nodes), 3).ok_or(PureIrWireError::Truncated)?,
    );
    for _ in 0..n_nodes {
        let ty_tag = r.u8()?;
        let ty = PureTy::from_byte(ty_tag).ok_or(PureIrWireError::InvalidTypeTag(ty_tag))?;
        let op_tag = r.u8()?;
        let op = match op_tag {
            0 => PureOp::Param(r.u32()?),
            1 => PureOp::ConstF32(r.u32()?),
            2 => PureOp::ConstF64(r.u64()?),
            3 => PureOp::ConstI64(r.i64()?),
            4 => match r.u8()? {
                0 => PureOp::ConstBool(false),
                1 => PureOp::ConstBool(true),
                other => return Err(PureIrWireError::InvalidBoolByte(other)),
            },
            5 => PureOp::Add(r.val_id()?, r.val_id()?),
            6 => PureOp::Sub(r.val_id()?, r.val_id()?),
            7 => PureOp::Mul(r.val_id()?, r.val_id()?),
            8 => PureOp::Div(r.val_id()?, r.val_id()?),
            9 => PureOp::Neg(r.val_id()?),
            10 => PureOp::Abs(r.val_id()?),
            11 => PureOp::Select {
                cond: r.val_id()?,
                then_val: r.val_id()?,
                else_val: r.val_id()?,
            },
            12 => PureOp::CmpLt(r.val_id()?, r.val_id()?),
            13 => PureOp::Exp(r.val_id()?),
            14 => PureOp::Ln(r.val_id()?),
            15 => PureOp::Sin(r.val_id()?),
            16 => PureOp::Cos(r.val_id()?),
            17 => PureOp::Sqrt(r.val_id()?),
            18 => PureOp::PowI { base: r.val_id()?, exp: r.i32()? },
            other => return Err(PureIrWireError::InvalidOpTag(other)),
        };
        ir.nodes.push(PureNode { ty, op });
    }

    ir.returns.reserve(
        r.0.checked_reserve_count(int::idx(n_returns), 4).ok_or(PureIrWireError::Truncated)?,
    );
    for _ in 0..n_returns {
        ir.returns.push(r.val_id()?);
    }

    if !r.0.is_empty() {
        return Err(PureIrWireError::TrailingBytes);
    }
    verify_pure_ir(&ir).map_err(PureIrWireError::Verify)?;
    Ok(OwnedVerifiedPureIr { ir: LinearGuard::dismiss(ir) })
}

// ============================================================================
// Algebraic-Simplifying Pure SSA Builder
// ============================================================================

/// Typed error returned by [`ReverseGrad`], [`ForwardJvp`], and [`IntervalBounds`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AutodiffError {
    OutputIndexOutOfBounds { index: usize, count: usize },
    NonFloatOutput { output_index: usize, actual: PureTy },
    NonFloatParam { param_index: usize, actual: PureTy },
    UnsupportedNonFloatOp { node: u32, ty: PureTy },
    ExponentOverflow { node: u32, exp: i32 },
    ParamCountOverflow,
}

impl fmt::Display for AutodiffError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OutputIndexOutOfBounds { index, count } => {
                write!(f, "autodiff: output index {index} out of bounds for {count} returns")
            }
            Self::NonFloatOutput { output_index, actual } => {
                write!(f, "autodiff: return[{output_index}] has non-float type {actual:?}")
            }
            Self::NonFloatParam { param_index, actual } => {
                write!(f, "autodiff: param[{param_index}] has non-float type {actual:?}")
            }
            Self::UnsupportedNonFloatOp { node, ty } => {
                write!(f, "autodiff: unsupported non-float node {node} of type {ty:?}")
            }
            Self::ExponentOverflow { node, exp } => {
                write!(f, "autodiff: integer exponent {exp} at node {node} overflows")
            }
            Self::ParamCountOverflow => {
                f.write_str("autodiff: expanded parameter count exceeds u32::MAX")
            }
        }
    }
}

impl core::error::Error for AutodiffError {}

struct SimpBuilder {
    ir: PureIr,
    zero_f64: Option<PureValId>,
    one_f64: Option<PureValId>,
    zero_f32: Option<PureValId>,
    one_f32: Option<PureValId>,
}

impl DropWith<Alloc<'_>> for SimpBuilder {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.ir.drop_with(alloc);
    }
}

impl SimpBuilder {
    fn new() -> Self {
        Self {
            ir: PureIr::new(),
            zero_f64: None,
            one_f64: None,
            zero_f32: None,
            one_f32: None,
        }
    }

    fn const_float(&mut self, ty: PureTy, v: f64) -> PureValId using alloc: Alloc<'_> {
        match ty {
            PureTy::F64 => {
                if v == 0.0 && v.is_sign_positive() {
                    if let Some(id) = self.zero_f64 {
                        return id;
                    }
                    let id = self.ir.const_f64(0.0);
                    self.zero_f64 = Some(id);
                    id
                } else if v == 1.0 {
                    if let Some(id) = self.one_f64 {
                        return id;
                    }
                    let id = self.ir.const_f64(1.0);
                    self.one_f64 = Some(id);
                    id
                } else {
                    self.ir.const_f64(v)
                }
            }
            PureTy::F32 => {
                let vf = v as f32;
                if vf == 0.0 && vf.is_sign_positive() {
                    if let Some(id) = self.zero_f32 {
                        return id;
                    }
                    let id = self.ir.const_f32(0.0);
                    self.zero_f32 = Some(id);
                    id
                } else if vf == 1.0 {
                    if let Some(id) = self.one_f32 {
                        return id;
                    }
                    let id = self.ir.const_f32(1.0);
                    self.one_f32 = Some(id);
                    id
                } else {
                    self.ir.const_f32(vf)
                }
            }
            PureTy::I64 | PureTy::Bool => unreachable!("const_float requires F32 or F64"),
        }
    }

    #[inline]
    fn const_val(&self, id: PureValId) -> Option<f64> {
        match self.ir.nodes[id.index()].op {
            PureOp::ConstF64(bits) => Some(f64::from_bits(bits)),
            PureOp::ConstF32(bits) => Some(f64::from(f32::from_bits(bits))),
            PureOp::Param(_)
            | PureOp::ConstI64(_)
            | PureOp::ConstBool(_)
            | PureOp::Add(_, _)
            | PureOp::Sub(_, _)
            | PureOp::Mul(_, _)
            | PureOp::Div(_, _)
            | PureOp::Neg(_)
            | PureOp::Abs(_)
            | PureOp::Select { .. }
            | PureOp::CmpLt(_, _)
            | PureOp::Exp(_)
            | PureOp::Ln(_)
            | PureOp::Sin(_)
            | PureOp::Cos(_)
            | PureOp::Sqrt(_)
            | PureOp::PowI { .. } => None,
        }
    }

    #[inline]
    fn is_zero(&self, id: PureValId) -> bool {
        self.const_val(id) == Some(0.0)
    }

    #[inline]
    fn is_one(&self, id: PureValId) -> bool {
        self.const_val(id) == Some(1.0)
    }

    #[inline]
    fn is_neg_one(&self, id: PureValId) -> bool {
        self.const_val(id) == Some(-1.0)
    }

    fn fold_binary(&mut self, ty: PureTy, va: f64, vb: f64, op: u8) -> PureValId
    using alloc: Alloc<'_> {
        match ty {
            PureTy::F64 => {
                let r = match op {
                    0 => va + vb,
                    1 => va - vb,
                    2 => va * vb,
                    3..=u8::MAX => va / vb,
                };
                self.const_float(PureTy::F64, r)
            }
            PureTy::F32 => {
                let (fa, fb) = (va as f32, vb as f32);
                let r = match op {
                    0 => fa + fb,
                    1 => fa - fb,
                    2 => fa * fb,
                    3..=u8::MAX => fa / fb,
                };
                self.ir.const_f32(r)
            }
            PureTy::I64 | PureTy::Bool => unreachable!("fold_binary requires F32 or F64"),
        }
    }

    fn neg(&mut self, ty: PureTy, a: PureValId) -> PureValId using alloc: Alloc<'_> {
        if let Some(v) = self.const_val(a) {
            return match ty {
                PureTy::F64 => self.const_float(PureTy::F64, -v),
                PureTy::F32 => self.ir.const_f32(-(v as f32)),
                PureTy::I64 | PureTy::Bool => unreachable!("neg requires float"),
            };
        }
        if let PureOp::Neg(inner) = self.ir.nodes[a.index()].op {
            return inner;
        }
        self.ir.push(ty, PureOp::Neg(a))
    }

    fn add(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
            return self.fold_binary(ty, va, vb, 0);
        }
        if self.is_zero(a) {
            return b;
        }
        if self.is_zero(b) {
            return a;
        }
        self.ir.push(ty, PureOp::Add(a, b))
    }

    fn sub(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
            return self.fold_binary(ty, va, vb, 1);
        }
        if self.is_zero(b) {
            return a;
        }
        if self.is_zero(a) {
            return self.neg(ty, b);
        }
        if a == b {
            return self.const_float(ty, 0.0);
        }
        self.ir.push(ty, PureOp::Sub(a, b))
    }

    fn mul(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
            return self.fold_binary(ty, va, vb, 2);
        }
        if self.is_zero(a) || self.is_zero(b) {
            return self.const_float(ty, 0.0);
        }
        if self.is_one(a) {
            return b;
        }
        if self.is_one(b) {
            return a;
        }
        if self.is_neg_one(a) {
            return self.neg(ty, b);
        }
        if self.is_neg_one(b) {
            return self.neg(ty, a);
        }
        self.ir.push(ty, PureOp::Mul(a, b))
    }

    fn div(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if let (Some(va), Some(vb)) = (self.const_val(a), self.const_val(b)) {
            if vb != 0.0 {
                return self.fold_binary(ty, va, vb, 3);
            }
        }
        if self.is_zero(a) {
            return self.const_float(ty, 0.0);
        }
        if self.is_one(b) {
            return a;
        }
        if self.is_neg_one(b) {
            return self.neg(ty, a);
        }
        self.ir.push(ty, PureOp::Div(a, b))
    }

    fn min(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if a == b {
            return a;
        }
        let lt = self.ir.push(PureTy::Bool, PureOp::CmpLt(a, b));
        self.ir.push(ty, PureOp::Select { cond: lt, then_val: a, else_val: b })
    }

    fn max(&mut self, ty: PureTy, a: PureValId, b: PureValId) -> PureValId using alloc: Alloc<'_> {
        if a == b {
            return a;
        }
        let gt = self.ir.push(PureTy::Bool, PureOp::CmpLt(b, a));
        self.ir.push(ty, PureOp::Select { cond: gt, then_val: a, else_val: b })
    }
}

// ============================================================================
// 1. Reverse-Mode VJP (`ReverseGrad`) — One Backward Pass with Diamond Fan-Out
// ============================================================================

/// Reverse-mode symbolic vector-Jacobian product (VJP) transform over [`PureIr`].
///
/// Transforms `f(x_0, ..., x_{n-1}) -> y` into `grad_f(x_0, ..., x_{n-1}) -> (dy/dx_0, ..., dy/dx_{n-1})`
/// in **one** backward sweep, accumulating diamond DAG fan-out paths and applying algebraic
/// simplifications (`x * 0 -> 0`, `x * 1 -> x`, `x + 0 -> x`, `x - 0 -> x`, `-(-x) -> x`, constant
/// folding).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReverseGrad {
    /// Index into `input.returns` to differentiate (defaults to `0`).
    pub output_index: usize,
}

impl ReverseGrad {
    #[inline]
    pub const fn new() -> Self {
        Self { output_index: 0 }
    }

    #[inline]
    pub const fn for_output(output_index: usize) -> Self {
        Self { output_index }
    }
}

fn accumulate_adjoint(
    builder: &mut SimpBuilder,
    adjoints: &mut [Option<PureValId>],
    ty: PureTy,
    target: PureValId,
    contrib: PureValId,
) using alloc: Alloc<'_> {
    if builder.is_zero(contrib) {
        return;
    }
    adjoints[target.index()] = match adjoints[target.index()] {
        None => Some(contrib),
        Some(prev) => Some(builder.add(ty, prev, contrib)),
    };
}

impl PureTransform for ReverseGrad {
    type Error = AutodiffError;

    fn transform(&self, input: &VerifiedPureIr<'_>) -> Result<PureIr, AutodiffError>
    using alloc: Alloc<'_> {
        let src = input.as_ir();
        let Some(&ret_id) = src.returns.get(self.output_index) else {
            return Err(AutodiffError::OutputIndexOutOfBounds {
                index: self.output_index,
                count: src.returns.len(),
            });
        };
        let out_ty = src.nodes[ret_id.index()].ty;
        if !out_ty.is_float() {
            return Err(AutodiffError::NonFloatOutput {
                output_index: self.output_index,
                actual: out_ty,
            });
        }
        for (p_idx, &p_ty) in src.params.iter().enumerate() {
            if !p_ty.is_float() {
                return Err(AutodiffError::NonFloatParam { param_index: p_idx, actual: p_ty });
            }
        }

        let mut b = LinearGuard::new(SimpBuilder::new(), |sb: SimpBuilder| sb.drop_with(alloc));
        b.ir.params.extend_from_slice(src.params.as_slice());
        b.ir.nodes.extend_from_slice(src.nodes.as_slice());

        let n = src.nodes.len();
        let mut adjoints = LinearGuard::new(
            Vec::<Option<PureValId>>::from_elem(None, n),
            |v: Vec<Option<PureValId>>| v.drop_with(alloc),
        );
        let mut param_grads = LinearGuard::new(
            Vec::<Option<PureValId>>::from_elem(None, src.params.len()),
            |v: Vec<Option<PureValId>>| v.drop_with(alloc),
        );

        let seed = b.const_float(out_ty, 1.0);
        adjoints[ret_id.index()] = Some(seed);

        for idx in (0..n).rev() {
            let Some(bar) = adjoints[idx] else { continue };
            let PureNode { ty, op } = src.nodes[idx];
            if !ty.is_float() {
                return Err(AutodiffError::UnsupportedNonFloatOp { node: idx.trunc_u32(), ty });
            }
            let py = PureValId(idx.trunc_u32());
            match op {
                PureOp::Param(p) => {
                    let p_idx = int::idx(p);
                    param_grads[p_idx] = match param_grads[p_idx] {
                        None => Some(bar),
                        Some(prev) => Some(b.add(ty, prev, bar)),
                    };
                }
                PureOp::ConstF32(_)
                | PureOp::ConstF64(_)
                | PureOp::ConstI64(_)
                | PureOp::ConstBool(_) => {}
                PureOp::Add(pa, pb) => {
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, bar);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pb, bar);
                }
                PureOp::Sub(pa, pb) => {
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, bar);
                    let neg_bar = b.neg(ty, bar);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pb, neg_bar);
                }
                PureOp::Mul(pa, pb) => {
                    let ca = b.mul(ty, bar, pb);
                    let cb = b.mul(ty, bar, pa);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pb, cb);
                }
                PureOp::Div(pa, pb) => {
                    // Numerically stable quotient pullback reusing primal `py = pa / pb`:
                    //   d/da = bar / pb,  d/db = -(bar / pb) * py  (avoids spurious pb^2 overflow).
                    let ca = b.div(ty, bar, pb);
                    let scaled = b.mul(ty, ca, py);
                    let cb = b.neg(ty, scaled);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pb, cb);
                }
                PureOp::Neg(pa) => {
                    let ca = b.neg(ty, bar);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Abs(pa) => {
                    // Right-subgradient convention at pa == 0: +1 for pa >= 0, -1 for pa < 0.
                    let zero = b.const_float(ty, 0.0);
                    let is_neg = b.ir.push(PureTy::Bool, PureOp::CmpLt(pa, zero));
                    let neg_bar = b.neg(ty, bar);
                    let ca = b.ir.push(
                        ty,
                        PureOp::Select { cond: is_neg, then_val: neg_bar, else_val: bar },
                    );
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Select { cond, then_val, else_val } => {
                    // Branchwise subgradient: routes upstream adjoint to the active arm.
                    let zero = b.const_float(ty, 0.0);
                    let ct = b.ir.push(
                        ty,
                        PureOp::Select { cond, then_val: bar, else_val: zero },
                    );
                    let ce = b.ir.push(
                        ty,
                        PureOp::Select { cond, then_val: zero, else_val: bar },
                    );
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, then_val, ct);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, else_val, ce);
                }
                PureOp::CmpLt(_, _) => {
                    return Err(AutodiffError::UnsupportedNonFloatOp { node: idx.trunc_u32(), ty });
                }
                PureOp::Exp(pa) => {
                    // d/da exp(a) = exp(a) = py
                    let ca = b.mul(ty, bar, py);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Ln(pa) => {
                    // Defined on smooth interior domain pa > 0.
                    let ca = b.div(ty, bar, pa);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Sin(pa) => {
                    let cos_a = b.ir.push(ty, PureOp::Cos(pa));
                    let ca = b.mul(ty, bar, cos_a);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Cos(pa) => {
                    let sin_a = b.ir.push(ty, PureOp::Sin(pa));
                    let prod = b.mul(ty, bar, sin_a);
                    let ca = b.neg(ty, prod);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::Sqrt(pa) => {
                    // Defined on smooth interior domain pa > 0: d/da sqrt(a) = 1 / (2 * py).
                    let two = b.const_float(ty, 2.0);
                    let denom = b.mul(ty, two, py);
                    let ca = b.div(ty, bar, denom);
                    accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, pa, ca);
                }
                PureOp::PowI { base, exp } => match exp {
                    0 => {}
                    1 => accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, base, bar),
                    2 => {
                        let two = b.const_float(ty, 2.0);
                        let two_x = b.mul(ty, two, base);
                        let ca = b.mul(ty, bar, two_x);
                        accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, base, ca);
                    }
                    other => {
                        let km1 = other.checked_sub(1).ok_or(AutodiffError::ExponentOverflow {
                            node: idx.trunc_u32(),
                            exp: other,
                        })?;
                        let k_const = b.const_float(ty, f64::from(other));
                        let pow_km1 = b.ir.push(ty, PureOp::PowI { base, exp: km1 });
                        let local = b.mul(ty, k_const, pow_km1);
                        let ca = b.mul(ty, bar, local);
                        accumulate_adjoint(&mut b, adjoints.as_mut_slice(), ty, base, ca);
                    }
                },
            }
        }

        for (p_idx, &p_ty) in src.params.iter().enumerate() {
            let grad = match param_grads[p_idx] {
                Some(g) => g,
                None => b.const_float(p_ty, 0.0),
            };
            b.ir.push_return(grad);
        }

        let sb = LinearGuard::dismiss(b);
        Ok(sb.ir)
    }
}

// ============================================================================
// 2. Forward-Mode JVP (`ForwardJvp`)
// ============================================================================

/// Forward-mode symbolic Jacobian-vector product (JVP) transform over [`PureIr`].
///
/// Transforms `f(x_0, ..., x_{n-1}) -> (y_0, ..., y_{m-1})` into
/// `jvp(x_0, ..., x_{n-1}, dx_0, ..., dx_{n-1}) -> (y_0, dy_0, ..., y_{m-1}, dy_{m-1})`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ForwardJvp;

impl ForwardJvp {
    #[inline]
    pub const fn new() -> Self {
        Self
    }
}

impl PureTransform for ForwardJvp {
    type Error = AutodiffError;

    fn transform(&self, input: &VerifiedPureIr<'_>) -> Result<PureIr, AutodiffError>
    using alloc: Alloc<'_> {
        let src = input.as_ir();
        for (p_idx, &p_ty) in src.params.iter().enumerate() {
            if !p_ty.is_float() {
                return Err(AutodiffError::NonFloatParam { param_index: p_idx, actual: p_ty });
            }
        }
        for (r_idx, &ret_id) in src.returns.iter().enumerate() {
            let r_ty = src.nodes[ret_id.index()].ty;
            if !r_ty.is_float() {
                return Err(AutodiffError::NonFloatOutput { output_index: r_idx, actual: r_ty });
            }
        }

        let n_params = u32::try_from(src.params.len())
            .ok()
            .filter(|&n| n.checked_mul(2).is_some())
            .ok_or(AutodiffError::ParamCountOverflow)?;
        let mut b = LinearGuard::new(SimpBuilder::new(), |sb: SimpBuilder| sb.drop_with(alloc));
        b.ir.params.extend_from_slice(src.params.as_slice());
        b.ir.params.extend_from_slice(src.params.as_slice());

        let mut primal = LinearGuard::new(
            Vec::<PureValId>::with_capacity(src.nodes.len()),
            |v: Vec<PureValId>| v.drop_with(alloc),
        );
        let mut tangent = LinearGuard::new(
            Vec::<Option<PureValId>>::with_capacity(src.nodes.len()),
            |v: Vec<Option<PureValId>>| v.drop_with(alloc),
        );

        for (idx, &PureNode { ty, op }) in src.nodes.iter().enumerate() {
            let (pv, tv) = match op {
                PureOp::Param(p) => {
                    let pv = b.ir.push(ty, PureOp::Param(p));
                    let tv = b.ir.push(ty, PureOp::Param(p + n_params));
                    (pv, Some(tv))
                }
                PureOp::ConstF32(bits) => {
                    let pv = b.ir.push(PureTy::F32, PureOp::ConstF32(bits));
                    let tv = b.const_float(PureTy::F32, 0.0);
                    (pv, Some(tv))
                }
                PureOp::ConstF64(bits) => {
                    let pv = b.ir.push(PureTy::F64, PureOp::ConstF64(bits));
                    let tv = b.const_float(PureTy::F64, 0.0);
                    (pv, Some(tv))
                }
                PureOp::ConstI64(v) => (b.ir.push(PureTy::I64, PureOp::ConstI64(v)), None),
                PureOp::ConstBool(v) => (b.ir.push(PureTy::Bool, PureOp::ConstBool(v)), None),
                PureOp::Add(a, c) => {
                    let pv = b.ir.push(ty, PureOp::Add(primal[a.index()], primal[c.index()]));
                    let tv = if ty.is_float() {
                        let ta = tangent[a.index()].unwrap();
                        let tc = tangent[c.index()].unwrap();
                        Some(b.add(ty, ta, tc))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Sub(a, c) => {
                    let pv = b.ir.push(ty, PureOp::Sub(primal[a.index()], primal[c.index()]));
                    let tv = if ty.is_float() {
                        let ta = tangent[a.index()].unwrap();
                        let tc = tangent[c.index()].unwrap();
                        Some(b.sub(ty, ta, tc))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Mul(a, c) => {
                    let pa = primal[a.index()];
                    let pc = primal[c.index()];
                    let pv = b.ir.push(ty, PureOp::Mul(pa, pc));
                    let tv = if ty.is_float() {
                        let ta = tangent[a.index()].unwrap();
                        let tc = tangent[c.index()].unwrap();
                        let t1 = b.mul(ty, ta, pc);
                        let t2 = b.mul(ty, pa, tc);
                        Some(b.add(ty, t1, t2))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Div(a, c) => {
                    let pa = primal[a.index()];
                    let pc = primal[c.index()];
                    let pv = b.ir.push(ty, PureOp::Div(pa, pc));
                    let tv = if ty.is_float() {
                        // Numerically stable quotient JVP: (da - (a / c) * dc) / c (avoids c^2 overflow).
                        let ta = tangent[a.index()].unwrap();
                        let tc = tangent[c.index()].unwrap();
                        let term = b.mul(ty, pv, tc);
                        let num = b.sub(ty, ta, term);
                        Some(b.div(ty, num, pc))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Neg(a) => {
                    let pv = b.ir.push(ty, PureOp::Neg(primal[a.index()]));
                    let tv = if ty.is_float() {
                        Some(b.neg(ty, tangent[a.index()].unwrap()))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Abs(a) => {
                    let pa = primal[a.index()];
                    let pv = b.ir.push(ty, PureOp::Abs(pa));
                    let tv = if ty.is_float() {
                        let ta = tangent[a.index()].unwrap();
                        let zero = b.const_float(ty, 0.0);
                        let is_neg = b.ir.push(PureTy::Bool, PureOp::CmpLt(pa, zero));
                        let neg_ta = b.neg(ty, ta);
                        Some(b.ir.push(
                            ty,
                            PureOp::Select { cond: is_neg, then_val: neg_ta, else_val: ta },
                        ))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::Select { cond, then_val, else_val } => {
                    let pcond = primal[cond.index()];
                    let pv = b.ir.push(
                        ty,
                        PureOp::Select {
                            cond: pcond,
                            then_val: primal[then_val.index()],
                            else_val: primal[else_val.index()],
                        },
                    );
                    let tv = if ty.is_float() {
                        let tt = tangent[then_val.index()].unwrap();
                        let te = tangent[else_val.index()].unwrap();
                        Some(b.ir.push(
                            ty,
                            PureOp::Select { cond: pcond, then_val: tt, else_val: te },
                        ))
                    } else {
                        None
                    };
                    (pv, tv)
                }
                PureOp::CmpLt(a, c) => {
                    let pv = b.ir.push(PureTy::Bool, PureOp::CmpLt(primal[a.index()], primal[c.index()]));
                    (pv, None)
                }
                PureOp::Exp(a) => {
                    let pa = primal[a.index()];
                    let ta = tangent[a.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::Exp(pa));
                    let tv = b.mul(ty, pv, ta);
                    (pv, Some(tv))
                }
                PureOp::Ln(a) => {
                    let pa = primal[a.index()];
                    let ta = tangent[a.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::Ln(pa));
                    let tv = b.div(ty, ta, pa);
                    (pv, Some(tv))
                }
                PureOp::Sin(a) => {
                    let pa = primal[a.index()];
                    let ta = tangent[a.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::Sin(pa));
                    let cos_a = b.ir.push(ty, PureOp::Cos(pa));
                    let tv = b.mul(ty, cos_a, ta);
                    (pv, Some(tv))
                }
                PureOp::Cos(a) => {
                    let pa = primal[a.index()];
                    let ta = tangent[a.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::Cos(pa));
                    let sin_a = b.ir.push(ty, PureOp::Sin(pa));
                    let prod = b.mul(ty, sin_a, ta);
                    let tv = b.neg(ty, prod);
                    (pv, Some(tv))
                }
                PureOp::Sqrt(a) => {
                    let pa = primal[a.index()];
                    let ta = tangent[a.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::Sqrt(pa));
                    let two = b.const_float(ty, 2.0);
                    let denom = b.mul(ty, two, pv);
                    let tv = b.div(ty, ta, denom);
                    (pv, Some(tv))
                }
                PureOp::PowI { base, exp } => {
                    let pb = primal[base.index()];
                    let tb = tangent[base.index()].unwrap();
                    let pv = b.ir.push(ty, PureOp::PowI { base: pb, exp });
                    let tv = match exp {
                        0 => b.const_float(ty, 0.0),
                        1 => tb,
                        2 => {
                            let two = b.const_float(ty, 2.0);
                            let two_x = b.mul(ty, two, pb);
                            b.mul(ty, two_x, tb)
                        }
                        other => {
                            let km1 = other.checked_sub(1).ok_or(AutodiffError::ExponentOverflow {
                                node: idx.trunc_u32(),
                                exp: other,
                            })?;
                            let k_const = b.const_float(ty, f64::from(other));
                            let pow_km1 = b.ir.push(ty, PureOp::PowI { base: pb, exp: km1 });
                            let deriv = b.mul(ty, k_const, pow_km1);
                            b.mul(ty, deriv, tb)
                        }
                    };
                    (pv, Some(tv))
                }
            };
            primal.push(pv);
            tangent.push(tv);
        }

        for &ret_id in src.returns.iter() {
            b.ir.push_return(primal[ret_id.index()]);
            b.ir.push_return(tangent[ret_id.index()].unwrap());
        }

        let sb = LinearGuard::dismiss(b);
        Ok(sb.ir)
    }
}

// ============================================================================
// 3. Interval Bounds (`IntervalBounds`) — Second Independent Library Transform
// ============================================================================

/// Sound interval-arithmetic enclosing transform over [`PureIr`], proving that the
/// `PureIr -> PureIr` transform primitive generalizes cleanly beyond automatic differentiation.
///
/// Transforms `f(x_0, ..., x_{n-1}) -> (y_0, ..., y_{m-1})` into
/// `bounds_f(x0_lo, x0_hi, ..., x{n-1}_lo, x{n-1}_hi) -> (y0_lo, y0_hi, ..., y{m-1}_lo, y{m-1}_hi)`
/// such that for every input point `x_i in [xi_lo, xi_hi]`, `f(x)_j in [yj_lo, yj_hi]`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IntervalBounds;

impl IntervalBounds {
    #[inline]
    pub const fn new() -> Self {
        Self
    }
}

fn iv_div(
    b: &mut SimpBuilder,
    ty: PureTy,
    al: PureValId,
    ah: PureValId,
    bl: PureValId,
    bh: PureValId,
) -> (PureValId, PureValId) using alloc: Alloc<'_> {
    let q1 = b.div(ty, al, bl);
    let q2 = b.div(ty, al, bh);
    let q3 = b.div(ty, ah, bl);
    let q4 = b.div(ty, ah, bh);
    let mn1 = b.min(ty, q1, q2);
    let mn2 = b.min(ty, q3, q4);
    let mx1 = b.max(ty, q1, q2);
    let mx2 = b.max(ty, q3, q4);
    let safe_lo = b.min(ty, mn1, mn2);
    let safe_hi = b.max(ty, mx1, mx2);

    // If 0 is inside [bl, bh] (neither bh < 0 nor 0 < bl), widen soundly to [-inf, +inf].
    let zero = b.const_float(ty, 0.0);
    let neg_inf = b.const_float(ty, f64::NEG_INFINITY);
    let pos_inf = b.const_float(ty, f64::INFINITY);
    let all_neg = b.ir.push(PureTy::Bool, PureOp::CmpLt(bh, zero));
    let all_pos = b.ir.push(PureTy::Bool, PureOp::CmpLt(zero, bl));
    let lo_pos = b.ir.push(ty, PureOp::Select { cond: all_pos, then_val: safe_lo, else_val: neg_inf });
    let hi_pos = b.ir.push(ty, PureOp::Select { cond: all_pos, then_val: safe_hi, else_val: pos_inf });
    let lo = b.ir.push(ty, PureOp::Select { cond: all_neg, then_val: safe_lo, else_val: lo_pos });
    let hi = b.ir.push(ty, PureOp::Select { cond: all_neg, then_val: safe_hi, else_val: hi_pos });
    (lo, hi)
}

fn iv_pow_pos(
    b: &mut SimpBuilder,
    ty: PureTy,
    al: PureValId,
    ah: PureValId,
    exp: i32,
) -> (PureValId, PureValId) using alloc: Alloc<'_> {
    if exp == 0 {
        let one = b.const_float(ty, 1.0);
        return (one, one);
    }
    if exp == 1 {
        return (al, ah);
    }
    let pl = b.ir.push(ty, PureOp::PowI { base: al, exp });
    let ph = b.ir.push(ty, PureOp::PowI { base: ah, exp });
    if exp % 2 != 0 {
        // Odd positive powers are strictly increasing on all reals.
        (pl, ph)
    } else {
        // Even positive powers attain minimum 0 when the interval straddles 0.
        let zero = b.const_float(ty, 0.0);
        let min_p = b.min(ty, pl, ph);
        let max_p = b.max(ty, pl, ph);
        let lo_neg = b.ir.push(PureTy::Bool, PureOp::CmpLt(al, zero));
        let hi_pos = b.ir.push(PureTy::Bool, PureOp::CmpLt(zero, ah));
        let inner = b.ir.push(ty, PureOp::Select { cond: hi_pos, then_val: zero, else_val: min_p });
        let lo = b.ir.push(ty, PureOp::Select { cond: lo_neg, then_val: inner, else_val: min_p });
        (lo, max_p)
    }
}

impl PureTransform for IntervalBounds {
    type Error = AutodiffError;

    fn transform(&self, input: &VerifiedPureIr<'_>) -> Result<PureIr, AutodiffError>
    using alloc: Alloc<'_> {
        let src = input.as_ir();
        for (p_idx, &p_ty) in src.params.iter().enumerate() {
            if !p_ty.is_float() {
                return Err(AutodiffError::NonFloatParam { param_index: p_idx, actual: p_ty });
            }
        }
        for (r_idx, &ret_id) in src.returns.iter().enumerate() {
            let r_ty = src.nodes[ret_id.index()].ty;
            if !r_ty.is_float() {
                return Err(AutodiffError::NonFloatOutput { output_index: r_idx, actual: r_ty });
            }
        }

        if u32::try_from(src.params.len()).ok().and_then(|n| n.checked_mul(2)).is_none() {
            return Err(AutodiffError::ParamCountOverflow);
        }

        let mut b = LinearGuard::new(SimpBuilder::new(), |sb: SimpBuilder| sb.drop_with(alloc));
        for &p_ty in src.params.iter() {
            b.ir.params.push(p_ty);
            b.ir.params.push(p_ty);
        }

        let mut lo_map = LinearGuard::new(
            Vec::<Option<PureValId>>::with_capacity(src.nodes.len()),
            |v: Vec<Option<PureValId>>| v.drop_with(alloc),
        );
        let mut hi_map = LinearGuard::new(
            Vec::<Option<PureValId>>::with_capacity(src.nodes.len()),
            |v: Vec<Option<PureValId>>| v.drop_with(alloc),
        );

        for (idx, &PureNode { ty, op }) in src.nodes.iter().enumerate() {
            let pair = if !ty.is_float() {
                // Non-float nodes (e.g. `I64` or `Bool` predicates feeding `Select`) are skipped
                // cleanly because `Select` takes the conservative interval hull of its float arms.
                None
            } else {
                match op {
                    PureOp::Param(p) => {
                        let raw_a = b.ir.push(ty, PureOp::Param(2 * p));
                        let raw_b = b.ir.push(ty, PureOp::Param(2 * p + 1));
                        let lo = b.min(ty, raw_a, raw_b);
                        let hi = b.max(ty, raw_a, raw_b);
                        Some((lo, hi))
                    }
                    PureOp::ConstF32(bits) => {
                        let c = b.ir.push(PureTy::F32, PureOp::ConstF32(bits));
                        Some((c, c))
                    }
                    PureOp::ConstF64(bits) => {
                        let c = b.ir.push(PureTy::F64, PureOp::ConstF64(bits));
                        Some((c, c))
                    }
                    PureOp::ConstI64(_) | PureOp::ConstBool(_) | PureOp::CmpLt(_, _) => None,
                    PureOp::Add(a, c) => {
                        let lo = b.add(ty, lo_map[a.index()].unwrap(), lo_map[c.index()].unwrap());
                        let hi = b.add(ty, hi_map[a.index()].unwrap(), hi_map[c.index()].unwrap());
                        Some((lo, hi))
                    }
                    PureOp::Sub(a, c) => {
                        let lo = b.sub(ty, lo_map[a.index()].unwrap(), hi_map[c.index()].unwrap());
                        let hi = b.sub(ty, hi_map[a.index()].unwrap(), lo_map[c.index()].unwrap());
                        Some((lo, hi))
                    }
                    PureOp::Mul(a, c) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let (cl, ch) = (lo_map[c.index()].unwrap(), hi_map[c.index()].unwrap());
                        let p1 = b.mul(ty, al, cl);
                        let p2 = b.mul(ty, al, ch);
                        let p3 = b.mul(ty, ah, cl);
                        let p4 = b.mul(ty, ah, ch);
                        let mn1 = b.min(ty, p1, p2);
                        let mn2 = b.min(ty, p3, p4);
                        let mx1 = b.max(ty, p1, p2);
                        let mx2 = b.max(ty, p3, p4);
                        Some((b.min(ty, mn1, mn2), b.max(ty, mx1, mx2)))
                    }
                    PureOp::Div(a, c) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let (cl, ch) = (lo_map[c.index()].unwrap(), hi_map[c.index()].unwrap());
                        Some(iv_div(&mut b, ty, al, ah, cl, ch))
                    }
                    PureOp::Neg(a) => {
                        let lo = b.neg(ty, hi_map[a.index()].unwrap());
                        let hi = b.neg(ty, lo_map[a.index()].unwrap());
                        Some((lo, hi))
                    }
                    PureOp::Abs(a) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let abs_l = b.ir.push(ty, PureOp::Abs(al));
                        let abs_h = b.ir.push(ty, PureOp::Abs(ah));
                        let hi = b.max(ty, abs_l, abs_h);
                        let min_abs = b.min(ty, abs_l, abs_h);
                        let zero = b.const_float(ty, 0.0);
                        let lo_neg = b.ir.push(PureTy::Bool, PureOp::CmpLt(al, zero));
                        let hi_pos = b.ir.push(PureTy::Bool, PureOp::CmpLt(zero, ah));
                        let inner = b.ir.push(
                            ty,
                            PureOp::Select { cond: hi_pos, then_val: zero, else_val: min_abs },
                        );
                        let lo = b.ir.push(
                            ty,
                            PureOp::Select { cond: lo_neg, then_val: inner, else_val: min_abs },
                        );
                        Some((lo, hi))
                    }
                    PureOp::Select { cond: _, then_val, else_val } => {
                        let lo = b.min(
                            ty,
                            lo_map[then_val.index()].unwrap(),
                            lo_map[else_val.index()].unwrap(),
                        );
                        let hi = b.max(
                            ty,
                            hi_map[then_val.index()].unwrap(),
                            hi_map[else_val.index()].unwrap(),
                        );
                        Some((lo, hi))
                    }
                    PureOp::Exp(a) => {
                        let lo = b.ir.push(ty, PureOp::Exp(lo_map[a.index()].unwrap()));
                        let hi = b.ir.push(ty, PureOp::Exp(hi_map[a.index()].unwrap()));
                        Some((lo, hi))
                    }
                    PureOp::Ln(a) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let zero = b.const_float(ty, 0.0);
                        let neg_inf = b.const_float(ty, f64::NEG_INFINITY);
                        let al_pos = b.ir.push(PureTy::Bool, PureOp::CmpLt(zero, al));
                        let ln_l = b.ir.push(ty, PureOp::Ln(al));
                        let lo = b.ir.push(
                            ty,
                            PureOp::Select { cond: al_pos, then_val: ln_l, else_val: neg_inf },
                        );
                        let hi = b.ir.push(ty, PureOp::Ln(ah));
                        Some((lo, hi))
                    }
                    PureOp::Sqrt(a) => {
                        let zero = b.const_float(ty, 0.0);
                        let cl = b.max(ty, lo_map[a.index()].unwrap(), zero);
                        let ch = b.max(ty, hi_map[a.index()].unwrap(), zero);
                        let lo = b.ir.push(ty, PureOp::Sqrt(cl));
                        let hi = b.ir.push(ty, PureOp::Sqrt(ch));
                        Some((lo, hi))
                    }
                    PureOp::Sin(a) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let is_wide = b.ir.push(PureTy::Bool, PureOp::CmpLt(al, ah));
                        let pt = b.ir.push(ty, PureOp::Sin(al));
                        let neg_one = b.const_float(ty, -1.0);
                        let pos_one = b.const_float(ty, 1.0);
                        let lo = b.ir.push(
                            ty,
                            PureOp::Select { cond: is_wide, then_val: neg_one, else_val: pt },
                        );
                        let hi = b.ir.push(
                            ty,
                            PureOp::Select { cond: is_wide, then_val: pos_one, else_val: pt },
                        );
                        Some((lo, hi))
                    }
                    PureOp::Cos(a) => {
                        let (al, ah) = (lo_map[a.index()].unwrap(), hi_map[a.index()].unwrap());
                        let is_wide = b.ir.push(PureTy::Bool, PureOp::CmpLt(al, ah));
                        let pt = b.ir.push(ty, PureOp::Cos(al));
                        let neg_one = b.const_float(ty, -1.0);
                        let pos_one = b.const_float(ty, 1.0);
                        let lo = b.ir.push(
                            ty,
                            PureOp::Select { cond: is_wide, then_val: neg_one, else_val: pt },
                        );
                        let hi = b.ir.push(
                            ty,
                            PureOp::Select { cond: is_wide, then_val: pos_one, else_val: pt },
                        );
                        Some((lo, hi))
                    }
                    PureOp::PowI { base, exp } => {
                        let (al, ah) =
                            (lo_map[base.index()].unwrap(), hi_map[base.index()].unwrap());
                        if exp >= 0 {
                            Some(iv_pow_pos(&mut b, ty, al, ah, exp))
                        } else {
                            // Reciprocate the base interval first, matching `powi_f64`'s
                            // evaluation order and preventing spurious overflow of `x^|k|`.
                            let pos_exp = exp.checked_neg().ok_or(
                                AutodiffError::ExponentOverflow { node: idx.trunc_u32(), exp },
                            )?;
                            let one = b.const_float(ty, 1.0);
                            let (inv_l, inv_h) = iv_div(&mut b, ty, one, one, al, ah);
                            Some(iv_pow_pos(&mut b, ty, inv_l, inv_h, pos_exp))
                        }
                    }
                }
            };
            lo_map.push(pair.map(|(l, _)| l));
            hi_map.push(pair.map(|(_, h)| h));
        }

        for &ret_id in src.returns.iter() {
            b.ir.push_return(lo_map[ret_id.index()].unwrap());
            b.ir.push_return(hi_map[ret_id.index()].unwrap());
        }

        let sb = LinearGuard::dismiss(b);
        Ok(sb.ir)
    }
}

// ============================================================================
// Deterministic `#![no_std]` Reference Evaluator (Powered by `blaze_math`)
// ============================================================================

/// Runtime scalar value for [`eval_pure_ir`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PureVal {
    F32(f32),
    F64(f64),
    I64(i64),
    Bool(bool),
}

impl PureVal {
    #[inline]
    pub const fn ty(self) -> PureTy {
        match self {
            Self::F32(_) => PureTy::F32,
            Self::F64(_) => PureTy::F64,
            Self::I64(_) => PureTy::I64,
            Self::Bool(_) => PureTy::Bool,
        }
    }

    #[inline]
    pub fn as_f64(self) -> Option<f64> {
        match self {
            Self::F64(v) => Some(v),
            Self::F32(_) | Self::I64(_) | Self::Bool(_) => None,
        }
    }
}

/// Typed evaluation error returned by [`eval_pure_ir`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PureEvalError {
    ArgCountMismatch { expected: usize, actual: usize },
    ArgTypeMismatch { index: usize, expected: PureTy, actual: PureTy },
    IntDivideByZero { node: u32 },
}

impl fmt::Display for PureEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ArgCountMismatch { expected, actual } => {
                write!(f, "pure eval: expected {expected} args, got {actual}")
            }
            Self::ArgTypeMismatch { index, expected, actual } => {
                write!(f, "pure eval: arg[{index}] expected {expected:?}, got {actual:?}")
            }
            Self::IntDivideByZero { node } => {
                write!(f, "pure eval: integer division by zero at node {node}")
            }
        }
    }
}

impl core::error::Error for PureEvalError {}

fn powi_f64(base: f64, exp: i32) -> f64 {
    let mut n = i64::from(exp);
    let mut b = if n < 0 {
        n = -n;
        1.0 / base
    } else {
        base
    };
    let mut acc = 1.0;
    while n > 0 {
        if (n & 1) != 0 {
            acc *= b;
        }
        b *= b;
        n >>= 1;
    }
    acc
}

/// Deterministically evaluates a [`VerifiedPureIr`] on `args` using `blaze_math`'s
/// bit-identical `#![no_std]` transcendentals.
pub fn eval_pure_ir(
    verified: &VerifiedPureIr<'_>,
    args: &[PureVal],
) -> Result<Vec<PureVal>, PureEvalError> using alloc: Alloc<'_> {
    let ir = verified.as_ir();
    if args.len() != ir.params.len() {
        return Err(PureEvalError::ArgCountMismatch {
            expected: ir.params.len(),
            actual: args.len(),
        });
    }
    for (index, (&expected, &arg)) in ir.params.iter().zip(args.iter()).enumerate() {
        let actual = arg.ty();
        if actual != expected {
            return Err(PureEvalError::ArgTypeMismatch { index, expected, actual });
        }
    }

    // Mark nodes reachable from `ir.returns` so dead integer divisions cannot fault evaluation.
    let mut live = LinearGuard::new(
        Vec::<bool>::from_elem(false, ir.nodes.len()),
        |v: Vec<bool>| v.drop_with(alloc),
    );
    for &ret_id in ir.returns.iter() {
        live[ret_id.index()] = true;
    }
    for idx in (0..ir.nodes.len()).rev() {
        if !live[idx] {
            continue;
        }
        match ir.nodes[idx].op {
            PureOp::Param(_)
            | PureOp::ConstF32(_)
            | PureOp::ConstF64(_)
            | PureOp::ConstI64(_)
            | PureOp::ConstBool(_) => {}
            PureOp::Add(a, b)
            | PureOp::Sub(a, b)
            | PureOp::Mul(a, b)
            | PureOp::Div(a, b)
            | PureOp::CmpLt(a, b) => {
                live[a.index()] = true;
                live[b.index()] = true;
            }
            PureOp::Neg(a)
            | PureOp::Abs(a)
            | PureOp::Exp(a)
            | PureOp::Ln(a)
            | PureOp::Sin(a)
            | PureOp::Cos(a)
            | PureOp::Sqrt(a)
            | PureOp::PowI { base: a, exp: _ } => {
                live[a.index()] = true;
            }
            PureOp::Select { cond, then_val, else_val } => {
                live[cond.index()] = true;
                live[then_val.index()] = true;
                live[else_val.index()] = true;
            }
        }
    }

    let mut vals = LinearGuard::new(
        Vec::<PureVal>::with_capacity(ir.nodes.len()),
        |v: Vec<PureVal>| v.drop_with(alloc),
    );

    for (idx, &PureNode { ty: _, op }) in ir.nodes.iter().enumerate() {
        if !live[idx] {
            vals.push(PureVal::Bool(false));
            continue;
        }
        let v = match op {
            PureOp::Param(p) => args[int::idx(p)],
            PureOp::ConstF32(bits) => PureVal::F32(f32::from_bits(bits)),
            PureOp::ConstF64(bits) => PureVal::F64(f64::from_bits(bits)),
            PureOp::ConstI64(n) => PureVal::I64(n),
            PureOp::ConstBool(b) => PureVal::Bool(b),
            PureOp::Add(a, b) => match (vals[a.index()], vals[b.index()]) {
                (PureVal::F32(x), PureVal::F32(y)) => PureVal::F32(x + y),
                (PureVal::F64(x), PureVal::F64(y)) => PureVal::F64(x + y),
                (PureVal::I64(x), PureVal::I64(y)) => PureVal::I64(x.wrapping_add(y)),
                (PureVal::F32(_), PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::F64(_), PureVal::F32(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::I64(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::Bool(_))
                | (PureVal::Bool(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_)) => {
                    unreachable!("verified Add operands")
                }
            },
            PureOp::Sub(a, b) => match (vals[a.index()], vals[b.index()]) {
                (PureVal::F32(x), PureVal::F32(y)) => PureVal::F32(x - y),
                (PureVal::F64(x), PureVal::F64(y)) => PureVal::F64(x - y),
                (PureVal::I64(x), PureVal::I64(y)) => PureVal::I64(x.wrapping_sub(y)),
                (PureVal::F32(_), PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::F64(_), PureVal::F32(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::I64(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::Bool(_))
                | (PureVal::Bool(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_)) => {
                    unreachable!("verified Sub operands")
                }
            },
            PureOp::Mul(a, b) => match (vals[a.index()], vals[b.index()]) {
                (PureVal::F32(x), PureVal::F32(y)) => PureVal::F32(x * y),
                (PureVal::F64(x), PureVal::F64(y)) => PureVal::F64(x * y),
                (PureVal::I64(x), PureVal::I64(y)) => PureVal::I64(x.wrapping_mul(y)),
                (PureVal::F32(_), PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::F64(_), PureVal::F32(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::I64(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::Bool(_))
                | (PureVal::Bool(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_)) => {
                    unreachable!("verified Mul operands")
                }
            },
            PureOp::Div(a, b) => match (vals[a.index()], vals[b.index()]) {
                (PureVal::F32(x), PureVal::F32(y)) => PureVal::F32(x / y),
                (PureVal::F64(x), PureVal::F64(y)) => PureVal::F64(x / y),
                (PureVal::I64(x), PureVal::I64(y)) => {
                    if y == 0 {
                        return Err(PureEvalError::IntDivideByZero { node: idx.trunc_u32() });
                    }
                    PureVal::I64(x.wrapping_div(y))
                }
                (PureVal::F32(_), PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::F64(_), PureVal::F32(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::I64(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::Bool(_))
                | (PureVal::Bool(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_)) => {
                    unreachable!("verified Div operands")
                }
            },
            PureOp::Neg(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(-x),
                PureVal::F64(x) => PureVal::F64(-x),
                PureVal::I64(x) => PureVal::I64(x.wrapping_neg()),
                PureVal::Bool(_) => unreachable!("verified Neg operand"),
            },
            PureOp::Abs(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::absf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::abs(x)),
                PureVal::I64(x) => PureVal::I64(x.wrapping_abs()),
                PureVal::Bool(_) => unreachable!("verified Abs operand"),
            },
            PureOp::Select { cond, then_val, else_val } => match vals[cond.index()] {
                PureVal::Bool(c) => {
                    if c {
                        vals[then_val.index()]
                    } else {
                        vals[else_val.index()]
                    }
                }
                PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) => {
                    unreachable!("verified Select cond")
                }
            },
            PureOp::CmpLt(a, b) => match (vals[a.index()], vals[b.index()]) {
                (PureVal::F32(x), PureVal::F32(y)) => PureVal::Bool(x < y),
                (PureVal::F64(x), PureVal::F64(y)) => PureVal::Bool(x < y),
                (PureVal::I64(x), PureVal::I64(y)) => PureVal::Bool(x < y),
                (PureVal::F32(_), PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::F64(_), PureVal::F32(_) | PureVal::I64(_) | PureVal::Bool(_))
                | (PureVal::I64(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::Bool(_))
                | (PureVal::Bool(_), PureVal::F32(_) | PureVal::F64(_) | PureVal::I64(_) | PureVal::Bool(_)) => {
                    unreachable!("verified CmpLt operands")
                }
            },
            PureOp::Exp(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::expf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::exp(x)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified Exp operand"),
            },
            PureOp::Ln(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::lnf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::ln(x)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified Ln operand"),
            },
            PureOp::Sin(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::sinf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::sin(x)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified Sin operand"),
            },
            PureOp::Cos(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::cosf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::cos(x)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified Cos operand"),
            },
            PureOp::Sqrt(a) => match vals[a.index()] {
                PureVal::F32(x) => PureVal::F32(blaze_math::sqrtf(x)),
                PureVal::F64(x) => PureVal::F64(blaze_math::sqrt(x)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified Sqrt operand"),
            },
            PureOp::PowI { base, exp } => match vals[base.index()] {
                PureVal::F32(x) => PureVal::F32(powi_f64(f64::from(x), exp) as f32),
                PureVal::F64(x) => PureVal::F64(powi_f64(x, exp)),
                PureVal::I64(_) | PureVal::Bool(_) => unreachable!("verified PowI operand"),
            },
        };
        vals.push(v);
    }

    let mut out = LinearGuard::new(
        Vec::<PureVal>::with_capacity(ir.returns.len()),
        |v: Vec<PureVal>| v.drop_with(alloc),
    );
    for &ret_id in ir.returns.iter() {
        out.push(vals[ret_id.index()]);
    }
    Ok(LinearGuard::dismiss(out))
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;
    use blaze_own::testing::heap;
    use blaze_own::{Alloc, DropWith, LinearGuard};

    use super::{
        ForwardJvp, IntervalBounds, PureIr, PureIrError, PureIrWireError, PureNode, PureOp,
        PureTransform, PureTy, PureVal, PureValId, ReverseGrad, TransformError,
        apply_pure_transform, decode_pure_ir_v1, encode_pure_ir_v1, eval_pure_ir, verify_pure_ir,
    };

    fn build_diamond_dag() -> PureIr using alloc: Alloc<'_> {
        // f(x, y) = (x * y + sin(x)) * (x + y)
        let mut ir = PureIr::new();
        let x = ir.add_param(PureTy::F64);
        let y = ir.add_param(PureTy::F64);
        let xy = ir.push(PureTy::F64, PureOp::Mul(x, y));
        let sx = ir.push(PureTy::F64, PureOp::Sin(x));
        let lhs = ir.push(PureTy::F64, PureOp::Add(xy, sx));
        let rhs = ir.push(PureTy::F64, PureOp::Add(x, y));
        let res = ir.push(PureTy::F64, PureOp::Mul(lhs, rhs));
        ir.set_returns(&[res]);
        ir
    }

    #[test]
    fn diamond_dag_reverse_grad_and_forward_jvp_agree_to_1e_12() {
        let alloc = heap().alloc();
        let f = LinearGuard::new(with alloc = alloc { build_diamond_dag() }, |ir: PureIr| {
            ir.drop_with(alloc);
        });
        let vf = verify_pure_ir(&f).expect("valid diamond DAG");

        let grad = LinearGuard::new(
            with alloc = alloc { apply_pure_transform(&vf, &ReverseGrad::new()).expect("VJP") },
            |g| g.drop_with(alloc),
        );
        let jvp = LinearGuard::new(
            with alloc = alloc { apply_pure_transform(&vf, &ForwardJvp::new()).expect("JVP") },
            |j| j.drop_with(alloc),
        );

        // Algebraic simplification check: ReverseGrad must not emit redundant `1.0 * x` ops for
        // the unit seed cotangent; total nodes on this 7-node DAG should stay compact (<= 16).
        assert!(
            grad.as_ir().nodes.len() <= 16,
            "expected algebraically simplified VJP graph, got {} nodes",
            grad.as_ir().nodes.len()
        );

        let points = [
            (1.25_f64, -0.75_f64, 0.6_f64, -0.8_f64),
            (-2.1_f64, 3.4_f64, 1.0_f64, 0.5_f64),
            (0.0_f64, 2.5_f64, -1.3_f64, 2.2_f64),
            (4.7_f64, 1.1_f64, 0.25_f64, 0.75_f64),
        ];

        for (x, y, vx, vy) in points {
            let exact_f = (x * y + blaze_math::sin(x)) * (x + y);
            let exact_dx = (y + blaze_math::cos(x)) * (x + y) + (x * y + blaze_math::sin(x));
            let exact_dy = x * (x + y) + (x * y + blaze_math::sin(x));

            let g_out = LinearGuard::new(
                with alloc = alloc {
                    eval_pure_ir(&grad.verified(), &[PureVal::F64(x), PureVal::F64(y)])
                        .expect("eval grad")
                },
                |v: Vec<PureVal>| v.drop_with(alloc),
            );
            let dx = g_out[0].as_f64().unwrap();
            let dy = g_out[1].as_f64().unwrap();
            assert!((dx - exact_dx).abs() < 1e-12, "dx mismatch: {dx} vs {exact_dx}");
            assert!((dy - exact_dy).abs() < 1e-12, "dy mismatch: {dy} vs {exact_dy}");

            let j_out = LinearGuard::new(
                with alloc = alloc {
                    eval_pure_ir(
                        &jvp.verified(),
                        &[PureVal::F64(x), PureVal::F64(y), PureVal::F64(vx), PureVal::F64(vy)],
                    )
                    .expect("eval jvp")
                },
                |v: Vec<PureVal>| v.drop_with(alloc),
            );
            let primal = j_out[0].as_f64().unwrap();
            let df = j_out[1].as_f64().unwrap();
            let dot = dx * vx + dy * vy;
            assert!((primal - exact_f).abs() < 1e-12, "primal mismatch: {primal} vs {exact_f}");
            assert!((df - dot).abs() < 1e-12, "JVP vs VJP dot mismatch: {df} vs {dot}");
        }
    }

    #[test]
    fn higher_order_reverse_over_reverse_second_derivative() {
        let alloc = heap().alloc();
        // f(x) = x^3 + sin(x) => f'(x) = 3x^2 + cos(x) => f''(x) = 6x - sin(x)
        let f = LinearGuard::new(
            with alloc = alloc {
                let mut ir = PureIr::new();
                let x = ir.add_param(PureTy::F64);
                let x3 = ir.push(PureTy::F64, PureOp::PowI { base: x, exp: 3 });
                let sx = ir.push(PureTy::F64, PureOp::Sin(x));
                let res = ir.push(PureTy::F64, PureOp::Add(x3, sx));
                ir.set_returns(&[res]);
                ir
            },
            |ir: PureIr| ir.drop_with(alloc),
        );
        let vf = verify_pure_ir(&f).expect("valid f");
        let df = LinearGuard::new(
            with alloc = alloc { apply_pure_transform(&vf, &ReverseGrad::new()).expect("f'") },
            |g| g.drop_with(alloc),
        );
        let d2f = LinearGuard::new(
            with alloc = alloc {
                apply_pure_transform(&df.verified(), &ReverseGrad::new()).expect("f''")
            },
            |g| g.drop_with(alloc),
        );

        for x in [-1.7_f64, 0.0, 0.9, 2.3] {
            let out = LinearGuard::new(
                with alloc = alloc {
                    eval_pure_ir(&d2f.verified(), &[PureVal::F64(x)]).expect("eval f''")
                },
                |v: Vec<PureVal>| v.drop_with(alloc),
            );
            let got = out[0].as_f64().unwrap();
            let exact = 6.0 * x - blaze_math::sin(x);
            assert!((got - exact).abs() < 1e-12, "f''({x}) = {got}, exact {exact}");
        }
    }

    #[test]
    fn interval_bounds_encloses_quadratic_and_zero_crossings() {
        let alloc = heap().alloc();

        // g(x) = x^2 - 2x + 3 on [1, 3]
        let g = LinearGuard::new(
            with alloc = alloc {
                let mut ir = PureIr::new();
                let x = ir.add_param(PureTy::F64);
                let x2 = ir.push(PureTy::F64, PureOp::PowI { base: x, exp: 2 });
                let two = ir.const_f64(2.0);
                let two_x = ir.push(PureTy::F64, PureOp::Mul(two, x));
                let diff = ir.push(PureTy::F64, PureOp::Sub(x2, two_x));
                let three = ir.const_f64(3.0);
                let res = ir.push(PureTy::F64, PureOp::Add(diff, three));
                ir.set_returns(&[res]);
                ir
            },
            |ir: PureIr| ir.drop_with(alloc),
        );
        let vg = verify_pure_ir(&g).expect("valid g");
        let iv = LinearGuard::new(
            with alloc = alloc { apply_pure_transform(&vg, &IntervalBounds::new()).expect("iv") },
            |v| v.drop_with(alloc),
        );

        let bounds = LinearGuard::new(
            with alloc = alloc {
                eval_pure_ir(&iv.verified(), &[PureVal::F64(1.0), PureVal::F64(3.0)])
                    .expect("eval iv")
            },
            |v: Vec<PureVal>| v.drop_with(alloc),
        );
        let lo = bounds[0].as_f64().unwrap();
        let hi = bounds[1].as_f64().unwrap();
        assert!(lo <= hi, "inverted interval [{lo}, {hi}]");

        for i in 0..=200 {
            let x = 1.0 + 2.0 * f64::from(i) / 200.0;
            let val = x * x - 2.0 * x + 3.0;
            assert!(lo <= val && val <= hi, "g({x}) = {val} escaped [{lo}, {hi}]");
        }

        // Zero-crossing even power: x^2 on [-2, 3] must include 0.0 -> [0.0, 9.0].
        let sq = LinearGuard::new(
            with alloc = alloc {
                let mut ir = PureIr::new();
                let x = ir.add_param(PureTy::F64);
                let x2 = ir.push(PureTy::F64, PureOp::PowI { base: x, exp: 2 });
                ir.set_returns(&[x2]);
                ir
            },
            |ir: PureIr| ir.drop_with(alloc),
        );
        let vsq = verify_pure_ir(&sq).expect("valid sq");
        let iv_sq = LinearGuard::new(
            with alloc = alloc { apply_pure_transform(&vsq, &IntervalBounds::new()).expect("iv sq") },
            |v| v.drop_with(alloc),
        );
        let sq_bounds = LinearGuard::new(
            with alloc = alloc {
                eval_pure_ir(&iv_sq.verified(), &[PureVal::F64(-2.0), PureVal::F64(3.0)])
                    .expect("eval sq bounds")
            },
            |v: Vec<PureVal>| v.drop_with(alloc),
        );
        assert_eq!(sq_bounds[0].as_f64().unwrap(), 0.0);
        assert_eq!(sq_bounds[1].as_f64().unwrap(), 9.0);
    }

    #[test]
    fn planted_buggy_transform_and_wire_corruption_rejected() {
        let alloc = heap().alloc();
        let f = LinearGuard::new(with alloc = alloc { build_diamond_dag() }, |ir: PureIr| {
            ir.drop_with(alloc);
        });
        let vf = verify_pure_ir(&f).expect("valid diamond DAG");

        // Planted buggy transform: forward SSA ref.
        struct BuggyTransform;
        impl PureTransform for BuggyTransform {
            type Error = ();
            fn transform(&self, _input: &super::VerifiedPureIr<'_>) -> Result<PureIr, ()>
            using alloc: Alloc<'_> {
                let mut ir = PureIr::new();
                ir.params.push(PureTy::F64);
                ir.nodes.push(PureNode { ty: PureTy::F64, op: PureOp::Sin(PureValId(1)) });
                ir.nodes.push(PureNode { ty: PureTy::F64, op: PureOp::Param(0) });
                ir.set_returns(&[PureValId(0)]);
                Ok(ir)
            }
        }
        let err = with alloc = alloc {
            apply_pure_transform(&vf, &BuggyTransform).unwrap_err()
        };
        assert_eq!(err, TransformError::Verify(PureIrError::OutOfOrderRef { node: 0, target: 1 }));

        // Wire round-trip + bad magic rejection.
        let wire = LinearGuard::new(
            with alloc = alloc { encode_pure_ir_v1(&vf) },
            |w: Vec<u8>| w.drop_with(alloc),
        );
        let decoded = LinearGuard::new(
            with alloc = alloc { decode_pure_ir_v1(wire.as_slice()).expect("decode") },
            |d| d.drop_with(alloc),
        );
        assert_eq!(decoded.as_ir(), &*f);

        let mut bad = LinearGuard::new(
            with alloc = alloc { wire.clone_in() },
            |w: Vec<u8>| w.drop_with(alloc),
        );
        bad[0] = b'!';
        let werr = with alloc = alloc { decode_pure_ir_v1(bad.as_slice()).unwrap_err() };
        assert_eq!(werr, PureIrWireError::BadMagic);
    }
}
