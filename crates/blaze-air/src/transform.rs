//! First-class whole-function pure SSA IR transforms (`PureIr -> PureIr`), verifier,
//! canonical `BZPI01` interchange codec, and lossless Stage B AIR/LIR bridge.
//!
//! Decouples user-level library transforms (such as `bstd::autodiff::{ReverseGrad, ForwardJvp,
//! IntervalBounds}`) from internal compiler `AIR` / `LIR` churn behind a minimal, versioned,
//! verified pure SSA view (`PURE_IR_VERSION = 1`). Every transform output is verified by
//! [`verify_pure_ir`] BEFORE any lowering to Stage B LIR or codegen.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_lir::builder::{Builder, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, RefKind, SigId};
use blaze_lir::{
    BuildError, Flags, FloatCond, IntCond, Op, Ty, Value, VerifiedFunc, VerifyError, View,
    verify_in,
};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::opt::{CalleeInfo, CalleeProvider, const_float_of, const_int_of};

/// Stable schema version of [`PureIr`].
pub const PURE_IR_VERSION: u32 = 1;

/// Canonical 6-byte magic header for the versioned `PureIrV1` binary interchange format
/// shared between `blaze-air::transform` and `bstd::autodiff`.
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
        self.0 as usize
    }
}

/// Orthogonal pure SSA operations in `PureIrV1` (zero side effects, zero mutation, zero I/O).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureOp {
    /// Function parameter reference (`0..params.len()`).
    Param(u32),
    /// IEEE-754 `f32` constant stored as raw bits.
    ConstF32(u32),
    /// IEEE-754 `f64` constant stored as raw bits.
    ConstF64(u64),
    /// Signed 64-bit integer constant.
    ConstI64(i64),
    /// Boolean constant.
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
///
/// Stores zero allocator bytes (`blaze_own::cap::Vec`); tear down via [`DropWith<Alloc<'_>>`].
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
    /// Creates an empty version-1 pure SSA graph with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            version: PURE_IR_VERSION,
            params: Vec::new(),
            nodes: Vec::new(),
            returns: Vec::new(),
        }
    }

    /// Declares a function parameter of type `ty` and emits its corresponding `PureOp::Param`
    /// SSA node, returning the node's [`PureValId`].
    pub fn add_param(&mut self, ty: PureTy) -> PureValId using alloc: Alloc<'_> {
        assert!(self.nodes.len() < u32::MAX as usize, "PureIr node count overflow");
        assert!(self.params.len() < u32::MAX as usize, "PureIr parameter count overflow");
        let param_idx = self.params.len() as u32;
        self.params.push(ty);
        self.push(ty, PureOp::Param(param_idx))
    }

    /// Appends one typed pure SSA node and returns its [`PureValId`].
    #[inline]
    pub fn push(&mut self, ty: PureTy, op: PureOp) -> PureValId using alloc: Alloc<'_> {
        assert!(self.nodes.len() < u32::MAX as usize, "PureIr node count overflow");
        let id = self.nodes.len() as u32;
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

    /// Replaces the graph's return list with `returns`.
    pub fn set_returns(&mut self, returns: &[PureValId]) using alloc: Alloc<'_> {
        self.returns.clear();
        self.returns.extend_from_slice(returns);
    }

    /// Appends one return value to the graph's return list.
    #[inline]
    pub fn push_return(&mut self, value: PureValId) using alloc: Alloc<'_> {
        self.returns.push(value);
    }

    /// Deep-clones this graph into the active `using alloc: Alloc<'_>`.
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
            Self::NodeCountOverflow => f.write_str("pure ir: node count exceeds u32::MAX"),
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

/// Owned, verified [`PureIr`] carrying its proof by construction (returned by
/// [`apply_pure_transform`], [`air_stage_b_to_pure_ir`], and [`decode_pure_ir_v1`]).
#[derive(Debug, PartialEq, Eq)]
pub struct OwnedVerifiedPureIr {
    ir: PureIr,
}

impl OwnedVerifiedPureIr {
    /// Borrows the zero-cost verification proof token.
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
    let node = node_idx as u32;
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

/// Verifies a [`PureIr`] graph in O(N) time and O(1) space, rejecting wrong versions,
/// empty returns, out-of-order SSA refs, cycles/self-refs, type mismatches, and invalid
/// return indices BEFORE any lowering or codegen.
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
    if ir.nodes.len() > u32::MAX as usize {
        return Err(PureIrError::NodeCountOverflow);
    }

    let nodes = ir.nodes.as_slice();
    let params = ir.params.as_slice();

    for (idx, &PureNode { ty, op }) in nodes.iter().enumerate() {
        let node = idx as u32;
        match op {
            PureOp::Param(p) => {
                let Some(&param_ty) = params.get(p as usize) else {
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
        if (target as usize) >= nodes.len() {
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
/// [`verify_pure_ir`], rejecting buggy transforms before any Stage B lowering or codegen.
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
// Canonical `BZPI01` Binary Interchange Codec (Shared with `bstd::autodiff`)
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

/// Hard decode caps preventing OOM from untrusted wire payloads.
const WIRE_MAX_PARAMS: u32 = 4096;
const WIRE_MAX_NODES: u32 = 1_000_000;
const WIRE_MAX_RETURNS: u32 = 4096;

/// Encodes a verified [`PureIr`] into the deterministic `BZPI01` little-endian wire format.
pub fn encode_pure_ir_v1(verified: &VerifiedPureIr<'_>) -> Vec<u8> using alloc: Alloc<'_> {
    let ir = verified.as_ir();
    let est = 6 + 4 + 12 + ir.params.len() + ir.nodes.len() * 14 + ir.returns.len() * 4;
    let mut out = Vec::with_capacity(est);
    out.extend_from_slice(&PURE_IR_WIRE_MAGIC);
    out.extend_from_slice(&ir.version.to_le_bytes());
    out.extend_from_slice(&(ir.params.len() as u32).to_le_bytes());
    out.extend_from_slice(&(ir.nodes.len() as u32).to_le_bytes());
    out.extend_from_slice(&(ir.returns.len() as u32).to_le_bytes());
    for &ty in ir.params.iter() {
        out.push(ty as u8);
    }
    for &PureNode { ty, op } in ir.nodes.iter() {
        out.push(ty as u8);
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

struct WireReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    #[inline]
    fn take<const N: usize>(&mut self) -> Result<[u8; N], PureIrWireError> {
        let end = self.pos.checked_add(N).ok_or(PureIrWireError::Truncated)?;
        let slice = self.bytes.get(self.pos..end).ok_or(PureIrWireError::Truncated)?;
        self.pos = end;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }

    #[inline]
    fn u8(&mut self) -> Result<u8, PureIrWireError> {
        Ok(self.take::<1>()?[0])
    }

    #[inline]
    fn u32(&mut self) -> Result<u32, PureIrWireError> {
        Ok(u32::from_le_bytes(self.take::<4>()?))
    }

    #[inline]
    fn i32(&mut self) -> Result<i32, PureIrWireError> {
        Ok(i32::from_le_bytes(self.take::<4>()?))
    }

    #[inline]
    fn u64(&mut self) -> Result<u64, PureIrWireError> {
        Ok(u64::from_le_bytes(self.take::<8>()?))
    }

    #[inline]
    fn i64(&mut self) -> Result<i64, PureIrWireError> {
        Ok(i64::from_le_bytes(self.take::<8>()?))
    }

    #[inline]
    fn val_id(&mut self) -> Result<PureValId, PureIrWireError> {
        Ok(PureValId(self.u32()?))
    }
}

/// Decodes and verifies a `BZPI01` binary buffer into an [`OwnedVerifiedPureIr`].
pub fn decode_pure_ir_v1(bytes: &[u8]) -> Result<OwnedVerifiedPureIr, PureIrWireError>
using alloc: Alloc<'_> {
    let mut r = WireReader { bytes, pos: 0 };
    if r.take::<6>()? != PURE_IR_WIRE_MAGIC {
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
    ir.params.reserve(n_params as usize);
    for _ in 0..n_params {
        let tag = r.u8()?;
        let ty = PureTy::from_byte(tag).ok_or(PureIrWireError::InvalidTypeTag(tag))?;
        ir.params.push(ty);
    }

    ir.nodes.reserve(n_nodes as usize);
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

    ir.returns.reserve(n_returns as usize);
    for _ in 0..n_returns {
        ir.returns.push(r.val_id()?);
    }

    if r.pos != r.bytes.len() {
        return Err(PureIrWireError::TrailingBytes);
    }
    verify_pure_ir(&ir).map_err(PureIrWireError::Verify)?;
    Ok(OwnedVerifiedPureIr { ir: LinearGuard::dismiss(ir) })
}

// ============================================================================
// Lossless `PureIrV1 <-> Stage B AIR/LIR` Bridge & Pure Stage B Math Library
// ============================================================================

/// Canonical `RefKind::Func` place IDs for pure math intrinsics lowered as `Flags::PURE`
/// direct calls in Stage B LIR. Used by both [`pure_ir_to_air_stage_b`] /
/// [`air_stage_b_to_pure_ir`] for lossless round-trip and [`PureMathLibrary`] for direct
/// execution on [`crate::interp::eval_stage_b`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum PureMathOp {
    ExpF64 = 0x7000_0001,
    ExpF32 = 0x7000_0002,
    LnF64 = 0x7000_0003,
    LnF32 = 0x7000_0004,
    SinF64 = 0x7000_0005,
    SinF32 = 0x7000_0006,
    CosF64 = 0x7000_0007,
    CosF32 = 0x7000_0008,
    SqrtF64 = 0x7000_0009,
    SqrtF32 = 0x7000_000A,
    PowIF64 = 0x7000_000B,
    PowIF32 = 0x7000_000C,
    AbsI64 = 0x7000_000D,
}

impl PureMathOp {
    #[inline]
    pub const fn from_place(place: u32) -> Option<Self> {
        match place {
            0x7000_0001 => Some(Self::ExpF64),
            0x7000_0002 => Some(Self::ExpF32),
            0x7000_0003 => Some(Self::LnF64),
            0x7000_0004 => Some(Self::LnF32),
            0x7000_0005 => Some(Self::SinF64),
            0x7000_0006 => Some(Self::SinF32),
            0x7000_0007 => Some(Self::CosF64),
            0x7000_0008 => Some(Self::CosF32),
            0x7000_0009 => Some(Self::SqrtF64),
            0x7000_000A => Some(Self::SqrtF32),
            0x7000_000B => Some(Self::PowIF64),
            0x7000_000C => Some(Self::PowIF32),
            0x7000_000D => Some(Self::AbsI64),
            0..=0x7000_0000 | 0x7000_000E..=u32::MAX => None,
        }
    }

    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::ExpF64 => "__blaze_pure_exp_f64",
            Self::ExpF32 => "__blaze_pure_exp_f32",
            Self::LnF64 => "__blaze_pure_ln_f64",
            Self::LnF32 => "__blaze_pure_ln_f32",
            Self::SinF64 => "__blaze_pure_sin_f64",
            Self::SinF32 => "__blaze_pure_sin_f32",
            Self::CosF64 => "__blaze_pure_cos_f64",
            Self::CosF32 => "__blaze_pure_cos_f32",
            Self::SqrtF64 => "__blaze_pure_sqrt_f64",
            Self::SqrtF32 => "__blaze_pure_sqrt_f32",
            Self::PowIF64 => "__blaze_pure_powi_f64",
            Self::PowIF32 => "__blaze_pure_powi_f32",
            Self::AbsI64 => "__blaze_pure_abs_i64",
        }
    }
}

/// Typed error returned by [`pure_ir_to_air_stage_b`] and [`air_stage_b_to_pure_ir`].
#[derive(Debug, PartialEq, Eq)]
pub enum PureIrBridgeError {
    Build(BuildError),
    VerifyLir(VerifyError),
    VerifyPure(PureIrError),
    ReturnIndexOutOfBounds { index: usize, count: usize },
    UnsupportedBlockCount(usize),
    UnsupportedTy(Ty),
    UnsupportedOp { inst: usize, op: Op },
    UnsupportedComparison { inst: usize },
    UnsupportedCallee { inst: usize, place: u32 },
    UnsupportedFlags { inst: usize, flags: Flags },
    InvalidCallSignature { inst: usize },
    InvalidCallArity { inst: usize, expected: usize, actual: usize },
    NonConstantPowExponent { inst: usize },
    MissingReturn,
}

impl fmt::Display for PureIrBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Build(err) => write!(f, "pure ir bridge: LIR build failed: {err}"),
            Self::VerifyLir(err) => write!(f, "pure ir bridge: LIR verify failed: {err}"),
            Self::VerifyPure(err) => write!(f, "pure ir bridge: PureIr verify failed: {err}"),
            Self::ReturnIndexOutOfBounds { index, count } => {
                write!(f, "pure ir bridge: return index {index} out of bounds for {count} returns")
            }
            Self::UnsupportedBlockCount(n) => {
                write!(f, "pure ir bridge: expected 1 basic block in pure Stage B body, got {n}")
            }
            Self::UnsupportedTy(ty) => write!(f, "pure ir bridge: unsupported Stage B type {ty:?}"),
            Self::UnsupportedOp { inst, op } => {
                write!(f, "pure ir bridge: unsupported Stage B op `{}` at v{inst}", op.name())
            }
            Self::UnsupportedComparison { inst } => {
                write!(f, "pure ir bridge: unsupported comparison predicate at v{inst}")
            }
            Self::UnsupportedCallee { inst, place } => {
                write!(f, "pure ir bridge: unrecognized pure callee place {place:#x} at v{inst}")
            }
            Self::UnsupportedFlags { inst, flags } => {
                write!(f, "pure ir bridge: unsupported Stage B flags {flags:?} at v{inst}")
            }
            Self::InvalidCallSignature { inst } => {
                write!(f, "pure ir bridge: pure math callee signature mismatch at v{inst}")
            }
            Self::InvalidCallArity { inst, expected, actual } => write!(
                f,
                "pure ir bridge: callee at v{inst} expects {expected} args, got {actual}"
            ),
            Self::NonConstantPowExponent { inst } => {
                write!(f, "pure ir bridge: powi call at v{inst} requires constant i32 exponent")
            }
            Self::MissingReturn => f.write_str("pure ir bridge: Stage B block ended without return"),
        }
    }
}

impl core::error::Error for PureIrBridgeError {}

#[inline]
const fn pure_ty_to_lir(ty: PureTy) -> Ty {
    match ty {
        PureTy::F32 => Ty::F32,
        PureTy::F64 => Ty::F64,
        PureTy::I64 => Ty::I64,
        PureTy::Bool => Ty::I1,
    }
}

#[inline]
fn lir_ty_to_pure(ty: Ty) -> Result<PureTy, PureIrBridgeError> {
    if ty == Ty::F32 {
        Ok(PureTy::F32)
    } else if ty == Ty::F64 {
        Ok(PureTy::F64)
    } else if ty == Ty::I64 {
        Ok(PureTy::I64)
    } else if ty == Ty::I1 {
        Ok(PureTy::Bool)
    } else {
        Err(PureIrBridgeError::UnsupportedTy(ty))
    }
}

fn lower_pure_ir_with_returns<'a>(
    verified: &VerifiedPureIr<'_>,
    selected_returns: &[PureValId],
    alloc: Alloc<'a>,
) -> Result<VerifiedFunc<Alloc<'a>>, PureIrBridgeError> {
    let ir = verified.as_ir();
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);

    let mut sig_params = LinearGuard::new(
        with alloc = alloc { Vec::<Param>::with_capacity(ir.params.len()) },
        move |v: Vec<Param>| {
            v.drop_with(alloc);
        },
    );
    for &ty in ir.params.iter() {
        with alloc = alloc {
            sig_params.push(Param::of(pure_ty_to_lir(ty)));
        }
    }

    let mut sig_rets = LinearGuard::new(
        with alloc = alloc { Vec::<Param>::with_capacity(selected_returns.len()) },
        move |v: Vec<Param>| {
            v.drop_with(alloc);
        },
    );
    for &ret_id in selected_returns {
        let ret_ty = ir.nodes[ret_id.index()].ty;
        with alloc = alloc {
            sig_rets.push(Param::of(pure_ty_to_lir(ret_ty)));
        }
    }

    let sig = b.sig(Conv::C, Variadic::No, sig_params.as_slice(), sig_rets.as_slice());
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let mut param_vals = LinearGuard::new(
        with alloc = alloc { Vec::<Value>::with_capacity(ir.params.len()) },
        move |v: Vec<Value>| {
            v.drop_with(alloc);
        },
    );
    for &ty in ir.params.iter() {
        let v = b.param(pure_ty_to_lir(ty));
        with alloc = alloc {
            param_vals.push(v);
        }
    }

    let sig_f64_1 = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    let sig_f32_1 = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F32)], &[Param::of(Ty::F32)]);
    let sig_powi_f64 = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F64), Param::of(Ty::I64)],
        &[Param::of(Ty::F64)],
    );
    let sig_powi_f32 = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::I64)],
        &[Param::of(Ty::F32)],
    );
    let sig_i64_1 = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);

    let emit_unary_math =
        |b: &mut Builder<Alloc<'a>>, op: PureMathOp, sig: SigId, arg: Value| -> Value {
            let r = b.reference(RefKind::Func, op as u32);
            b.call(Flags::PURE, r, sig, &[arg])
        };

    let mut node_vals = LinearGuard::new(
        with alloc = alloc { Vec::<Value>::with_capacity(ir.nodes.len()) },
        move |v: Vec<Value>| {
            v.drop_with(alloc);
        },
    );

    for &PureNode { ty, op } in ir.nodes.iter() {
        let val = match op {
            PureOp::Param(p) => param_vals[p as usize],
            PureOp::ConstF32(bits) => b.fconst(Ty::F32, u128::from(bits)),
            PureOp::ConstF64(bits) => b.fconst(Ty::F64, u128::from(bits)),
            PureOp::ConstI64(v) => b.iconst(Ty::I64, v as u64 as u128),
            PureOp::ConstBool(v) => b.iconst(Ty::I1, u128::from(v)),
            PureOp::Add(a, c) => {
                let lir_op = if ty.is_float() { Op::Fadd } else { Op::Add };
                b.binary(lir_op, Flags::NONE, node_vals[a.index()], node_vals[c.index()])
            }
            PureOp::Sub(a, c) => {
                let lir_op = if ty.is_float() { Op::Fsub } else { Op::Sub };
                b.binary(lir_op, Flags::NONE, node_vals[a.index()], node_vals[c.index()])
            }
            PureOp::Mul(a, c) => {
                let lir_op = if ty.is_float() { Op::Fmul } else { Op::Mul };
                b.binary(lir_op, Flags::NONE, node_vals[a.index()], node_vals[c.index()])
            }
            PureOp::Div(a, c) => {
                let lir_op = if ty.is_float() { Op::Fdiv } else { Op::Sdiv };
                b.binary(lir_op, Flags::NONE, node_vals[a.index()], node_vals[c.index()])
            }
            PureOp::Neg(a) => {
                let lir_op = if ty.is_float() { Op::Fneg } else { Op::Neg };
                b.unary(lir_op, Flags::NONE, node_vals[a.index()])
            }
            PureOp::Abs(a) => {
                let va = node_vals[a.index()];
                if ty.is_float() {
                    b.unary(Op::Fabs, Flags::NONE, va)
                } else {
                    emit_unary_math(&mut b, PureMathOp::AbsI64, sig_i64_1, va)
                }
            }
            PureOp::Select { cond, then_val, else_val } => b.select(
                Flags::NONE,
                node_vals[cond.index()],
                node_vals[then_val.index()],
                node_vals[else_val.index()],
            ),
            PureOp::CmpLt(a, c) => {
                let op_ty = ir.nodes[a.index()].ty;
                let va = node_vals[a.index()];
                let vc = node_vals[c.index()];
                if op_ty.is_float() {
                    b.fcmp(FloatCond::Olt, va, vc)
                } else {
                    b.icmp(IntCond::Slt, va, vc)
                }
            }
            PureOp::Exp(a) => {
                let va = node_vals[a.index()];
                match ty {
                    PureTy::F64 => emit_unary_math(&mut b, PureMathOp::ExpF64, sig_f64_1, va),
                    PureTy::F32 => emit_unary_math(&mut b, PureMathOp::ExpF32, sig_f32_1, va),
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
            PureOp::Ln(a) => {
                let va = node_vals[a.index()];
                match ty {
                    PureTy::F64 => emit_unary_math(&mut b, PureMathOp::LnF64, sig_f64_1, va),
                    PureTy::F32 => emit_unary_math(&mut b, PureMathOp::LnF32, sig_f32_1, va),
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
            PureOp::Sin(a) => {
                let va = node_vals[a.index()];
                match ty {
                    PureTy::F64 => emit_unary_math(&mut b, PureMathOp::SinF64, sig_f64_1, va),
                    PureTy::F32 => emit_unary_math(&mut b, PureMathOp::SinF32, sig_f32_1, va),
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
            PureOp::Cos(a) => {
                let va = node_vals[a.index()];
                match ty {
                    PureTy::F64 => emit_unary_math(&mut b, PureMathOp::CosF64, sig_f64_1, va),
                    PureTy::F32 => emit_unary_math(&mut b, PureMathOp::CosF32, sig_f32_1, va),
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
            PureOp::Sqrt(a) => {
                let va = node_vals[a.index()];
                match ty {
                    PureTy::F64 => emit_unary_math(&mut b, PureMathOp::SqrtF64, sig_f64_1, va),
                    PureTy::F32 => emit_unary_math(&mut b, PureMathOp::SqrtF32, sig_f32_1, va),
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
            PureOp::PowI { base, exp } => {
                let vb = node_vals[base.index()];
                let ve = b.iconst(Ty::I64, i64::from(exp) as u64 as u128);
                match ty {
                    PureTy::F64 => {
                        let r = b.reference(RefKind::Func, PureMathOp::PowIF64 as u32);
                        b.call(Flags::PURE, r, sig_powi_f64, &[vb, ve])
                    }
                    PureTy::F32 => {
                        let r = b.reference(RefKind::Func, PureMathOp::PowIF32 as u32);
                        b.call(Flags::PURE, r, sig_powi_f32, &[vb, ve])
                    }
                    PureTy::I64 | PureTy::Bool => unreachable!("verified float op"),
                }
            }
        };
        with alloc = alloc {
            node_vals.push(val);
        }
    }

    let mut ret_vals = LinearGuard::new(
        with alloc = alloc { Vec::<Value>::with_capacity(selected_returns.len()) },
        move |v: Vec<Value>| {
            v.drop_with(alloc);
        },
    );
    for &ret_id in selected_returns {
        with alloc = alloc {
            ret_vals.push(node_vals[ret_id.index()]);
        }
    }
    b.ret(ret_vals.as_slice());

    b.finish_verified().map_err(PureIrBridgeError::Build)
}

/// Losslessly lowers a [`VerifiedPureIr`] into a `blaze_lir::verify_in`-verified Stage B
/// AIR/LIR function ready for [`crate::interp::eval_stage_b`] (with [`PureMathLibrary`]) or
/// Stage B optimization/codegen.
pub fn pure_ir_to_air_stage_b<'a>(
    verified: &VerifiedPureIr<'_>,
    alloc: Alloc<'a>,
) -> Result<VerifiedFunc<Alloc<'a>>, PureIrBridgeError> {
    lower_pure_ir_with_returns(verified, verified.as_ir().returns.as_slice(), alloc)
}

/// Lowers a single return output `return_index` of a multi-return [`VerifiedPureIr`] to Stage B
/// AIR/LIR (useful when evaluating functions with `> 2` outputs component-by-component on
/// [`crate::interp::eval_stage_b`], whose `Op::Return` arity cap is 2).
pub fn pure_ir_select_return_to_air_stage_b<'a>(
    verified: &VerifiedPureIr<'_>,
    return_index: usize,
    alloc: Alloc<'a>,
) -> Result<VerifiedFunc<Alloc<'a>>, PureIrBridgeError> {
    let rets = verified.as_ir().returns.as_slice();
    let Some(&ret_id) = rets.get(return_index) else {
        return Err(PureIrBridgeError::ReturnIndexOutOfBounds {
            index: return_index,
            count: rets.len(),
        });
    };
    lower_pure_ir_with_returns(verified, &[ret_id], alloc)
}

fn expected_math_sig(op: PureMathOp) -> (&'static [Ty], Ty) {
    match op {
        PureMathOp::ExpF64
        | PureMathOp::LnF64
        | PureMathOp::SinF64
        | PureMathOp::CosF64
        | PureMathOp::SqrtF64 => (&[Ty::F64], Ty::F64),
        PureMathOp::ExpF32
        | PureMathOp::LnF32
        | PureMathOp::SinF32
        | PureMathOp::CosF32
        | PureMathOp::SqrtF32 => (&[Ty::F32], Ty::F32),
        PureMathOp::PowIF64 => (&[Ty::F64, Ty::I64], Ty::F64),
        PureMathOp::PowIF32 => (&[Ty::F32, Ty::I64], Ty::F32),
        PureMathOp::AbsI64 => (&[Ty::I64], Ty::I64),
    }
}

fn validate_math_call_sig(view: View<'_>, sig_id: SigId, op: PureMathOp) -> bool {
    let sig = view.sig(sig_id);
    if sig.conv != Conv::C as u8 || sig.bits != 0 {
        return false;
    }
    let (exp_params, exp_ret) = expected_math_sig(op);
    sig.params.len() == exp_params.len()
        && sig.rets.len() == 1
        && sig.rets[0].ty == exp_ret.0
        && sig.params.iter().zip(exp_params.iter()).all(|(p, &ty)| p.ty == ty.0)
}

/// Losslessly lifts a single-block pure Stage B AIR/LIR [`View`] back into an
/// [`OwnedVerifiedPureIr`], rejecting side-effecting ops, memory ops, semantic flags not
/// representable in `PureIrV1`, multi-block CFGs, or unrecognized/mismatched callees cleanly.
pub fn air_stage_b_to_pure_ir(view: View<'_>) -> Result<OwnedVerifiedPureIr, PureIrBridgeError>
using alloc: Alloc<'_> {
    verify_in(view, &alloc).map_err(PureIrBridgeError::VerifyLir)?;
    if view.blocks() != 1 {
        return Err(PureIrBridgeError::UnsupportedBlockCount(view.blocks()));
    }

    let mut ir = LinearGuard::new(PureIr::new(), |ir: PureIr| ir.drop_with(alloc));
    let mut val_map = LinearGuard::new(
        Vec::<Option<PureValId>>::from_elem(None, view.len()),
        |v: Vec<Option<PureValId>>| v.drop_with(alloc),
    );
    let mut pow_exp_consts = LinearGuard::new(
        Vec::<bool>::from_elem(false, view.len()),
        |v: Vec<bool>| v.drop_with(alloc),
    );

    // Pre-mark constant i64 arguments that serve exclusively as validated `PowI` exponents so
    // lifting `pure_ir_to_air_stage_b` round-trips cleanly without leaving dead exponent nodes.
    let mut use_counts = LinearGuard::new(
        Vec::<u32>::from_elem(0, view.len()),
        |v: Vec<u32>| v.drop_with(alloc),
    );
    for inst in 0..view.len() {
        view.each_value(inst, |v| {
            use_counts[v as usize] = use_counts[v as usize].saturating_add(1);
        });
    }
    for inst in 0..view.len() {
        if view.op(inst) == Op::Call && view.flags(inst) == Flags::PURE {
            let mut o = view.operands(inst);
            let reference = view.reference(o.reference());
            let sig_id = o.sig();
            let args = o.values();
            if reference.kind == RefKind::Func as u32
                && let Some(math_op @ (PureMathOp::PowIF64 | PureMathOp::PowIF32)) =
                    PureMathOp::from_place(reference.place)
                && validate_math_call_sig(view, sig_id, math_op)
                && args.len() == 2
            {
                let exp_inst = args.get(1).index();
                if use_counts[exp_inst] == 1
                    && view.ty(Value(exp_inst as u32)) == Ty::I64
                    && const_int_of(view, exp_inst).is_some()
                {
                    pow_exp_consts[exp_inst] = true;
                }
            }
        }
    }

    let mut saw_return = false;
    for inst in 0..view.len() {
        if pow_exp_consts[inst] {
            continue;
        }
        let op = view.op(inst);
        let flags = view.flags(inst);
        if op == Op::Call {
            if flags != Flags::PURE {
                return Err(PureIrBridgeError::UnsupportedFlags { inst, flags });
            }
        } else if flags != Flags::NONE {
            return Err(PureIrBridgeError::UnsupportedFlags { inst, flags });
        }
        let lir_ty = view.ty(Value(inst as u32));
        let mut o = view.operands(inst);

        let mapped = match op {
            Op::Param => {
                let ty = lir_ty_to_pure(lir_ty)?;
                Some(ir.add_param(ty))
            }
            Op::Fconst | Op::FconstWide => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let (bits, _) = const_float_of(view, inst)
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let pop = match ty {
                    PureTy::F32 => PureOp::ConstF32(bits as u32),
                    PureTy::F64 => PureOp::ConstF64(bits as u64),
                    PureTy::I64 | PureTy::Bool => {
                        return Err(PureIrBridgeError::UnsupportedTy(lir_ty));
                    }
                };
                Some(ir.push(ty, pop))
            }
            Op::Iconst | Op::IconstWide => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let (raw, _) = const_int_of(view, inst)
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let pop = match ty {
                    PureTy::I64 => PureOp::ConstI64(raw as u64 as i64),
                    PureTy::Bool => PureOp::ConstBool((raw & 1) != 0),
                    PureTy::F32 | PureTy::F64 => {
                        return Err(PureIrBridgeError::UnsupportedTy(lir_ty));
                    }
                };
                Some(ir.push(ty, pop))
            }
            Op::Add | Op::Fadd => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Add(a, b)))
            }
            Op::Sub | Op::Fsub => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Sub(a, b)))
            }
            Op::Mul | Op::Fmul => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Mul(a, b)))
            }
            Op::Sdiv | Op::Fdiv => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Div(a, b)))
            }
            Op::Neg | Op::Fneg => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Neg(a)))
            }
            Op::Fabs => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Abs(a)))
            }
            Op::Select => {
                let ty = lir_ty_to_pure(lir_ty)?;
                let cond = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let then_val = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let else_val = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(ty, PureOp::Select { cond, then_val, else_val }))
            }
            Op::Fcmp => {
                let cond = o.float_cond();
                if cond != FloatCond::Olt {
                    return Err(PureIrBridgeError::UnsupportedComparison { inst });
                }
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(PureTy::Bool, PureOp::CmpLt(a, b)))
            }
            Op::Icmp => {
                let cond = o.int_cond();
                if cond != IntCond::Slt {
                    return Err(PureIrBridgeError::UnsupportedComparison { inst });
                }
                let a = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                let b = val_map[o.value().index()]
                    .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                Some(ir.push(PureTy::Bool, PureOp::CmpLt(a, b)))
            }
            Op::Call => {
                let reference = view.reference(o.reference());
                let sig_id = o.sig();
                let args = o.values();
                if reference.kind != RefKind::Func as u32 {
                    return Err(PureIrBridgeError::UnsupportedCallee {
                        inst,
                        place: reference.place,
                    });
                }
                let math_op = PureMathOp::from_place(reference.place)
                    .ok_or(PureIrBridgeError::UnsupportedCallee { inst, place: reference.place })?;
                if !validate_math_call_sig(view, sig_id, math_op) {
                    return Err(PureIrBridgeError::InvalidCallSignature { inst });
                }
                let ty = lir_ty_to_pure(lir_ty)?;
                let pure_op = match math_op {
                    PureMathOp::ExpF64 | PureMathOp::ExpF32 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Exp(a)
                    }
                    PureMathOp::LnF64 | PureMathOp::LnF32 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Ln(a)
                    }
                    PureMathOp::SinF64 | PureMathOp::SinF32 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Sin(a)
                    }
                    PureMathOp::CosF64 | PureMathOp::CosF32 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Cos(a)
                    }
                    PureMathOp::SqrtF64 | PureMathOp::SqrtF32 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Sqrt(a)
                    }
                    PureMathOp::AbsI64 => {
                        if args.len() != 1 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 1,
                                actual: args.len(),
                            });
                        }
                        let a = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        PureOp::Abs(a)
                    }
                    PureMathOp::PowIF64 | PureMathOp::PowIF32 => {
                        if args.len() != 2 {
                            return Err(PureIrBridgeError::InvalidCallArity {
                                inst,
                                expected: 2,
                                actual: args.len(),
                            });
                        }
                        let base = val_map[args.get(0).index()]
                            .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                        let exp_val = args.get(1);
                        if view.ty(exp_val) != Ty::I64 {
                            return Err(PureIrBridgeError::InvalidCallSignature { inst });
                        }
                        let (exp_raw, _) = const_int_of(view, exp_val.index())
                            .ok_or(PureIrBridgeError::NonConstantPowExponent { inst })?;
                        let exp = i32::try_from(exp_raw as u64 as i64)
                            .map_err(|_| PureIrBridgeError::NonConstantPowExponent { inst })?;
                        PureOp::PowI { base, exp }
                    }
                };
                Some(ir.push(ty, pure_op))
            }
            Op::Return => {
                saw_return = true;
                let rets = o.values();
                for v in rets.iter() {
                    let id = val_map[v.index()]
                        .ok_or(PureIrBridgeError::UnsupportedOp { inst, op })?;
                    ir.push_return(id);
                }
                None
            }
            other => return Err(PureIrBridgeError::UnsupportedOp { inst, op: other }),
        };

        if let Some(id) = mapped {
            val_map[inst] = Some(id);
        }
    }

    if !saw_return {
        return Err(PureIrBridgeError::MissingReturn);
    }

    verify_pure_ir(&ir).map_err(PureIrBridgeError::VerifyPure)?;
    Ok(OwnedVerifiedPureIr { ir: LinearGuard::dismiss(ir) })
}

// ============================================================================
// Pure Stage B LIR Math Library (`impl CalleeProvider` for `eval_stage_b`)
// ============================================================================

/// Self-contained verified Stage B LIR implementations of all [`PureMathOp`] intrinsics
/// (`exp`, `ln`, `sin`, `cos`, `sqrt`, `powi` on `f64`/`f32`, plus `abs_i64`) built purely
/// from IEEE-754 Stage B LIR instructions so [`crate::interp::eval_stage_b`] executes every
/// [`PureIr`] operation directly (`< 1e-12` relative error on normal finite `f64` inputs,
/// widened/rounded once for `f32`, with full IEEE special-value handling for `NaN`/`±inf`/`±0`
/// and subnormals).
pub struct PureMathLibrary<'a> {
    exp_f64: VerifiedFunc<Alloc<'a>>,
    exp_f32: VerifiedFunc<Alloc<'a>>,
    ln_f64: VerifiedFunc<Alloc<'a>>,
    ln_f32: VerifiedFunc<Alloc<'a>>,
    sin_f64: VerifiedFunc<Alloc<'a>>,
    sin_f32: VerifiedFunc<Alloc<'a>>,
    cos_f64: VerifiedFunc<Alloc<'a>>,
    cos_f32: VerifiedFunc<Alloc<'a>>,
    sqrt_f64: VerifiedFunc<Alloc<'a>>,
    sqrt_f32: VerifiedFunc<Alloc<'a>>,
    powi_f64: VerifiedFunc<Alloc<'a>>,
    powi_f32: VerifiedFunc<Alloc<'a>>,
    abs_i64: VerifiedFunc<Alloc<'a>>,
}

impl<'a> PureMathLibrary<'a> {
    /// Builds and verifies all 13 pure Stage B LIR math helpers in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Result<Self, BuildError> {
        Ok(Self {
            exp_f64: build_exp_f64(alloc)?,
            exp_f32: build_f32_unary_wrapper(PureMathOp::ExpF64, alloc)?,
            ln_f64: build_ln_f64(alloc)?,
            ln_f32: build_f32_unary_wrapper(PureMathOp::LnF64, alloc)?,
            sin_f64: build_sin_f64(alloc)?,
            sin_f32: build_f32_unary_wrapper(PureMathOp::SinF64, alloc)?,
            cos_f64: build_cos_f64(alloc)?,
            cos_f32: build_f32_unary_wrapper(PureMathOp::CosF64, alloc)?,
            sqrt_f64: build_sqrt_f64(alloc)?,
            sqrt_f32: build_f32_unary_wrapper(PureMathOp::SqrtF64, alloc)?,
            powi_f64: build_powi_f64(alloc)?,
            powi_f32: build_powi_f32_wrapper(alloc)?,
            abs_i64: build_abs_i64(alloc)?,
        })
    }

    fn callee_for(&self, op: PureMathOp) -> CalleeInfo<'_> {
        let view = match op {
            PureMathOp::ExpF64 => self.exp_f64.view(),
            PureMathOp::ExpF32 => self.exp_f32.view(),
            PureMathOp::LnF64 => self.ln_f64.view(),
            PureMathOp::LnF32 => self.ln_f32.view(),
            PureMathOp::SinF64 => self.sin_f64.view(),
            PureMathOp::SinF32 => self.sin_f32.view(),
            PureMathOp::CosF64 => self.cos_f64.view(),
            PureMathOp::CosF32 => self.cos_f32.view(),
            PureMathOp::SqrtF64 => self.sqrt_f64.view(),
            PureMathOp::SqrtF32 => self.sqrt_f32.view(),
            PureMathOp::PowIF64 => self.powi_f64.view(),
            PureMathOp::PowIF32 => self.powi_f32.view(),
            PureMathOp::AbsI64 => self.abs_i64.view(),
        };
        CalleeInfo { name: op.name(), is_cold: false, is_panic: false, view }
    }
}

impl CalleeProvider for PureMathLibrary<'_> {
    fn lookup_callee(&self, _ref_id: blaze_lir::func::RefId) -> Option<CalleeInfo<'_>> {
        None
    }

    fn lookup_callee_from(
        &self,
        caller: View<'_>,
        ref_id: blaze_lir::func::RefId,
    ) -> Option<CalleeInfo<'_>> {
        let rec = caller.reference(ref_id);
        if rec.kind != RefKind::Func as u32 {
            return None;
        }
        PureMathOp::from_place(rec.place).map(|op| self.callee_for(op))
    }

    fn models_rust_allocators(&self) -> bool {
        false
    }
}

#[inline]
fn f64_const<'a>(b: &mut Builder<Alloc<'a>>, v: f64) -> Value {
    b.fconst(Ty::F64, u128::from(v.to_bits()))
}

/// Exact IEEE-754 ties-to-even rounding to nearest integer as `f64` for `|x| < 2^51`.
fn emit_round_f64<'a>(b: &mut Builder<Alloc<'a>>, x: Value) -> Value {
    // `3.0 * 2^51 = 6755399441055744.0`: adding shifts ULP to 1.0, subtracting recovers integer.
    let magic = f64_const(b, 6_755_399_441_055_744.0);
    let shifted = b.binary(Op::Fadd, Flags::NONE, x, magic);
    b.binary(Op::Fsub, Flags::NONE, shifted, magic)
}

/// Exact `i64 -> f64` conversion for `|k| < 2^50` using only `Add`, `Or`, `Bitcast`, `Fsub`
/// (requires zero `SitoFp` support in the Stage B interpreter).
fn emit_small_i64_to_f64<'a>(b: &mut Builder<Alloc<'a>>, k: Value) -> Value {
    let bias = b.iconst(Ty::I64, 1u128 << 51);
    let exp_magic = b.iconst(Ty::I64, 0x4330_0000_0000_0000_u128);
    let biased = b.binary(Op::Add, Flags::NONE, k, bias);
    let bits = b.binary(Op::Or, Flags::NONE, biased, exp_magic);
    let as_f64 = b.convert(Op::Bitcast, Flags::NONE, Ty::F64, bits);
    let magic = f64_const(b, 6_755_399_441_055_744.0);
    b.binary(Op::Fsub, Flags::NONE, as_f64, magic)
}

/// Evaluates Horner polynomial `c[0] + z * (c[1] + z * (...))` in Stage B LIR.
fn emit_horner_f64<'a>(b: &mut Builder<Alloc<'a>>, z: Value, coeffs: &[f64]) -> Value {
    let mut acc = f64_const(b, coeffs[coeffs.len() - 1]);
    for &c in coeffs[..coeffs.len() - 1].iter().rev() {
        let prod = b.binary(Op::Fmul, Flags::NONE, acc, z);
        let ck = f64_const(b, c);
        acc = b.binary(Op::Fadd, Flags::NONE, ck, prod);
    }
    acc
}

fn build_f32_unary_wrapper<'a>(
    f64_op: PureMathOp,
    alloc: Alloc<'a>,
) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F32)], &[Param::of(Ty::F32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F32);
    let x64 = b.convert(Op::Fpext, Flags::NONE, Ty::F64, x);
    let sig64 = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    let callee = b.reference(RefKind::Func, f64_op as u32);
    let y64 = b.call(Flags::PURE, callee, sig64, &[x64]);
    let y32 = b.convert(Op::Fptrunc, Flags::NONE, Ty::F32, y64);
    b.ret(&[y32]);
    b.finish_verified()
}

fn build_powi_f32_wrapper<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::I64)],
        &[Param::of(Ty::F32)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F32);
    let exp = b.param(Ty::I64);
    let x64 = b.convert(Op::Fpext, Flags::NONE, Ty::F64, x);
    let sig64 = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F64), Param::of(Ty::I64)],
        &[Param::of(Ty::F64)],
    );
    let callee = b.reference(RefKind::Func, PureMathOp::PowIF64 as u32);
    let y64 = b.call(Flags::PURE, callee, sig64, &[x64, exp]);
    let y32 = b.convert(Op::Fptrunc, Flags::NONE, Ty::F32, y64);
    b.ret(&[y32]);
    b.finish_verified()
}

fn build_abs_i64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let is_neg = b.icmp(IntCond::Slt, x, zero);
    let neg_x = b.unary(Op::Neg, Flags::NONE, x);
    let res = b.select(Flags::NONE, is_neg, neg_x, x);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_sin_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);

    // Range-reduce x into [-pi, pi] using high/low Cody-Waite split of 2*pi.
    let inv_2pi = f64_const(&mut b, 1.0 / core::f64::consts::TAU);
    let two_pi_hi = f64_const(&mut b, 6.283_185_307_179_586_f64);
    let two_pi_lo = f64_const(&mut b, 2.449_293_598_294_706_4e-16_f64);
    let scaled = b.binary(Op::Fmul, Flags::NONE, x, inv_2pi);
    let k = emit_round_f64(&mut b, scaled);
    let k_hi = b.binary(Op::Fmul, Flags::NONE, k, two_pi_hi);
    let k_lo = b.binary(Op::Fmul, Flags::NONE, k, two_pi_lo);
    let r1 = b.binary(Op::Fsub, Flags::NONE, x, k_hi);
    let r = b.binary(Op::Fsub, Flags::NONE, r1, k_lo);

    // Fold [-pi, pi] -> [-pi/2, pi/2] preserving exact sin(r) sign.
    let half_pi = f64_const(&mut b, core::f64::consts::FRAC_PI_2);
    let neg_half_pi = f64_const(&mut b, -core::f64::consts::FRAC_PI_2);
    let pi = f64_const(&mut b, core::f64::consts::PI);
    let neg_pi = f64_const(&mut b, -core::f64::consts::PI);

    let gt_half = b.fcmp(FloatCond::Ogt, r, half_pi);
    let pi_minus_r = b.binary(Op::Fsub, Flags::NONE, pi, r);
    let t1 = b.select(Flags::NONE, gt_half, pi_minus_r, r);

    let lt_neg_half = b.fcmp(FloatCond::Olt, r, neg_half_pi);
    let neg_pi_minus_r = b.binary(Op::Fsub, Flags::NONE, neg_pi, r);
    let t = b.select(Flags::NONE, lt_neg_half, neg_pi_minus_r, t1);

    // Degree-19 Taylor polynomial on [-pi/2, pi/2]: truncation error < 3e-16.
    let t2 = b.binary(Op::Fmul, Flags::NONE, t, t);
    let coeffs = [
        1.0,
        -1.0 / 6.0,
        1.0 / 120.0,
        -1.0 / 5_040.0,
        1.0 / 362_880.0,
        -1.0 / 39_916_800.0,
        1.0 / 6_227_020_800.0,
        -1.0 / 1_307_674_368_000.0,
        1.0 / 355_687_428_096_000.0,
        -1.0 / 121_645_100_408_832_000.0,
    ];
    let poly = emit_horner_f64(&mut b, t2, &coeffs);
    let res = b.binary(Op::Fmul, Flags::NONE, t, poly);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_cos_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);

    let inv_2pi = f64_const(&mut b, 1.0 / core::f64::consts::TAU);
    let two_pi_hi = f64_const(&mut b, 6.283_185_307_179_586_f64);
    let two_pi_lo = f64_const(&mut b, 2.449_293_598_294_706_4e-16_f64);
    let scaled = b.binary(Op::Fmul, Flags::NONE, x, inv_2pi);
    let k = emit_round_f64(&mut b, scaled);
    let k_hi = b.binary(Op::Fmul, Flags::NONE, k, two_pi_hi);
    let k_lo = b.binary(Op::Fmul, Flags::NONE, k, two_pi_lo);
    let r1 = b.binary(Op::Fsub, Flags::NONE, x, k_hi);
    let r = b.binary(Op::Fsub, Flags::NONE, r1, k_lo);

    // cos(-r) = cos(r), fold |r| in [0, pi] -> [0, pi/2] with sign flip when |r| > pi/2.
    let u = b.unary(Op::Fabs, Flags::NONE, r);
    let half_pi = f64_const(&mut b, core::f64::consts::FRAC_PI_2);
    let pi = f64_const(&mut b, core::f64::consts::PI);
    let gt_half = b.fcmp(FloatCond::Ogt, u, half_pi);
    let pi_minus_u = b.binary(Op::Fsub, Flags::NONE, pi, u);
    let t = b.select(Flags::NONE, gt_half, pi_minus_u, u);
    let one = f64_const(&mut b, 1.0);
    let neg_one = f64_const(&mut b, -1.0);
    let sign = b.select(Flags::NONE, gt_half, neg_one, one);

    // Degree-20 Taylor polynomial on [0, pi/2]: truncation error < 2e-17.
    let t2 = b.binary(Op::Fmul, Flags::NONE, t, t);
    let coeffs = [
        1.0,
        -1.0 / 2.0,
        1.0 / 24.0,
        -1.0 / 720.0,
        1.0 / 40_320.0,
        -1.0 / 3_628_800.0,
        1.0 / 479_001_600.0,
        -1.0 / 87_178_291_200.0,
        1.0 / 20_922_789_888_000.0,
        -1.0 / 6_402_373_705_728_000.0,
        1.0 / 2_432_902_008_176_640_000.0,
    ];
    let poly = emit_horner_f64(&mut b, t2, &coeffs);
    let res = b.binary(Op::Fmul, Flags::NONE, sign, poly);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_exp_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);

    // Classify NaN, overflow (> 709.782712893384), and underflow (< -745.133219101941) BEFORE
    // range reduction so NaN never reaches `FptoSi`.
    let zero = f64_const(&mut b, 0.0);
    let is_nan = b.fcmp(FloatCond::Uno, x, x);
    let hi_lim = f64_const(&mut b, 709.782_712_893_384_f64);
    let lo_lim = f64_const(&mut b, -745.133_219_101_941_f64);
    let is_ovf = b.fcmp(FloatCond::Ogt, x, hi_lim);
    let is_udf = b.fcmp(FloatCond::Olt, x, lo_lim);
    let x_no_nan = b.select(Flags::NONE, is_nan, zero, x);
    let x_clamped_hi = b.select(Flags::NONE, is_ovf, hi_lim, x_no_nan);
    let xc = b.select(Flags::NONE, is_udf, lo_lim, x_clamped_hi);

    // x = k * ln(2) + r, |r| <= ln(2)/2.
    let log2_e = f64_const(&mut b, core::f64::consts::LOG2_E);
    let ln2_hi = f64_const(&mut b, 0.693_147_180_369_123_8_f64);
    let ln2_lo = f64_const(&mut b, 1.908_214_929_270_587_7e-10_f64);
    let scaled = b.binary(Op::Fmul, Flags::NONE, xc, log2_e);
    let k_f = emit_round_f64(&mut b, scaled);
    let k_hi = b.binary(Op::Fmul, Flags::NONE, k_f, ln2_hi);
    let k_lo = b.binary(Op::Fmul, Flags::NONE, k_f, ln2_lo);
    let r1 = b.binary(Op::Fsub, Flags::NONE, xc, k_hi);
    let r = b.binary(Op::Fsub, Flags::NONE, r1, k_lo);

    // Degree-12 Taylor polynomial on [-0.35, 0.35]: truncation error < 2e-16.
    let coeffs = [
        1.0,
        1.0,
        1.0 / 2.0,
        1.0 / 6.0,
        1.0 / 24.0,
        1.0 / 120.0,
        1.0 / 720.0,
        1.0 / 5_040.0,
        1.0 / 40_320.0,
        1.0 / 362_880.0,
        1.0 / 3_628_800.0,
        1.0 / 39_916_800.0,
        1.0 / 479_001_600.0,
    ];
    let poly = emit_horner_f64(&mut b, r, &coeffs);

    // Two-stage power-of-two scaling `2^k1 * 2^k2` with `k1 = k >> 1`, `k2 = k - k1` so both
    // near-overflow (`k = 1024`) and subnormal gradual underflow (`k in -1075..-1022`) stay in
    // normal IEEE exponent range for both factors.
    let k_i = b.convert(Op::FptoSi, Flags::NONE, Ty::I64, k_f);
    let one_i = b.iconst(Ty::I64, 1);
    let bias = b.iconst(Ty::I64, 1023);
    let shift = b.iconst(Ty::I64, 52);
    let k1 = b.binary(Op::Ashr, Flags::NONE, k_i, one_i);
    let k2 = b.binary(Op::Sub, Flags::NONE, k_i, k1);
    let b1 = b.binary(Op::Add, Flags::NONE, k1, bias);
    let b2 = b.binary(Op::Add, Flags::NONE, k2, bias);
    let s1_bits = b.binary(Op::Shl, Flags::NONE, b1, shift);
    let s2_bits = b.binary(Op::Shl, Flags::NONE, b2, shift);
    let s1 = b.convert(Op::Bitcast, Flags::NONE, Ty::F64, s1_bits);
    let s2 = b.convert(Op::Bitcast, Flags::NONE, Ty::F64, s2_bits);
    let scaled1 = b.binary(Op::Fmul, Flags::NONE, poly, s1);
    let normal = b.binary(Op::Fmul, Flags::NONE, scaled1, s2);

    let pos_inf = f64_const(&mut b, f64::INFINITY);
    let with_ovf = b.select(Flags::NONE, is_ovf, pos_inf, normal);
    let with_udf = b.select(Flags::NONE, is_udf, zero, with_ovf);
    let res = b.select(Flags::NONE, is_nan, x, with_udf);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_ln_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);

    // Normalize positive subnormals by multiplying by 2^52 and subtracting 52 from the exponent.
    let zero = f64_const(&mut b, 0.0);
    let one = f64_const(&mut b, 1.0);
    let pos_inf = f64_const(&mut b, f64::INFINITY);
    let min_normal = f64_const(&mut b, f64::MIN_POSITIVE);
    let two_pow_52 = f64_const(&mut b, 4_503_599_627_370_496.0);

    let is_nan = b.fcmp(FloatCond::Uno, x, x);
    let is_pos_inf = b.fcmp(FloatCond::Oeq, x, pos_inf);
    let is_zero = b.fcmp(FloatCond::Oeq, x, zero);
    let is_neg = b.fcmp(FloatCond::Olt, x, zero);
    let is_pos = b.fcmp(FloatCond::Ogt, x, zero);
    let is_subnormal_raw = b.fcmp(FloatCond::Olt, x, min_normal);
    let is_pos_subnormal = b.binary(Op::And, Flags::NONE, is_pos, is_subnormal_raw);

    let x_scaled = b.binary(Op::Fmul, Flags::NONE, x, two_pow_52);
    let x_norm_pos = b.select(Flags::NONE, is_pos_subnormal, x_scaled, x);
    let x_safe = b.select(Flags::NONE, is_pos, x_norm_pos, one);

    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I64, x_safe);
    let c52 = b.iconst(Ty::I64, 52);
    let c0 = b.iconst(Ty::I64, 0);
    let mask_exp = b.iconst(Ty::I64, 0x7FF);
    let c1023 = b.iconst(Ty::I64, 1023);
    let mask_mant = b.iconst(Ty::I64, 0x000F_FFFF_FFFF_FFFF_u128);
    let exp_one = b.iconst(Ty::I64, 0x3FF0_0000_0000_0000_u128);

    let shifted = b.binary(Op::Lshr, Flags::NONE, bits, c52);
    let raw_exp = b.binary(Op::And, Flags::NONE, shifted, mask_exp);
    let e_unadjusted = b.binary(Op::Sub, Flags::NONE, raw_exp, c1023);
    let sub_adj = b.select(Flags::NONE, is_pos_subnormal, c52, c0);
    let e0 = b.binary(Op::Sub, Flags::NONE, e_unadjusted, sub_adj);

    let mant_bits = b.binary(Op::And, Flags::NONE, bits, mask_mant);
    let m0_bits = b.binary(Op::Or, Flags::NONE, mant_bits, exp_one);
    let m0 = b.convert(Op::Bitcast, Flags::NONE, Ty::F64, m0_bits);

    // Center mantissa into [sqrt(0.5), sqrt(2)] so |(m-1)/(m+1)| <= 0.1716.
    let sqrt2 = f64_const(&mut b, core::f64::consts::SQRT_2);
    let half = f64_const(&mut b, 0.5);
    let one_i = b.iconst(Ty::I64, 1);
    let gt_sqrt2 = b.fcmp(FloatCond::Ogt, m0, sqrt2);
    let m_half = b.binary(Op::Fmul, Flags::NONE, m0, half);
    let m = b.select(Flags::NONE, gt_sqrt2, m_half, m0);
    let e_plus = b.binary(Op::Add, Flags::NONE, e0, one_i);
    let e = b.select(Flags::NONE, gt_sqrt2, e_plus, e0);

    let two = f64_const(&mut b, 2.0);
    let num = b.binary(Op::Fsub, Flags::NONE, m, one);
    let den = b.binary(Op::Fadd, Flags::NONE, m, one);
    let s = b.binary(Op::Fdiv, Flags::NONE, num, den);
    let s2 = b.binary(Op::Fmul, Flags::NONE, s, s);

    let coeffs = [
        1.0,
        1.0 / 3.0,
        1.0 / 5.0,
        1.0 / 7.0,
        1.0 / 9.0,
        1.0 / 11.0,
        1.0 / 13.0,
        1.0 / 15.0,
        1.0 / 17.0,
    ];
    let poly = emit_horner_f64(&mut b, s2, &coeffs);
    let two_s = b.binary(Op::Fmul, Flags::NONE, two, s);
    let ln_m = b.binary(Op::Fmul, Flags::NONE, two_s, poly);

    let e_f = emit_small_i64_to_f64(&mut b, e);
    let ln2_hi = f64_const(&mut b, 0.693_147_180_369_123_8_f64);
    let ln2_lo = f64_const(&mut b, 1.908_214_929_270_587_7e-10_f64);
    let e_hi = b.binary(Op::Fmul, Flags::NONE, e_f, ln2_hi);
    let e_lo = b.binary(Op::Fmul, Flags::NONE, e_f, ln2_lo);
    let tail = b.binary(Op::Fadd, Flags::NONE, ln_m, e_lo);
    let normal = b.binary(Op::Fadd, Flags::NONE, e_hi, tail);

    // Handle IEEE special values: +inf -> +inf, 0 -> -inf, < 0 -> NaN, NaN -> NaN.
    let neg_inf = f64_const(&mut b, f64::NEG_INFINITY);
    let nan = f64_const(&mut b, f64::NAN);
    let r1 = b.select(Flags::NONE, is_pos_inf, pos_inf, normal);
    let r2 = b.select(Flags::NONE, is_zero, neg_inf, r1);
    let r3 = b.select(Flags::NONE, is_neg, nan, r2);
    let res = b.select(Flags::NONE, is_nan, x, r3);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_sqrt_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);

    let zero = f64_const(&mut b, 0.0);
    let one = f64_const(&mut b, 1.0);
    let pos_inf = f64_const(&mut b, f64::INFINITY);
    let min_normal = f64_const(&mut b, f64::MIN_POSITIVE);
    let two_pow_54 = f64_const(&mut b, 18_014_398_509_481_984.0);
    let two_pow_neg27 = f64_const(&mut b, 7.450_580_596_923_828e-9_f64);

    let is_nan = b.fcmp(FloatCond::Uno, x, x);
    let is_pos_inf = b.fcmp(FloatCond::Oeq, x, pos_inf);
    let is_zero = b.fcmp(FloatCond::Oeq, x, zero);
    let is_neg = b.fcmp(FloatCond::Olt, x, zero);
    let is_pos = b.fcmp(FloatCond::Ogt, x, zero);
    let is_lt_pos_inf = b.fcmp(FloatCond::Olt, x, pos_inf);
    let is_finite_pos = b.binary(Op::And, Flags::NONE, is_pos, is_lt_pos_inf);
    let is_lt_min_normal = b.fcmp(FloatCond::Olt, x, min_normal);
    let is_subnormal = b.binary(Op::And, Flags::NONE, is_finite_pos, is_lt_min_normal);

    // Normalize positive subnormals by 2^54 before Newton-Raphson, then scale back by 2^-27.
    let x_scaled = b.binary(Op::Fmul, Flags::NONE, x, two_pow_54);
    let x_norm = b.select(Flags::NONE, is_subnormal, x_scaled, x);
    let safe_x = b.select(Flags::NONE, is_finite_pos, x_norm, one);

    // Fast IEEE exponent-halving initial estimate followed by 6 Newton-Raphson iterations.
    let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I64, safe_x);
    let c1 = b.iconst(Ty::I64, 1);
    let half_bias = b.iconst(Ty::I64, 0x1FF8_0000_0000_0000_u128);
    let halved = b.binary(Op::Lshr, Flags::NONE, bits, c1);
    let guess_bits = b.binary(Op::Add, Flags::NONE, halved, half_bias);
    let mut g = b.convert(Op::Bitcast, Flags::NONE, Ty::F64, guess_bits);
    let half = f64_const(&mut b, 0.5);
    for _ in 0..6 {
        let q = b.binary(Op::Fdiv, Flags::NONE, safe_x, g);
        let sum = b.binary(Op::Fadd, Flags::NONE, g, q);
        g = b.binary(Op::Fmul, Flags::NONE, half, sum);
    }
    let g_rescaled = b.binary(Op::Fmul, Flags::NONE, g, two_pow_neg27);
    let root = b.select(Flags::NONE, is_subnormal, g_rescaled, g);

    // IEEE special cases: sqrt(±0) = ±0 (return x), sqrt(+inf) = +inf, sqrt(NaN) = NaN, sqrt(<0) = NaN.
    let nan = f64_const(&mut b, f64::NAN);
    let r1 = b.select(Flags::NONE, is_zero, x, root);
    let r2 = b.select(Flags::NONE, is_pos_inf, pos_inf, r1);
    let r3 = b.select(Flags::NONE, is_neg, nan, r2);
    let res = b.select(Flags::NONE, is_nan, x, r3);
    b.ret(&[res]);
    b.finish_verified()
}

fn build_powi_f64<'a>(alloc: Alloc<'a>) -> Result<VerifiedFunc<Alloc<'a>>, BuildError> {
    let mut b: Builder<Alloc<'a>> = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F64), Param::of(Ty::I64)],
        &[Param::of(Ty::F64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let loop_hdr = b.create_block(BlockKind::Normal);
    let loop_body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let base = b.param(Ty::F64);
    let exp = b.param(Ty::I64);
    let zero_i = b.iconst(Ty::I64, 0);
    let one_f = f64_const(&mut b, 1.0);
    let is_neg = b.icmp(IntCond::Slt, exp, zero_i);
    let inv_base = b.binary(Op::Fdiv, Flags::NONE, one_f, base);
    let neg_exp = b.unary(Op::Neg, Flags::NONE, exp);
    let init_base = b.select(Flags::NONE, is_neg, inv_base, base);
    let init_n = b.select(Flags::NONE, is_neg, neg_exp, exp);
    b.jump((loop_hdr, &[one_f, init_base, init_n]));

    b.begin(loop_hdr);
    let acc = b.param(Ty::F64);
    let cur_base = b.param(Ty::F64);
    let cur_n = b.param(Ty::I64);
    let zero_chk = b.iconst(Ty::I64, 0);
    let has_more = b.icmp(IntCond::Ugt, cur_n, zero_chk);
    b.br(Flags::NONE, has_more, (loop_body, &[]), (exit, &[acc]));

    b.begin(loop_body);
    let one_i = b.iconst(Ty::I64, 1);
    let zero_i2 = b.iconst(Ty::I64, 0);
    let bit = b.binary(Op::And, Flags::NONE, cur_n, one_i);
    let is_odd = b.icmp(IntCond::Ne, bit, zero_i2);
    let acc_mul = b.binary(Op::Fmul, Flags::NONE, acc, cur_base);
    let next_acc = b.select(Flags::NONE, is_odd, acc_mul, acc);
    let next_base = b.binary(Op::Fmul, Flags::NONE, cur_base, cur_base);
    let next_n = b.binary(Op::Lshr, Flags::NONE, cur_n, one_i);
    b.jump((loop_hdr, &[next_acc, next_base, next_n]));

    b.begin(exit);
    let out = b.param(Ty::F64);
    b.ret(&[out]);

    b.finish_verified()
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;
    use blaze_own::testing::heap;
    use blaze_own::{Alloc, DropWith, LinearGuard};

    use super::{
        PURE_IR_VERSION, PureIr, PureIrError, PureIrWireError, PureMathLibrary, PureNode, PureOp,
        PureTransform, PureTy, PureValId, TransformError, air_stage_b_to_pure_ir,
        apply_pure_transform, decode_pure_ir_v1, encode_pure_ir_v1,
        pure_ir_select_return_to_air_stage_b, pure_ir_to_air_stage_b, verify_pure_ir,
    };
    use crate::interp::{EvalMem, EvalOutcome, SimVal, eval_stage_b};

    /// Independent `#![no_std]` high-precision `sin` reference (degree-25 Taylor after `2*pi`
    /// range reduction) so tests remain strictly `#![no_std]` under `#![deny(blaze::std_use)]`.
    fn ref_sin(x: f64) -> f64 {
        let k = ((x / core::f64::consts::TAU) + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0;
        let mut r = (x - k * 6.283_185_307_179_586_f64) - k * 2.449_293_598_294_706_4e-16_f64;
        if r > core::f64::consts::FRAC_PI_2 {
            r = core::f64::consts::PI - r;
        } else if r < -core::f64::consts::FRAC_PI_2 {
            r = -core::f64::consts::PI - r;
        }
        let r2 = r * r;
        let mut term = r;
        let mut sum = r;
        let mut n = 1.0;
        while n <= 12.0 {
            term = -term * r2 / ((2.0 * n) * (2.0 * n + 1.0));
            sum += term;
            n += 1.0;
        }
        sum
    }

    /// Independent `#![no_std]` high-precision `cos` reference.
    fn ref_cos(x: f64) -> f64 {
        let k = ((x / core::f64::consts::TAU) + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0;
        let r = (x - k * 6.283_185_307_179_586_f64) - k * 2.449_293_598_294_706_4e-16_f64;
        let mut u = r.abs();
        let sign = if u > core::f64::consts::FRAC_PI_2 {
            u = core::f64::consts::PI - u;
            -1.0
        } else {
            1.0
        };
        let u2 = u * u;
        let mut term = 1.0;
        let mut sum = 1.0;
        let mut n = 1.0;
        while n <= 12.0 {
            term = -term * u2 / ((2.0 * n - 1.0) * (2.0 * n));
            sum += term;
            n += 1.0;
        }
        sign * sum
    }

    /// Helper: executes a verified Stage B `Func` taking `f64` args and returning 1 or 2 `f64`s.
    fn eval_f64_stage_b<const N: usize>(
        func: &blaze_lir::VerifiedFunc<Alloc<'_>>,
        args: &[f64],
        math: &PureMathLibrary<'_>,
        alloc: Alloc<'_>,
    ) -> [f64; N] {
        let mut sim_args = LinearGuard::new(
            with alloc = alloc { Vec::<SimVal>::with_capacity(args.len()) },
            move |v: Vec<SimVal>| {
                v.drop_with(alloc);
            },
        );
        for &a in args {
            with alloc = alloc {
                sim_args.push(SimVal::Scalar(u128::from(a.to_bits())));
            }
        }
        let mut mem = LinearGuard::new(EvalMem::new(), |m: EvalMem| m.drop_with(alloc));
        let report = eval_stage_b(func.view(), sim_args.as_slice(), &mut mem, math, alloc);
        let EvalOutcome::Returned(bits, count) = report.outcome else {
            panic!("expected Returned outcome, got {:?}", report.outcome);
        };
        assert_eq!(count, N, "unexpected return arity");
        core::array::from_fn(|i| f64::from_bits(bits[i] as u64))
    }

    /// Minimal algebraic-simplifying reverse-mode VJP `PureTransform` proving the compiler-side
    /// `PureTransform` + `pure_ir_to_air_stage_b` + `eval_stage_b` end-to-end contract.
    struct TestReverseGrad;

    impl PureTransform for TestReverseGrad {
        type Error = &'static str;

        fn transform(&self, input: &super::VerifiedPureIr<'_>) -> Result<PureIr, Self::Error>
        using alloc: Alloc<'_> {
            let src = input.as_ir();
            let mut out = LinearGuard::new(PureIr::new(), |ir: PureIr| ir.drop_with(alloc));
            out.params.extend_from_slice(src.params.as_slice());
            out.nodes.extend_from_slice(src.nodes.as_slice());

            let n = src.nodes.len();
            let mut adj = LinearGuard::new(
                Vec::<Option<PureValId>>::from_elem(None, n),
                |v: Vec<Option<PureValId>>| v.drop_with(alloc),
            );

            let ret_id = src.returns[0];
            let out_ty = src.nodes[ret_id.index()].ty;
            if out_ty != PureTy::F64 {
                return Err("expected F64 return");
            }
            adj[ret_id.index()] = Some(out.const_f64(1.0));

            let is_zero = |ir: &PureIr, id: PureValId| -> bool {
                matches!(ir.nodes[id.index()].op, PureOp::ConstF64(b) if f64::from_bits(b) == 0.0)
            };
            let is_one = |ir: &PureIr, id: PureValId| -> bool {
                matches!(ir.nodes[id.index()].op, PureOp::ConstF64(b) if f64::from_bits(b) == 1.0)
            };
            let simp_add = |ir: &mut PureIr, a: PureValId, b: PureValId| -> PureValId {
                if is_zero(ir, a) {
                    b
                } else if is_zero(ir, b) {
                    a
                } else {
                    with alloc = alloc { ir.push(PureTy::F64, PureOp::Add(a, b)) }
                }
            };
            let simp_mul = |ir: &mut PureIr, a: PureValId, b: PureValId| -> PureValId {
                if is_zero(ir, a) || is_zero(ir, b) {
                    with alloc = alloc { ir.const_f64(0.0) }
                } else if is_one(ir, a) {
                    b
                } else if is_one(ir, b) {
                    a
                } else {
                    with alloc = alloc { ir.push(PureTy::F64, PureOp::Mul(a, b)) }
                }
            };
            let acc = |ir: &mut PureIr, adj: &mut [Option<PureValId>], dst: PureValId, c: PureValId| {
                adj[dst.index()] = match adj[dst.index()] {
                    None => Some(c),
                    Some(prev) => Some(simp_add(ir, prev, c)),
                };
            };

            for idx in (0..n).rev() {
                let Some(bar) = adj[idx] else { continue };
                match src.nodes[idx].op {
                    PureOp::Param(_)
                    | PureOp::ConstF32(_)
                    | PureOp::ConstF64(_)
                    | PureOp::ConstI64(_)
                    | PureOp::ConstBool(_) => {}
                    PureOp::Add(a, b) => {
                        acc(&mut out, adj.as_mut_slice(), a, bar);
                        acc(&mut out, adj.as_mut_slice(), b, bar);
                    }
                    PureOp::Sub(a, b) => {
                        acc(&mut out, adj.as_mut_slice(), a, bar);
                        let nb = out.push(PureTy::F64, PureOp::Neg(bar));
                        acc(&mut out, adj.as_mut_slice(), b, nb);
                    }
                    PureOp::Mul(a, b) => {
                        let ca = simp_mul(&mut out, bar, b);
                        let cb = simp_mul(&mut out, bar, a);
                        acc(&mut out, adj.as_mut_slice(), a, ca);
                        acc(&mut out, adj.as_mut_slice(), b, cb);
                    }
                    PureOp::Sin(a) => {
                        let cos_a = out.push(PureTy::F64, PureOp::Cos(a));
                        let ca = simp_mul(&mut out, bar, cos_a);
                        acc(&mut out, adj.as_mut_slice(), a, ca);
                    }
                    PureOp::Cos(a) => {
                        let sin_a = out.push(PureTy::F64, PureOp::Sin(a));
                        let p = simp_mul(&mut out, bar, sin_a);
                        let ca = out.push(PureTy::F64, PureOp::Neg(p));
                        acc(&mut out, adj.as_mut_slice(), a, ca);
                    }
                    PureOp::Div(_, _)
                    | PureOp::Neg(_)
                    | PureOp::Abs(_)
                    | PureOp::Select { .. }
                    | PureOp::CmpLt(_, _)
                    | PureOp::Exp(_)
                    | PureOp::Ln(_)
                    | PureOp::Sqrt(_)
                    | PureOp::PowI { .. } => return Err("unsupported op in test VJP"),
                }
            }

            let zero = out.const_f64(0.0);
            for p in 0..src.params.len() as u32 {
                let mut total: Option<PureValId> = None;
                for (i, node) in src.nodes.iter().enumerate() {
                    if node.op == PureOp::Param(p)
                        && let Some(g) = adj[i]
                    {
                        total = Some(match total {
                            None => g,
                            Some(prev) => simp_add(&mut out, prev, g),
                        });
                    }
                }
                out.push_return(total.unwrap_or(zero));
            }

            Ok(LinearGuard::dismiss(out))
        }
    }

    /// Minimal forward-mode JVP `PureTransform` returning `(f(x, y), df/dx * vx + df/dy * vy)`.
    struct TestForwardJvp;

    impl PureTransform for TestForwardJvp {
        type Error = &'static str;

        fn transform(&self, input: &super::VerifiedPureIr<'_>) -> Result<PureIr, Self::Error>
        using alloc: Alloc<'_> {
            let src = input.as_ir();
            let n_params = src.params.len();
            let mut out = LinearGuard::new(PureIr::new(), |ir: PureIr| ir.drop_with(alloc));
            out.params.extend_from_slice(src.params.as_slice());
            out.params.extend_from_slice(src.params.as_slice());

            let mut pmap = LinearGuard::new(
                Vec::<PureValId>::with_capacity(src.nodes.len()),
                |v: Vec<PureValId>| v.drop_with(alloc),
            );
            let mut tmap = LinearGuard::new(
                Vec::<PureValId>::with_capacity(src.nodes.len()),
                |v: Vec<PureValId>| v.drop_with(alloc),
            );

            for &PureNode { ty, op } in src.nodes.iter() {
                if ty != PureTy::F64 {
                    return Err("expected F64 node");
                }
                let (pv, tv) = match op {
                    PureOp::Param(p) => (
                        out.push(PureTy::F64, PureOp::Param(p)),
                        out.push(PureTy::F64, PureOp::Param(p + n_params as u32)),
                    ),
                    PureOp::ConstF64(bits) => {
                        (out.push(PureTy::F64, PureOp::ConstF64(bits)), out.const_f64(0.0))
                    }
                    PureOp::Add(a, b) => (
                        out.push(PureTy::F64, PureOp::Add(pmap[a.index()], pmap[b.index()])),
                        out.push(PureTy::F64, PureOp::Add(tmap[a.index()], tmap[b.index()])),
                    ),
                    PureOp::Mul(a, b) => {
                        let pa = pmap[a.index()];
                        let pb = pmap[b.index()];
                        let ta = tmap[a.index()];
                        let tb = tmap[b.index()];
                        let pv = out.push(PureTy::F64, PureOp::Mul(pa, pb));
                        let t1 = out.push(PureTy::F64, PureOp::Mul(ta, pb));
                        let t2 = out.push(PureTy::F64, PureOp::Mul(pa, tb));
                        let tv = out.push(PureTy::F64, PureOp::Add(t1, t2));
                        (pv, tv)
                    }
                    PureOp::Sin(a) => {
                        let pa = pmap[a.index()];
                        let ta = tmap[a.index()];
                        let pv = out.push(PureTy::F64, PureOp::Sin(pa));
                        let c = out.push(PureTy::F64, PureOp::Cos(pa));
                        let tv = out.push(PureTy::F64, PureOp::Mul(c, ta));
                        (pv, tv)
                    }
                    PureOp::ConstF32(_)
                    | PureOp::ConstI64(_)
                    | PureOp::ConstBool(_)
                    | PureOp::Sub(_, _)
                    | PureOp::Div(_, _)
                    | PureOp::Neg(_)
                    | PureOp::Abs(_)
                    | PureOp::Select { .. }
                    | PureOp::CmpLt(_, _)
                    | PureOp::Exp(_)
                    | PureOp::Ln(_)
                    | PureOp::Cos(_)
                    | PureOp::Sqrt(_)
                    | PureOp::PowI { .. } => return Err("unsupported op in test JVP"),
                };
                pmap.push(pv);
                tmap.push(tv);
            }

            let ret = src.returns[0];
            out.set_returns(&[pmap[ret.index()], tmap[ret.index()]]);
            Ok(LinearGuard::dismiss(out))
        }
    }

    /// Minimal interval-bounds `PureTransform` proving non-autodiff library transform generality
    /// directly on `PureIr -> Stage B AIR -> eval_stage_b`.
    struct TestIntervalBounds;

    impl PureTransform for TestIntervalBounds {
        type Error = &'static str;

        fn transform(&self, input: &super::VerifiedPureIr<'_>) -> Result<PureIr, Self::Error>
        using alloc: Alloc<'_> {
            let src = input.as_ir();
            let mut out = LinearGuard::new(PureIr::new(), |ir: PureIr| ir.drop_with(alloc));
            for &ty in src.params.iter() {
                out.params.push(ty);
                out.params.push(ty);
            }

            let min2 = |ir: &mut PureIr, a: PureValId, b: PureValId| -> PureValId {
                with alloc = alloc {
                    let lt = ir.push(PureTy::Bool, PureOp::CmpLt(a, b));
                    ir.push(PureTy::F64, PureOp::Select { cond: lt, then_val: a, else_val: b })
                }
            };
            let max2 = |ir: &mut PureIr, a: PureValId, b: PureValId| -> PureValId {
                with alloc = alloc {
                    let lt = ir.push(PureTy::Bool, PureOp::CmpLt(b, a));
                    ir.push(PureTy::F64, PureOp::Select { cond: lt, then_val: a, else_val: b })
                }
            };

            let mut lo_map = LinearGuard::new(
                Vec::<PureValId>::with_capacity(src.nodes.len()),
                |v: Vec<PureValId>| v.drop_with(alloc),
            );
            let mut hi_map = LinearGuard::new(
                Vec::<PureValId>::with_capacity(src.nodes.len()),
                |v: Vec<PureValId>| v.drop_with(alloc),
            );

            for &PureNode { ty, op } in src.nodes.iter() {
                if ty != PureTy::F64 {
                    return Err("expected F64 node");
                }
                let (lo, hi) = match op {
                    PureOp::Param(p) => {
                        let a = out.push(PureTy::F64, PureOp::Param(2 * p));
                        let b = out.push(PureTy::F64, PureOp::Param(2 * p + 1));
                        (min2(&mut out, a, b), max2(&mut out, a, b))
                    }
                    PureOp::ConstF64(bits) => {
                        let c = out.push(PureTy::F64, PureOp::ConstF64(bits));
                        (c, c)
                    }
                    PureOp::Add(a, b) => (
                        out.push(PureTy::F64, PureOp::Add(lo_map[a.index()], lo_map[b.index()])),
                        out.push(PureTy::F64, PureOp::Add(hi_map[a.index()], hi_map[b.index()])),
                    ),
                    PureOp::Sub(a, b) => (
                        out.push(PureTy::F64, PureOp::Sub(lo_map[a.index()], hi_map[b.index()])),
                        out.push(PureTy::F64, PureOp::Sub(hi_map[a.index()], lo_map[b.index()])),
                    ),
                    PureOp::Mul(a, b) => {
                        let p1 = out.push(PureTy::F64, PureOp::Mul(lo_map[a.index()], lo_map[b.index()]));
                        let p2 = out.push(PureTy::F64, PureOp::Mul(lo_map[a.index()], hi_map[b.index()]));
                        let p3 = out.push(PureTy::F64, PureOp::Mul(hi_map[a.index()], lo_map[b.index()]));
                        let p4 = out.push(PureTy::F64, PureOp::Mul(hi_map[a.index()], hi_map[b.index()]));
                        let mn1 = min2(&mut out, p1, p2);
                        let mn2 = min2(&mut out, p3, p4);
                        let mx1 = max2(&mut out, p1, p2);
                        let mx2 = max2(&mut out, p3, p4);
                        (min2(&mut out, mn1, mn2), max2(&mut out, mx1, mx2))
                    }
                    PureOp::PowI { base, exp: 2 } => {
                        let al = lo_map[base.index()];
                        let ah = hi_map[base.index()];
                        let pl = out.push(PureTy::F64, PureOp::PowI { base: al, exp: 2 });
                        let ph = out.push(PureTy::F64, PureOp::PowI { base: ah, exp: 2 });
                        let zero = out.const_f64(0.0);
                        let min_p = min2(&mut out, pl, ph);
                        let max_p = max2(&mut out, pl, ph);
                        let lo_neg = out.push(PureTy::Bool, PureOp::CmpLt(al, zero));
                        let hi_pos = out.push(PureTy::Bool, PureOp::CmpLt(zero, ah));
                        let inner = out.push(
                            PureTy::F64,
                            PureOp::Select { cond: hi_pos, then_val: zero, else_val: min_p },
                        );
                        let lo = out.push(
                            PureTy::F64,
                            PureOp::Select { cond: lo_neg, then_val: inner, else_val: min_p },
                        );
                        (lo, max_p)
                    }
                    PureOp::ConstF32(_)
                    | PureOp::ConstI64(_)
                    | PureOp::ConstBool(_)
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
                    | PureOp::PowI { .. } => return Err("unsupported op in test interval"),
                };
                lo_map.push(lo);
                hi_map.push(hi);
            }

            for &ret in src.returns.iter() {
                out.push_return(lo_map[ret.index()]);
                out.push_return(hi_map[ret.index()]);
            }
            Ok(LinearGuard::dismiss(out))
        }
    }

    #[test]
    fn diamond_dag_reverse_grad_and_forward_jvp_on_air_interp() {
        let alloc = heap().alloc();
        let math = PureMathLibrary::new(alloc).expect("math library");

        // Build diamond DAG: f(x, y) = (x * y + sin(x)) * (x + y)
        let f = with alloc = alloc {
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
        };
        let f = LinearGuard::new(f, |ir: PureIr| ir.drop_with(alloc));
        let verified_f = verify_pure_ir(&f).expect("valid diamond DAG");

        // Reverse-mode VJP -> lower to Stage B AIR -> execute on `eval_stage_b`.
        let grad_ir = with alloc = alloc {
            apply_pure_transform(&verified_f, &TestReverseGrad).expect("reverse grad")
        };
        let grad_ir = LinearGuard::new(grad_ir, |g| g.drop_with(alloc));
        let grad_stage_b =
            pure_ir_to_air_stage_b(&grad_ir.verified(), alloc).expect("lower grad to Stage B");

        // Forward-mode JVP -> lower to Stage B AIR -> execute on `eval_stage_b`.
        let jvp_ir = with alloc = alloc {
            apply_pure_transform(&verified_f, &TestForwardJvp).expect("forward jvp")
        };
        let jvp_ir = LinearGuard::new(jvp_ir, |j| j.drop_with(alloc));
        let jvp_stage_b =
            pure_ir_to_air_stage_b(&jvp_ir.verified(), alloc).expect("lower jvp to Stage B");

        // Independent hardcoded high-precision (17-digit) reference values for sin(x), cos(x)
        // so the test oracle does not share range-reduction code with `PureMathLibrary`.
        let cases = [
            (
                1.25_f64,
                -0.75_f64,
                0.6_f64,
                -0.8_f64,
                0.948_984_619_355_586_2_f64,
                0.315_322_362_395_268_7_f64,
            ),
            (
                -2.1_f64,
                3.4_f64,
                1.0_f64,
                0.5_f64,
                -0.863_209_366_648_873_7_f64,
                -0.504_846_104_599_857_6_f64,
            ),
            (0.0_f64, 2.5_f64, -1.3_f64, 2.2_f64, 0.0_f64, 1.0_f64),
            (
                4.7_f64,
                1.1_f64,
                0.25_f64,
                0.75_f64,
                -0.999_923_257_564_100_8_f64,
                -0.012_388_663_462_890_56_f64,
            ),
        ];

        for (x, y, vx, vy, sin_x, cos_x) in cases {
            let exact_f = (x * y + sin_x) * (x + y);
            let exact_dx = (y + cos_x) * (x + y) + (x * y + sin_x);
            let exact_dy = x * (x + y) + (x * y + sin_x);

            let [dx, dy] = eval_f64_stage_b::<2>(&grad_stage_b, &[x, y], &math, alloc);
            assert!(
                (dx - exact_dx).abs() < 1e-9,
                "dx mismatch at ({x}, {y}): got {dx}, exact {exact_dx}"
            );
            assert!(
                (dy - exact_dy).abs() < 1e-9,
                "dy mismatch at ({x}, {y}): got {dy}, exact {exact_dy}"
            );

            // Independent central finite-difference sanity check on `f` itself.
            let h = 1e-6_f64;
            let fd_dx =
                (((x + h) * y + ref_sin(x + h)) * (x + h + y)
                    - ((x - h) * y + ref_sin(x - h)) * (x - h + y))
                    / (2.0 * h);
            let fd_dy =
                ((x * (y + h) + ref_sin(x)) * (x + y + h)
                    - (x * (y - h) + ref_sin(x)) * (x + y - h))
                    / (2.0 * h);
            assert!((dx - fd_dx).abs() < 1e-6, "dx vs finite-diff mismatch: {dx} vs {fd_dx}");
            assert!((dy - fd_dy).abs() < 1e-6, "dy vs finite-diff mismatch: {dy} vs {fd_dy}");

            let [primal, df] =
                eval_f64_stage_b::<2>(&jvp_stage_b, &[x, y, vx, vy], &math, alloc);
            let dot = dx * vx + dy * vy;
            assert!(
                (primal - exact_f).abs() < 1e-9,
                "primal mismatch at ({x}, {y}): got {primal}, exact {exact_f}"
            );
            assert!(
                (df - dot).abs() < 1e-9,
                "JVP vs VJP dot product mismatch: jvp={df}, dot={dot}"
            );
        }
    }

    #[test]
    fn interval_bounds_encloses_quadratic_on_air_interp() {
        let alloc = heap().alloc();
        let math = PureMathLibrary::new(alloc).expect("math library");

        // g(x) = x^2 - 2*x + 3 on [1, 3]
        let g = with alloc = alloc {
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
        };
        let g = LinearGuard::new(g, |ir: PureIr| ir.drop_with(alloc));
        let verified_g = verify_pure_ir(&g).expect("valid quadratic");

        let iv_ir = with alloc = alloc {
            apply_pure_transform(&verified_g, &TestIntervalBounds).expect("interval bounds")
        };
        let iv_ir = LinearGuard::new(iv_ir, |v| v.drop_with(alloc));
        let iv_stage_b =
            pure_ir_to_air_stage_b(&iv_ir.verified(), alloc).expect("lower interval to Stage B");

        let [lo, hi] = eval_f64_stage_b::<2>(&iv_stage_b, &[1.0, 3.0], &math, alloc);
        assert!(lo <= hi, "inverted interval [{lo}, {hi}]");

        for i in 0..=200 {
            let x = 1.0 + 2.0 * (i as f64) / 200.0;
            let val = x * x - 2.0 * x + 3.0;
            assert!(
                lo <= val && val <= hi,
                "sample g({x}) = {val} escaped interval [{lo}, {hi}]"
            );
        }
    }

    #[test]
    fn round_trip_all_ops_through_air_stage_b_and_wire() {
        let alloc = heap().alloc();
        let math = PureMathLibrary::new(alloc).expect("math library");

        let ir = with alloc = alloc {
            let mut ir = PureIr::new();
            let x = ir.add_param(PureTy::F64);
            let k = ir.add_param(PureTy::I64);
            let c2 = ir.const_f64(2.0);
            let c1 = ir.const_i64(1);
            let cf32 = ir.const_f32(1.5_f32);
            let _cf32_neg = ir.push(PureTy::F32, PureOp::Neg(cf32));
            let cbool = ir.const_bool(true);
            let k_abs = ir.push(PureTy::I64, PureOp::Abs(k));
            let k_cmp = ir.push(PureTy::Bool, PureOp::CmpLt(k_abs, c1));
            let cond = ir.push(
                PureTy::Bool,
                PureOp::Select { cond: cbool, then_val: k_cmp, else_val: cbool },
            );
            let e = ir.push(PureTy::F64, PureOp::Exp(x));
            let l = ir.push(PureTy::F64, PureOp::Ln(e));
            let s = ir.push(PureTy::F64, PureOp::Sin(l));
            let c = ir.push(PureTy::F64, PureOp::Cos(l));
            let sq = ir.push(PureTy::F64, PureOp::Sqrt(c2));
            let pw = ir.push(PureTy::F64, PureOp::PowI { base: sq, exp: 2 });
            let sum = ir.push(PureTy::F64, PureOp::Add(s, c));
            let diff = ir.push(PureTy::F64, PureOp::Sub(sum, c2));
            let restored = ir.push(PureTy::F64, PureOp::Add(diff, c2));
            let neg = ir.push(PureTy::F64, PureOp::Neg(restored));
            let abs = ir.push(PureTy::F64, PureOp::Abs(neg));
            let div = ir.push(PureTy::F64, PureOp::Div(abs, pw));
            let chosen =
                ir.push(PureTy::F64, PureOp::Select { cond, then_val: div, else_val: pw });
            ir.set_returns(&[chosen]);
            ir
        };
        let ir = LinearGuard::new(ir, |ir: PureIr| ir.drop_with(alloc));
        let verified = verify_pure_ir(&ir).expect("valid full-op IR");

        // 1. BZPI01 wire round-trip
        let wire = with alloc = alloc { encode_pure_ir_v1(&verified) };
        let wire = LinearGuard::new(wire, |w: Vec<u8>| w.drop_with(alloc));
        let decoded = with alloc = alloc { decode_pure_ir_v1(wire.as_slice()).expect("decode") };
        let decoded = LinearGuard::new(decoded, |d| d.drop_with(alloc));
        assert_eq!(decoded.as_ir(), &*ir);

        // Corrupt magic rejected
        let mut bad = with alloc = alloc { wire.clone_in() };
        bad[0] = b'X';
        let bad = LinearGuard::new(bad, |w: Vec<u8>| w.drop_with(alloc));
        let err = with alloc = alloc { decode_pure_ir_v1(bad.as_slice()).unwrap_err() };
        assert_eq!(err, PureIrWireError::BadMagic);

        // 2. Stage B LIR lossless round-trip + execution check
        let stage_b = pure_ir_to_air_stage_b(&verified, alloc).expect("lower to Stage B");
        let lifted = with alloc = alloc { air_stage_b_to_pure_ir(stage_b.view()).expect("lift") };
        let lifted = LinearGuard::new(lifted, |l| l.drop_with(alloc));
        assert_eq!(lifted.as_ir(), &*ir);

        let re_lowered =
            pure_ir_select_return_to_air_stage_b(&lifted.verified(), 0, alloc).expect("re-lower");
        let mut mem = LinearGuard::new(EvalMem::new(), |m: EvalMem| m.drop_with(alloc));
        let x = 0.7_f64;
        let report = eval_stage_b(
            re_lowered.view(),
            &[SimVal::Scalar(u128::from(x.to_bits())), SimVal::Scalar(0)],
            &mut mem,
            &math,
            alloc,
        );
        let EvalOutcome::Returned(bits, 1) = report.outcome else {
            panic!("expected single return, got {:?}", report.outcome);
        };
        let got = f64::from_bits(bits[0] as u64);
        let expected = (ref_sin(x) + ref_cos(x)).abs() / 2.0;
        assert!((got - expected).abs() < 1e-9, "got {got}, expected {expected}");
    }

    #[test]
    fn planted_buggy_transforms_rejected_by_verifier_before_codegen() {
        let alloc = heap().alloc();

        let seed = with alloc = alloc {
            let mut ir = PureIr::new();
            let x = ir.add_param(PureTy::F64);
            ir.set_returns(&[x]);
            ir
        };
        let seed = LinearGuard::new(seed, |ir: PureIr| ir.drop_with(alloc));
        let verified_seed = verify_pure_ir(&seed).expect("valid seed");

        // Planted bug 1: out-of-order forward SSA reference
        struct OutOfOrderBug;
        impl PureTransform for OutOfOrderBug {
            type Error = ();
            fn transform(&self, _input: &super::VerifiedPureIr<'_>) -> Result<PureIr, ()>
            using alloc: Alloc<'_> {
                let mut ir = PureIr::new();
                ir.params.push(PureTy::F64);
                // Node 0 references node 1 before node 1 is defined!
                ir.nodes.push(PureNode { ty: PureTy::F64, op: PureOp::Neg(PureValId(1)) });
                ir.nodes.push(PureNode { ty: PureTy::F64, op: PureOp::Param(0) });
                ir.set_returns(&[PureValId(0)]);
                Ok(ir)
            }
        }
        let err = with alloc = alloc { apply_pure_transform(&verified_seed, &OutOfOrderBug).unwrap_err() };
        assert_eq!(err, TransformError::Verify(PureIrError::OutOfOrderRef { node: 0, target: 1 }));

        // Planted bug 2: self-referential cycle
        struct CycleBug;
        impl PureTransform for CycleBug {
            type Error = ();
            fn transform(&self, _input: &super::VerifiedPureIr<'_>) -> Result<PureIr, ()>
            using alloc: Alloc<'_> {
                let mut ir = PureIr::new();
                ir.nodes.push(PureNode { ty: PureTy::F64, op: PureOp::Exp(PureValId(0)) });
                ir.set_returns(&[PureValId(0)]);
                Ok(ir)
            }
        }
        let err = with alloc = alloc { apply_pure_transform(&verified_seed, &CycleBug).unwrap_err() };
        assert_eq!(err, TransformError::Verify(PureIrError::CycleOrSelfRef { node: 0, target: 0 }));

        // Planted bug 3: type mismatch (F64 + I64)
        struct TypeMismatchBug;
        impl PureTransform for TypeMismatchBug {
            type Error = ();
            fn transform(&self, _input: &super::VerifiedPureIr<'_>) -> Result<PureIr, ()>
            using alloc: Alloc<'_> {
                let mut ir = PureIr::new();
                let a = ir.const_f64(1.0);
                let b = ir.const_i64(2);
                let bad = ir.push(PureTy::F64, PureOp::Add(a, b));
                ir.set_returns(&[bad]);
                Ok(ir)
            }
        }
        let err = with alloc = alloc {
            apply_pure_transform(&verified_seed, &TypeMismatchBug).unwrap_err()
        };
        assert_eq!(
            err,
            TransformError::Verify(PureIrError::TypeMismatch {
                node: 2,
                expected: PureTy::F64,
                actual: PureTy::I64,
            })
        );

        // Planted bug 4: invalid return index
        struct BadReturnBug;
        impl PureTransform for BadReturnBug {
            type Error = ();
            fn transform(&self, _input: &super::VerifiedPureIr<'_>) -> Result<PureIr, ()>
            using alloc: Alloc<'_> {
                let mut ir = PureIr::new();
                let _ = ir.const_f64(42.0);
                ir.set_returns(&[PureValId(99)]);
                Ok(ir)
            }
        }
        let err = with alloc = alloc { apply_pure_transform(&verified_seed, &BadReturnBug).unwrap_err() };
        assert_eq!(
            err,
            TransformError::Verify(PureIrError::InvalidReturn {
                return_index: 0,
                target: 99,
                node_count: 1,
            })
        );

        // Planted bug 5: unsupported schema version
        let bad_ver = with alloc = alloc {
            let mut ir = PureIr::new();
            ir.version = PURE_IR_VERSION + 1;
            let c = ir.const_f64(1.0);
            ir.set_returns(&[c]);
            ir
        };
        let bad_ver = LinearGuard::new(bad_ver, |ir: PureIr| ir.drop_with(alloc));
        assert_eq!(
            verify_pure_ir(&bad_ver).unwrap_err(),
            PureIrError::UnsupportedVersion { expected: PURE_IR_VERSION, actual: PURE_IR_VERSION + 1 }
        );
    }
}
