//! Zero-allocation `#![no_std]` Symbolic Differentiator for [`crate::emit::IrFn`] GPU Shaders.
//!
//! Takes any plain-Rust `#[gpu::helper]` shader function (e.g. `fresnel_schlick`, `beer_lambert`,
//! `ggx_spec`, or a 3D SDF `torus_sdf(p: Vec3, t: Vec2) -> f32`) and emits algebraically simplified
//! **Metal Shading Language (MSL 3.2)** and **WGSL** symbolic derivative helpers directly into any
//! [`core::fmt::Write`] sink:
//!
//! - **Scalar / component partial derivatives**: [`emit_msl_symbolic_grad`] and
//!   [`emit_wgsl_symbolic_grad`] emit `d_<fn>_d_<param>(...)` (and `d_<fn>_d_<param>_<comp>(...)`
//!   for `"p.x"` / `"p.y"` / `"p.z"`).
//! - **Analytic vector gradients / SDF surface normals**: calling [`emit_msl_symbolic_grad`] or
//!   [`emit_wgsl_symbolic_grad`] on a scalar-returning function with respect to a `Vec2`/`Vec3`/`Vec4`
//!   parameter (e.g. `"p"`) emits `grad_<fn>_<param>(...) -> float3` computing the exact analytic
//!   gradient $\nabla_p f(p)$ in one vectorized forward pass (shared primals, zero dead zero-terms).
//! - **Forward-mode JVP**: [`emit_msl_symbolic_jvp`] and [`emit_wgsl_symbolic_jvp`] emit
//!   `jvp_<fn>(<primals...>, <tangents...>)`.
//! - **Reverse-mode AD (`bwd_diff` + [`Accum`] + [`PrimalTape`])**: [`emit_msl_bwd_diff`],
//!   [`emit_wgsl_bwd_diff`], [`emit_msl_bwd_diff_with`], [`emit_wgsl_bwd_diff_with`], and
//!   [`eval_bwd_diff_fn`] record SSA-versioned primals (`_t0, _t1, ...`), branch predicates, and
//!   bounded `ForRange` loops (`<= MAX_UNROLL_ITERS`) on a fixed-capacity `#![no_std]` tape,
//!   emitting all parameter gradients in one reverse sweep (`AccumMode::LocalStruct` or
//!   `AccumMode::AtomicBuffer`) while refusing unbounded loops with [`DiffError::UnboundedReverseLoop`].
//! - **Expression-level `#![no_std]` symbolic arena**: [`DiffArena`] + [`DiffArena::differentiate_expr`]
//!   with constant folding, zero/identity elimination (`0 * x -> 0`, `1 * x -> x`, `x + 0 -> x`,
//!   `x - x -> 0`, basis-vector `dot`/swizzle collapsing), MSL/WGSL emission, and `#![no_std]`
//!   CPU evaluation ([`DiffArena::eval`] and [`eval_symbolic_grad_fn`]).

#![forbid(unsafe_code)]

use core::fmt::{self, Write};

use crate::emit::{
    IrBinOp, IrExpr, IrFn, IrStmt, IrTy, IrUnaryOp, StackWriter, msl_builtin_name, wgsl_builtin_name,
};
use crate::math;
use crate::vec::{Vec2, Vec3, Vec4, vec2, vec3, vec4};

pub use crate::emit::ShaderLang as DiffLang;

/// Typed error returned by symbolic differentiation and emission routines.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum DiffError {
    /// Requested `respect_to` parameter (or vector component) does not exist on the `IrFn`.
    UnknownParam,
    /// Parameter type is not a differentiable floating-point scalar or vector (`f32`/`Vec2`/`Vec3`/`Vec4`).
    NonDifferentiableParam,
    /// Return type is incompatible with the requested derivative mode.
    NonDifferentiableReturn,
    /// Fixed-capacity `#![no_std]` [`DiffArena`] ran out of node or argument slots.
    ArenaFull,
    /// Fixed-capacity lexical scope exceeded its maximum variable count.
    ScopeFull,
    /// Encountered a shader expression kind that cannot be differentiated.
    UnsupportedExpr(&'static str),
    /// Encountered a non-builtin call with non-zero argument derivatives.
    UnsupportedCall { name: [u8; 32], len: u8 },
    /// Underlying [`core::fmt::Write`] sink returned [`fmt::Error`].
    FormatError,
    /// Reverse-mode AD encountered a `while` loop, dynamic `ForRange` bound, `break`/`continue`,
    /// or constant trip count exceeding [`MAX_UNROLL_ITERS`].
    UnboundedReverseLoop,
    /// Fixed-capacity [`PrimalTape`] exceeded its statement, slot, branch, phi or iteration limit.
    TapeOverflow,
}

impl DiffError {
    /// Constructs [`DiffError::UnsupportedCall`] copying up to 32 UTF-8 bytes of `callee`.
    pub fn unsupported_call(callee: &str) -> Self {
        let mut buf = [0u8; 32];
        let mut len = 0u8;
        for ch in callee.chars() {
            let start = usize::from(len);
            let end = start + ch.len_utf8();
            let Some(dst) = buf.get_mut(start..end) else { break };
            let Ok(next) = u8::try_from(end) else { break };
            ch.encode_utf8(dst);
            len = next;
        }
        Self::UnsupportedCall { name: buf, len }
    }
}

impl From<fmt::Error> for DiffError {
    #[inline]
    fn from(_: fmt::Error) -> Self {
        Self::FormatError
    }
}

impl fmt::Display for DiffError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnknownParam => f.write_str("gpu::diff: unknown parameter name"),
            Self::NonDifferentiableParam => {
                f.write_str("gpu::diff: parameter is not a differentiable float/vector type")
            }
            Self::NonDifferentiableReturn => {
                f.write_str("gpu::diff: return type is not differentiable")
            }
            Self::ArenaFull => f.write_str("gpu::diff: symbolic expression arena capacity exceeded"),
            Self::ScopeFull => f.write_str("gpu::diff: variable scope capacity exceeded"),
            Self::UnsupportedExpr(msg) => write!(f, "gpu::diff: unsupported expression ({msg})"),
            Self::UnsupportedCall { ref name, len } => {
                let s = match name.get(..usize::from(len)).map(core::str::from_utf8) {
                    Some(Ok(s)) => s,
                    None | Some(Err(_)) => "<invalid call name>",
                };
                write!(f, "gpu::diff: unsupported call with non-zero derivative (`{s}`)")
            }
            Self::FormatError => f.write_str("gpu::diff: formatting error"),
            Self::UnboundedReverseLoop => f.write_str(
                "gpu::diff: unbounded or dynamic loop cannot be differentiated in reverse mode (requires constant bounds <= MAX_UNROLL_ITERS)",
            ),
            Self::TapeOverflow => {
                f.write_str("gpu::diff: reverse-mode primal tape capacity exceeded")
            }
        }
    }
}

/// Dense handle into a [`DiffArena`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct SymId(u16);

impl SymId {
    #[inline]
    pub const fn index(self) -> usize {
        crate::usize_from_u16(self.0)
    }
}

/// Whether a [`SymNode::Select`] condition is a scalar `bool` or componentwise `boolN` vector.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SymSelectKind {
    ScalarCond,
    ComponentCond,
}

/// Symbolic shader expression node stored inside [`DiffArena`].
#[derive(Copy, Clone, Debug)]
pub enum SymNode<'a> {
    LitF32(f32),
    LitBool(bool),
    LitU32(u32),
    LitI32(i32),
    /// Reference to a primal variable or parameter `name`.
    Var(&'a str),
    /// Reference to a tangent variable (`d_<name>` when `channel == None`, or
    /// `dx_<name>`/`dy_<name>`/`dz_<name>`/`dw_<name>` when `channel == Some(0..4)`).
    DVar(&'a str, Option<u8>),
    /// Reference to a recorded SSA primal tape slot (`_t0`, `_t1`, ...).
    TapeVar(u16),
    /// Reference to an adjoint variable for a recorded tape slot (`d__t0`, `d__t1`, ...).
    AdjVar(u16),
    Unary(IrUnaryOp, SymId),
    Binary(IrBinOp, SymId, SymId),
    Field(SymId, &'a str),
    Construct(IrTy, u16, u8),
    Call(&'a str, u16, u8),
    Cast(IrTy, SymId),
    /// Conditional selection returning `then_val` when `cond` is true, else `else_val`.
    Select {
        kind: SymSelectKind,
        cond: SymId,
        then_val: SymId,
        else_val: SymId,
    },
}

/// Concrete `#![no_std]` runtime value produced by [`DiffArena::eval`] and [`eval_symbolic_grad_fn`].
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum EvalVal {
    F32(f32),
    Bool(bool),
    BoolVec2([bool; 2]),
    BoolVec3([bool; 3]),
    BoolVec4([bool; 4]),
    U32(u32),
    I32(i32),
    Vec2(Vec2),
    Vec3(Vec3),
    Vec4(Vec4),
}

impl EvalVal {
    #[inline]
    pub fn as_f32(self) -> Option<f32> {
        match self {
            Self::F32(v) => Some(v),
            Self::Bool(_) | Self::BoolVec2(_) | Self::BoolVec3(_) | Self::BoolVec4(_)
            | Self::U32(_) | Self::I32(_) | Self::Vec2(_) | Self::Vec3(_) | Self::Vec4(_) => None,
        }
    }

    #[inline]
    pub fn as_vec2(self) -> Option<Vec2> {
        match self {
            Self::Vec2(v) => Some(v),
            Self::F32(_) | Self::Bool(_) | Self::BoolVec2(_) | Self::BoolVec3(_)
            | Self::BoolVec4(_) | Self::U32(_) | Self::I32(_) | Self::Vec3(_) | Self::Vec4(_) => None,
        }
    }

    #[inline]
    pub fn as_vec3(self) -> Option<Vec3> {
        match self {
            Self::Vec3(v) => Some(v),
            Self::F32(_) | Self::Bool(_) | Self::BoolVec2(_) | Self::BoolVec3(_)
            | Self::BoolVec4(_) | Self::U32(_) | Self::I32(_) | Self::Vec2(_) | Self::Vec4(_) => None,
        }
    }

    #[inline]
    pub fn as_vec4(self) -> Option<Vec4> {
        match self {
            Self::Vec4(v) => Some(v),
            Self::F32(_) | Self::Bool(_) | Self::BoolVec2(_) | Self::BoolVec3(_)
            | Self::BoolVec4(_) | Self::U32(_) | Self::I32(_) | Self::Vec2(_) | Self::Vec3(_) => None,
        }
    }

    #[inline]
    pub fn zero_of(ty: IrTy) -> Self {
        match ty {
            IrTy::Vec2 => Self::Vec2(Vec2::splat(0.0)),
            IrTy::Vec3 => Self::Vec3(Vec3::splat(0.0)),
            IrTy::Vec4 => Self::Vec4(Vec4::splat(0.0)),
            IrTy::Bool => Self::Bool(false),
            IrTy::U32 => Self::U32(0),
            IrTy::I32 => Self::I32(0),
            IrTy::Void | IrTy::F32 | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2
            | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2 | IrTy::Mat3 | IrTy::Mat4
            | IrTy::Struct(_) | IrTy::Array(..) => Self::F32(0.0),
        }
    }
}

/// Fixed-capacity `#![no_std]` variable type environment (`name -> IrTy`).
#[derive(Copy, Clone, Debug)]
pub struct TypeEnv<'a> {
    entries: [(&'a str, IrTy); 64],
    len: usize,
}

impl<'a> TypeEnv<'a> {
    #[inline]
    pub const fn new() -> Self {
        Self { entries: [("", IrTy::Void); 64], len: 0 }
    }

    pub fn from_fn(func: &IrFn<'a>) -> Result<Self, DiffError> {
        let mut env = Self::new();
        for p in func.params {
            env.insert(p.name, p.ty)?;
        }
        Ok(env)
    }

    pub fn insert(&mut self, name: &'a str, ty: IrTy) -> Result<(), DiffError> {
        for entry in self.entries.iter_mut().take(self.len) {
            if entry.0 == name {
                entry.1 = ty;
                return Ok(());
            }
        }
        *self.entries.get_mut(self.len).ok_or(DiffError::ScopeFull)? = (name, ty);
        self.len += 1;
        Ok(())
    }

    #[inline]
    pub fn get(&self, name: &str) -> Option<IrTy> {
        self.entries.get(..self.len)?.iter().rev().find(|entry| entry.0 == name).map(|e| e.1)
    }
}

impl Default for TypeEnv<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Fixed-capacity `#![no_std]` derivative seed table mapping variable names to symbolic derivative
/// [`SymId`]s inside a [`DiffArena`].
#[derive(Copy, Clone, Debug)]
pub struct DiffSeeds<'a> {
    entries: [(&'a str, SymId); 64],
    len: usize,
}

impl<'a> DiffSeeds<'a> {
    #[inline]
    pub const fn new() -> Self {
        Self { entries: [("", SymId(0)); 64], len: 0 }
    }

    pub fn insert(&mut self, name: &'a str, deriv: SymId) -> Result<(), DiffError> {
        for entry in self.entries.iter_mut().take(self.len) {
            if entry.0 == name {
                entry.1 = deriv;
                return Ok(());
            }
        }
        *self.entries.get_mut(self.len).ok_or(DiffError::ScopeFull)? = (name, deriv);
        self.len += 1;
        Ok(())
    }

    #[inline]
    pub fn get(&self, name: &str) -> Option<SymId> {
        self.entries.get(..self.len)?.iter().rev().find(|entry| entry.0 == name).map(|e| e.1)
    }
}

impl Default for DiffSeeds<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

#[inline]
const fn is_diff_ty(ty: IrTy) -> bool {
    matches!(ty, IrTy::F32 | IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4)
}

#[inline]
const fn vec_len(ty: IrTy) -> Option<u8> {
    match ty {
        IrTy::Vec2 => Some(2),
        IrTy::Vec3 => Some(3),
        IrTy::Vec4 => Some(4),
        IrTy::Void | IrTy::Bool | IrTy::F32 | IrTy::I32 | IrTy::U32 | IrTy::UVec2
        | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2
        | IrTy::Mat3 | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..) => None,
    }
}

#[inline]
const fn is_vec_ty(ty: IrTy) -> bool {
    vec_len(ty).is_some()
}

#[inline]
fn swizzle_ty(field: &str) -> IrTy {
    match field.len() {
        1 => IrTy::F32,
        2 => IrTy::Vec2,
        3 => IrTy::Vec3,
        4 => IrTy::Vec4,
        _ => IrTy::F32,
    }
}

#[inline]
fn comp_index(ch: u8) -> Option<u8> {
    match ch {
        b'x' | b'r' => Some(0),
        b'y' | b'g' => Some(1),
        b'z' | b'b' => Some(2),
        b'w' | b'a' => Some(3),
        _ => None,
    }
}

#[inline]
fn comp_name(idx: u8) -> &'static str {
    match idx {
        0 => "x",
        1 => "y",
        2 => "z",
        _ => "w",
    }
}

#[inline]
fn channel_prefix(channel: Option<u8>) -> &'static str {
    match channel {
        None => "d_",
        Some(0) => "dx_",
        Some(1) => "dy_",
        Some(2) => "dz_",
        Some(_) => "dw_",
    }
}

// ============================================================================
// Fixed-Capacity #![no_std] Symbolic Expression Arena (`DiffArena`)
// ============================================================================

const ARENA_MAX_NODES: usize = 768;
const ARENA_MAX_ARGS: usize = 1024;
const MAX_EXPR_DEPTH: u8 = 64;
const MAX_BLOCK_DEPTH: usize = 16;

// Array types contain static references and can even be cyclic. Validate
// before recursive emission or derived structural equality on stored nodes.
fn validate_type_depth(mut ty: IrTy) -> Result<(), DiffError> {
    let mut remaining = MAX_EXPR_DEPTH;
    while let IrTy::Array(elem, _) = ty {
        remaining = remaining.checked_sub(1).ok_or(DiffError::UnsupportedExpr("array type too deep"))?;
        ty = *elem;
    }
    Ok(())
}

/// Fixed-capacity `#![no_std]` symbolic expression arena with algebraic simplification
/// (`0 * x -> 0`, `1 * x -> x`, `-1 * x -> -x`, `x + 0 -> x`, `x - x -> 0`, constant folding,
/// basis-vector projection and dot-product collapsing).
pub struct DiffArena<'a> {
    nodes: [SymNode<'a>; ARENA_MAX_NODES],
    tys: [IrTy; ARENA_MAX_NODES],
    heights: [u8; ARENA_MAX_NODES],
    len: usize,
    args: [SymId; ARENA_MAX_ARGS],
    args_len: usize,
    simplifications: u32,
}

impl<'a> DiffArena<'a> {
    /// Creates an empty symbolic expression arena on the stack (zero heap allocation).
    pub const fn new() -> Self {
        Self {
            nodes: [SymNode::LitF32(0.0); ARENA_MAX_NODES],
            tys: [IrTy::F32; ARENA_MAX_NODES],
            heights: [0; ARENA_MAX_NODES],
            len: 0,
            args: [SymId(0); ARENA_MAX_ARGS],
            args_len: 0,
            simplifications: 0,
        }
    }

    /// Resets the arena while preserving the cumulative simplification counter.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
        self.args_len = 0;
    }

    /// Total number of symbolic algebraic simplifications performed by this arena.
    #[inline]
    pub const fn simplifications(&self) -> u32 {
        self.simplifications
    }

    /// Number of currently allocated nodes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn node(&self, id: SymId) -> Result<SymNode<'a>, DiffError> {
        self.require_live(id)?;
        Ok(self.live_node(id))
    }

    fn live_node(&self, id: SymId) -> SymNode<'a> {
        // SymId is created only by push, within the fixed node array.
        self.nodes.get(id.index()).copied().unwrap_or(SymNode::LitF32(0.0))
    }

    #[inline]
    pub fn ty(&self, id: SymId) -> Result<IrTy, DiffError> {
        self.require_live(id)?;
        Ok(self.live_ty(id))
    }

    fn live_ty(&self, id: SymId) -> IrTy {
        self.tys.get(id.index()).copied().unwrap_or(IrTy::Void)
    }

    #[inline]
    pub fn args_slice(&self, offset: u16, count: u8) -> Option<&[SymId]> {
        let start = usize::from(offset);
        let end = start.checked_add(usize::from(count))?;
        self.args.get(..self.args_len)?.get(start..end)
    }

    // Only for ranges stored by push_args on live nodes.
    fn node_args(&self, offset: u16, count: u8) -> &[SymId] {
        self.args_slice(offset, count).unwrap_or_default()
    }

    fn require_live(&self, id: SymId) -> Result<(), DiffError> {
        if id.index() >= self.len {
            return Err(DiffError::UnsupportedExpr("invalid symbolic expression handle"));
        }
        Ok(())
    }

    fn count_simplification(&mut self) {
        self.simplifications = self.simplifications.saturating_add(1);
    }

    fn push(&mut self, node: SymNode<'a>, ty: IrTy) -> Result<SymId, DiffError> {
        validate_type_depth(ty)?;
        if self.len >= ARENA_MAX_NODES {
            return Err(DiffError::ArenaFull);
        }
        // Children must already exist, even after clear. Bound the resulting
        // DAG height for all recursive consumers, including public builders.
        let height = |id: SymId| {
            self.heights.get(id.index()).copied().ok_or(DiffError::ArenaFull)
        };
        let max_child = match node {
            SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_)
            | SymNode::Var(_) | SymNode::DVar(..) | SymNode::TapeVar(_) | SymNode::AdjVar(_) => 0,
            SymNode::Unary(_, a) | SymNode::Field(a, _) | SymNode::Cast(_, a) => height(a)?,
            SymNode::Binary(_, a, b) => height(a)?.max(height(b)?),
            SymNode::Select { cond, then_val, else_val, .. } => {
                height(cond)?.max(height(then_val)?).max(height(else_val)?)
            }
            SymNode::Construct(_, off, count) | SymNode::Call(_, off, count) => {
                let mut max = 0;
                for &arg in self.node_args(off, count) {
                    max = max.max(height(arg)?);
                }
                max
            }
        };
        if max_child >= MAX_EXPR_DEPTH {
            return Err(DiffError::UnsupportedExpr("symbolic expression too deep"));
        }
        let Ok(index) = u16::try_from(self.len) else { return Err(DiffError::ArenaFull) };
        let id = SymId(index);
        *self.heights.get_mut(self.len).ok_or(DiffError::ArenaFull)? = max_child + 1;
        *self.nodes.get_mut(self.len).ok_or(DiffError::ArenaFull)? = node;
        *self.tys.get_mut(self.len).ok_or(DiffError::ArenaFull)? = ty;
        self.len += 1;
        Ok(id)
    }

    fn push_args(&mut self, slice: &[SymId]) -> Result<(u16, u8), DiffError> {
        // Evaluation uses eight-element temporary arrays.
        if slice.len() > 8 {
            return Err(DiffError::UnsupportedExpr("more than 8 symbolic arguments"));
        }
        let end = self.args_len.checked_add(slice.len())
            .filter(|&end| end <= self.args.len())
            .ok_or(DiffError::ArenaFull)?;
        for &id in slice {
            self.require_live(id)?;
        }
        let Ok(off) = u16::try_from(self.args_len) else { return Err(DiffError::ArenaFull) };
        let Ok(count) = u8::try_from(slice.len()) else { return Err(DiffError::ArenaFull) };
        let dest = self.args.get_mut(self.args_len..end).ok_or(DiffError::ArenaFull)?;
        dest.copy_from_slice(slice);
        self.args_len = end;
        Ok((off, count))
    }

    #[inline]
    pub fn lit_f32(&mut self, v: f32) -> Result<SymId, DiffError> {
        self.push(SymNode::LitF32(v), IrTy::F32)
    }

    #[inline]
    pub fn lit_bool(&mut self, v: bool) -> Result<SymId, DiffError> {
        self.push(SymNode::LitBool(v), IrTy::Bool)
    }

    #[inline]
    pub fn lit_u32(&mut self, v: u32) -> Result<SymId, DiffError> {
        self.push(SymNode::LitU32(v), IrTy::U32)
    }

    #[inline]
    pub fn lit_i32(&mut self, v: i32) -> Result<SymId, DiffError> {
        self.push(SymNode::LitI32(v), IrTy::I32)
    }

    #[inline]
    pub fn var(&mut self, name: &'a str, ty: IrTy) -> Result<SymId, DiffError> {
        self.push(SymNode::Var(name), ty)
    }

    #[inline]
    pub fn dvar(&mut self, name: &'a str, channel: Option<u8>, ty: IrTy) -> Result<SymId, DiffError> {
        self.push(SymNode::DVar(name, channel), ty)
    }

    #[inline]
    pub fn tape_var(&mut self, slot: u16, ty: IrTy) -> Result<SymId, DiffError> {
        self.push(SymNode::TapeVar(slot), ty)
    }

    #[inline]
    pub fn adj_var(&mut self, slot: u16, ty: IrTy) -> Result<SymId, DiffError> {
        self.push(SymNode::AdjVar(slot), ty)
    }

    /// Reduces a vector expression to `IrTy::F32` by summing components via `dot(v, VecN(1.0))`
    /// when pulling back a scalar operand broadcast to a vector, or splats/passes through when
    /// types already match.
    pub fn reduce_to_ty(&mut self, id: SymId, target_ty: IrTy) -> Result<SymId, DiffError> {
        self.require_live(id)?;
        let src_ty = self.live_ty(id);
        if src_ty == target_ty {
            return Ok(id);
        }
        if target_ty == IrTy::F32 && is_vec_ty(src_ty) {
            if self.is_zero(id) {
                self.count_simplification();
                return self.lit_f32(0.0);
            }
            let ones = self.one(src_ty)?;
            return self.call("dot", &[id, ones], IrTy::F32);
        }
        self.splat_if_needed(id, target_ty)
    }

    /// Constructs an exact zero value of type `ty`.
    pub fn zero(&mut self, ty: IrTy) -> Result<SymId, DiffError> {
        match ty {
            IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4 => {
                let z = self.lit_f32(0.0)?;
                let (off, cnt) = self.push_args(&[z])?;
                self.push(SymNode::Construct(ty, off, cnt), ty)
            }
            IrTy::U32 => self.lit_u32(0),
            IrTy::I32 => self.lit_i32(0),
            IrTy::Bool => self.lit_bool(false),
            IrTy::Void | IrTy::F32 | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2
            | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2 | IrTy::Mat3 | IrTy::Mat4
            | IrTy::Struct(_) | IrTy::Array(..) => self.lit_f32(0.0),
        }
    }

    /// Constructs a scalar `1.0` or vector splat `VecN(1.0)`.
    pub fn one(&mut self, ty: IrTy) -> Result<SymId, DiffError> {
        match ty {
            IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4 => {
                let o = self.lit_f32(1.0)?;
                let (off, cnt) = self.push_args(&[o])?;
                self.push(SymNode::Construct(ty, off, cnt), ty)
            }
            IrTy::Void | IrTy::Bool | IrTy::F32 | IrTy::I32 | IrTy::U32 | IrTy::UVec2
            | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2
            | IrTy::Mat3 | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..) => self.lit_f32(1.0),
        }
    }

    /// Constructs a unit basis vector (e.g. `vec3(1.0, 0.0, 0.0)` for `comp == 0`).
    pub fn unit_basis(&mut self, ty: IrTy, comp: u8) -> Result<SymId, DiffError> {
        match vec_len(ty) {
            None => self.lit_f32(1.0),
            Some(n) => {
                let mut comps = [SymId(0); 4];
                let comps = comps.get_mut(..usize::from(n)).ok_or(DiffError::ArenaFull)?;
                for (i, dest) in comps.iter_mut().enumerate() {
                    *dest = self.lit_f32(if i == usize::from(comp) { 1.0 } else { 0.0 })?;
                }
                self.construct(ty, comps)
            }
        }
    }

    /// Returns `true` if `id` is algebraically known to be zero (scalar `0.0` or all-zero vector).
    pub fn is_zero(&self, id: SymId) -> bool {
        if id.index() >= self.len {
            return false;
        }
        match self.live_node(id) {
            SymNode::LitF32(v) => v == 0.0,
            SymNode::LitU32(0) | SymNode::LitI32(0) => true,
            SymNode::Construct(ty, off, cnt) if is_vec_ty(ty) && cnt > 0 => {
                self.node_args(off, cnt).iter().all(|&a| self.is_zero(a))
            }
            SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_) | SymNode::Var(_)
            | SymNode::DVar(..) | SymNode::TapeVar(_) | SymNode::AdjVar(_)
            | SymNode::Unary(..) | SymNode::Binary(..) | SymNode::Field(..)
            | SymNode::Construct(..) | SymNode::Call(..) | SymNode::Cast(..)
            | SymNode::Select { .. } => false,
        }
    }

    /// Returns `Some(f)` if `id` is a scalar `LitF32(f)`.
    #[inline]
    pub fn as_lit_f32(&self, id: SymId) -> Option<f32> {
        if id.index() >= self.len {
            return None;
        }
        match self.live_node(id) {
            SymNode::LitF32(v) => Some(v),
            SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_) | SymNode::Var(_)
            | SymNode::DVar(..) | SymNode::TapeVar(_) | SymNode::AdjVar(_)
            | SymNode::Unary(..) | SymNode::Binary(..) | SymNode::Field(..)
            | SymNode::Construct(..) | SymNode::Call(..) | SymNode::Cast(..)
            | SymNode::Select { .. } => None,
        }
    }

    /// Returns `true` if `id` is scalar `1.0` or a vector whose components are all `1.0`.
    pub fn is_one(&self, id: SymId) -> bool {
        if id.index() >= self.len {
            return false;
        }
        match self.live_node(id) {
            SymNode::LitF32(v) => v == 1.0,
            SymNode::Construct(ty, off, cnt) if is_vec_ty(ty) && cnt > 0 => {
                self.node_args(off, cnt).iter().all(|&a| self.is_one(a))
            }
            SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_) | SymNode::Var(_)
            | SymNode::DVar(..) | SymNode::TapeVar(_) | SymNode::AdjVar(_)
            | SymNode::Unary(..) | SymNode::Binary(..) | SymNode::Field(..)
            | SymNode::Construct(..) | SymNode::Call(..) | SymNode::Cast(..)
            | SymNode::Select { .. } => false,
        }
    }

    /// Returns `true` if `id` is scalar `-1.0`.
    #[inline]
    pub fn is_neg_one_scalar(&self, id: SymId) -> bool {
        self.as_lit_f32(id) == Some(-1.0)
    }

    /// Structural equality check on two symbolic expression nodes (bounded depth for fast folding).
    pub fn sym_eq(&self, a: SymId, b: SymId) -> bool {
        a.index() < self.len && b.index() < self.len && self.sym_eq_depth(a, b, 6)
    }

    fn sym_eq_depth(&self, a: SymId, b: SymId, depth: u8) -> bool {
        if a == b {
            return true;
        }
        if depth == 0 {
            return false;
        }
        match (self.live_node(a), self.live_node(b)) {
            (SymNode::LitF32(x), SymNode::LitF32(y)) => x.to_bits() == y.to_bits(),
            (SymNode::LitBool(x), SymNode::LitBool(y)) => x == y,
            (SymNode::LitU32(x), SymNode::LitU32(y)) => x == y,
            (SymNode::LitI32(x), SymNode::LitI32(y)) => x == y,
            (SymNode::Var(x), SymNode::Var(y)) => x == y,
            (SymNode::DVar(x, cx), SymNode::DVar(y, cy)) => x == y && cx == cy,
            (SymNode::TapeVar(x), SymNode::TapeVar(y)) => x == y,
            (SymNode::AdjVar(x), SymNode::AdjVar(y)) => x == y,
            (SymNode::Unary(ox, ix), SymNode::Unary(oy, iy)) => {
                ox == oy && self.sym_eq_depth(ix, iy, depth - 1)
            }
            (SymNode::Binary(ox, lx, rx), SymNode::Binary(oy, ly, ry)) => {
                ox == oy
                    && self.sym_eq_depth(lx, ly, depth - 1)
                    && self.sym_eq_depth(rx, ry, depth - 1)
            }
            (SymNode::Field(bx, fx), SymNode::Field(by, fy)) => {
                fx == fy && self.sym_eq_depth(bx, by, depth - 1)
            }
            (SymNode::Construct(tx, ox, cx), SymNode::Construct(ty, oy, cy)) => {
                tx == ty
                    && cx == cy
                    && self.node_args(ox, cx)
                        .iter()
                        .zip(self.node_args(oy, cy).iter())
                        .all(|(&x, &y)| self.sym_eq_depth(x, y, depth - 1))
            }
            (SymNode::Call(nx, ox, cx), SymNode::Call(ny, oy, cy)) => {
                nx == ny
                    && cx == cy
                    && self.node_args(ox, cx)
                        .iter()
                        .zip(self.node_args(oy, cy).iter())
                        .all(|(&x, &y)| self.sym_eq_depth(x, y, depth - 1))
            }
            (SymNode::Cast(tx, ix), SymNode::Cast(ty, iy)) => {
                tx == ty && self.sym_eq_depth(ix, iy, depth - 1)
            }
            (
                SymNode::Select { kind: kx, cond: cx, then_val: tx, else_val: ex },
                SymNode::Select { kind: ky, cond: cy, then_val: ty, else_val: ey },
            ) => {
                kx == ky
                    && self.sym_eq_depth(cx, cy, depth - 1)
                    && self.sym_eq_depth(tx, ty, depth - 1)
                    && self.sym_eq_depth(ex, ey, depth - 1)
            }
            (SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_)
            | SymNode::LitI32(_) | SymNode::Var(_) | SymNode::DVar(..) | SymNode::TapeVar(_)
            | SymNode::AdjVar(_) | SymNode::Unary(..) | SymNode::Binary(..)
            | SymNode::Field(..) | SymNode::Construct(..) | SymNode::Call(..)
            | SymNode::Cast(..) | SymNode::Select { .. }, _) => false,
        }
    }

    /// If `id` is a unit basis vector (exactly one component `1.0` and all others `0.0`), returns
    /// `Some(comp_idx)`.
    pub fn as_unit_basis(&self, id: SymId) -> Option<(IrTy, u8)> {
        if id.index() >= self.len {
            return None;
        }
        let SymNode::Construct(ty, off, cnt) = self.live_node(id) else {
            return None;
        };
        if cnt != vec_len(ty)? {
            return None;
        }
        let args = self.node_args(off, cnt);
        let mut found: Option<u8> = None;
        for (i, &a) in (0..cnt).zip(args) {
            if self.is_one(a) {
                if found.is_some() {
                    return None;
                }
                found = Some(i);
            } else if !self.is_zero(a) {
                return None;
            }
        }
        found.map(|c| (ty, c))
    }

    /// If `id` is a scalar-typed expression that should be promoted to `target_vec_ty` for a
    /// componentwise comparison (`x > lo`), splats it cleanly.
    fn splat_if_needed(&mut self, id: SymId, target_ty: IrTy) -> Result<SymId, DiffError> {
        if self.live_ty(id) == target_ty || !is_vec_ty(target_ty) {
            return Ok(id);
        }
        let (off, cnt) = self.push_args(&[id])?;
        self.push(SymNode::Construct(target_ty, off, cnt), target_ty)
    }

    /// Negation preserves signed zero, including in primal expressions.
    pub fn neg(&mut self, a: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        if let Some(v) = self.as_lit_f32(a) {
            self.count_simplification();
            return self.lit_f32(-v);
        }
        if let SymNode::Unary(IrUnaryOp::Neg, inner) = self.live_node(a) {
            self.count_simplification();
            return Ok(inner);
        }
        let ty = self.live_ty(a);
        self.push(SymNode::Unary(IrUnaryOp::Neg, a), ty)
    }

    /// Algebraic addition (`0 + b -> b`, `a + 0 -> a`, `a + a -> 2 * a`, constant folding).
    pub fn add(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        self.require_live(b)?;
        let res_ty = combine_arith_ty(self.live_ty(a), self.live_ty(b));
        if self.is_zero(a) {
            self.count_simplification();
            return self.splat_if_needed(b, res_ty);
        }
        if self.is_zero(b) {
            self.count_simplification();
            return self.splat_if_needed(a, res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.count_simplification();
            return self.lit_f32(x + y);
        }
        if let (SymNode::LitU32(x), SymNode::LitU32(y)) =
            (self.live_node(a), self.live_node(b))
        {
            self.count_simplification();
            return self.lit_u32(x.wrapping_add(y));
        }
        if let (SymNode::LitI32(x), SymNode::LitI32(y)) =
            (self.live_node(a), self.live_node(b))
        {
            self.count_simplification();
            return self.lit_i32(x.wrapping_add(y));
        }
        if matches!(self.live_node(b), SymNode::Unary(IrUnaryOp::Neg, inner) if self.sym_eq(a, inner))
            || matches!(self.live_node(a), SymNode::Unary(IrUnaryOp::Neg, inner) if self.sym_eq(inner, b))
        {
            self.count_simplification();
            return self.zero(res_ty);
        }
        if is_diff_ty(res_ty) && self.sym_eq(a, b) {
            self.count_simplification();
            let two = self.lit_f32(2.0)?;
            return self.mul(two, a);
        }
        self.push(SymNode::Binary(IrBinOp::Add, a, b), res_ty)
    }

    /// Algebraic subtraction (`a - 0 -> a`, `0 - b -> -b`, `a - a -> 0`, constant folding).
    pub fn sub(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        self.require_live(b)?;
        let res_ty = combine_arith_ty(self.live_ty(a), self.live_ty(b));
        if self.is_zero(b) {
            self.count_simplification();
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_zero(a) {
            self.count_simplification();
            let nb = self.neg(b)?;
            return self.splat_if_needed(nb, res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.count_simplification();
            return self.lit_f32(x - y);
        }
        if self.sym_eq(a, b) {
            self.count_simplification();
            return self.zero(res_ty);
        }
        self.push(SymNode::Binary(IrBinOp::Sub, a, b), res_ty)
    }

    /// Algebraic multiplication (`0 * x -> 0`, `1 * x -> x`, `-1 * x -> -x`, constant folding).
    pub fn mul(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        self.require_live(b)?;
        let res_ty = combine_arith_ty(self.live_ty(a), self.live_ty(b));
        if self.is_zero(a) || self.is_zero(b) {
            self.count_simplification();
            return self.zero(res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.count_simplification();
            return self.lit_f32(x * y);
        }
        if self.is_one(a) {
            self.count_simplification();
            return self.splat_if_needed(b, res_ty);
        }
        if self.is_one(b) {
            self.count_simplification();
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_neg_one_scalar(a) {
            self.count_simplification();
            let nb = self.neg(b)?;
            return self.splat_if_needed(nb, res_ty);
        }
        if self.is_neg_one_scalar(b) {
            self.count_simplification();
            let na = self.neg(a)?;
            return self.splat_if_needed(na, res_ty);
        }
        // Fold `c1 * (c2 * x) -> (c1 * c2) * x`.
        if let (Some(c1), SymNode::Binary(IrBinOp::Mul, bl, br)) =
            (self.as_lit_f32(a), self.live_node(b))
        {
            if let Some(c2) = self.as_lit_f32(bl) {
                self.count_simplification();
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, br);
            }
            if let Some(c2) = self.as_lit_f32(br) {
                self.count_simplification();
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, bl);
            }
        }
        if let (Some(c2), SymNode::Binary(IrBinOp::Mul, al, ar)) =
            (self.as_lit_f32(b), self.live_node(a))
        {
            if let Some(c1) = self.as_lit_f32(al) {
                self.count_simplification();
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, ar);
            }
            if let Some(c1) = self.as_lit_f32(ar) {
                self.count_simplification();
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, al);
            }
        }
        self.push(SymNode::Binary(IrBinOp::Mul, a, b), res_ty)
    }

    /// Algebraic division (`0 / x -> 0`, `x / 1 -> x`, `x / -1 -> -x`, constant folding).
    pub fn div(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        self.require_live(b)?;
        if matches!(self.live_ty(a), IrTy::I32 | IrTy::U32) {
            return self.binary(IrBinOp::Div, a, b);
        }
        let res_ty = combine_arith_ty(self.live_ty(a), self.live_ty(b));
        if self.is_zero(a) {
            self.count_simplification();
            return self.zero(res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            if y != 0.0 {
                self.count_simplification();
                return self.lit_f32(x / y);
            }
        }
        if self.is_one(b) {
            self.count_simplification();
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_neg_one_scalar(b) {
            self.count_simplification();
            let na = self.neg(a)?;
            return self.splat_if_needed(na, res_ty);
        }
        self.push(SymNode::Binary(IrBinOp::Div, a, b), res_ty)
    }

    /// Preserve primal operations, including integer zero divisors. Algebraic
    /// identities for inactive tangents apply only during derivative construction.
    pub fn binary(&mut self, op: IrBinOp, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        self.require_live(a)?;
        self.require_live(b)?;
        match op {
            IrBinOp::Eq
            | IrBinOp::Ne
            | IrBinOp::Lt
            | IrBinOp::Le
            | IrBinOp::Gt
            | IrBinOp::Ge
            | IrBinOp::And
            | IrBinOp::Or => self.push(SymNode::Binary(op, a, b), IrTy::Bool),
            IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div
            | IrBinOp::Rem | IrBinOp::BitAnd | IrBinOp::BitOr | IrBinOp::BitXor
            | IrBinOp::Shl | IrBinOp::Shr => {
                let res_ty = combine_arith_ty(self.live_ty(a), self.live_ty(b));
                self.push(SymNode::Binary(op, a, b), res_ty)
            }
        }
    }

    /// Field / vector swizzle with algebraic projection collapsing (`vec3(a, b, c).x -> a`,
    /// `vec3(0).xy -> vec2(0)`).
    pub fn field(&mut self, base: SymId, name: &'a str) -> Result<SymId, DiffError> {
        self.require_live(base)?;
        if let Some(width) = vec_len(self.live_ty(base)) {
            if !(1..=4).contains(&name.len()) {
                return Err(DiffError::UnsupportedExpr("invalid swizzle length"));
            }
            // Check before folding a scalar splat, which would otherwise
            // turn even vec2(x).z into x and hide the invalid projection.
            for ch in name.bytes() {
                let lane = comp_index(ch).ok_or(DiffError::UnsupportedExpr("swizzle"))?;
                if lane >= width {
                    return Err(DiffError::UnsupportedExpr("swizzle out of range"));
                }
            }
        }
        let fty = swizzle_ty(name);
        if let SymNode::Construct(cty, off, cnt) = self.live_node(base) {
            if !is_vec_ty(cty) || self.node_args(off, cnt).iter().any(|&arg| is_vec_ty(self.live_ty(arg))) {
                return self.push(SymNode::Field(base, name), fty);
            }
            let args = self.node_args(off, cnt);
            let mut extracted = [SymId(0); 4];
            let extracted = extracted.get_mut(..name.len())
                .ok_or(DiffError::UnsupportedExpr("invalid swizzle length"))?;
            for (dest, ch) in extracted.iter_mut().zip(name.bytes()) {
                let lane = comp_index(ch).ok_or(DiffError::UnsupportedExpr("swizzle"))?;
                let index = if cnt == 1 { 0 } else { usize::from(lane) };
                let Some(&arg) = args.get(index) else {
                    return self.push(SymNode::Field(base, name), fty);
                };
                *dest = arg;
            }
            self.count_simplification();
            if let [only] = extracted {
                return Ok(*only);
            }
            return self.construct(fty, extracted);
        }
        self.push(SymNode::Field(base, name), fty)
    }

    /// Keep the sign of each zero component through construction and projection.
    pub fn construct(&mut self, ty: IrTy, items: &[SymId]) -> Result<SymId, DiffError> {
        let (off, cnt) = self.push_args(items)?;
        self.push(SymNode::Construct(ty, off, cnt), ty)
    }

    /// Builtin / helper call with algebraic simplification (`dot(v, e_i) -> v.i`, `dot(0, v) -> 0`,
    /// `pow(x, 0) -> 1`, `pow(x, 1) -> x`).
    pub fn call(&mut self, name: &'a str, items: &[SymId], ret_ty: IrTy) -> Result<SymId, DiffError> {
        if let [a, b] = items {
            self.require_live(*a)?;
            self.require_live(*b)?;
        }
        if let ("dot", &[a, b]) = (name, items) {
            if self.is_zero(a) || self.is_zero(b) {
                self.count_simplification();
                return self.lit_f32(0.0);
            }
            if let Some((_, comp)) = self.as_unit_basis(b) {
                self.count_simplification();
                return self.field(a, comp_name(comp));
            }
            if let Some((_, comp)) = self.as_unit_basis(a) {
                self.count_simplification();
                return self.field(b, comp_name(comp));
            }
        }
        if let ("pow", &[base, exponent]) = (name, items) {
            if let Some(p) = self.as_lit_f32(exponent) {
                if p == 0.0 {
                    self.count_simplification();
                    return self.one(ret_ty);
                }
                if p == 1.0 {
                    self.count_simplification();
                    return Ok(base);
                }
            }
        }
        self.primal_call(name, items, ret_ty)
    }

    // Even a zero coefficient in a primal dot product can multiply infinity.
    fn primal_call(&mut self, name: &'a str, items: &[SymId], ret_ty: IrTy) -> Result<SymId, DiffError> {
        let (off, cnt) = self.push_args(items)?;
        self.push(SymNode::Call(name, off, cnt), ret_ty)
    }

    /// Conditional selection (`select(false_val, true_val, cond)`), folding constant conditions
    /// and identical branches (`select(x, x, c) -> x`).
    pub fn select(
        &mut self,
        kind: SymSelectKind,
        cond: SymId,
        then_val: SymId,
        else_val: SymId,
    ) -> Result<SymId, DiffError> {
        self.require_live(cond)?;
        self.require_live(then_val)?;
        self.require_live(else_val)?;
        if let SymNode::LitBool(b) = self.live_node(cond) {
            self.count_simplification();
            return Ok(if b { then_val } else { else_val });
        }
        if self.sym_eq(then_val, else_val) {
            self.count_simplification();
            return Ok(then_val);
        }
        let ty = self.live_ty(then_val);
        self.push(SymNode::Select { kind, cond, then_val, else_val }, ty)
    }

    /// Lowers a primal [`IrExpr`] into this arena (without differentiation).
    pub fn lower_expr(&mut self, expr: &IrExpr<'a>, env: &TypeEnv<'a>) -> Result<SymId, DiffError> {
        self.lower_expr_at(expr, env, MAX_EXPR_DEPTH)
    }

    fn lower_expr_at(
        &mut self,
        expr: &IrExpr<'a>,
        env: &TypeEnv<'a>,
        depth: u8,
    ) -> Result<SymId, DiffError> {
        let next = depth.checked_sub(1).ok_or(DiffError::UnsupportedExpr("expression too deep"))?;
        match expr {
            IrExpr::LitF32(v) => self.lit_f32(*v),
            IrExpr::LitU32(v) => self.lit_u32(*v),
            IrExpr::LitI32(v) => self.lit_i32(*v),
            IrExpr::LitBool(b) => self.lit_bool(*b),
            IrExpr::Var(name) => {
                let ty = env.get(name).unwrap_or(IrTy::F32);
                self.var(name, ty)
            }
            IrExpr::Unary(op, inner) => {
                let a = self.lower_expr_at(inner, env, next)?;
                match op {
                    IrUnaryOp::Neg => self.neg(a),
                    IrUnaryOp::Not => self.push(SymNode::Unary(IrUnaryOp::Not, a), IrTy::Bool),
                    IrUnaryOp::BitNot => {
                        let ty = self.live_ty(a);
                        self.push(SymNode::Unary(IrUnaryOp::BitNot, a), ty)
                    }
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                let a = self.lower_expr_at(lhs, env, next)?;
                let b = self.lower_expr_at(rhs, env, next)?;
                self.binary(*op, a, b)
            }
            IrExpr::Field(base, field) => {
                let b = self.lower_expr_at(base, env, next)?;
                self.field(b, field)
            }
            IrExpr::Construct(ty, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("constructor > 8 args"));
                }
                let lowered = lowered.get_mut(..args.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, a) in lowered.iter_mut().zip(args.iter()) {
                    *dest = self.lower_expr_at(a, env, next)?;
                }
                self.construct(*ty, lowered)
            }
            IrExpr::Call(name, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("call > 8 args"));
                }
                let lowered = lowered.get_mut(..args.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, a) in lowered.iter_mut().zip(args.iter()) {
                    *dest = self.lower_expr_at(a, env, next)?;
                }
                let ret_ty = infer_call_ret_ty(name, lowered, self);
                self.primal_call(name, lowered, ret_ty)
            }
            IrExpr::Cast(ty, inner) => {
                let a = self.lower_expr_at(inner, env, next)?;
                self.push(SymNode::Cast(*ty, a), *ty)
            }
            IrExpr::Select { cond, then_val, else_val } => {
                let c = self.lower_expr_at(cond, env, next)?;
                let t = self.lower_expr_at(then_val, env, next)?;
                let f = self.lower_expr_at(else_val, env, next)?;
                self.select(SymSelectKind::ScalarCond, c, t, f)
            }
            IrExpr::Index(_, _) => Err(DiffError::UnsupportedExpr("index")),
            IrExpr::Sample2d { .. } => Err(DiffError::UnsupportedExpr("sample2d")),
            IrExpr::Load2d { .. } => Err(DiffError::UnsupportedExpr("load2d")),
            IrExpr::LoadTexel2d { .. } => Err(DiffError::UnsupportedExpr("load_texel2d")),
            IrExpr::Store2d { .. } => Err(DiffError::UnsupportedExpr("store2d")),
            IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. } => {
                Err(DiffError::UnsupportedExpr("ray_query"))
            }
            IrExpr::BufferLen(_) => Err(DiffError::UnsupportedExpr("buffer_len")),
            IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_) | IrExpr::ThreadGroup(_) => {
                Err(DiffError::UnsupportedExpr("thread_builtin"))
            }
        }
    }

    /// Simultaneously lowers and symbolically differentiates `expr` with respect to `seeds`,
    /// returning `(primal_id, deriv_id)` with full algebraic simplification.
    pub fn differentiate_expr(
        &mut self,
        expr: &IrExpr<'a>,
        env: &TypeEnv<'a>,
        seeds: &DiffSeeds<'a>,
    ) -> Result<(SymId, SymId), DiffError> {
        self.differentiate_expr_at(expr, env, seeds, MAX_EXPR_DEPTH)
    }

    fn differentiate_expr_at(
        &mut self,
        expr: &IrExpr<'a>,
        env: &TypeEnv<'a>,
        seeds: &DiffSeeds<'a>,
        depth: u8,
    ) -> Result<(SymId, SymId), DiffError> {
        let next = depth.checked_sub(1).ok_or(DiffError::UnsupportedExpr("expression too deep"))?;
        match expr {
            IrExpr::LitF32(v) => {
                let p = self.lit_f32(*v)?;
                let d = self.lit_f32(0.0)?;
                Ok((p, d))
            }
            IrExpr::LitU32(v) => {
                let p = self.lit_u32(*v)?;
                let d = self.lit_u32(0)?;
                Ok((p, d))
            }
            IrExpr::LitI32(v) => {
                let p = self.lit_i32(*v)?;
                let d = self.lit_i32(0)?;
                Ok((p, d))
            }
            IrExpr::LitBool(b) => {
                let p = self.lit_bool(*b)?;
                let d = self.lit_bool(false)?;
                Ok((p, d))
            }
            IrExpr::Var(name) => {
                let ty = env.get(name).unwrap_or(IrTy::F32);
                let p = self.var(name, ty)?;
                let d = match seeds.get(name) {
                    Some(seed_id) => {
                        self.require_live(seed_id)?;
                        seed_id
                    }
                    None => self.zero(ty)?,
                };
                Ok((p, d))
            }
            IrExpr::Unary(op, inner) => {
                let (p, dp) = self.differentiate_expr_at(inner, env, seeds, next)?;
                match op {
                    IrUnaryOp::Neg => {
                        let np = self.neg(p)?;
                        let nd = self.neg(dp)?;
                        Ok((np, nd))
                    }
                    IrUnaryOp::Not => {
                        let np = self.push(SymNode::Unary(IrUnaryOp::Not, p), IrTy::Bool)?;
                        let nd = self.lit_bool(false)?;
                        Ok((np, nd))
                    }
                    IrUnaryOp::BitNot => {
                        let ty = self.live_ty(p);
                        let np = self.push(SymNode::Unary(IrUnaryOp::BitNot, p), ty)?;
                        let nd = self.zero(ty)?;
                        Ok((np, nd))
                    }
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                let (a, da) = self.differentiate_expr_at(lhs, env, seeds, next)?;
                let (b, db) = self.differentiate_expr_at(rhs, env, seeds, next)?;
                let p = self.binary(*op, a, b)?;
                let d = match op {
                    IrBinOp::Add => self.add(da, db)?,
                    IrBinOp::Sub => self.sub(da, db)?,
                    IrBinOp::Mul => {
                        // Product rule: `d(a * b) = da * b + a * db`, specialized to
                        // `d(a * a) = 2 * a * da` when operands are structurally equal!
                        if self.sym_eq(a, b) && self.sym_eq(da, db) {
                            self.count_simplification();
                            let two = self.lit_f32(2.0)?;
                            let two_a = self.mul(two, a)?;
                            self.mul(two_a, da)?
                        } else {
                            let t1 = self.mul(da, b)?;
                            let t2 = self.mul(a, db)?;
                            self.add(t1, t2)?
                        }
                    }
                    IrBinOp::Div => {
                        // Quotient rule: `d(a / b) = (da * b - a * db) / (b * b)`,
                        // specialized to `da / b` when `db == 0`!
                        if self.is_zero(db) {
                            self.count_simplification();
                            self.div(da, b)?
                        } else if self.is_zero(da) {
                            self.count_simplification();
                            let num = self.mul(a, db)?;
                            let neg_num = self.neg(num)?;
                            let b2 = self.mul(b, b)?;
                            self.div(neg_num, b2)?
                        } else {
                            let t1 = self.mul(da, b)?;
                            let t2 = self.mul(a, db)?;
                            let num = self.sub(t1, t2)?;
                            let b2 = self.mul(b, b)?;
                            self.div(num, b2)?
                        }
                    }
                    IrBinOp::Rem | IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le
                    | IrBinOp::Gt | IrBinOp::Ge | IrBinOp::And | IrBinOp::Or | IrBinOp::BitAnd
                    | IrBinOp::BitOr | IrBinOp::BitXor | IrBinOp::Shl | IrBinOp::Shr => {
                        self.zero(self.live_ty(p))?
                    }
                };
                Ok((p, d))
            }
            IrExpr::Field(base, field) => {
                let (b, db) = self.differentiate_expr_at(base, env, seeds, next)?;
                let p = self.field(b, field)?;
                let d = self.field(db, field)?;
                Ok((p, d))
            }
            IrExpr::Construct(ty, args) => {
                let mut ps = [SymId(0); 8];
                let mut ds = [SymId(0); 8];
                if args.len() > ps.len() {
                    return Err(DiffError::UnsupportedExpr("constructor > 8 args"));
                }
                let ps = ps.get_mut(..args.len()).ok_or(DiffError::ArenaFull)?;
                let ds = ds.get_mut(..args.len()).ok_or(DiffError::ArenaFull)?;
                for ((p, d), a) in ps.iter_mut().zip(ds.iter_mut()).zip(args.iter()) {
                    (*p, *d) = self.differentiate_expr_at(a, env, seeds, next)?;
                }
                let p = self.construct(*ty, ps)?;
                let d = if is_diff_ty(*ty) {
                    self.construct(*ty, ds)?
                } else {
                    self.zero(*ty)?
                };
                Ok((p, d))
            }
            IrExpr::Cast(ty, inner) => {
                let (a, da) = self.differentiate_expr_at(inner, env, seeds, next)?;
                let p = self.push(SymNode::Cast(*ty, a), *ty)?;
                let d = if *ty == IrTy::F32 && self.live_ty(a) == IrTy::F32 {
                    da
                } else {
                    self.zero(*ty)?
                };
                Ok((p, d))
            }
            IrExpr::Call(name, args) => self.differentiate_call(name, args, env, seeds, next),
            IrExpr::Select { cond, then_val, else_val } => {
                let c = self.lower_expr_at(cond, env, next)?;
                let (pt, dt) = self.differentiate_expr_at(then_val, env, seeds, next)?;
                let (pf, df) = self.differentiate_expr_at(else_val, env, seeds, next)?;
                let p = self.select(SymSelectKind::ScalarCond, c, pt, pf)?;
                let d = self.select(SymSelectKind::ScalarCond, c, dt, df)?;
                Ok((p, d))
            }
            IrExpr::Index(_, _) => Err(DiffError::UnsupportedExpr("index")),
            IrExpr::Sample2d { .. } => Err(DiffError::UnsupportedExpr("sample2d")),
            IrExpr::Load2d { .. } => Err(DiffError::UnsupportedExpr("load2d")),
            IrExpr::LoadTexel2d { .. } => Err(DiffError::UnsupportedExpr("load_texel2d")),
            IrExpr::Store2d { .. } => Err(DiffError::UnsupportedExpr("store2d")),
            IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. } => {
                Err(DiffError::UnsupportedExpr("ray_query"))
            }
            IrExpr::BufferLen(_) => Err(DiffError::UnsupportedExpr("buffer_len")),
            IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_) | IrExpr::ThreadGroup(_) => {
                Err(DiffError::UnsupportedExpr("thread_builtin"))
            }
        }
    }

    fn differentiate_call(
        &mut self,
        name: &'a str,
        args: &'a [IrExpr<'a>],
        env: &TypeEnv<'a>,
        seeds: &DiffSeeds<'a>,
        next: u8,
    ) -> Result<(SymId, SymId), DiffError> {
        let mut ps = [SymId(0); 8];
        let mut ds = [SymId(0); 8];
        if args.len() > ps.len() {
            return Err(DiffError::UnsupportedExpr("call > 8 args"));
        }
        let mut all_zero = true;
        for ((p, d), a) in ps.iter_mut().zip(ds.iter_mut()).zip(args) {
            (*p, *d) = self.differentiate_expr_at(a, env, seeds, next)?;
            if !self.is_zero(*d) {
                all_zero = false;
            }
        }
        let p_slice = ps.get(..args.len()).ok_or(DiffError::ArenaFull)?;
        let ret_ty = infer_call_ret_ty(name, p_slice, self);
        let primal = self.primal_call(name, p_slice, ret_ty)?;

        // Fast path: if ALL arguments have zero derivative, ANY pure function (including user
        // helper calls like `fresnel_schlick(vdh, f0)` inside `ggx_spec` when differentiating
        // w.r.t. `rough`!) has exact derivative `0`.
        if all_zero {
            self.count_simplification();
            let z = self.zero(ret_ty)?;
            return Ok((primal, z));
        }

        let [p0, p1, p2, ..] = ps;
        let [d0, d1, d2, ..] = ds;
        let deriv = match (name, args.len()) {
            ("sin", 1) => {
                // `d(sin(u)) = cos(u) * du`
                let c = self.call("cos", &[p0], ret_ty)?;
                self.mul(c, d0)?
            }
            ("cos", 1) => {
                // `d(cos(u)) = -sin(u) * du`
                let s = self.call("sin", &[p0], ret_ty)?;
                let ns = self.neg(s)?;
                self.mul(ns, d0)?
            }
            ("tan", 1) => {
                // `d(tan(u)) = du / (cos(u) * cos(u))`
                let c = self.call("cos", &[p0], ret_ty)?;
                let c2 = self.mul(c, c)?;
                self.div(d0, c2)?
            }
            ("exp", 1) => {
                // `d(exp(u)) = exp(u) * du`
                self.mul(primal, d0)?
            }
            ("exp2", 1) => {
                // `d(exp2(u)) = exp2(u) * ln(2) * du`
                let ln2 = self.lit_f32(core::f32::consts::LN_2)?;
                let k = self.mul(primal, ln2)?;
                self.mul(k, d0)?
            }
            ("log" | "ln", 1) => {
                // `d(ln(u)) = du / u`
                self.div(d0, p0)?
            }
            ("log2", 1) => {
                // `d(log2(u)) = du / (u * ln(2))`
                let ln2 = self.lit_f32(core::f32::consts::LN_2)?;
                let denom = self.mul(p0, ln2)?;
                self.div(d0, denom)?
            }
            ("sqrt", 1) => {
                // `d(sqrt(u)) = (0.5 * du) / sqrt(u)`
                let half = self.lit_f32(0.5)?;
                let num = self.mul(half, d0)?;
                self.div(num, primal)?
            }
            ("rsqrt", 1) => {
                // `d(u^{-1/2}) = -0.5 * du / (u * sqrt(u))`
                let neg_half = self.lit_f32(-0.5)?;
                let num = self.mul(neg_half, d0)?;
                let sq = self.call("sqrt", &[p0], ret_ty)?;
                let denom = self.mul(p0, sq)?;
                self.div(num, denom)?
            }
            ("abs", 1) => {
                // `d(abs(u)) = sign(u) * du` (exact subgradient, works for scalar and vector!)
                let s = self.call("sign", &[p0], ret_ty)?;
                self.mul(s, d0)?
            }
            ("pow", 2) => {
                let (u, v) = (p0, p1);
                let (du, dv) = (d0, d1);
                if self.is_zero(dv) {
                    // Power rule with constant exponent: `v * pow(u, v - 1) * du`
                    let one = self.lit_f32(1.0)?;
                    let vm1 = self.sub(v, one)?;
                    let up = self.call("pow", &[u, vm1], ret_ty)?;
                    let t = self.mul(v, up)?;
                    self.mul(t, du)?
                } else if self.is_zero(du) {
                    // Exponential rule with constant base: `pow(u, v) * log(u) * dv`
                    let lu = self.call("log", &[u], ret_ty)?;
                    let t = self.mul(primal, lu)?;
                    self.mul(t, dv)?
                } else {
                    // General `pow(u, v)`: `pow(u, v) * (dv * log(u) + v * du / u)`
                    let lu = self.call("log", &[u], ret_ty)?;
                    let t1 = self.mul(dv, lu)?;
                    let vdu = self.mul(v, du)?;
                    let t2 = self.div(vdu, u)?;
                    let sum = self.add(t1, t2)?;
                    self.mul(primal, sum)?
                }
            }
            ("max", 2) => {
                let kind = if is_vec_ty(ret_ty) {
                    SymSelectKind::ComponentCond
                } else {
                    SymSelectKind::ScalarCond
                };
                let b_cmp = self.splat_if_needed(p1, ret_ty)?;
                let da_v = self.splat_if_needed(d0, ret_ty)?;
                let db_v = self.splat_if_needed(d1, ret_ty)?;
                let cond = self.binary(IrBinOp::Ge, p0, b_cmp)?;
                self.select(kind, cond, da_v, db_v)?
            }
            ("min", 2) => {
                let kind = if is_vec_ty(ret_ty) {
                    SymSelectKind::ComponentCond
                } else {
                    SymSelectKind::ScalarCond
                };
                let b_cmp = self.splat_if_needed(p1, ret_ty)?;
                let da_v = self.splat_if_needed(d0, ret_ty)?;
                let db_v = self.splat_if_needed(d1, ret_ty)?;
                let cond = self.binary(IrBinOp::Le, p0, b_cmp)?;
                self.select(kind, cond, da_v, db_v)?
            }
            ("clamp", 3) => {
                let (x, lo, hi) = (p0, p1, p2);
                let (dx, dlo, dhi) = (d0, d1, d2);
                let lo_c = self.splat_if_needed(lo, ret_ty)?;
                let hi_c = self.splat_if_needed(hi, ret_ty)?;
                let zero = self.zero(ret_ty)?;
                if self.is_zero(dlo) && self.is_zero(dhi) {
                    if is_vec_ty(ret_ty) {
                        let gt_lo = self.binary(IrBinOp::Gt, x, lo_c)?;
                        let lt_hi = self.binary(IrBinOp::Lt, x, hi_c)?;
                        let inner = self.select(SymSelectKind::ComponentCond, gt_lo, dx, zero)?;
                        self.select(SymSelectKind::ComponentCond, lt_hi, inner, zero)?
                    } else {
                        let gt_lo = self.binary(IrBinOp::Gt, x, lo_c)?;
                        let lt_hi = self.binary(IrBinOp::Lt, x, hi_c)?;
                        let in_range = self.binary(IrBinOp::And, gt_lo, lt_hi)?;
                        self.select(SymSelectKind::ScalarCond, in_range, dx, zero)?
                    }
                } else {
                    let kind = if is_vec_ty(ret_ty) {
                        SymSelectKind::ComponentCond
                    } else {
                        SymSelectKind::ScalarCond
                    };
                    let dlo_v = self.splat_if_needed(dlo, ret_ty)?;
                    let dhi_v = self.splat_if_needed(dhi, ret_ty)?;
                    let ge_hi = self.binary(IrBinOp::Ge, x, hi_c)?;
                    let le_lo = self.binary(IrBinOp::Le, x, lo_c)?;
                    let upper = self.select(kind, ge_hi, dhi_v, dx)?;
                    self.select(kind, le_lo, dlo_v, upper)?
                }
            }
            ("saturate", 1) => {
                let x = p0;
                let dx = d0;
                let zero = self.zero(ret_ty)?;
                let one = self.one(ret_ty)?;
                if is_vec_ty(ret_ty) {
                    let gt0 = self.binary(IrBinOp::Gt, x, zero)?;
                    let lt1 = self.binary(IrBinOp::Lt, x, one)?;
                    let inner = self.select(SymSelectKind::ComponentCond, gt0, dx, zero)?;
                    self.select(SymSelectKind::ComponentCond, lt1, inner, zero)?
                } else {
                    let gt0 = self.binary(IrBinOp::Gt, x, zero)?;
                    let lt1 = self.binary(IrBinOp::Lt, x, one)?;
                    let in_range = self.binary(IrBinOp::And, gt0, lt1)?;
                    self.select(SymSelectKind::ScalarCond, in_range, dx, zero)?
                }
            }
            ("mix" | "lerp", 3) => {
                // `d(a + (b - a) * t) = da * (1 - t) + db * t + (b - a) * dt`
                let (a, b, t) = (p0, p1, p2);
                let (da, db, dt) = (d0, d1, d2);
                let one = self.one(self.live_ty(t))?;
                let omt = self.sub(one, t)?;
                let term_a = self.mul(da, omt)?;
                let term_b = self.mul(db, t)?;
                let bma = self.sub(b, a)?;
                let term_t = self.mul(bma, dt)?;
                let s1 = self.add(term_a, term_b)?;
                self.add(s1, term_t)?
            }
            ("fma", 3) => {
                // `d(a * b + c) = da * b + a * db + dc`
                let t1 = self.mul(d0, p1)?;
                let t2 = self.mul(p0, d1)?;
                let s = self.add(t1, t2)?;
                self.add(s, d2)?
            }
            ("smoothstep", 3) => {
                // `t = clamp((x - e0) / (e1 - e0), 0, 1); d = 6 * t * (1 - t) * dt`
                let (e0, e1, x) = (p0, p1, p2);
                let (de0, de1, dx) = (d0, d1, d2);
                let span = self.sub(e1, e0)?;
                let xme0 = self.sub(x, e0)?;
                let raw_t = self.div(xme0, span)?;
                let z = self.zero(ret_ty)?;
                let o = self.one(ret_ty)?;
                let t = self.call("clamp", &[raw_t, z, o], ret_ty)?;
                let dspan = self.sub(de1, de0)?;
                let tdspan = self.mul(t, dspan)?;
                let dx_m_de0 = self.sub(dx, de0)?;
                let num = self.sub(dx_m_de0, tdspan)?;
                let dt = self.div(num, span)?;
                let six = self.lit_f32(6.0)?;
                let omt = self.sub(o, t)?;
                let st = self.mul(six, t)?;
                let slope = self.mul(st, omt)?;
                self.mul(slope, dt)?
            }
            ("dot", 2) => {
                // `d(dot(a, b)) = dot(da, b) + dot(a, db)`
                let t1 = self.call("dot", &[d0, p1], IrTy::F32)?;
                let t2 = self.call("dot", &[p0, d1], IrTy::F32)?;
                self.add(t1, t2)?
            }
            ("length", 1) => {
                // `d(length(v)) = dot(v, dv) / max(length(v), 1e-12)`
                let num = self.call("dot", &[p0, d0], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[primal, eps], IrTy::F32)?;
                self.div(num, safe_len)?
            }
            ("distance", 2) => {
                // `d(length(a - b)) = dot(a - b, da - db) / max(length(a - b), 1e-12)`
                let diff = self.sub(p0, p1)?;
                let ddiff = self.sub(d0, d1)?;
                let num = self.call("dot", &[diff, ddiff], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[primal, eps], IrTy::F32)?;
                self.div(num, safe_len)?
            }
            ("normalize", 1) => {
                // `d(v / ||v||) = (dv - v_hat * dot(v_hat, dv)) / max(||v||, 1e-12)`
                let raw_len = self.call("length", &[p0], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[raw_len, eps], IrTy::F32)?;
                let proj = self.call("dot", &[primal, d0], IrTy::F32)?;
                let proj_vec = self.mul(primal, proj)?;
                let perp = self.sub(d0, proj_vec)?;
                self.div(perp, safe_len)?
            }
            ("cross", 2) => {
                // `d(cross(a, b)) = cross(da, b) + cross(a, db)`
                let t1 = if self.is_zero(d0) {
                    self.zero(IrTy::Vec3)?
                } else {
                    self.call("cross", &[d0, p1], IrTy::Vec3)?
                };
                let t2 = if self.is_zero(d1) {
                    self.zero(IrTy::Vec3)?
                } else {
                    self.call("cross", &[p0, d1], IrTy::Vec3)?
                };
                self.add(t1, t2)?
            }
            ("reflect", 2) => {
                // `reflect(i, n) = i - 2 * dot(n, i) * n`
                // `d = di - 2 * ((dot(dn, i) + dot(n, di)) * n + dot(n, i) * dn)`
                let (i_v, n_v) = (p0, p1);
                let (di, dn) = (d0, d1);
                let d_dni = self.call("dot", &[dn, i_v], IrTy::F32)?;
                let d_ndi = self.call("dot", &[n_v, di], IrTy::F32)?;
                let d_dot = self.add(d_dni, d_ndi)?;
                let t1 = self.mul(n_v, d_dot)?;
                let ni = self.call("dot", &[n_v, i_v], IrTy::F32)?;
                let t2 = self.mul(dn, ni)?;
                let sum = self.add(t1, t2)?;
                let two = self.lit_f32(2.0)?;
                let scaled = self.mul(two, sum)?;
                self.sub(di, scaled)?
            }
            ("floor" | "ceil" | "round" | "trunc" | "sign" | "step", _) => self.zero(ret_ty)?,
            ("fract" | "frac", 1) => d0,
            _ => return Err(DiffError::unsupported_call(name)),
        };

        Ok((primal, deriv))
    }

    /// Emits `id` as valid MSL or WGSL source code directly into `out`.
    pub fn emit_expr(&self, lang: DiffLang, id: SymId, out: &mut dyn Write) -> fmt::Result {
        let Ok(()) = self.require_live(id) else { return Err(fmt::Error) };
        match self.live_node(id) {
            SymNode::LitF32(v) => write_float_lit(lang, out, v),
            SymNode::LitBool(b) => out.write_str(if b { "true" } else { "false" }),
            SymNode::LitU32(v) => write!(out, "{v}u"),
            SymNode::LitI32(v) => lang.write_expr(out, None, &IrExpr::LitI32(v)),
            SymNode::Var(name) => out.write_str(name),
            SymNode::DVar(name, ch) => {
                out.write_str(channel_prefix(ch))?;
                out.write_str(name)
            }
            SymNode::TapeVar(slot) => write!(out, "_t{slot}"),
            SymNode::AdjVar(slot) => write!(out, "d__t{slot}"),
            SymNode::Unary(op, inner) => {
                let sym = match op {
                    IrUnaryOp::Neg => "- ",
                    IrUnaryOp::Not => "!",
                    IrUnaryOp::BitNot => "~",
                };
                write!(out, "({sym}")?;
                self.emit_expr(lang, inner, out)?;
                out.write_str(")")
            }
            SymNode::Binary(op, lhs, rhs) => {
                out.write_str("(")?;
                self.emit_expr(lang, lhs, out)?;
                write!(out, " {} ", bin_op_str(op))?;
                self.emit_expr(lang, rhs, out)?;
                out.write_str(")")
            }
            SymNode::Field(base, field) => {
                self.emit_expr(lang, base, out)?;
                write!(out, ".{field}")
            }
            SymNode::Construct(ty, off, cnt) => {
                write_ty(lang, out, ty)?;
                out.write_str("(")?;
                for (i, &a) in self.node_args(off, cnt).iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    self.emit_expr(lang, a, out)?;
                }
                out.write_str(")")
            }
            SymNode::Call(name, off, cnt) => {
                let emitted_name = match lang {
                    DiffLang::Msl => msl_builtin_name(name),
                    DiffLang::Wgsl => wgsl_builtin_name(name),
                };
                write!(out, "{emitted_name}(")?;
                for (i, &a) in self.node_args(off, cnt).iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    self.emit_expr(lang, a, out)?;
                }
                out.write_str(")")
            }
            SymNode::Cast(ty, inner) => {
                write_ty(lang, out, ty)?;
                out.write_str("(")?;
                self.emit_expr(lang, inner, out)?;
                out.write_str(")")
            }
            SymNode::Select { kind, cond, then_val, else_val } => match (lang, kind) {
                (DiffLang::Msl, SymSelectKind::ScalarCond) => {
                    out.write_str("((")?;
                    self.emit_expr(lang, cond, out)?;
                    out.write_str(") ? (")?;
                    self.emit_expr(lang, then_val, out)?;
                    out.write_str(") : (")?;
                    self.emit_expr(lang, else_val, out)?;
                    out.write_str("))")
                }
                (DiffLang::Msl, SymSelectKind::ComponentCond)
                | (DiffLang::Wgsl, SymSelectKind::ScalarCond | SymSelectKind::ComponentCond) => {
                    // Both Metal (`metal::select(a, b, c)`) and WGSL (`select(f, t, c)`) put
                    // `(false_val, true_val, cond)` in the exact same order!
                    out.write_str("select(")?;
                    self.emit_expr(lang, else_val, out)?;
                    out.write_str(", ")?;
                    self.emit_expr(lang, then_val, out)?;
                    out.write_str(", ")?;
                    self.emit_expr(lang, cond, out)?;
                    out.write_str(")")
                }
            },
        }
    }

    /// Evaluates `id` directly on CPU (`#![no_std]`) using `crate::math` and `crate::vec`.
    pub fn eval(&self, id: SymId, bindings: &[(&str, EvalVal)]) -> Result<EvalVal, DiffError> {
        self.require_live(id)?;
        self.eval_with_tangents(id, bindings, &[])
    }

    fn eval_with_tangents(
        &self,
        id: SymId,
        primals: &[(&str, EvalVal)],
        tangents: &[(&str, Option<u8>, EvalVal)],
    ) -> Result<EvalVal, DiffError> {
        match self.live_node(id) {
            SymNode::LitF32(v) => Ok(EvalVal::F32(v)),
            SymNode::LitBool(b) => Ok(EvalVal::Bool(b)),
            SymNode::LitU32(v) => Ok(EvalVal::U32(v)),
            SymNode::LitI32(v) => Ok(EvalVal::I32(v)),
            SymNode::Var(name) => primals
                .iter()
                .rev()
                .find(|(k, _)| *k == name)
                .map(|(_, v)| *v)
                .ok_or(DiffError::UnknownParam),
            SymNode::DVar(name, ch) => tangents
                .iter()
                .rev()
                .find(|(k, c, _)| *k == name && *c == ch)
                .map(|(_, _, v)| *v)
                .ok_or(DiffError::UnknownParam),
            SymNode::TapeVar(_) | SymNode::AdjVar(_) => Err(DiffError::UnknownParam),
            SymNode::Unary(op, inner) => {
                let v = self.eval_with_tangents(inner, primals, tangents)?;
                eval_unary(op, v)
            }
            SymNode::Binary(op, lhs, rhs) => {
                let a = self.eval_with_tangents(lhs, primals, tangents)?;
                if short_circuits(op, a) {
                    return Ok(a);
                }
                let b = self.eval_with_tangents(rhs, primals, tangents)?;
                eval_binary(op, a, b)
            }
            SymNode::Field(base, field) => {
                let v = self.eval_with_tangents(base, primals, tangents)?;
                eval_field(v, field)
            }
            SymNode::Construct(ty, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.node_args(off, cnt);
                let vals = vals.get_mut(..sl.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, &a) in vals.iter_mut().zip(sl) {
                    *dest = self.eval_with_tangents(a, primals, tangents)?;
                }
                eval_construct(ty, vals)
            }
            SymNode::Call(name, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.node_args(off, cnt);
                let vals = vals.get_mut(..sl.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, &a) in vals.iter_mut().zip(sl) {
                    *dest = self.eval_with_tangents(a, primals, tangents)?;
                }
                eval_call(name, vals)
            }
            SymNode::Cast(ty, inner) => {
                let v = self.eval_with_tangents(inner, primals, tangents)?;
                eval_cast(ty, v)
            }
            SymNode::Select { cond, then_val, else_val, .. } => {
                let c = self.eval_with_tangents(cond, primals, tangents)?;
                let t = self.eval_with_tangents(then_val, primals, tangents)?;
                let f = self.eval_with_tangents(else_val, primals, tangents)?;
                eval_select(c, t, f)
            }
        }
    }

    fn eval_with_tape(
        &self,
        id: SymId,
        tape: &PrimalTape<'_>,
        slot_vals: &[EvalVal],
        adj_vals: &[EvalVal],
    ) -> Result<EvalVal, DiffError> {
        match self.live_node(id) {
            SymNode::LitF32(v) => Ok(EvalVal::F32(v)),
            SymNode::LitBool(b) => Ok(EvalVal::Bool(b)),
            SymNode::LitU32(v) => Ok(EvalVal::U32(v)),
            SymNode::LitI32(v) => Ok(EvalVal::I32(v)),
            SymNode::Var(name) => {
                let slot = tape.slot_of_param(name).ok_or(DiffError::UnknownParam)?;
                slot_vals.get(usize::from(slot)).copied().ok_or(DiffError::TapeOverflow)
            }
            SymNode::DVar(name, None) => {
                let slot = tape.slot_of_param(name).ok_or(DiffError::UnknownParam)?;
                adj_vals.get(usize::from(slot)).copied().ok_or(DiffError::TapeOverflow)
            }
            SymNode::DVar(_, Some(_)) => Err(DiffError::UnsupportedExpr("channel dvar in tape")),
            SymNode::TapeVar(slot) => slot_vals.get(usize::from(slot)).copied().ok_or(DiffError::TapeOverflow),
            SymNode::AdjVar(slot) => adj_vals.get(usize::from(slot)).copied().ok_or(DiffError::TapeOverflow),
            SymNode::Unary(op, inner) => {
                let v = self.eval_with_tape(inner, tape, slot_vals, adj_vals)?;
                eval_unary(op, v)
            }
            SymNode::Binary(op, lhs, rhs) => {
                let a = self.eval_with_tape(lhs, tape, slot_vals, adj_vals)?;
                if short_circuits(op, a) {
                    return Ok(a);
                }
                let b = self.eval_with_tape(rhs, tape, slot_vals, adj_vals)?;
                eval_binary(op, a, b)
            }
            SymNode::Field(base, field) => {
                let v = self.eval_with_tape(base, tape, slot_vals, adj_vals)?;
                eval_field(v, field)
            }
            SymNode::Construct(ty, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.node_args(off, cnt);
                let vals = vals.get_mut(..sl.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, &a) in vals.iter_mut().zip(sl) {
                    *dest = self.eval_with_tape(a, tape, slot_vals, adj_vals)?;
                }
                eval_construct(ty, vals)
            }
            SymNode::Call(name, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.node_args(off, cnt);
                let vals = vals.get_mut(..sl.len()).ok_or(DiffError::ArenaFull)?;
                for (dest, &a) in vals.iter_mut().zip(sl) {
                    *dest = self.eval_with_tape(a, tape, slot_vals, adj_vals)?;
                }
                eval_call(name, vals)
            }
            SymNode::Cast(ty, inner) => {
                let v = self.eval_with_tape(inner, tape, slot_vals, adj_vals)?;
                eval_cast(ty, v)
            }
            SymNode::Select { cond, then_val, else_val, .. } => {
                let c = self.eval_with_tape(cond, tape, slot_vals, adj_vals)?;
                let t = self.eval_with_tape(then_val, tape, slot_vals, adj_vals)?;
                let f = self.eval_with_tape(else_val, tape, slot_vals, adj_vals)?;
                eval_select(c, t, f)
            }
        }
    }
}

impl Default for DiffArena<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

fn combine_arith_ty(a: IrTy, b: IrTy) -> IrTy {
    if is_vec_ty(a) {
        a
    } else if is_vec_ty(b) {
        b
    } else {
        a
    }
}

fn infer_call_ret_ty(name: &str, args: &[SymId], arena: &DiffArena<'_>) -> IrTy {
    match name {
        "dot" | "length" | "distance" | "asfloat" => IrTy::F32,
        "asuint" => IrTy::U32,
        "asint" => IrTy::I32,
        "cross" => IrTy::Vec3,
        _ => args.first().map_or(IrTy::F32, |&id| arena.live_ty(id)),
    }
}

// ============================================================================
// Function-Level Symbolic Differentiation -> MSL / WGSL Emission
// ============================================================================

#[derive(Copy, Clone, Debug)]
enum VarDiff {
    Zero,
    ConstF32(f32),
    UnitBasis { ty: IrTy, comp: u8 },
    TangentVar { channel: Option<u8> },
}

#[derive(Copy, Clone, Debug)]
struct ScopeEntry<'a> {
    name: &'a str,
    ty: IrTy,
    diffs: [VarDiff; 4],
}

#[derive(Copy, Clone, Debug)]
struct DiffScope<'a> {
    entries: [ScopeEntry<'a>; 64],
    len: usize,
    channels: usize,
}

impl<'a> DiffScope<'a> {
    const fn new(channels: usize) -> Self {
        Self {
            entries: [ScopeEntry { name: "", ty: IrTy::Void, diffs: [VarDiff::Zero; 4] }; 64],
            len: 0,
            channels,
        }
    }

    fn set(&mut self, name: &'a str, ty: IrTy, diffs: [VarDiff; 4]) -> Result<(), DiffError> {
        for entry in self.entries.iter_mut().take(self.len) {
            if entry.name == name {
                entry.ty = ty;
                entry.diffs = diffs;
                return Ok(());
            }
        }
        let next = self.entries.get_mut(self.len).ok_or(DiffError::ScopeFull)?;
        *next = ScopeEntry { name, ty, diffs };
        self.len += 1;
        Ok(())
    }

    fn get(&self, name: &str) -> Option<&ScopeEntry<'a>> {
        self.entries.iter().take(self.len).rfind(|entry| entry.name == name)
    }

    fn to_type_env(&self) -> Result<TypeEnv<'a>, DiffError> {
        let mut env = TypeEnv::new();
        for entry in self.entries.iter().take(self.len) {
            env.insert(entry.name, entry.ty)?;
        }
        Ok(env)
    }

    fn seeds_for_channel(
        &self,
        ch: usize,
        arena: &mut DiffArena<'a>,
    ) -> Result<DiffSeeds<'a>, DiffError> {
        let mut seeds = DiffSeeds::new();
        for e in self.entries.iter().take(self.len) {
            let sym = match *e.diffs.get(ch).ok_or(DiffError::ScopeFull)? {
                VarDiff::Zero => continue,
                VarDiff::ConstF32(v) => arena.lit_f32(v)?,
                VarDiff::UnitBasis { ty, comp } => arena.unit_basis(ty, comp)?,
                VarDiff::TangentVar { channel } => arena.dvar(e.name, channel, e.ty)?,
            };
            seeds.insert(e.name, sym)?;
        }
        Ok(seeds)
    }
}

#[derive(Copy, Clone, Debug)]
enum DiffTarget<'a> {
    /// Partial derivative w.r.t. scalar parameter `param`.
    ScalarParam(&'a str),
    /// Partial derivative w.r.t. vector component `param.<comp>`.
    VecComp(&'a str, IrTy, u8),
    /// Full analytic vector gradient `\nabla_{param} f` returning `vec_ty`.
    VecGrad(&'a str, IrTy, usize),
    /// Forward-mode JVP with tangent parameters for all differentiable inputs.
    Jvp,
}

impl DiffTarget<'_> {
    fn param_diffs(self, name: &str) -> [VarDiff; 4] {
        let mut diffs = [VarDiff::Zero; 4];
        let [first, ..] = &mut diffs;
        match self {
            DiffTarget::ScalarParam(p) if p == name => *first = VarDiff::ConstF32(1.0),
            DiffTarget::VecComp(p, ty, comp) if p == name => {
                *first = VarDiff::UnitBasis { ty, comp };
            }
            DiffTarget::VecGrad(p, ty, n) if p == name => {
                for (comp, diff) in (0u8..4).zip(diffs.iter_mut().take(n)) {
                    *diff = VarDiff::UnitBasis { ty, comp };
                }
            }
            DiffTarget::ScalarParam(_) | DiffTarget::VecComp(..) | DiffTarget::VecGrad(..)
            | DiffTarget::Jvp => {}
        }
        diffs
    }
}

fn resolve_target<'a>(func: &IrFn<'a>, respect_to: &'a str) -> Result<DiffTarget<'a>, DiffError> {
    if let Some((base, comp_str)) = respect_to.split_once('.') {
        let param = func
            .params
            .iter()
            .find(|p| p.name == base)
            .ok_or(DiffError::UnknownParam)?;
        let n = vec_len(param.ty).ok_or(DiffError::NonDifferentiableParam)?;
        let &[byte] = comp_str.as_bytes() else {
            return Err(DiffError::UnknownParam);
        };
        let comp = comp_index(byte).ok_or(DiffError::UnknownParam)?;
        if comp >= n {
            return Err(DiffError::UnknownParam);
        }
        if !is_diff_ty(func.ret) {
            return Err(DiffError::NonDifferentiableReturn);
        }
        return Ok(DiffTarget::VecComp(param.name, param.ty, comp));
    }

    let param = func
        .params
        .iter()
        .find(|p| p.name == respect_to)
        .ok_or(DiffError::UnknownParam)?;
    if !is_diff_ty(param.ty) {
        return Err(DiffError::NonDifferentiableParam);
    }
    if !is_diff_ty(func.ret) {
        return Err(DiffError::NonDifferentiableReturn);
    }
    match vec_len(param.ty) {
        None => Ok(DiffTarget::ScalarParam(param.name)),
        Some(n) => {
            if func.ret != IrTy::F32 {
                return Err(DiffError::NonDifferentiableReturn);
            }
            Ok(DiffTarget::VecGrad(param.name, param.ty, usize::from(n)))
        }
    }
}

/// Emits an algebraically simplified **Metal Shading Language (MSL 3.2)** symbolic derivative
/// helper function for `func` with respect to `respect_to`:
/// - Scalar parameter `"cos_t"` -> `<ret_ty> d_<name>_d_cos_t(...)`
/// - Vector component `"p.x"` -> `<ret_ty> d_<name>_d_p_x(...)`
/// - Vector parameter `"p"` on scalar-returning SDF -> `float3 grad_<name>_p(...)`
pub fn emit_msl_symbolic_grad(
    func: &IrFn<'_>,
    respect_to: &str,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_diff_helper(DiffLang::Msl, func, respect_to, None, out)
}

/// Emits an algebraically simplified **WGSL** symbolic derivative helper function for `func`
/// with respect to `respect_to`.
pub fn emit_wgsl_symbolic_grad(
    func: &IrFn<'_>,
    respect_to: &str,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_diff_helper(DiffLang::Wgsl, func, respect_to, None, out)
}

/// Emits an MSL symbolic derivative helper with an optional custom emitted function name
/// (e.g. `Some("d_fresnel_d_cos_t")` or `Some("grad_sdf_p")`).
pub fn emit_msl_diff_helper(
    func: &IrFn<'_>,
    respect_to: &str,
    custom_name: Option<&str>,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_diff_helper(DiffLang::Msl, func, respect_to, custom_name, out)
}

/// Emits a WGSL symbolic derivative helper with an optional custom emitted function name.
pub fn emit_wgsl_diff_helper(
    func: &IrFn<'_>,
    respect_to: &str,
    custom_name: Option<&str>,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_diff_helper(DiffLang::Wgsl, func, respect_to, custom_name, out)
}

/// Emits a **Metal Shading Language (MSL 3.2)** forward-mode Jacobian-vector product (JVP)
/// helper `jvp_<name>(<primal_params...>, <d_params...>) -> <ret_ty>`.
pub fn emit_msl_symbolic_jvp(func: &IrFn<'_>, out: &mut dyn Write) -> Result<(), DiffError> {
    emit_jvp_inner(DiffLang::Msl, func, None, out)
}

/// Emits a **WGSL** forward-mode Jacobian-vector product (JVP) helper
/// `fn jvp_<name>(<primal_params...>, <d_params...>) -> <ret_ty>`.
pub fn emit_wgsl_symbolic_jvp(func: &IrFn<'_>, out: &mut dyn Write) -> Result<(), DiffError> {
    emit_jvp_inner(DiffLang::Wgsl, func, None, out)
}

fn emit_diff_helper(
    lang: DiffLang,
    func: &IrFn<'_>,
    respect_to: &str,
    custom_name: Option<&str>,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    let target = resolve_target(func, respect_to)?;
    let (ret_ty, channels) = match target {
        DiffTarget::ScalarParam(_) | DiffTarget::VecComp(_, _, _) => (func.ret, 1usize),
        DiffTarget::VecGrad(_, vty, n) => (vty, n),
        DiffTarget::Jvp => (func.ret, 1usize),
    };

    let mut scope = DiffScope::new(channels);
    for p in func.params {
        scope.set(p.name, p.ty, target.param_diffs(p.name))?;
    }

    let mut fn_name_buf = StackWriter::<128>::new();
    if let Some(name) = custom_name {
        fn_name_buf.write_str(name)?;
    } else {
        match target {
            DiffTarget::ScalarParam(p) => write!(&mut fn_name_buf, "d_{}_d_{p}", func.name)?,
            DiffTarget::VecComp(p, _, comp) => {
                write!(&mut fn_name_buf, "d_{}_d_{p}_{}", func.name, comp_name(comp))?;
            }
            DiffTarget::VecGrad(p, _, _) => write!(&mut fn_name_buf, "grad_{}_{p}", func.name)?,
            DiffTarget::Jvp => write!(&mut fn_name_buf, "jvp_{}", func.name)?,
        }
    }

    write_fn_header(lang, out, fn_name_buf.as_str(), func.params, false, ret_ty)?;
    let mut arena = DiffArena::new();
    emit_stmts(lang, func.body, &mut scope, &mut arena, ret_ty, true, 1, out)?;
    writeln!(out, "}}")?;
    Ok(())
}

fn emit_jvp_inner(
    lang: DiffLang,
    func: &IrFn<'_>,
    custom_name: Option<&str>,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    if !is_diff_ty(func.ret) {
        return Err(DiffError::NonDifferentiableReturn);
    }
    let mut scope = DiffScope::new(1);
    for p in func.params {
        let mut diffs = [VarDiff::Zero; 4];
        if is_diff_ty(p.ty) {
            let [first, ..] = &mut diffs;
            *first = VarDiff::TangentVar { channel: None };
        }
        scope.set(p.name, p.ty, diffs)?;
    }

    let mut fn_name_buf = StackWriter::<128>::new();
    if let Some(name) = custom_name {
        fn_name_buf.write_str(name)?;
    } else {
        write!(&mut fn_name_buf, "jvp_{}", func.name)?;
    }

    write_fn_header(lang, out, fn_name_buf.as_str(), func.params, true, func.ret)?;
    let mut arena = DiffArena::new();
    emit_stmts(lang, func.body, &mut scope, &mut arena, func.ret, true, 1, out)?;
    writeln!(out, "}}")?;
    Ok(())
}

fn write_fn_header(
    lang: DiffLang,
    out: &mut dyn Write,
    name: &str,
    params: &[crate::emit::IrFnParam],
    include_tangent_params: bool,
    ret_ty: IrTy,
) -> fmt::Result {
    match lang {
        DiffLang::Msl => {
            write_ty(lang, out, ret_ty)?;
            write!(out, " {name}(")?;
            let mut first = true;
            for p in params {
                if !first {
                    out.write_str(", ")?;
                }
                first = false;
                write_ty(lang, out, p.ty)?;
                write!(out, " {}", p.name)?;
            }
            if include_tangent_params {
                for p in params {
                    if is_diff_ty(p.ty) {
                        if !first {
                            out.write_str(", ")?;
                        }
                        first = false;
                        write_ty(lang, out, p.ty)?;
                        write!(out, " d_{}", p.name)?;
                    }
                }
            }
            writeln!(out, ") {{")
        }
        DiffLang::Wgsl => {
            write!(out, "fn {name}(")?;
            let mut first = true;
            for p in params {
                if !first {
                    out.write_str(", ")?;
                }
                first = false;
                write!(out, "{}: ", p.name)?;
                write_ty(lang, out, p.ty)?;
            }
            if include_tangent_params {
                for p in params {
                    if is_diff_ty(p.ty) {
                        if !first {
                            out.write_str(", ")?;
                        }
                        first = false;
                        write!(out, "d_{}: ", p.name)?;
                        write_ty(lang, out, p.ty)?;
                    }
                }
            }
            out.write_str(") -> ")?;
            write_ty(lang, out, ret_ty)?;
            writeln!(out, " {{")
        }
    }
}

fn emit_stmts<'a>(
    lang: DiffLang,
    stmts: &'a [IrStmt<'a>],
    scope: &mut DiffScope<'a>,
    arena: &mut DiffArena<'a>,
    ret_ty: IrTy,
    is_top_level: bool,
    depth: usize,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    if depth > MAX_BLOCK_DEPTH {
        return Err(DiffError::UnsupportedExpr("statement nesting too deep"));
    }
    let channels = scope.channels;
    for (stmt_idx, stmt) in stmts.iter().enumerate() {
        let is_last = is_top_level && stmt_idx + 1 == stmts.len();
        arena.clear();
        let env = scope.to_type_env()?;

        match stmt {
            IrStmt::Let { name, ty, mutable, init } => {
                let primal_id = arena.lower_expr(init, &env)?;
                let var_ty = ty.unwrap_or_else(|| arena.live_ty(primal_id));

                // Emit primal binding.
                write_indent(out, depth)?;
                write_primal_decl(lang, out, var_ty, name, *mutable)?;
                out.write_str(" = ")?;
                arena.emit_expr(lang, primal_id, out)?;
                writeln!(out, ";")?;

                // Differentiate initializer across active channels.
                let mut diffs = [VarDiff::Zero; 4];
                if is_diff_ty(var_ty) {
                    for (ch, diff) in (0u8..4).zip(diffs.iter_mut().take(channels)) {
                        arena.clear();
                        let seeds = scope.seeds_for_channel(usize::from(ch), arena)?;
                        let (_, d_id) = arena.differentiate_expr(init, &env, &seeds)?;
                        let ch_tag = if channels > 1 { Some(ch) } else { None };

                        if *mutable {
                            // Always materialize mutable tangent variable so later `if`/loop
                            // assignments can mutate it safely.
                            write_indent(out, depth)?;
                            write_tangent_decl(lang, out, var_ty, name, ch_tag, true)?;
                            out.write_str(" = ")?;
                            arena.emit_expr(lang, d_id, out)?;
                            writeln!(out, ";")?;
                            *diff = VarDiff::TangentVar { channel: ch_tag };
                        } else if arena.is_zero(d_id) {
                            *diff = VarDiff::Zero;
                        } else if let Some(c) = arena.as_lit_f32(d_id) {
                            *diff = VarDiff::ConstF32(c);
                        } else if let Some((bty, comp)) = arena.as_unit_basis(d_id) {
                            *diff = VarDiff::UnitBasis { ty: bty, comp };
                        } else {
                            write_indent(out, depth)?;
                            write_tangent_decl(lang, out, var_ty, name, ch_tag, false)?;
                            out.write_str(" = ")?;
                            arena.emit_expr(lang, d_id, out)?;
                            writeln!(out, ";")?;
                            *diff = VarDiff::TangentVar { channel: ch_tag };
                        }
                    }
                }
                scope.set(name, var_ty, diffs)?;
            }
            IrStmt::Assign { target, value } => {
                // CRITICAL: emit tangent updates BEFORE mutating the primal variable so
                // self-referential assignments (`y = y * x`) read the old primal `y`!
                match target {
                    IrExpr::Var(name) => {
                        let target_entry = scope.get(name).copied();
                        if let Some(entry) = target_entry.filter(|e| is_diff_ty(e.ty)) {
                            for (ch, &diff) in entry.diffs.iter().take(channels).enumerate() {
                                if let VarDiff::TangentVar { channel } = diff {
                                    arena.clear();
                                    let seeds = scope.seeds_for_channel(ch, arena)?;
                                    let (_, d_val) = arena.differentiate_expr(value, &env, &seeds)?;
                                    write_indent(out, depth)?;
                                    write!(out, "{}{name} = ", channel_prefix(channel))?;
                                    arena.emit_expr(lang, d_val, out)?;
                                    writeln!(out, ";")?;
                                }
                            }
                        }
                        arena.clear();
                        let p_val = arena.lower_expr(value, &env)?;
                        write_indent(out, depth)?;
                        write!(out, "{name} = ")?;
                        arena.emit_expr(lang, p_val, out)?;
                        writeln!(out, ";")?;
                    }
                    IrExpr::Field(IrExpr::Var(name), field) => {
                        let target_entry = scope.get(name).copied();
                        if let Some(entry) = target_entry.filter(|e| is_diff_ty(e.ty)) {
                            for (ch, &diff) in entry.diffs.iter().take(channels).enumerate() {
                                if let VarDiff::TangentVar { channel } = diff {
                                    arena.clear();
                                    let seeds = scope.seeds_for_channel(ch, arena)?;
                                    let (_, d_val) = arena.differentiate_expr(value, &env, &seeds)?;
                                    write_indent(out, depth)?;
                                    write!(out, "{}{name}.{field} = ", channel_prefix(channel))?;
                                    arena.emit_expr(lang, d_val, out)?;
                                    writeln!(out, ";")?;
                                }
                            }
                        }
                        arena.clear();
                        let p_val = arena.lower_expr(value, &env)?;
                        write_indent(out, depth)?;
                        write!(out, "{name}.{field} = ")?;
                        arena.emit_expr(lang, p_val, out)?;
                        writeln!(out, ";")?;
                    }
                    IrExpr::LitF32(_) | IrExpr::LitU32(_) | IrExpr::LitI32(_)
                    | IrExpr::LitBool(_) | IrExpr::Unary(..) | IrExpr::Binary(..)
                    | IrExpr::Field(..) | IrExpr::Index(..) | IrExpr::Construct(..)
                    | IrExpr::Call(..) | IrExpr::Cast(..) | IrExpr::Select { .. }
                    | IrExpr::Sample2d { .. } | IrExpr::Load2d { .. }
                    | IrExpr::LoadTexel2d { .. } | IrExpr::Store2d { .. }
                    | IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. }
                    | IrExpr::BufferLen(_) | IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_)
                    | IrExpr::ThreadGroup(_) => {
                        return Err(DiffError::UnsupportedExpr("complex assign target"));
                    }
                }
            }
            IrStmt::If { cond, then_body, else_body } => {
                let cond_id = arena.lower_expr(cond, &env)?;
                write_indent(out, depth)?;
                out.write_str("if (")?;
                arena.emit_expr(lang, cond_id, out)?;
                writeln!(out, ") {{")?;

                let mut then_scope = *scope;
                emit_stmts(lang, then_body, &mut then_scope, arena, ret_ty, false, depth + 1, out)?;

                write_indent(out, depth)?;
                if else_body.is_empty() {
                    writeln!(out, "}}")?;
                } else {
                    writeln!(out, "}} else {{")?;
                    let mut else_scope = *scope;
                    emit_stmts(
                        lang,
                        else_body,
                        &mut else_scope,
                        arena,
                        ret_ty,
                        false,
                        depth + 1,
                        out,
                    )?;
                    write_indent(out, depth)?;
                    writeln!(out, "}}")?;
                }
            }
            IrStmt::ForRange { var, start, end, body } => {
                let start_id = arena.lower_expr(start, &env)?;
                let end_id = arena.lower_expr(end, &env)?;
                write_indent(out, depth)?;
                match lang {
                    DiffLang::Msl => write!(out, "for (uint {var} = ")?,
                    DiffLang::Wgsl => write!(out, "for (var {var}: u32 = ")?,
                }
                arena.emit_expr(lang, start_id, out)?;
                write!(out, "; {var} < ")?;
                arena.emit_expr(lang, end_id, out)?;
                match lang {
                    DiffLang::Msl => writeln!(out, "; {var} += 1u) {{")?,
                    DiffLang::Wgsl => writeln!(out, "; {var} = {var} + 1u) {{")?,
                }
                let mut loop_scope = *scope;
                loop_scope.set(var, IrTy::U32, [VarDiff::Zero; 4])?;
                emit_stmts(lang, body, &mut loop_scope, arena, ret_ty, false, depth + 1, out)?;
                write_indent(out, depth)?;
                writeln!(out, "}}")?;
            }
            IrStmt::While { cond, body } => {
                let cond_id = arena.lower_expr(cond, &env)?;
                write_indent(out, depth)?;
                out.write_str("while (")?;
                arena.emit_expr(lang, cond_id, out)?;
                writeln!(out, ") {{")?;
                let mut loop_scope = *scope;
                emit_stmts(lang, body, &mut loop_scope, arena, ret_ty, false, depth + 1, out)?;
                write_indent(out, depth)?;
                writeln!(out, "}}")?;
            }
            IrStmt::Return(Some(expr)) => {
                emit_return_deriv(lang, expr, &env, scope, arena, ret_ty, depth, out)?;
            }
            IrStmt::Expr(expr) if is_last && ret_ty != IrTy::Void => {
                emit_return_deriv(lang, expr, &env, scope, arena, ret_ty, depth, out)?;
            }
            IrStmt::Expr(expr) => {
                let p_id = arena.lower_expr(expr, &env)?;
                write_indent(out, depth)?;
                arena.emit_expr(lang, p_id, out)?;
                writeln!(out, ";")?;
            }
            IrStmt::Return(None) => {
                write_indent(out, depth)?;
                writeln!(out, "return;")?;
            }
            IrStmt::Break => {
                write_indent(out, depth)?;
                writeln!(out, "break;")?;
            }
            IrStmt::Continue => {
                write_indent(out, depth)?;
                writeln!(out, "continue;")?;
            }
            IrStmt::WorkgroupBarrier => crate::emit::write_stmt(lang, out, None, stmt, depth)?,
            IrStmt::SharedArray { .. } => {
                return Err(DiffError::UnsupportedExpr("workgroup shared array"));
            }
            IrStmt::Discard => {
                write_indent(out, depth)?;
                match lang {
                    DiffLang::Msl => writeln!(out, "discard_fragment();")?,
                    DiffLang::Wgsl => writeln!(out, "discard;")?,
                }
            }
        }
    }
    Ok(())
}

fn emit_return_deriv<'a>(
    lang: DiffLang,
    expr: &'a IrExpr<'a>,
    env: &TypeEnv<'a>,
    scope: &DiffScope<'a>,
    arena: &mut DiffArena<'a>,
    ret_ty: IrTy,
    depth: usize,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    write_indent(out, depth)?;
    out.write_str("return ")?;
    if scope.channels == 1 {
        arena.clear();
        let seeds = scope.seeds_for_channel(0, arena)?;
        let (_, d_id) = arena.differentiate_expr(expr, env, &seeds)?;
        arena.emit_expr(lang, d_id, out)?;
    } else {
        // Multi-channel vector gradient: `float3(d0, d1, d2)` / `vec3<f32>(d0, d1, d2)`.
        write_ty(lang, out, ret_ty)?;
        out.write_str("(")?;
        for ch in 0..scope.channels {
            if ch > 0 {
                out.write_str(", ")?;
            }
            arena.clear();
            let seeds = scope.seeds_for_channel(ch, arena)?;
            let (_, d_id) = arena.differentiate_expr(expr, env, &seeds)?;
            arena.emit_expr(lang, d_id, out)?;
        }
        out.write_str(")")?;
    }
    writeln!(out, ";")?;
    Ok(())
}

// ============================================================================
// #![no_std] CPU Symbolic Derivative Evaluator (Oracle for Tests & Verification)
// ============================================================================

struct EvalFrame<'a> {
    remaining_iterations: usize,
    primals: [(&'a str, EvalVal); 64],
    primal_len: usize,
    tangents: [(&'a str, Option<u8>, EvalVal); 128],
    tangent_len: usize,
}

impl<'a> EvalFrame<'a> {
    const fn new() -> Self {
        Self {
            remaining_iterations: MAX_LOOP_ITERATIONS,
            primals: [("", EvalVal::F32(0.0)); 64],
            primal_len: 0,
            tangents: [("", None, EvalVal::F32(0.0)); 128],
            tangent_len: 0,
        }
    }

    fn set_primal(&mut self, name: &'a str, val: EvalVal) -> Result<(), DiffError> {
        for entry in self.primals.iter_mut().take(self.primal_len) {
            if entry.0 == name {
                entry.1 = val;
                return Ok(());
            }
        }
        *self.primals.get_mut(self.primal_len).ok_or(DiffError::ScopeFull)? = (name, val);
        self.primal_len += 1;
        Ok(())
    }

    fn set_tangent(&mut self, name: &'a str, ch: Option<u8>, val: EvalVal) -> Result<(), DiffError> {
        for entry in self.tangents.iter_mut().take(self.tangent_len) {
            if entry.0 == name && entry.1 == ch {
                entry.2 = val;
                return Ok(());
            }
        }
        *self.tangents.get_mut(self.tangent_len).ok_or(DiffError::ScopeFull)? = (name, ch, val);
        self.tangent_len += 1;
        Ok(())
    }

    fn primals_slice(&self) -> Result<&[(&'a str, EvalVal)], DiffError> {
        self.primals.get(..self.primal_len).ok_or(DiffError::ScopeFull)
    }

    fn tangents_slice(&self) -> Result<&[(&'a str, Option<u8>, EvalVal)], DiffError> {
        self.tangents.get(..self.tangent_len).ok_or(DiffError::ScopeFull)
    }
}

/// Evaluates the exact symbolic derivative of `func` with respect to `respect_to` at `args`
/// purely on CPU (`#![no_std]`), executing the exact same simplified symbolic expressions that
/// [`emit_msl_symbolic_grad`] / [`emit_wgsl_symbolic_grad`] emit!
pub fn eval_symbolic_grad_fn<'a>(
    func: &IrFn<'a>,
    respect_to: &'a str,
    args: &[(&'a str, EvalVal)],
) -> Result<EvalVal, DiffError> {
    let target = resolve_target(func, respect_to)?;
    let (ret_ty, channels) = match target {
        DiffTarget::ScalarParam(_) | DiffTarget::VecComp(_, _, _) => (func.ret, 1usize),
        DiffTarget::VecGrad(_, vty, n) => (vty, n),
        DiffTarget::Jvp => (func.ret, 1usize),
    };

    let mut scope = DiffScope::new(channels);
    let mut frame = EvalFrame::new();
    for p in func.params {
        let val = args
            .iter()
            .find(|(k, _)| *k == p.name)
            .map(|(_, v)| *v)
            .ok_or(DiffError::UnknownParam)?;
        frame.set_primal(p.name, val)?;

        scope.set(p.name, p.ty, target.param_diffs(p.name))?;
    }

    let mut arena = DiffArena::new();
    match eval_stmts(func.body, &mut scope, &mut frame, &mut arena, ret_ty, true, 1)? {
        Some(v) => Ok(v),
        None => Ok(EvalVal::zero_of(ret_ty)),
    }
}

fn eval_stmts<'a>(
    stmts: &'a [IrStmt<'a>],
    scope: &mut DiffScope<'a>,
    frame: &mut EvalFrame<'a>,
    arena: &mut DiffArena<'a>,
    ret_ty: IrTy,
    is_top_level: bool,
    depth: usize,
) -> Result<Option<EvalVal>, DiffError> {
    if depth > MAX_BLOCK_DEPTH {
        return Err(DiffError::UnsupportedExpr("statement nesting too deep"));
    }
    let channels = scope.channels;
    for (stmt_idx, stmt) in stmts.iter().enumerate() {
        let is_last = is_top_level && stmt_idx + 1 == stmts.len();
        arena.clear();
        let env = scope.to_type_env()?;

        match stmt {
            IrStmt::Let { name, ty, mutable, init } => {
                let primal_id = arena.lower_expr(init, &env)?;
                let var_ty = ty.unwrap_or_else(|| arena.live_ty(primal_id));
                let p_val = arena.eval_with_tangents(
                    primal_id,
                    frame.primals_slice()?,
                    frame.tangents_slice()?,
                )?;

                let mut diffs = [VarDiff::Zero; 4];
                if is_diff_ty(var_ty) {
                    for (ch, diff) in (0u8..4).zip(diffs.iter_mut().take(channels)) {
                        arena.clear();
                        let seeds = scope.seeds_for_channel(usize::from(ch), arena)?;
                        let (_, d_id) = arena.differentiate_expr(init, &env, &seeds)?;
                        let ch_tag = if channels > 1 { Some(ch) } else { None };
                        if *mutable {
                            let d_val = arena.eval_with_tangents(
                                d_id,
                                frame.primals_slice()?,
                                frame.tangents_slice()?,
                            )?;
                            frame.set_tangent(name, ch_tag, d_val)?;
                            *diff = VarDiff::TangentVar { channel: ch_tag };
                        } else if arena.is_zero(d_id) {
                            *diff = VarDiff::Zero;
                        } else if let Some(c) = arena.as_lit_f32(d_id) {
                            *diff = VarDiff::ConstF32(c);
                        } else if let Some((bty, comp)) = arena.as_unit_basis(d_id) {
                            *diff = VarDiff::UnitBasis { ty: bty, comp };
                        } else {
                            let d_val = arena.eval_with_tangents(
                                d_id,
                                frame.primals_slice()?,
                                frame.tangents_slice()?,
                            )?;
                            frame.set_tangent(name, ch_tag, d_val)?;
                            *diff = VarDiff::TangentVar { channel: ch_tag };
                        }
                    }
                }
                frame.set_primal(name, p_val)?;
                scope.set(name, var_ty, diffs)?;
            }
            IrStmt::Assign { target, value } => match target {
                IrExpr::Var(name) => {
                    let entry = scope.get(name).copied();
                    let mut new_tangents = [None; 4];
                    if let Some(e) = entry.filter(|e| is_diff_ty(e.ty)) {
                        let updates = e.diffs.iter().zip(&mut new_tangents).take(channels);
                        for (ch, (&diff, update)) in updates.enumerate() {
                            if let VarDiff::TangentVar { channel } = diff {
                                arena.clear();
                                let seeds = scope.seeds_for_channel(ch, arena)?;
                                let (_, d_id) = arena.differentiate_expr(value, &env, &seeds)?;
                                let d_val = arena.eval_with_tangents(
                                    d_id,
                                    frame.primals_slice()?,
                                    frame.tangents_slice()?,
                                )?;
                                *update = Some((channel, d_val));
                            }
                        }
                    }
                    arena.clear();
                    let p_id = arena.lower_expr(value, &env)?;
                    let p_val = arena.eval_with_tangents(
                        p_id,
                        frame.primals_slice()?,
                        frame.tangents_slice()?,
                    )?;
                    for item in new_tangents.into_iter().flatten() {
                        frame.set_tangent(name, item.0, item.1)?;
                    }
                    frame.set_primal(name, p_val)?;
                }
                IrExpr::LitF32(_) | IrExpr::LitU32(_) | IrExpr::LitI32(_) | IrExpr::LitBool(_)
                | IrExpr::Unary(..) | IrExpr::Binary(..) | IrExpr::Field(..)
                | IrExpr::Index(..) | IrExpr::Construct(..) | IrExpr::Call(..)
                | IrExpr::Cast(..) | IrExpr::Select { .. } | IrExpr::Sample2d { .. }
                | IrExpr::Load2d { .. } | IrExpr::LoadTexel2d { .. } | IrExpr::Store2d { .. }
                | IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. }
                | IrExpr::BufferLen(_) | IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_)
                | IrExpr::ThreadGroup(_) => return Err(DiffError::UnsupportedExpr("eval complex assign")),
            },
            IrStmt::If { cond, then_body, else_body } => {
                let cond_id = arena.lower_expr(cond, &env)?;
                let c_val = arena.eval_with_tangents(
                    cond_id,
                    frame.primals_slice()?,
                    frame.tangents_slice()?,
                )?;
                let take_then = matches!(c_val, EvalVal::Bool(true));
                let mut branch_scope = *scope;
                let res = if take_then {
                    eval_stmts(then_body, &mut branch_scope, frame, arena, ret_ty, false, depth + 1)?
                } else {
                    eval_stmts(else_body, &mut branch_scope, frame, arena, ret_ty, false, depth + 1)?
                };
                if res.is_some() {
                    return Ok(res);
                }
            }
            IrStmt::ForRange { var, start, end, body } => {
                let s_id = arena.lower_expr(start, &env)?;
                let s_val = arena.eval_with_tangents(
                    s_id,
                    frame.primals_slice()?,
                    frame.tangents_slice()?,
                )?;
                arena.clear();
                let e_id = arena.lower_expr(end, &env)?;
                let e_val = arena.eval_with_tangents(
                    e_id,
                    frame.primals_slice()?,
                    frame.tangents_slice()?,
                )?;
                match (s_val, e_val) {
                    (EvalVal::U32(sv), EvalVal::U32(ev)) => {
                        for k in sv..ev {
                            frame.remaining_iterations = frame.remaining_iterations.checked_sub(1)
                                .ok_or(DiffError::UnsupportedExpr("loop iteration limit"))?;
                            let mut loop_scope = *scope;
                            loop_scope.set(var, IrTy::U32, [VarDiff::Zero; 4])?;
                            frame.set_primal(var, EvalVal::U32(k))?;
                            if let Some(r) =
                                eval_stmts(body, &mut loop_scope, frame, arena, ret_ty, false, depth + 1)?
                            {
                                return Ok(Some(r));
                            }
                        }
                    }
                    (EvalVal::I32(sv), EvalVal::I32(ev)) => {
                        for k in sv..ev {
                            frame.remaining_iterations = frame.remaining_iterations.checked_sub(1)
                                .ok_or(DiffError::UnsupportedExpr("loop iteration limit"))?;
                            let mut loop_scope = *scope;
                            loop_scope.set(var, IrTy::I32, [VarDiff::Zero; 4])?;
                            frame.set_primal(var, EvalVal::I32(k))?;
                            if let Some(r) =
                                eval_stmts(body, &mut loop_scope, frame, arena, ret_ty, false, depth + 1)?
                            {
                                return Ok(Some(r));
                            }
                        }
                    }
                    (EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_)
                    | EvalVal::BoolVec3(_) | EvalVal::BoolVec4(_) | EvalVal::U32(_)
                    | EvalVal::I32(_) | EvalVal::Vec2(_) | EvalVal::Vec3(_)
                    | EvalVal::Vec4(_), _) => return Err(DiffError::UnsupportedExpr("for range bounds")),
                }
            }
            IrStmt::Return(Some(expr)) => {
                return Ok(Some(eval_return_deriv(expr, &env, scope, frame, arena, ret_ty)?));
            }
            IrStmt::Expr(expr) if is_last && ret_ty != IrTy::Void => {
                return Ok(Some(eval_return_deriv(expr, &env, scope, frame, arena, ret_ty)?));
            }
            IrStmt::While { .. } | IrStmt::SharedArray { .. } | IrStmt::WorkgroupBarrier
            | IrStmt::Break | IrStmt::Continue | IrStmt::Discard | IrStmt::Return(None)
            | IrStmt::Expr(_) => {}
        }
    }
    Ok(None)
}

fn eval_return_deriv<'a>(
    expr: &'a IrExpr<'a>,
    env: &TypeEnv<'a>,
    scope: &DiffScope<'a>,
    frame: &EvalFrame<'a>,
    arena: &mut DiffArena<'a>,
    ret_ty: IrTy,
) -> Result<EvalVal, DiffError> {
    if scope.channels == 1 {
        arena.clear();
        let seeds = scope.seeds_for_channel(0, arena)?;
        let (_, d_id) = arena.differentiate_expr(expr, env, &seeds)?;
        arena.eval_with_tangents(d_id, frame.primals_slice()?, frame.tangents_slice()?)
    } else {
        let mut comps = [0.0_f32; 4];
        for (ch, component) in comps.iter_mut().take(scope.channels).enumerate() {
            arena.clear();
            let seeds = scope.seeds_for_channel(ch, arena)?;
            let (_, d_id) = arena.differentiate_expr(expr, env, &seeds)?;
            let v = arena.eval_with_tangents(d_id, frame.primals_slice()?, frame.tangents_slice()?)?;
            *component = v.as_f32().ok_or(DiffError::NonDifferentiableReturn)?;
        }
        let [x, y, z, w] = comps;
        match ret_ty {
            IrTy::Vec2 => Ok(EvalVal::Vec2(vec2(x, y))),
            IrTy::Vec3 => Ok(EvalVal::Vec3(vec3(x, y, z))),
            IrTy::Vec4 => Ok(EvalVal::Vec4(vec4(x, y, z, w))),
            IrTy::Void | IrTy::Bool | IrTy::F32 | IrTy::I32 | IrTy::U32 | IrTy::UVec2
            | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2
            | IrTy::Mat3 | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..) => {
                Err(DiffError::NonDifferentiableReturn)
            }
        }
    }
}

// ============================================================================
// Formatting Helpers (Zero Heap Allocation)
// ============================================================================

fn write_indent(out: &mut dyn Write, depth: usize) -> fmt::Result {
    for _ in 0..depth {
        out.write_str("    ")?;
    }
    Ok(())
}

fn write_primal_decl(
    lang: DiffLang,
    out: &mut dyn Write,
    ty: IrTy,
    name: &str,
    mutable: bool,
) -> fmt::Result {
    match lang {
        DiffLang::Msl => {
            if !mutable {
                out.write_str("const ")?;
            }
            write_ty(lang, out, ty)?;
            write!(out, " {name}")
        }
        DiffLang::Wgsl => {
            out.write_str(if mutable { "var " } else { "let " })?;
            write!(out, "{name}: ")?;
            write_ty(lang, out, ty)
        }
    }
}

fn write_tangent_decl(
    lang: DiffLang,
    out: &mut dyn Write,
    ty: IrTy,
    name: &str,
    channel: Option<u8>,
    mutable: bool,
) -> fmt::Result {
    let prefix = channel_prefix(channel);
    match lang {
        DiffLang::Msl => {
            if !mutable {
                out.write_str("const ")?;
            }
            write_ty(lang, out, ty)?;
            write!(out, " {prefix}{name}")
        }
        DiffLang::Wgsl => {
            out.write_str(if mutable { "var " } else { "let " })?;
            write!(out, "{prefix}{name}: ")?;
            write_ty(lang, out, ty)
        }
    }
}

fn write_ty(lang: DiffLang, out: &mut dyn Write, ty: IrTy) -> fmt::Result {
    let Ok(()) = validate_type_depth(ty) else { return Err(fmt::Error) };
    write_validated_ty(lang, out, ty)
}

fn write_validated_ty(lang: DiffLang, out: &mut dyn Write, ty: IrTy) -> fmt::Result {
    match lang {
        DiffLang::Msl => match ty {
            IrTy::Void => out.write_str("void"),
            IrTy::Bool => out.write_str("bool"),
            IrTy::F32 => out.write_str("float"),
            IrTy::I32 => out.write_str("int"),
            IrTy::U32 => out.write_str("uint"),
            IrTy::Vec2 => out.write_str("float2"),
            IrTy::Vec3 => out.write_str("float3"),
            IrTy::Vec4 => out.write_str("float4"),
            IrTy::UVec2 => out.write_str("uint2"),
            IrTy::UVec3 => out.write_str("uint3"),
            IrTy::UVec4 => out.write_str("uint4"),
            IrTy::IVec2 => out.write_str("int2"),
            IrTy::IVec3 => out.write_str("int3"),
            IrTy::IVec4 => out.write_str("int4"),
            IrTy::Mat2 => out.write_str("float2x2"),
            IrTy::Mat3 => out.write_str("float3x3"),
            IrTy::Mat4 => out.write_str("float4x4"),
            IrTy::Struct(name) => out.write_str(name),
            IrTy::Array(elem, n) => {
                out.write_str("array<")?;
                write_validated_ty(lang, out, *elem)?;
                write!(out, ", {n}>")
            }
        },
        DiffLang::Wgsl => match ty {
            IrTy::Void => Ok(()),
            IrTy::Bool => out.write_str("bool"),
            IrTy::F32 => out.write_str("f32"),
            IrTy::I32 => out.write_str("i32"),
            IrTy::U32 => out.write_str("u32"),
            IrTy::Vec2 => out.write_str("vec2<f32>"),
            IrTy::Vec3 => out.write_str("vec3<f32>"),
            IrTy::Vec4 => out.write_str("vec4<f32>"),
            IrTy::UVec2 => out.write_str("vec2<u32>"),
            IrTy::UVec3 => out.write_str("vec3<u32>"),
            IrTy::UVec4 => out.write_str("vec4<u32>"),
            IrTy::IVec2 => out.write_str("vec2<i32>"),
            IrTy::IVec3 => out.write_str("vec3<i32>"),
            IrTy::IVec4 => out.write_str("vec4<i32>"),
            IrTy::Mat2 => out.write_str("mat2x2<f32>"),
            IrTy::Mat3 => out.write_str("mat3x3<f32>"),
            IrTy::Mat4 => out.write_str("mat4x4<f32>"),
            IrTy::Struct(name) => out.write_str(name),
            IrTy::Array(elem, n) => {
                out.write_str("array<")?;
                write_validated_ty(lang, out, *elem)?;
                write!(out, ", {n}>")
            }
        },
    }
}

fn write_float_lit(lang: DiffLang, out: &mut dyn Write, v: f32) -> fmt::Result {
    lang.write_expr(out, None, &IrExpr::LitF32(v))?;
    if lang == DiffLang::Msl && v.is_finite() && v.to_bits() != 0x8000_0000 {
        out.write_str("f")?;
    }
    Ok(())
}

fn bin_op_str(op: IrBinOp) -> &'static str {
    match op {
        IrBinOp::Add => "+",
        IrBinOp::Sub => "-",
        IrBinOp::Mul => "*",
        IrBinOp::Div => "/",
        IrBinOp::Rem => "%",
        IrBinOp::Eq => "==",
        IrBinOp::Ne => "!=",
        IrBinOp::Lt => "<",
        IrBinOp::Le => "<=",
        IrBinOp::Gt => ">",
        IrBinOp::Ge => ">=",
        IrBinOp::And => "&&",
        IrBinOp::Or => "||",
        IrBinOp::BitAnd => "&",
        IrBinOp::BitOr => "|",
        IrBinOp::BitXor => "^",
        IrBinOp::Shl => "<<",
        IrBinOp::Shr => ">>",
    }
}

// ============================================================================
// #![no_std] CPU Evaluation Primitives for `EvalVal`
// ============================================================================

fn eval_unary(op: IrUnaryOp, v: EvalVal) -> Result<EvalVal, DiffError> {
    match (op, v) {
        (IrUnaryOp::Neg, EvalVal::F32(x)) => Ok(EvalVal::F32(-x)),
        (IrUnaryOp::Neg, EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(-x)),
        (IrUnaryOp::Neg, EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(-x)),
        (IrUnaryOp::Neg, EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(-x)),
        (IrUnaryOp::Neg, EvalVal::I32(x)) => Ok(EvalVal::I32(x.wrapping_neg())),
        (IrUnaryOp::Not, EvalVal::Bool(b)) => Ok(EvalVal::Bool(!b)),
        (IrUnaryOp::BitNot, EvalVal::U32(x)) => Ok(EvalVal::U32(!x)),
        (IrUnaryOp::BitNot, EvalVal::I32(x)) => Ok(EvalVal::I32(!x)),
        (IrUnaryOp::Neg, EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_))
        | (IrUnaryOp::Not, EvalVal::F32(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
            | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_))
        | (IrUnaryOp::BitNot, EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_)
            | EvalVal::BoolVec3(_) | EvalVal::BoolVec4(_) | EvalVal::Vec2(_)
            | EvalVal::Vec3(_) | EvalVal::Vec4(_)) => Err(DiffError::UnsupportedExpr("eval unary")),
    }
}

// Match the emitted && and || before evaluating a potentially invalid RHS.
fn short_circuits(op: IrBinOp, lhs: EvalVal) -> bool {
    matches!((op, lhs), (IrBinOp::And, EvalVal::Bool(false)) | (IrBinOp::Or, EvalVal::Bool(true)))
}

fn eval_binary(op: IrBinOp, a: EvalVal, b: EvalVal) -> Result<EvalVal, DiffError> {
    match (op, a, b) {
        (IrBinOp::Add, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::F32(x + y)),
        (IrBinOp::Sub, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::F32(x - y)),
        (IrBinOp::Mul, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::F32(x * y)),
        (IrBinOp::Div, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::F32(x / y)),

        (IrBinOp::Add, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::Vec2(x + y)),
        (IrBinOp::Sub, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::Vec2(x - y)),
        (IrBinOp::Mul, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::Vec2(x * y)),
        (IrBinOp::Div, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::Vec2(x / y)),
        (IrBinOp::Mul, EvalVal::Vec2(x), EvalVal::F32(s)) => Ok(EvalVal::Vec2(x * s)),
        (IrBinOp::Mul, EvalVal::F32(s), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(s * x)),
        (IrBinOp::Div, EvalVal::Vec2(x), EvalVal::F32(s)) => Ok(EvalVal::Vec2(x / s)),
        (IrBinOp::Div, EvalVal::F32(s), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(s / x)),
        (IrBinOp::Add, EvalVal::Vec2(x), EvalVal::F32(s)) => Ok(EvalVal::Vec2(x + s)),
        (IrBinOp::Add, EvalVal::F32(s), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(s + x)),
        (IrBinOp::Sub, EvalVal::Vec2(x), EvalVal::F32(s)) => Ok(EvalVal::Vec2(x - s)),
        (IrBinOp::Sub, EvalVal::F32(s), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(s - x)),

        (IrBinOp::Add, EvalVal::Vec3(x), EvalVal::Vec3(y)) => Ok(EvalVal::Vec3(x + y)),
        (IrBinOp::Sub, EvalVal::Vec3(x), EvalVal::Vec3(y)) => Ok(EvalVal::Vec3(x - y)),
        (IrBinOp::Mul, EvalVal::Vec3(x), EvalVal::Vec3(y)) => Ok(EvalVal::Vec3(x * y)),
        (IrBinOp::Div, EvalVal::Vec3(x), EvalVal::Vec3(y)) => Ok(EvalVal::Vec3(x / y)),
        (IrBinOp::Mul, EvalVal::Vec3(x), EvalVal::F32(s)) => Ok(EvalVal::Vec3(x * s)),
        (IrBinOp::Mul, EvalVal::F32(s), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(s * x)),
        (IrBinOp::Div, EvalVal::Vec3(x), EvalVal::F32(s)) => Ok(EvalVal::Vec3(x / s)),
        (IrBinOp::Div, EvalVal::F32(s), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(s / x)),
        (IrBinOp::Add, EvalVal::Vec3(x), EvalVal::F32(s)) => Ok(EvalVal::Vec3(x + s)),
        (IrBinOp::Add, EvalVal::F32(s), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(s + x)),
        (IrBinOp::Sub, EvalVal::Vec3(x), EvalVal::F32(s)) => Ok(EvalVal::Vec3(x - s)),
        (IrBinOp::Sub, EvalVal::F32(s), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(s - x)),

        (IrBinOp::Add, EvalVal::Vec4(x), EvalVal::Vec4(y)) => Ok(EvalVal::Vec4(x + y)),
        (IrBinOp::Sub, EvalVal::Vec4(x), EvalVal::Vec4(y)) => Ok(EvalVal::Vec4(x - y)),
        (IrBinOp::Mul, EvalVal::Vec4(x), EvalVal::Vec4(y)) => Ok(EvalVal::Vec4(x * y)),
        (IrBinOp::Div, EvalVal::Vec4(x), EvalVal::Vec4(y)) => Ok(EvalVal::Vec4(x / y)),
        (IrBinOp::Mul, EvalVal::Vec4(x), EvalVal::F32(s)) => Ok(EvalVal::Vec4(x * s)),
        (IrBinOp::Mul, EvalVal::F32(s), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(s * x)),
        (IrBinOp::Div, EvalVal::Vec4(x), EvalVal::F32(s)) => Ok(EvalVal::Vec4(x / s)),
        (IrBinOp::Div, EvalVal::F32(s), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(s / x)),
        (IrBinOp::Add, EvalVal::Vec4(x), EvalVal::F32(s)) => Ok(EvalVal::Vec4(x + s)),
        (IrBinOp::Add, EvalVal::F32(s), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(s + x)),
        (IrBinOp::Sub, EvalVal::Vec4(x), EvalVal::F32(s)) => Ok(EvalVal::Vec4(x - s)),
        (IrBinOp::Sub, EvalVal::F32(s), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(s - x)),

        (IrBinOp::Lt, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x < y)),
        (IrBinOp::Le, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x <= y)),
        (IrBinOp::Gt, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x > y)),
        (IrBinOp::Ge, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x >= y)),
        (IrBinOp::Eq, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x == y)),
        (IrBinOp::Ne, EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::Bool(x != y)),

        (IrBinOp::Lt, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::BoolVec2([x.x < y.x, x.y < y.y])),
        (IrBinOp::Le, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::BoolVec2([x.x <= y.x, x.y <= y.y])),
        (IrBinOp::Gt, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::BoolVec2([x.x > y.x, x.y > y.y])),
        (IrBinOp::Ge, EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::BoolVec2([x.x >= y.x, x.y >= y.y])),

        (IrBinOp::Lt, EvalVal::Vec3(x), EvalVal::Vec3(y)) => {
            Ok(EvalVal::BoolVec3([x.x < y.x, x.y < y.y, x.z < y.z]))
        }
        (IrBinOp::Le, EvalVal::Vec3(x), EvalVal::Vec3(y)) => {
            Ok(EvalVal::BoolVec3([x.x <= y.x, x.y <= y.y, x.z <= y.z]))
        }
        (IrBinOp::Gt, EvalVal::Vec3(x), EvalVal::Vec3(y)) => {
            Ok(EvalVal::BoolVec3([x.x > y.x, x.y > y.y, x.z > y.z]))
        }
        (IrBinOp::Ge, EvalVal::Vec3(x), EvalVal::Vec3(y)) => {
            Ok(EvalVal::BoolVec3([x.x >= y.x, x.y >= y.y, x.z >= y.z]))
        }

        (IrBinOp::Lt, EvalVal::Vec4(x), EvalVal::Vec4(y)) => {
            Ok(EvalVal::BoolVec4([x.x < y.x, x.y < y.y, x.z < y.z, x.w < y.w]))
        }
        (IrBinOp::Le, EvalVal::Vec4(x), EvalVal::Vec4(y)) => {
            Ok(EvalVal::BoolVec4([x.x <= y.x, x.y <= y.y, x.z <= y.z, x.w <= y.w]))
        }
        (IrBinOp::Gt, EvalVal::Vec4(x), EvalVal::Vec4(y)) => {
            Ok(EvalVal::BoolVec4([x.x > y.x, x.y > y.y, x.z > y.z, x.w > y.w]))
        }
        (IrBinOp::Ge, EvalVal::Vec4(x), EvalVal::Vec4(y)) => {
            Ok(EvalVal::BoolVec4([x.x >= y.x, x.y >= y.y, x.z >= y.z, x.w >= y.w]))
        }

        (IrBinOp::Eq, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x == y)),
        (IrBinOp::Ne, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x != y)),
        (IrBinOp::And, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x && y)),
        (IrBinOp::Or, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x || y)),

        (IrBinOp::Add, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x.wrapping_add(y))),
        (IrBinOp::Sub, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x.wrapping_sub(y))),
        (IrBinOp::Mul, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x.wrapping_mul(y))),
        (IrBinOp::Div, EvalVal::U32(x), EvalVal::U32(y)) if y != 0 => Ok(EvalVal::U32(x / y)),
        (IrBinOp::Rem, EvalVal::U32(x), EvalVal::U32(y)) if y != 0 => Ok(EvalVal::U32(x % y)),
        (IrBinOp::BitAnd, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x & y)),
        (IrBinOp::BitOr, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x | y)),
        (IrBinOp::BitXor, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x ^ y)),
        (IrBinOp::Shl, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x.wrapping_shl(y))),
        (IrBinOp::Shr, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::U32(x.wrapping_shr(y))),
        (IrBinOp::Lt, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x < y)),
        (IrBinOp::Le, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x <= y)),
        (IrBinOp::Gt, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x > y)),
        (IrBinOp::Ge, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x >= y)),
        (IrBinOp::Eq, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x == y)),
        (IrBinOp::Ne, EvalVal::U32(x), EvalVal::U32(y)) => Ok(EvalVal::Bool(x != y)),

        (IrBinOp::Add, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x.wrapping_add(y))),
        (IrBinOp::Sub, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x.wrapping_sub(y))),
        (IrBinOp::Mul, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x.wrapping_mul(y))),
        (IrBinOp::Div, EvalVal::I32(x), EvalVal::I32(y)) if y != 0 => {
            Ok(EvalVal::I32(x.wrapping_div(y)))
        }
        (IrBinOp::Rem, EvalVal::I32(x), EvalVal::I32(y)) if y != 0 => {
            Ok(EvalVal::I32(x.wrapping_rem(y)))
        }
        (IrBinOp::BitAnd, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x & y)),
        (IrBinOp::BitOr, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x | y)),
        (IrBinOp::BitXor, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::I32(x ^ y)),
        (IrBinOp::Shl, EvalVal::I32(x), EvalVal::U32(y)) => Ok(EvalVal::I32(x.wrapping_shl(y))),
        (IrBinOp::Shr, EvalVal::I32(x), EvalVal::U32(y)) => Ok(EvalVal::I32(x.wrapping_shr(y))),
        (IrBinOp::Lt, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x < y)),
        (IrBinOp::Le, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x <= y)),
        (IrBinOp::Gt, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x > y)),
        (IrBinOp::Ge, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x >= y)),
        (IrBinOp::Eq, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x == y)),
        (IrBinOp::Ne, EvalVal::I32(x), EvalVal::I32(y)) => Ok(EvalVal::Bool(x != y)),
        // Every operator and left operand still has unsupported right operands.
        // This includes zero divisors rejected by the integer guards above.
        (
            IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div | IrBinOp::Rem
            | IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge
            | IrBinOp::And | IrBinOp::Or | IrBinOp::BitAnd | IrBinOp::BitOr | IrBinOp::BitXor
            | IrBinOp::Shl | IrBinOp::Shr,
            EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
            | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
            _,
        ) => Err(DiffError::UnsupportedExpr("eval binary")),
    }
}

fn eval_field(v: EvalVal, field: &str) -> Result<EvalVal, DiffError> {
    let get = |c: u8| -> Result<f32, DiffError> {
        let idx = comp_index(c).ok_or(DiffError::UnsupportedExpr("swizzle"))?;
        match (v, idx) {
            (EvalVal::Vec2(u), 0) => Ok(u.x),
            (EvalVal::Vec2(u), 1) => Ok(u.y),
            (EvalVal::Vec3(u), 0) => Ok(u.x),
            (EvalVal::Vec3(u), 1) => Ok(u.y),
            (EvalVal::Vec3(u), 2) => Ok(u.z),
            (EvalVal::Vec4(u), 0) => Ok(u.x),
            (EvalVal::Vec4(u), 1) => Ok(u.y),
            (EvalVal::Vec4(u), 2) => Ok(u.z),
            (EvalVal::Vec4(u), 3) => Ok(u.w),
            (EvalVal::Vec2(_), 2..) | (EvalVal::Vec3(_), 3..) | (EvalVal::Vec4(_), 4..)
            | (EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_), _) => {
                Err(DiffError::UnsupportedExpr("field index"))
            }
        }
    };
    match field.as_bytes() {
        &[x] => Ok(EvalVal::F32(get(x)?)),
        &[x, y] => Ok(EvalVal::Vec2(vec2(get(x)?, get(y)?))),
        &[x, y, z] => Ok(EvalVal::Vec3(vec3(get(x)?, get(y)?, get(z)?))),
        &[x, y, z, w] => Ok(EvalVal::Vec4(vec4(get(x)?, get(y)?, get(z)?, get(w)?))),
        [] | [_, _, _, _, _, ..] => Err(DiffError::UnsupportedExpr("swizzle len")),
    }
}

fn eval_construct(ty: IrTy, args: &[EvalVal]) -> Result<EvalVal, DiffError> {
    let mut flat = [0.0_f32; 4];
    let mut slots = flat.iter_mut();
    for &a in args {
        let mut push = |value| -> Result<(), DiffError> {
            *slots.next().ok_or(DiffError::UnsupportedExpr("eval construct"))? = value;
            Ok(())
        };
        match a {
            EvalVal::F32(x) => push(x)?,
            EvalVal::Vec2(v) => {
                push(v.x)?;
                push(v.y)?;
            }
            EvalVal::Vec3(v) => {
                push(v.x)?;
                push(v.y)?;
                push(v.z)?;
            }
            EvalVal::Vec4(v) => {
                push(v.x)?;
                push(v.y)?;
                push(v.z)?;
                push(v.w)?;
            }
            EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) => {
                return Err(DiffError::UnsupportedExpr("eval construct"));
            }
        }
    }
    let n = 4 - slots.len();
    let [x, y, z, w] = flat;
    if n != 1 && vec_len(ty).map(usize::from) != Some(n) {
        return Err(DiffError::UnsupportedExpr("vector constructor width"));
    }
    match ty {
        IrTy::Vec2 => {
            if n == 1 {
                Ok(EvalVal::Vec2(Vec2::splat(x)))
            } else {
                Ok(EvalVal::Vec2(vec2(x, y)))
            }
        }
        IrTy::Vec3 => {
            if n == 1 {
                Ok(EvalVal::Vec3(Vec3::splat(x)))
            } else {
                Ok(EvalVal::Vec3(vec3(x, y, z)))
            }
        }
        IrTy::Vec4 => {
            if n == 1 {
                Ok(EvalVal::Vec4(Vec4::splat(x)))
            } else {
                Ok(EvalVal::Vec4(vec4(x, y, z, w)))
            }
        }
        IrTy::Void | IrTy::Bool | IrTy::F32 | IrTy::I32 | IrTy::U32
        | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4
        | IrTy::Mat2 | IrTy::Mat3 | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..) => {
            Err(DiffError::UnsupportedExpr("eval construct ty"))
        }
    }
}

fn eval_cast(ty: IrTy, v: EvalVal) -> Result<EvalVal, DiffError> {
    match (ty, v) {
        (IrTy::F32, EvalVal::F32(x)) => Ok(EvalVal::F32(x)),
        (IrTy::F32, EvalVal::U32(x)) => Ok(EvalVal::F32(math::to_f32(x))),
        (IrTy::F32, EvalVal::I32(x)) => {
            let magnitude = math::to_f32(x.unsigned_abs());
            Ok(EvalVal::F32(if x < 0 { -magnitude } else { magnitude }))
        }
        (IrTy::U32, EvalVal::F32(x)) => Ok(EvalVal::U32(math::to_u32(x))),
        (IrTy::F32 | IrTy::U32, EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_))
        | (IrTy::U32, EvalVal::U32(_) | EvalVal::I32(_))
        | (IrTy::Void | IrTy::Bool | IrTy::I32 | IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4
            | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4
            | IrTy::Mat2 | IrTy::Mat3 | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..), _) => {
            Err(DiffError::UnsupportedExpr("eval cast"))
        }
    }
}

fn eval_select(cond: EvalVal, then_val: EvalVal, else_val: EvalVal) -> Result<EvalVal, DiffError> {
    match (cond, then_val, else_val) {
        (EvalVal::Bool(c), t, f) => Ok(if c { t } else { f }),
        (EvalVal::BoolVec2([x, y]), EvalVal::Vec2(t), EvalVal::Vec2(f)) => {
            Ok(EvalVal::Vec2(vec2(if x { t.x } else { f.x }, if y { t.y } else { f.y })))
        }
        (EvalVal::BoolVec3([x, y, z]), EvalVal::Vec3(t), EvalVal::Vec3(f)) => Ok(EvalVal::Vec3(vec3(
            if x { t.x } else { f.x },
            if y { t.y } else { f.y },
            if z { t.z } else { f.z },
        ))),
        (EvalVal::BoolVec4([x, y, z, w]), EvalVal::Vec4(t), EvalVal::Vec4(f)) => Ok(EvalVal::Vec4(vec4(
            if x { t.x } else { f.x },
            if y { t.y } else { f.y },
            if z { t.z } else { f.z },
            if w { t.w } else { f.w },
        ))),
        (
            EvalVal::F32(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_) | EvalVal::BoolVec4(_)
            | EvalVal::U32(_) | EvalVal::I32(_) | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
            _,
            _,
        ) => Err(DiffError::UnsupportedExpr("eval select")),
    }
}

fn map_unary_f32(v: EvalVal, f: fn(f32) -> f32) -> Result<EvalVal, DiffError> {
    match v {
        EvalVal::F32(x) => Ok(EvalVal::F32(f(x))),
        EvalVal::Vec2(u) => Ok(EvalVal::Vec2(vec2(f(u.x), f(u.y)))),
        EvalVal::Vec3(u) => Ok(EvalVal::Vec3(vec3(f(u.x), f(u.y), f(u.z)))),
        EvalVal::Vec4(u) => Ok(EvalVal::Vec4(vec4(f(u.x), f(u.y), f(u.z), f(u.w)))),
        EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
        | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) => {
            Err(DiffError::UnsupportedExpr("eval unary fn"))
        }
    }
}

fn map_binary_f32(a: EvalVal, b: EvalVal, f: fn(f32, f32) -> f32) -> Result<EvalVal, DiffError> {
    match (a, b) {
        (EvalVal::F32(x), EvalVal::F32(y)) => Ok(EvalVal::F32(f(x, y))),
        (EvalVal::Vec2(x), EvalVal::Vec2(y)) => Ok(EvalVal::Vec2(vec2(f(x.x, y.x), f(x.y, y.y)))),
        (EvalVal::Vec3(x), EvalVal::Vec3(y)) => {
            Ok(EvalVal::Vec3(vec3(f(x.x, y.x), f(x.y, y.y), f(x.z, y.z))))
        }
        (EvalVal::Vec4(x), EvalVal::Vec4(y)) => {
            Ok(EvalVal::Vec4(vec4(f(x.x, y.x), f(x.y, y.y), f(x.z, y.z), f(x.w, y.w))))
        }
        (EvalVal::Vec2(x), EvalVal::F32(s)) => Ok(EvalVal::Vec2(vec2(f(x.x, s), f(x.y, s)))),
        (EvalVal::Vec3(x), EvalVal::F32(s)) => {
            Ok(EvalVal::Vec3(vec3(f(x.x, s), f(x.y, s), f(x.z, s))))
        }
        (EvalVal::Vec4(x), EvalVal::F32(s)) => {
            Ok(EvalVal::Vec4(vec4(f(x.x, s), f(x.y, s), f(x.z, s), f(x.w, s))))
        }
        (EvalVal::F32(s), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(vec2(f(s, x.x), f(s, x.y)))),
        (EvalVal::F32(s), EvalVal::Vec3(x)) => {
            Ok(EvalVal::Vec3(vec3(f(s, x.x), f(s, x.y), f(s, x.z))))
        }
        (EvalVal::F32(s), EvalVal::Vec4(x)) => {
            Ok(EvalVal::Vec4(vec4(f(s, x.x), f(s, x.y), f(s, x.z), f(s, x.w))))
        }
        (
            EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
            | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
            _,
        ) => Err(DiffError::UnsupportedExpr("eval binary fn")),
    }
}

fn eval_call(name: &str, args: &[EvalVal]) -> Result<EvalVal, DiffError> {
    if let ("asfloat", [EvalVal::U32(bits)]) = (name, args) {
        return Ok(EvalVal::F32(math::asfloat(*bits)));
    }
    if let ("asuint", [EvalVal::F32(x)]) = (name, args) {
        return Ok(EvalVal::U32(math::asuint(*x)));
    }
    if let ("asint", [EvalVal::F32(x)]) = (name, args) {
        return Ok(EvalVal::I32(math::asint(*x)));
    }
    match (name, args) {
        ("sin", &[a]) => map_unary_f32(a, math::sin),
        ("cos", &[a]) => map_unary_f32(a, math::cos),
        ("tan", &[a]) => map_unary_f32(a, math::tan),
        ("exp", &[a]) => map_unary_f32(a, math::exp),
        ("exp2", &[a]) => map_unary_f32(a, math::exp2),
        ("log" | "ln", &[a]) => map_unary_f32(a, math::ln),
        ("log2", &[a]) => map_unary_f32(a, math::log2),
        ("sqrt", &[a]) => map_unary_f32(a, math::sqrt),
        ("rsqrt", &[a]) => map_unary_f32(a, math::rsqrt),
        ("abs", &[a]) => map_unary_f32(a, math::abs),
        ("sign", &[a]) => map_unary_f32(a, math::sign),
        ("floor", &[a]) => map_unary_f32(a, math::floor),
        ("ceil", &[a]) => map_unary_f32(a, math::ceil),
        ("round", &[a]) => map_unary_f32(a, math::round),
        ("trunc", &[a]) => map_unary_f32(a, math::trunc),
        ("fract" | "frac", &[a]) => map_unary_f32(a, math::fract),
        ("saturate", &[a]) => map_unary_f32(a, math::saturate),
        ("pow", &[a, b]) => map_binary_f32(a, b, math::pow),
        ("max", &[a, b]) => map_binary_f32(a, b, f32::max),
        ("min", &[a, b]) => map_binary_f32(a, b, f32::min),
        ("step", &[a, b]) => map_binary_f32(a, b, math::step),
        ("clamp", &[a, b, c]) => {
            let hi_clamped = map_binary_f32(a, c, f32::min)?;
            map_binary_f32(hi_clamped, b, f32::max)
        }
        ("mix" | "lerp", &[a, b, c]) => {
            let diff = eval_binary(IrBinOp::Sub, b, a)?;
            let scaled = eval_binary(IrBinOp::Mul, diff, c)?;
            eval_binary(IrBinOp::Add, a, scaled)
        }
        ("fma", [_, _, _]) => {
            // Round once, including when the standalone product would overflow.
            let mut width = 1;
            let mut lanes = [[0.0; 4]; 3];
            for (dst, &arg) in lanes.iter_mut().zip(args) {
                let n = match arg {
                    EvalVal::F32(x) => { *dst = [x; 4]; 1 }
                    EvalVal::Vec2(v) => { *dst = [v.x, v.y, 0.0, 0.0]; 2 }
                    EvalVal::Vec3(v) => { *dst = [v.x, v.y, v.z, 0.0]; 3 }
                    EvalVal::Vec4(v) => { *dst = [v.x, v.y, v.z, v.w]; 4 }
                    EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                    | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) => {
                        return Err(DiffError::UnsupportedExpr("eval fma operand"));
                    }
                };
                if width != 1 && n != 1 && width != n {
                    return Err(DiffError::UnsupportedExpr("eval fma width"));
                }
                width = width.max(n);
            }
            let [a, b, c] = lanes;
            let mut result = [0.0; 4];
            let operands = a.into_iter().zip(b).zip(c).take(width);
            for (dst, ((x, y), z)) in result.iter_mut().zip(operands) {
                *dst = math::fma(x, y, z);
            }
            let [x, y, z, w] = result;
            match width {
                1 => Ok(EvalVal::F32(x)),
                2 => Ok(EvalVal::Vec2(vec2(x, y))),
                3 => Ok(EvalVal::Vec3(vec3(x, y, z))),
                4 => Ok(EvalVal::Vec4(vec4(x, y, z, w))),
                _ => Err(DiffError::UnsupportedExpr("eval fma width")),
            }
        }
        ("smoothstep", &[a, b, c]) => match (a, b, c) {
            (EvalVal::F32(e0), EvalVal::F32(e1), EvalVal::F32(x)) => {
                Ok(EvalVal::F32(math::smoothstep(e0, e1, x)))
            }
            (EvalVal::Vec2(e0), EvalVal::Vec2(e1), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(vec2(
                math::smoothstep(e0.x, e1.x, x.x),
                math::smoothstep(e0.y, e1.y, x.y),
            ))),
            (EvalVal::Vec3(e0), EvalVal::Vec3(e1), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(vec3(
                math::smoothstep(e0.x, e1.x, x.x),
                math::smoothstep(e0.y, e1.y, x.y),
                math::smoothstep(e0.z, e1.z, x.z),
            ))),
            (EvalVal::Vec4(e0), EvalVal::Vec4(e1), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(vec4(
                math::smoothstep(e0.x, e1.x, x.x),
                math::smoothstep(e0.y, e1.y, x.y),
                math::smoothstep(e0.z, e1.z, x.z),
                math::smoothstep(e0.w, e1.w, x.w),
            ))),
            (EvalVal::F32(e0), EvalVal::F32(e1), EvalVal::Vec2(x)) => Ok(EvalVal::Vec2(vec2(
                math::smoothstep(e0, e1, x.x),
                math::smoothstep(e0, e1, x.y),
            ))),
            (EvalVal::F32(e0), EvalVal::F32(e1), EvalVal::Vec3(x)) => Ok(EvalVal::Vec3(vec3(
                math::smoothstep(e0, e1, x.x),
                math::smoothstep(e0, e1, x.y),
                math::smoothstep(e0, e1, x.z),
            ))),
            (EvalVal::F32(e0), EvalVal::F32(e1), EvalVal::Vec4(x)) => Ok(EvalVal::Vec4(vec4(
                math::smoothstep(e0, e1, x.x),
                math::smoothstep(e0, e1, x.y),
                math::smoothstep(e0, e1, x.z),
                math::smoothstep(e0, e1, x.w),
            ))),
            (
                EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
                | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
                _,
                _,
            ) => Err(DiffError::UnsupportedExpr("eval smoothstep")),
        },
        ("dot", &[a, b]) => match (a, b) {
            (EvalVal::Vec2(a), EvalVal::Vec2(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            (EvalVal::Vec4(a), EvalVal::Vec4(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            (
                EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
                | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
                _,
            ) => Err(DiffError::UnsupportedExpr("eval dot")),
        },
        ("length", &[a]) => match a {
            EvalVal::Vec2(v) => Ok(EvalVal::F32(math::length(v))),
            EvalVal::Vec3(v) => Ok(EvalVal::F32(math::length(v))),
            EvalVal::Vec4(v) => Ok(EvalVal::F32(math::length(v))),
            EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) => {
                Err(DiffError::UnsupportedExpr("eval length"))
            }
        },
        ("distance", &[a, b]) => match (a, b) {
            (EvalVal::Vec2(a), EvalVal::Vec2(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            (EvalVal::Vec4(a), EvalVal::Vec4(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            (
                EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
                | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
                _,
            ) => Err(DiffError::UnsupportedExpr("eval distance")),
        },
        ("normalize", &[a]) => match a {
            EvalVal::Vec2(v) => Ok(EvalVal::Vec2(math::normalize(v))),
            EvalVal::Vec3(v) => Ok(EvalVal::Vec3(math::normalize(v))),
            EvalVal::Vec4(v) => Ok(EvalVal::Vec4(math::normalize(v))),
            EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
            | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) => {
                Err(DiffError::UnsupportedExpr("eval normalize"))
            }
        },
        ("cross", &[a, b]) => match (a, b) {
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::Vec3(math::cross(a, b))),
            (
                EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
                | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
                _,
            ) => Err(DiffError::UnsupportedExpr("eval cross")),
        },
        ("reflect", &[a, b]) => match (a, b) {
            (EvalVal::Vec2(i), EvalVal::Vec2(n)) => Ok(EvalVal::Vec2(math::reflect(i, n))),
            (EvalVal::Vec3(i), EvalVal::Vec3(n)) => Ok(EvalVal::Vec3(math::reflect(i, n))),
            (EvalVal::Vec4(i), EvalVal::Vec4(n)) => Ok(EvalVal::Vec4(math::reflect(i, n))),
            (
                EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
                | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_)
                | EvalVal::Vec2(_) | EvalVal::Vec3(_) | EvalVal::Vec4(_),
                _,
            ) => Err(DiffError::UnsupportedExpr("eval reflect")),
        },
        _ => Err(DiffError::unsupported_call(name)),
    }
}

// ============================================================================
// Reverse-Mode Automatic Differentiation (`bwd_diff`, `Accum`, `PrimalTape`)
// ============================================================================

/// Maximum number of recorded primal statements in a fixed-capacity `#![no_std]` [`PrimalTape`].
pub const MAX_TAPE_STMTS: usize = 128;

/// Maximum constant trip count allowed for bounded `ForRange` loops in reverse-mode AD.
/// Loops with dynamic or larger bounds fail loudly with [`DiffError::UnboundedReverseLoop`].
pub const MAX_UNROLL_ITERS: usize = 32;

/// Aggregate loop budget per CPU gradient evaluation or reverse tape, including nested loops.
const MAX_LOOP_ITERATIONS: usize = MAX_TAPE_STMTS * MAX_UNROLL_ITERS;

/// Maximum number of parameters stored in [`BwdGrads`].
pub const MAX_BWD_PARAMS: usize = 16;

const MAX_TAPE_SLOTS: usize = 192;
const MAX_TAPE_CONDS: usize = 32;
const MAX_TAPE_PHIS: usize = 64;
const TAPE_NONE: u16 = u16::MAX;

/// Associative gradient accumulation effect (`0` identity, `+=` combine) used by reverse-mode
/// automatic differentiation (`bwd_diff`) for fan-out variables, vector swizzle scatter-add,
/// and parallel GPU gradient reductions.
pub trait Accum: Copy {
    fn zero() -> Self;
    fn accum(&mut self, delta: Self);
}

impl Accum for f32 {
    #[inline]
    fn zero() -> Self {
        0.0
    }

    #[inline]
    fn accum(&mut self, delta: Self) {
        *self += delta;
    }
}

impl Accum for Vec2 {
    #[inline]
    fn zero() -> Self {
        Vec2::splat(0.0)
    }

    #[inline]
    fn accum(&mut self, delta: Self) {
        *self += delta;
    }
}

impl Accum for Vec3 {
    #[inline]
    fn zero() -> Self {
        Vec3::splat(0.0)
    }

    #[inline]
    fn accum(&mut self, delta: Self) {
        *self += delta;
    }
}

impl Accum for Vec4 {
    #[inline]
    fn zero() -> Self {
        Vec4::splat(0.0)
    }

    #[inline]
    fn accum(&mut self, delta: Self) {
        *self += delta;
    }
}

/// Strategy used by generated GPU reverse-mode helpers to emit accumulated parameter gradients.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AccumMode {
    /// Return all parameter gradients in a generated `BwdGrad_<fn>` struct (register-local).
    LocalStruct,
    /// Accumulate thread-local gradients into a shared global atomic float gradient buffer.
    AtomicBuffer,
}

/// Fixed-capacity `#![no_std]` parameter gradient map returned by [`eval_bwd_diff_fn`].
#[derive(Copy, Clone, Debug)]
pub struct BwdGrads<'a> {
    entries: [(&'a str, EvalVal); MAX_BWD_PARAMS],
    len: usize,
}

impl<'a> BwdGrads<'a> {
    #[inline]
    pub const fn new() -> Self {
        Self { entries: [("", EvalVal::F32(0.0)); MAX_BWD_PARAMS], len: 0 }
    }

    fn push(&mut self, name: &'a str, val: EvalVal) -> Result<(), DiffError> {
        *self.entries.get_mut(self.len).ok_or(DiffError::TapeOverflow)? = (name, val);
        self.len += 1;
        Ok(())
    }

    /// Looks up the reverse-mode gradient for parameter `name`.
    #[inline]
    pub fn get(&self, name: &str) -> Option<EvalVal> {
        self.iter().iter().find(|(key, _)| *key == name).map(|(_, value)| *value)
    }

    /// Accumulates the scalar `f32` gradient for `name` into `target` via [`Accum::accum`].
    /// Returns `true` if `name` was found with an `f32` gradient.
    #[inline]
    pub fn accum_into_f32(&self, name: &str, target: &mut f32) -> bool {
        if let Some(EvalVal::F32(v)) = self.get(name) {
            target.accum(v);
            true
        } else {
            false
        }
    }

    /// Accumulates the `Vec2` gradient for `name` into `target` via [`Accum::accum`].
    #[inline]
    pub fn accum_into_vec2(&self, name: &str, target: &mut Vec2) -> bool {
        if let Some(EvalVal::Vec2(v)) = self.get(name) {
            target.accum(v);
            true
        } else {
            false
        }
    }

    /// Accumulates the `Vec3` gradient for `name` into `target` via [`Accum::accum`].
    #[inline]
    pub fn accum_into_vec3(&self, name: &str, target: &mut Vec3) -> bool {
        if let Some(EvalVal::Vec3(v)) = self.get(name) {
            target.accum(v);
            true
        } else {
            false
        }
    }

    /// Accumulates the `Vec4` gradient for `name` into `target` via [`Accum::accum`].
    #[inline]
    pub fn accum_into_vec4(&self, name: &str, target: &mut Vec4) -> bool {
        if let Some(EvalVal::Vec4(v)) = self.get(name) {
            target.accum(v);
            true
        } else {
            false
        }
    }

    /// Number of differentiable parameter gradients stored.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Slice view over all `(param_name, grad)` entries.
    #[inline]
    pub fn iter(&self) -> &[(&'a str, EvalVal)] {
        // Only push advances len, after a checked write.
        self.entries.get(..self.len).unwrap_or_default()
    }
}

impl Default for BwdGrads<'_> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

fn accum_eval_val(target: &mut EvalVal, delta: EvalVal) -> Result<(), DiffError> {
    match (target, delta) {
        (EvalVal::F32(t), EvalVal::F32(d)) => {
            t.accum(d);
            Ok(())
        }
        (EvalVal::Vec2(t), EvalVal::Vec2(d)) => {
            t.accum(d);
            Ok(())
        }
        (EvalVal::Vec3(t), EvalVal::Vec3(d)) => {
            t.accum(d);
            Ok(())
        }
        (EvalVal::Vec4(t), EvalVal::Vec4(d)) => {
            t.accum(d);
            Ok(())
        }
        (EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
        | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) | EvalVal::Vec2(_)
        | EvalVal::Vec3(_) | EvalVal::Vec4(_), _) => {
            Err(DiffError::UnsupportedExpr("accum type mismatch"))
        }
    }
}

fn accum_eval_comp(target: &mut EvalVal, comp: u8, delta: f32) -> Result<(), DiffError> {
    match (target, comp) {
        (EvalVal::Vec2(t), 0) => {
            t.x.accum(delta);
            Ok(())
        }
        (EvalVal::Vec2(t), 1) => {
            t.y.accum(delta);
            Ok(())
        }
        (EvalVal::Vec3(t), 0) => {
            t.x.accum(delta);
            Ok(())
        }
        (EvalVal::Vec3(t), 1) => {
            t.y.accum(delta);
            Ok(())
        }
        (EvalVal::Vec3(t), 2) => {
            t.z.accum(delta);
            Ok(())
        }
        (EvalVal::Vec4(t), 0) => {
            t.x.accum(delta);
            Ok(())
        }
        (EvalVal::Vec4(t), 1) => {
            t.y.accum(delta);
            Ok(())
        }
        (EvalVal::Vec4(t), 2) => {
            t.z.accum(delta);
            Ok(())
        }
        (EvalVal::Vec4(t), 3) => {
            t.w.accum(delta);
            Ok(())
        }
        (EvalVal::F32(_) | EvalVal::Bool(_) | EvalVal::BoolVec2(_) | EvalVal::BoolVec3(_)
        | EvalVal::BoolVec4(_) | EvalVal::U32(_) | EvalVal::I32(_) | EvalVal::Vec2(_)
        | EvalVal::Vec3(_) | EvalVal::Vec4(_), _) => {
            Err(DiffError::UnsupportedExpr("accum comp mismatch"))
        }
    }
}

fn eval_val_matches_ty(val: EvalVal, ty: IrTy) -> bool {
    matches!(
        (val, ty),
        (EvalVal::F32(_), IrTy::F32)
            | (EvalVal::Vec2(_), IrTy::Vec2)
            | (EvalVal::Vec3(_), IrTy::Vec3)
            | (EvalVal::Vec4(_), IrTy::Vec4)
            | (EvalVal::Bool(_), IrTy::Bool)
            | (EvalVal::U32(_), IrTy::U32)
            | (EvalVal::I32(_), IrTy::I32)
    )
}

#[derive(Copy, Clone, Debug)]
struct TapeParam<'a> {
    name: &'a str,
    ty: IrTy,
    slot: u16,
    diff: bool,
}

#[derive(Copy, Clone, Debug)]
struct TapeSlot<'a> {
    ty: IrTy,
    param_name: Option<&'a str>,
    hoisted: bool,
}

#[derive(Copy, Clone, Debug)]
struct TapeBlock {
    head: u16,
    tail: u16,
}

impl TapeBlock {
    const EMPTY: Self = Self { head: TAPE_NONE, tail: TAPE_NONE };
}

#[derive(Copy, Clone, Debug)]
struct TapePhi {
    phi_slot: u16,
    then_slot: u16,
    else_slot: u16,
}

#[derive(Copy, Clone, Debug)]
enum TapeStmt {
    Bind {
        dst: u16,
        expr: SymId,
    },
    Branch {
        cond_id: u16,
        cond_expr: SymId,
        cond_hoisted: bool,
        then_block: TapeBlock,
        else_block: TapeBlock,
        phi_start: u16,
        phi_len: u16,
    },
}

#[derive(Copy, Clone, Debug)]
struct TapeVarScope<'a> {
    entries: [(&'a str, u16); 64],
    len: usize,
}

impl<'a> TapeVarScope<'a> {
    const fn new() -> Self {
        Self { entries: [("", 0); 64], len: 0 }
    }

    fn push(&mut self, name: &'a str, slot: u16) -> Result<(), DiffError> {
        *self.entries.get_mut(self.len).ok_or(DiffError::ScopeFull)? = (name, slot);
        self.len += 1;
        Ok(())
    }

    fn get(&self, name: &str) -> Option<u16> {
        for &(key, slot) in self.entries.iter().take(self.len).rev() {
            if key == name {
                return Some(slot);
            }
        }
        None
    }

    fn assign(&mut self, name: &str, slot: u16) -> Result<(), DiffError> {
        for entry in self.entries.iter_mut().take(self.len).rev() {
            if entry.0 == name {
                entry.1 = slot;
                return Ok(());
            }
        }
        Err(DiffError::UnknownParam)
    }
}

#[derive(Copy, Clone, Debug)]
struct ConstIntScope<'a> {
    entries: [(&'a str, i64, IrTy); 32],
    len: usize,
}

impl<'a> ConstIntScope<'a> {
    const fn new() -> Self {
        Self { entries: [("", 0, IrTy::U32); 32], len: 0 }
    }

    fn set(&mut self, name: &'a str, val: i64, ty: IrTy) -> Result<(), DiffError> {
        for entry in self.entries.iter_mut().take(self.len) {
            if entry.0 == name {
                entry.1 = val;
                entry.2 = ty;
                return Ok(());
            }
        }
        *self.entries.get_mut(self.len).ok_or(DiffError::ScopeFull)? = (name, val, ty);
        self.len += 1;
        Ok(())
    }

    fn get(&self, name: &str) -> Option<(i64, IrTy)> {
        for &(key, val, ty) in self.entries.iter().take(self.len).rev() {
            if key == name {
                return Some((val, ty));
            }
        }
        None
    }

    fn remove(&mut self, name: &str) {
        let Some((last, rest)) = self.entries.get_mut(..self.len).and_then(|s| s.split_last_mut()) else {
            return;
        };
        if last.0 == name {
            self.len -= 1;
        } else if let Some(entry) = rest.iter_mut().rfind(|e| e.0 == name) {
            *entry = *last;
            self.len -= 1;
        }
    }
}

fn eval_const_int(
    expr: &IrExpr<'_>,
    loop_consts: &ConstIntScope<'_>,
    let_consts: &ConstIntScope<'_>,
    depth: u8,
) -> Option<(i64, IrTy)> {
    let next = depth.checked_sub(1)?;
    let (value, ty) = match expr {
        IrExpr::LitU32(v) => Some((i64::from(*v), IrTy::U32)),
        IrExpr::LitI32(v) => Some((i64::from(*v), IrTy::I32)),
        IrExpr::Var(name) => loop_consts.get(name).or_else(|| let_consts.get(name)),
        IrExpr::Unary(IrUnaryOp::Neg, inner) => {
            let (v, ty) = eval_const_int(inner, loop_consts, let_consts, next)?;
            Some((v.checked_neg()?, ty))
        }
        IrExpr::Binary(op, lhs, rhs) => {
            let (a, ta) = eval_const_int(lhs, loop_consts, let_consts, next)?;
            let (b, tb) = eval_const_int(rhs, loop_consts, let_consts, next)?;
            if ta != tb {
                return None;
            }
            let res = match op {
                IrBinOp::Add => a.checked_add(b)?,
                IrBinOp::Sub => a.checked_sub(b)?,
                IrBinOp::Mul => a.checked_mul(b)?,
                IrBinOp::Div if b != 0 => a.checked_div(b)?,
                IrBinOp::Rem if b != 0 => a.checked_rem(b)?,
                IrBinOp::Div | IrBinOp::Rem | IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt
                | IrBinOp::Le | IrBinOp::Gt | IrBinOp::Ge | IrBinOp::And | IrBinOp::Or
                | IrBinOp::BitAnd | IrBinOp::BitOr | IrBinOp::BitXor | IrBinOp::Shl
                | IrBinOp::Shr => return None,
            };
            Some((res, ta))
        }
        IrExpr::Unary(IrUnaryOp::Not | IrUnaryOp::BitNot, _) | IrExpr::LitF32(_)
        | IrExpr::LitBool(_) | IrExpr::Field(..) | IrExpr::Index(..) | IrExpr::Construct(..)
        | IrExpr::Call(..) | IrExpr::Cast(..) | IrExpr::Select { .. }
        | IrExpr::Sample2d { .. } | IrExpr::Load2d { .. } | IrExpr::LoadTexel2d { .. }
        | IrExpr::Store2d { .. } | IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. }
        | IrExpr::BufferLen(_) | IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_)
        | IrExpr::ThreadGroup(_) => None,
    }?;
    // Reject a constant as soon as an intermediate escapes its shader type.
    if (ty == IrTy::I32 && i32::try_from(value).is_ok())
        || (ty == IrTy::U32 && u32::try_from(value).is_ok())
    {
        Some((value, ty))
    } else {
        None
    }
}

fn block_always_returns(stmts: &[IrStmt<'_>], depth: usize) -> Result<bool, DiffError> {
    if depth > MAX_BLOCK_DEPTH {
        return Err(DiffError::UnsupportedExpr("statement nesting too deep"));
    }
    Ok(match stmts.last() {
        Some(IrStmt::Return(_)) => true,
        Some(IrStmt::If { then_body, else_body, .. }) => {
            !else_body.is_empty()
                && block_always_returns(then_body, depth + 1)?
                && block_always_returns(else_body, depth + 1)?
        }
        None | Some(IrStmt::Let { .. } | IrStmt::Assign { .. } | IrStmt::ForRange { .. }
        | IrStmt::While { .. } | IrStmt::SharedArray { .. } | IrStmt::WorkgroupBarrier
        | IrStmt::Break | IrStmt::Continue | IrStmt::Discard | IrStmt::Expr(_)) => false,
    })
}

/// Fixed-capacity `#![no_std]` SSA-versioned primal tape for reverse-mode AD.
///
/// Records every `Let`, SSA-versioned `Assign` (`_t0`, `_t1`, ...), `If` branch predicate +
/// phi joins, and statically unrolled bounded `ForRange` (`<= MAX_UNROLL_ITERS`) while loudly
/// refusing unbounded/dynamic reverse loops with [`DiffError::UnboundedReverseLoop`].
pub struct PrimalTape<'a> {
    fn_name: &'a str,
    ret_ty: IrTy,
    params: [TapeParam<'a>; MAX_BWD_PARAMS],
    param_len: usize,
    slots: [TapeSlot<'a>; MAX_TAPE_SLOTS],
    slot_len: usize,
    stmts: [TapeStmt; MAX_TAPE_STMTS],
    next: [u16; MAX_TAPE_STMTS],
    prev: [u16; MAX_TAPE_STMTS],
    stmt_len: usize,
    phis: [TapePhi; MAX_TAPE_PHIS],
    phi_len: usize,
    cond_count: u16,
    remaining_iterations: usize,
    root_block: TapeBlock,
    ret_slot: Option<u16>,
    arena: DiffArena<'a>,
}

impl<'a> PrimalTape<'a> {
    /// Records `func` into a fixed-capacity `#![no_std]` SSA primal tape.
    pub fn record(func: &IrFn<'a>) -> Result<Self, DiffError> {
        if !is_diff_ty(func.ret) {
            return Err(DiffError::NonDifferentiableReturn);
        }
        if func.params.len() > MAX_BWD_PARAMS {
            return Err(DiffError::TapeOverflow);
        }

        let mut tape = Self {
            fn_name: func.name,
            ret_ty: func.ret,
            params: [TapeParam { name: "", ty: IrTy::Void, slot: 0, diff: false }; MAX_BWD_PARAMS],
            param_len: 0,
            slots: [TapeSlot { ty: IrTy::Void, param_name: None, hoisted: false }; MAX_TAPE_SLOTS],
            slot_len: 0,
            stmts: [TapeStmt::Bind { dst: 0, expr: SymId(0) }; MAX_TAPE_STMTS],
            next: [TAPE_NONE; MAX_TAPE_STMTS],
            prev: [TAPE_NONE; MAX_TAPE_STMTS],
            stmt_len: 0,
            phis: [TapePhi { phi_slot: 0, then_slot: 0, else_slot: 0 }; MAX_TAPE_PHIS],
            phi_len: 0,
            cond_count: 0,
            remaining_iterations: MAX_LOOP_ITERATIONS,
            root_block: TapeBlock::EMPTY,
            ret_slot: None,
            arena: DiffArena::new(),
        };

        let mut scope = TapeVarScope::new();
        let mut any_diff_param = false;
        for p in func.params {
            let slot = tape.alloc_slot(p.ty, Some(p.name), false)?;
            let diff = is_diff_ty(p.ty);
            if diff {
                any_diff_param = true;
            }
            *tape.params.get_mut(tape.param_len).ok_or(DiffError::TapeOverflow)? = TapeParam { name: p.name, ty: p.ty, slot, diff };
            tape.param_len += 1;
            scope.push(p.name, slot)?;
        }
        if !any_diff_param {
            return Err(DiffError::NonDifferentiableParam);
        }

        let mut loop_consts = ConstIntScope::new();
        let mut let_consts = ConstIntScope::new();
        let (root, ret_slot) =
            tape.record_block(func.body, &mut scope, &mut loop_consts, &mut let_consts, true, false, 1)?;
        tape.root_block = root;
        tape.ret_slot = ret_slot;
        if tape.ret_slot.is_none() {
            return Err(DiffError::NonDifferentiableReturn);
        }
        Ok(tape)
    }

    /// Number of recorded primal tape statements (`Bind` + `Branch`).
    #[inline]
    pub const fn stmt_count(&self) -> usize {
        self.stmt_len
    }

    /// Total number of SSA slots (parameters + intermediate `_t0, _t1, ...` + phi slots).
    #[inline]
    pub const fn slot_count(&self) -> usize {
        self.slot_len
    }

    /// Number of recorded boolean branch predicates (`_c0, _c1, ...`).
    #[inline]
    pub const fn branch_count(&self) -> usize {
        crate::usize_from_u16(self.cond_count)
    }

    #[inline]
    fn slot_of_param(&self, name: &str) -> Option<u16> {
        for param in self.params.iter().take(self.param_len) {
            if param.name == name {
                return Some(param.slot);
            }
        }
        None
    }

    fn phi_range(&self, start: u16, len: u16) -> Option<&[TapePhi]> {
        let start = usize::from(start);
        self.phis.get(start..start.checked_add(usize::from(len))?)
    }

    fn differentiable_slot(&self, slot: u16) -> bool {
        self.slots.get(usize::from(slot)).is_some_and(|info| is_diff_ty(info.ty))
    }

    fn alloc_slot(
        &mut self,
        ty: IrTy,
        param_name: Option<&'a str>,
        hoisted: bool,
    ) -> Result<u16, DiffError> {
        if self.slot_len >= MAX_TAPE_SLOTS {
            return Err(DiffError::TapeOverflow);
        }
        let Ok(id) = u16::try_from(self.slot_len) else { return Err(DiffError::TapeOverflow) };
        *self.slots.get_mut(self.slot_len).ok_or(DiffError::TapeOverflow)? = TapeSlot { ty, param_name, hoisted };
        self.slot_len += 1;
        Ok(id)
    }

    fn push_stmt(&mut self, block: &mut TapeBlock, stmt: TapeStmt) -> Result<u16, DiffError> {
        if self.stmt_len >= MAX_TAPE_STMTS {
            return Err(DiffError::TapeOverflow);
        }
        let Ok(id) = u16::try_from(self.stmt_len) else { return Err(DiffError::TapeOverflow) };
        *self.stmts.get_mut(self.stmt_len).ok_or(DiffError::TapeOverflow)? = stmt;
        *self.next.get_mut(self.stmt_len).ok_or(DiffError::TapeOverflow)? = TAPE_NONE;
        *self.prev.get_mut(self.stmt_len).ok_or(DiffError::TapeOverflow)? = block.tail;
        if block.tail != TAPE_NONE {
            *self.next.get_mut(usize::from(block.tail)).ok_or(DiffError::TapeOverflow)? = id;
        } else {
            block.head = id;
        }
        block.tail = id;
        self.stmt_len += 1;
        Ok(id)
    }

    fn append_block(&mut self, dst: &mut TapeBlock, src: TapeBlock) -> Result<(), DiffError> {
        if src.head == TAPE_NONE {
            return Ok(());
        }
        if dst.head == TAPE_NONE {
            *dst = src;
            return Ok(());
        }
        *self.next.get_mut(usize::from(dst.tail)).ok_or(DiffError::TapeOverflow)? = src.head;
        *self.prev.get_mut(usize::from(src.head)).ok_or(DiffError::TapeOverflow)? = dst.tail;
        dst.tail = src.tail;
        Ok(())
    }

    fn slot_primal_sym(&mut self, slot: u16) -> Result<SymId, DiffError> {
        let info = *self.slots.get(usize::from(slot)).ok_or(DiffError::TapeOverflow)?;
        match info.param_name {
            Some(name) => self.arena.var(name, info.ty),
            None => self.arena.tape_var(slot, info.ty),
        }
    }

    fn lower_tape_expr_at(
        &mut self,
        expr: &IrExpr<'a>,
        scope: &TapeVarScope<'a>,
        loop_consts: &ConstIntScope<'a>,
        depth: u8,
    ) -> Result<SymId, DiffError> {
        let next = depth.checked_sub(1).ok_or(DiffError::UnsupportedExpr("expression too deep"))?;
        match expr {
            IrExpr::LitF32(v) => self.arena.lit_f32(*v),
            IrExpr::LitU32(v) => self.arena.lit_u32(*v),
            IrExpr::LitI32(v) => self.arena.lit_i32(*v),
            IrExpr::LitBool(b) => self.arena.lit_bool(*b),
            IrExpr::Var(name) => {
                if let Some((val, ty)) = loop_consts.get(name) {
                    return match ty {
                        IrTy::I32 => {
                            let Ok(value) = i32::try_from(val) else {
                                return Err(DiffError::UnboundedReverseLoop);
                            };
                            self.arena.lit_i32(value)
                        }
                        IrTy::U32 => {
                            let Ok(value) = u32::try_from(val) else {
                                return Err(DiffError::UnboundedReverseLoop);
                            };
                            self.arena.lit_u32(value)
                        }
                        IrTy::Void | IrTy::Bool | IrTy::F32 | IrTy::Vec2
                        | IrTy::Vec3 | IrTy::Vec4 | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4
                        | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2 | IrTy::Mat3
                        | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..) => {
                            Err(DiffError::UnsupportedExpr("non-integer loop variable"))
                        }
                    };
                }
                let slot = scope.get(name).ok_or(DiffError::UnknownParam)?;
                self.slot_primal_sym(slot)
            }
            IrExpr::Unary(op, inner) => {
                let a = self.lower_tape_expr_at(inner, scope, loop_consts, next)?;
                match op {
                    IrUnaryOp::Neg => self.arena.neg(a),
                    IrUnaryOp::Not => self.arena.push(SymNode::Unary(IrUnaryOp::Not, a), IrTy::Bool),
                    IrUnaryOp::BitNot => {
                        let ty = self.arena.live_ty(a);
                        self.arena.push(SymNode::Unary(IrUnaryOp::BitNot, a), ty)
                    }
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                let mut a = self.lower_tape_expr_at(lhs, scope, loop_consts, next)?;
                let mut b = self.lower_tape_expr_at(rhs, scope, loop_consts, next)?;
                if matches!(op, IrBinOp::Add | IrBinOp::Sub) {
                    let res_ty = combine_arith_ty(self.arena.live_ty(a), self.arena.live_ty(b));
                    if is_vec_ty(res_ty) {
                        a = self.arena.splat_if_needed(a, res_ty)?;
                        b = self.arena.splat_if_needed(b, res_ty)?;
                    }
                }
                self.arena.binary(*op, a, b)
            }
            IrExpr::Field(base, field) => {
                let b = self.lower_tape_expr_at(base, scope, loop_consts, next)?;
                self.arena.field(b, field)
            }
            IrExpr::Construct(ty, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("constructor > 8 args"));
                }
                let lowered = lowered.get_mut(..args.len()).ok_or(DiffError::TapeOverflow)?;
                for (item, a) in lowered.iter_mut().zip(args.iter()) {
                    *item = self.lower_tape_expr_at(a, scope, loop_consts, next)?;
                }
                self.arena.construct(*ty, lowered)
            }
            IrExpr::Call(name, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("call > 8 args"));
                }
                let lowered = lowered.get_mut(..args.len()).ok_or(DiffError::TapeOverflow)?;
                for (item, a) in lowered.iter_mut().zip(args.iter()) {
                    *item = self.lower_tape_expr_at(a, scope, loop_consts, next)?;
                }
                let ret_ty = infer_call_ret_ty(name, lowered, &self.arena);
                // Splat scalar bounds/operands for vector `max`/`min`/`clamp` so both MSL and WGSL
                // receive identically typed arguments.
                if is_vec_ty(ret_ty) {
                    match (*name, &mut *lowered) {
                        ("max" | "min", [a, b]) | ("clamp", [_, a, b]) => {
                            *a = self.arena.splat_if_needed(*a, ret_ty)?;
                            *b = self.arena.splat_if_needed(*b, ret_ty)?;
                        }
                        ("pow", [_, b]) => {
                            *b = self.arena.splat_if_needed(*b, ret_ty)?;
                        }
                        _ => {}
                    }
                }
                self.arena.primal_call(name, lowered, ret_ty)
            }
            IrExpr::Cast(ty, inner) => {
                let a = self.lower_tape_expr_at(inner, scope, loop_consts, next)?;
                self.arena.push(SymNode::Cast(*ty, a), *ty)
            }
            IrExpr::Select { cond, then_val, else_val } => {
                let c = self.lower_tape_expr_at(cond, scope, loop_consts, next)?;
                let t = self.lower_tape_expr_at(then_val, scope, loop_consts, next)?;
                let f = self.lower_tape_expr_at(else_val, scope, loop_consts, next)?;
                self.arena.select(SymSelectKind::ScalarCond, c, t, f)
            }
            IrExpr::Index(_, _) => Err(DiffError::UnsupportedExpr("index")),
            IrExpr::Sample2d { .. } => Err(DiffError::UnsupportedExpr("sample2d")),
            IrExpr::Load2d { .. } => Err(DiffError::UnsupportedExpr("load2d")),
            IrExpr::LoadTexel2d { .. } => Err(DiffError::UnsupportedExpr("load_texel2d")),
            IrExpr::Store2d { .. } => Err(DiffError::UnsupportedExpr("store2d")),
            IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. } => {
                Err(DiffError::UnsupportedExpr("ray_query"))
            }
            IrExpr::BufferLen(_) => Err(DiffError::UnsupportedExpr("buffer_len")),
            IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_) | IrExpr::ThreadGroup(_) => {
                Err(DiffError::UnsupportedExpr("thread_builtin"))
            }
        }
    }

    fn bind_return_expr(
        &mut self,
        expr: &IrExpr<'a>,
        scope: &TapeVarScope<'a>,
        loop_consts: &ConstIntScope<'a>,
        block: &mut TapeBlock,
        in_branch: bool,
    ) -> Result<u16, DiffError> {
        let expr_id = self.lower_tape_expr_at(expr, scope, loop_consts, MAX_EXPR_DEPTH)?;
        match self.arena.live_node(expr_id) {
            SymNode::Var(name) => {
                if let Some(slot) = self.slot_of_param(name) {
                    return Ok(slot);
                }
            }
            SymNode::TapeVar(slot) => return Ok(slot),
            SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_)
            | SymNode::DVar(..) | SymNode::AdjVar(_) | SymNode::Unary(..)
            | SymNode::Binary(..) | SymNode::Field(..) | SymNode::Construct(..)
            | SymNode::Call(..) | SymNode::Cast(..) | SymNode::Select { .. } => {}
        }
        let dst = self.alloc_slot(self.ret_ty, None, in_branch)?;
        self.push_stmt(block, TapeStmt::Bind { dst, expr: expr_id })?;
        Ok(dst)
    }

    fn record_block(
        &mut self,
        stmts: &'a [IrStmt<'a>],
        scope: &mut TapeVarScope<'a>,
        loop_consts: &mut ConstIntScope<'a>,
        let_consts: &mut ConstIntScope<'a>,
        is_top_level: bool,
        in_branch: bool,
        depth: usize,
    ) -> Result<(TapeBlock, Option<u16>), DiffError> {
        if depth > MAX_BLOCK_DEPTH {
            return Err(DiffError::UnsupportedExpr("statement nesting too deep"));
        }
        let next = MAX_EXPR_DEPTH;
        let mut block = TapeBlock::EMPTY;
        for (idx, stmt) in stmts.iter().enumerate() {
            let is_last = is_top_level && idx + 1 == stmts.len();
            match stmt {
                IrStmt::Let { name, ty, mutable, init } => {
                    let expr_id = self.lower_tape_expr_at(init, scope, loop_consts, next)?;
                    let var_ty = ty.unwrap_or_else(|| self.arena.live_ty(expr_id));
                    let dst = self.alloc_slot(var_ty, None, in_branch)?;
                    self.push_stmt(&mut block, TapeStmt::Bind { dst, expr: expr_id })?;
                    scope.push(name, dst)?;
                    loop_consts.remove(name);
                    if !*mutable {
                        if let Some((cv, cty)) = eval_const_int(init, loop_consts, let_consts, next) {
                            let_consts.set(name, cv, cty)?;
                        } else {
                            let_consts.remove(name);
                        }
                    } else {
                        let_consts.remove(name);
                    }
                }
                IrStmt::Assign { target, value } => match target {
                    IrExpr::Var(name) => {
                        let prev_slot = scope.get(name).ok_or(DiffError::UnknownParam)?;
                        let var_ty = self.slots.get(usize::from(prev_slot)).ok_or(DiffError::TapeOverflow)?.ty;
                        let val_id = self.lower_tape_expr_at(value, scope, loop_consts, next)?;
                        let dst = self.alloc_slot(var_ty, None, in_branch)?;
                        self.push_stmt(&mut block, TapeStmt::Bind { dst, expr: val_id })?;
                        scope.assign(name, dst)?;
                        let_consts.remove(name);
                    }
                    IrExpr::Field(IrExpr::Var(name), field) => {
                        let prev_slot = scope.get(name).ok_or(DiffError::UnknownParam)?;
                        let vec_ty = self.slots.get(usize::from(prev_slot)).ok_or(DiffError::TapeOverflow)?.ty;
                        let n = usize::from(vec_len(vec_ty)
                            .ok_or(DiffError::UnsupportedExpr("non-vector field assign"))?);
                        let val_id = self.lower_tape_expr_at(value, scope, loop_consts, next)?;
                        let prev_sym = self.slot_primal_sym(prev_slot)?;
                        let mut comps = [SymId(0); 4];
                        for (i, slot_c) in (0u8..).zip(comps.iter_mut()).take(n) {
                            *slot_c = self.arena.field(prev_sym, comp_name(i))?;
                        }
                        let bytes = field.as_bytes();
                        if bytes.is_empty() || bytes.len() > n {
                            return Err(DiffError::UnsupportedExpr("invalid assignment swizzle"));
                        }
                        for (k, &ch) in (0u8..).zip(bytes) {
                            let ci = comp_index(ch)
                                .ok_or(DiffError::UnsupportedExpr("invalid field assign"))?;
                            if usize::from(ci) >= n {
                                return Err(DiffError::UnsupportedExpr("field out of bounds"));
                            }
                            *comps.get_mut(usize::from(ci)).ok_or(DiffError::TapeOverflow)? = if bytes.len() == 1 {
                                val_id
                            } else {
                                self.arena.field(val_id, comp_name(k))?
                            };
                        }
                        let new_vec = self.arena.construct(vec_ty, comps.get(..n).ok_or(DiffError::TapeOverflow)?)?;
                        let dst = self.alloc_slot(vec_ty, None, in_branch)?;
                        self.push_stmt(&mut block, TapeStmt::Bind { dst, expr: new_vec })?;
                        scope.assign(name, dst)?;
                    }
                    IrExpr::LitF32(_) | IrExpr::LitU32(_) | IrExpr::LitI32(_)
                    | IrExpr::LitBool(_) | IrExpr::Unary(..) | IrExpr::Binary(..)
                    | IrExpr::Field(..) | IrExpr::Index(..) | IrExpr::Construct(..)
                    | IrExpr::Call(..) | IrExpr::Cast(..) | IrExpr::Select { .. }
                    | IrExpr::Sample2d { .. } | IrExpr::Load2d { .. }
                    | IrExpr::LoadTexel2d { .. } | IrExpr::Store2d { .. }
                    | IrExpr::TraceClosest { .. } | IrExpr::TraceOccluded { .. }
                    | IrExpr::BufferLen(_) | IrExpr::ThreadGlobal(_) | IrExpr::ThreadLocal(_)
                    | IrExpr::ThreadGroup(_) => {
                        return Err(DiffError::UnsupportedExpr("complex assign target"));
                    }
                },
                IrStmt::If { cond, then_body, else_body } => {
                    let cond_expr = self.lower_tape_expr_at(cond, scope, loop_consts, next)?;
                    if usize::from(self.cond_count) >= MAX_TAPE_CONDS {
                        return Err(DiffError::TapeOverflow);
                    }
                    let cond_id = self.cond_count;
                    self.cond_count += 1;

                    let consume_tail_as_else = else_body.is_empty()
                        && block_always_returns(then_body, depth + 1)?
                        && idx + 1 < stmts.len();
                    let effective_else: &'a [IrStmt<'a>] = if consume_tail_as_else {
                        stmts.get(idx + 1..).ok_or(DiffError::TapeOverflow)?
                    } else {
                        else_body
                    };

                    let outer_len = scope.len;
                    let mut then_scope = *scope;
                    let mut then_loop_c = *loop_consts;
                    let mut then_let_c = *let_consts;
                    let (then_block, then_ret) = self.record_block(
                        then_body,
                        &mut then_scope,
                        &mut then_loop_c,
                        &mut then_let_c,
                        is_top_level,
                        true,
                        depth + 1,
                    )?;

                    let mut else_scope = *scope;
                    let mut else_loop_c = *loop_consts;
                    let mut else_let_c = *let_consts;
                    let (else_block, else_ret) = self.record_block(
                        effective_else,
                        &mut else_scope,
                        &mut else_loop_c,
                        &mut else_let_c,
                        is_top_level,
                        true,
                        depth + 1,
                    )?;

                    let Ok(phi_start) = u16::try_from(self.phi_len) else { return Err(DiffError::TapeOverflow) };
                    for ((entry, &(_, t_slot)), &(_, e_slot)) in scope.entries.iter_mut()
                        .zip(then_scope.entries.iter()).zip(else_scope.entries.iter()).take(outer_len)
                    {
                        if t_slot != e_slot {
                            let pre_ty = self.slots.get(usize::from(entry.1)).ok_or(DiffError::TapeOverflow)?.ty;
                            let phi_slot = self.alloc_slot(pre_ty, None, true)?;
                            if self.phi_len >= MAX_TAPE_PHIS {
                                return Err(DiffError::TapeOverflow);
                            }
                            *self.phis.get_mut(self.phi_len).ok_or(DiffError::TapeOverflow)? =
                                TapePhi { phi_slot, then_slot: t_slot, else_slot: e_slot };
                            self.phi_len += 1;
                            entry.1 = phi_slot;
                            let_consts.remove(entry.0);
                        }
                    }

                    let branch_ret = match (then_ret, else_ret) {
                        (Some(tr), Some(er)) => {
                            let ret_phi = self.alloc_slot(self.ret_ty, None, true)?;
                            if self.phi_len >= MAX_TAPE_PHIS {
                                return Err(DiffError::TapeOverflow);
                            }
                            *self.phis.get_mut(self.phi_len).ok_or(DiffError::TapeOverflow)? =
                                TapePhi { phi_slot: ret_phi, then_slot: tr, else_slot: er };
                            self.phi_len += 1;
                            Some(ret_phi)
                        }
                        (None, None) => None,
                        (Some(_), None) | (None, Some(_)) => {
                            return Err(DiffError::UnsupportedExpr(
                                "partial early return inside if/else",
                            ));
                        }
                    };

                    let Ok(phi_end) = u16::try_from(self.phi_len) else { return Err(DiffError::TapeOverflow) };
                    let phi_len = phi_end - phi_start;
                    self.push_stmt(
                        &mut block,
                        TapeStmt::Branch {
                            cond_id,
                            cond_expr,
                            cond_hoisted: in_branch,
                            then_block,
                            else_block,
                            phi_start,
                            phi_len,
                        },
                    )?;

                    if branch_ret.is_some() || consume_tail_as_else {
                        return Ok((block, branch_ret));
                    }
                }
                IrStmt::ForRange { var, start, end, body } => {
                    let Some((s_val, s_ty)) = eval_const_int(start, loop_consts, let_consts, next) else {
                        return Err(DiffError::UnboundedReverseLoop);
                    };
                    let Some((e_val, e_ty)) = eval_const_int(end, loop_consts, let_consts, next) else {
                        return Err(DiffError::UnboundedReverseLoop);
                    };
                    if s_ty != e_ty {
                        return Err(DiffError::UnboundedReverseLoop);
                    }
                    if e_val > s_val {
                        let Ok(trips) = usize::try_from(e_val.abs_diff(s_val)) else {
                            return Err(DiffError::UnboundedReverseLoop);
                        };
                        if trips > MAX_UNROLL_ITERS {
                            return Err(DiffError::UnboundedReverseLoop);
                        }
                        // Nested empty loops consume work without allocating tape statements.
                        self.remaining_iterations = self.remaining_iterations
                            .checked_sub(trips).ok_or(DiffError::TapeOverflow)?;
                        let saved_loop_consts = *loop_consts;
                        for k in s_val..e_val {
                            let iter_scope_len = scope.len;
                            let mut iter_loop_c = saved_loop_consts;
                            iter_loop_c.set(var, k, s_ty)?;
                            let mut iter_let_c = *let_consts;
                            let (iter_block, iter_ret) = self.record_block(
                                body,
                                scope,
                                &mut iter_loop_c,
                                &mut iter_let_c,
                                false,
                                in_branch,
                                depth + 1,
                            )?;
                            scope.len = iter_scope_len;
                            self.append_block(&mut block, iter_block)?;
                            if iter_ret.is_some() {
                                *loop_consts = saved_loop_consts;
                                return Ok((block, iter_ret));
                            }
                        }
                        *loop_consts = saved_loop_consts;
                    }
                }
                IrStmt::While { .. } | IrStmt::Break | IrStmt::Continue => {
                    return Err(DiffError::UnboundedReverseLoop);
                }
                IrStmt::Return(Some(expr)) => {
                    let slot =
                        self.bind_return_expr(expr, scope, loop_consts, &mut block, in_branch)?;
                    return Ok((block, Some(slot)));
                }
                IrStmt::Expr(expr) if is_last && self.ret_ty != IrTy::Void => {
                    let slot =
                        self.bind_return_expr(expr, scope, loop_consts, &mut block, in_branch)?;
                    return Ok((block, Some(slot)));
                }
                IrStmt::Expr(expr) => {
                    self.lower_tape_expr_at(expr, scope, loop_consts, next)?;
                }
                IrStmt::SharedArray { .. } => {
                    return Err(DiffError::UnsupportedExpr("workgroup shared array"));
                }
                IrStmt::Return(None) | IrStmt::WorkgroupBarrier | IrStmt::Discard => {
                    return Err(DiffError::UnsupportedExpr("non-differentiable control statement"));
                }
            }
        }
        Ok((block, None))
    }
}

// ----------------------------------------------------------------------------
// Symbolic Reverse-Mode VJP Pullback Engine (Shared by MSL, WGSL & CPU Eval)
// ----------------------------------------------------------------------------

#[derive(Copy, Clone, Debug)]
struct SlotContrib {
    slot: u16,
    full: Option<SymId>,
    comps: [Option<SymId>; 4],
}

struct PullbackContribs {
    entries: [SlotContrib; 16],
    len: usize,
}

impl PullbackContribs {
    const fn new() -> Self {
        Self {
            entries: [SlotContrib { slot: 0, full: None, comps: [None; 4] }; 16],
            len: 0,
        }
    }

    fn clear(&mut self) {
        self.len = 0;
    }

    fn slot_entry(&mut self, slot: u16) -> Result<&mut SlotContrib, DiffError> {
        if let Some(idx) = self.entries.iter().take(self.len).position(|e| e.slot == slot) {
            return self.entries.get_mut(idx).ok_or(DiffError::TapeOverflow);
        }
        let entry = self.entries.get_mut(self.len).ok_or(DiffError::TapeOverflow)?;
        *entry = SlotContrib { slot, full: None, comps: [None; 4] };
        self.len += 1;
        Ok(entry)
    }

    fn add_full<'a>(
        &mut self,
        slot: u16,
        delta: SymId,
        arena: &mut DiffArena<'a>,
    ) -> Result<(), DiffError> {
        if arena.is_zero(delta) {
            return Ok(());
        }
        let entry = self.slot_entry(slot)?;
        entry.full = Some(match entry.full {
            None => delta,
            Some(prev) => arena.add(prev, delta)?,
        });
        Ok(())
    }

    fn add_comp<'a>(
        &mut self,
        slot: u16,
        comp: u8,
        delta: SymId,
        arena: &mut DiffArena<'a>,
    ) -> Result<(), DiffError> {
        if arena.is_zero(delta) {
            return Ok(());
        }
        let entry = self.slot_entry(slot)?;
        let value = entry.comps.get_mut(usize::from(comp)).ok_or(DiffError::TapeOverflow)?;
        *value = Some(match *value {
            None => delta,
            Some(prev) => arena.add(prev, delta)?,
        });
        Ok(())
    }

    fn iter(&self) -> impl Iterator<Item = &SlotContrib> {
        self.entries.iter().take(self.len)
    }
}

fn swizzle_range(offset: usize, len: u8) -> Result<&'static str, DiffError> {
    match (offset, len) {
        (0, 2) => Ok("xy"),
        (1, 2) => Ok("yz"),
        (2, 2) => Ok("zw"),
        (0, 3) => Ok("xyz"),
        (1, 3) => Ok("yzw"),
        (0, 4) => Ok("xyzw"),
        _ => Err(DiffError::UnsupportedExpr("vector constructor layout")),
    }
}

fn copy_sym_to<'a>(
    src: &DiffArena<'a>,
    id: SymId,
    dst: &mut DiffArena<'a>,
) -> Result<SymId, DiffError> {
    let ty = src.live_ty(id);
    match src.live_node(id) {
        SymNode::LitF32(v) => dst.lit_f32(v),
        SymNode::LitBool(b) => dst.lit_bool(b),
        SymNode::LitU32(v) => dst.lit_u32(v),
        SymNode::LitI32(v) => dst.lit_i32(v),
        SymNode::Var(name) => dst.var(name, ty),
        SymNode::DVar(name, ch) => dst.dvar(name, ch, ty),
        SymNode::TapeVar(slot) => dst.tape_var(slot, ty),
        SymNode::AdjVar(slot) => dst.adj_var(slot, ty),
        SymNode::Unary(op, inner) => {
            let a = copy_sym_to(src, inner, dst)?;
            match op {
                IrUnaryOp::Neg => dst.neg(a),
                IrUnaryOp::Not => dst.push(SymNode::Unary(IrUnaryOp::Not, a), IrTy::Bool),
                IrUnaryOp::BitNot => dst.push(SymNode::Unary(IrUnaryOp::BitNot, a), ty),
            }
        }
        SymNode::Binary(op, lhs, rhs) => {
            let a = copy_sym_to(src, lhs, dst)?;
            let b = copy_sym_to(src, rhs, dst)?;
            dst.binary(op, a, b)
        }
        SymNode::Field(base, field) => {
            let b = copy_sym_to(src, base, dst)?;
            dst.field(b, field)
        }
        SymNode::Construct(cty, off, cnt) => {
            let mut items = [SymId(0); 8];
            let sl = src.node_args(off, cnt);
            let items = items.get_mut(..sl.len()).ok_or(DiffError::TapeOverflow)?;
            for (item, &a) in items.iter_mut().zip(sl) {
                *item = copy_sym_to(src, a, dst)?;
            }
            dst.construct(cty, items)
        }
        SymNode::Call(name, off, cnt) => {
            let mut items = [SymId(0); 8];
            let sl = src.node_args(off, cnt);
            let items = items.get_mut(..sl.len()).ok_or(DiffError::TapeOverflow)?;
            for (item, &a) in items.iter_mut().zip(sl) {
                *item = copy_sym_to(src, a, dst)?;
            }
            dst.primal_call(name, items, ty)
        }
        SymNode::Cast(cty, inner) => {
            let a = copy_sym_to(src, inner, dst)?;
            dst.push(SymNode::Cast(cty, a), cty)
        }
        SymNode::Select { kind, cond, then_val, else_val } => {
            let c = copy_sym_to(src, cond, dst)?;
            let t = copy_sym_to(src, then_val, dst)?;
            let f = copy_sym_to(src, else_val, dst)?;
            dst.select(kind, c, t, f)
        }
    }
}

fn has_diff_dep(tape: &PrimalTape<'_>, id: SymId) -> bool {
    match tape.arena.live_node(id) {
        SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_) => {
            false
        }
        SymNode::Var(name) => {
            tape.slot_of_param(name).is_some_and(|s| tape.differentiable_slot(s))
        }
        SymNode::TapeVar(slot) => tape.differentiable_slot(slot),
        SymNode::DVar(_, _) | SymNode::AdjVar(_) => false,
        SymNode::Unary(IrUnaryOp::Neg, inner) | SymNode::Field(inner, _) => {
            has_diff_dep(tape, inner)
        }
        SymNode::Unary(IrUnaryOp::Not | IrUnaryOp::BitNot, _) => false,
        SymNode::Binary(op, lhs, rhs) => match op {
            IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div => {
                has_diff_dep(tape, lhs) || has_diff_dep(tape, rhs)
            }
            IrBinOp::Rem | IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le | IrBinOp::Gt
            | IrBinOp::Ge | IrBinOp::And | IrBinOp::Or | IrBinOp::BitAnd | IrBinOp::BitOr
            | IrBinOp::BitXor | IrBinOp::Shl | IrBinOp::Shr => false,
        },
        SymNode::Construct(ty, off, cnt) => {
            is_diff_ty(ty) && tape.arena.node_args(off, cnt).iter().any(|&a| has_diff_dep(tape, a))
        }
        SymNode::Call(name, off, cnt) => {
            !matches!(name, "floor" | "ceil" | "round" | "trunc" | "sign" | "step")
                && tape.arena.node_args(off, cnt).iter().any(|&a| has_diff_dep(tape, a))
        }
        SymNode::Cast(ty, inner) => ty == IrTy::F32 && has_diff_dep(tape, inner),
        SymNode::Select { then_val, else_val, .. } => {
            has_diff_dep(tape, then_val) || has_diff_dep(tape, else_val)
        }
    }
}

fn mark_expr_active(tape: &PrimalTape<'_>, id: SymId, active: &mut [bool; MAX_TAPE_SLOTS]) -> Result<(), DiffError> {
    match tape.arena.live_node(id) {
        SymNode::Var(name) => {
            if let Some(s) = tape.slot_of_param(name).filter(|&s| tape.differentiable_slot(s)) {
                *active.get_mut(usize::from(s)).ok_or(DiffError::TapeOverflow)? = true;
            }
        }
        SymNode::TapeVar(slot) => {
            if tape.differentiable_slot(slot) {
                *active.get_mut(usize::from(slot)).ok_or(DiffError::TapeOverflow)? = true;
            }
        }
        SymNode::Unary(IrUnaryOp::Neg, inner) | SymNode::Field(inner, _) => {
            mark_expr_active(tape, inner, active)?;
        }
        SymNode::Binary(op, lhs, rhs)
            if matches!(op, IrBinOp::Add | IrBinOp::Sub | IrBinOp::Mul | IrBinOp::Div) =>
        {
            mark_expr_active(tape, lhs, active)?;
            mark_expr_active(tape, rhs, active)?;
        }
        SymNode::Construct(ty, off, cnt) if is_diff_ty(ty) => {
            for &a in tape.arena.node_args(off, cnt) {
                mark_expr_active(tape, a, active)?;
            }
        }
        SymNode::Call(name, off, cnt)
            if !matches!(name, "floor" | "ceil" | "round" | "trunc" | "sign" | "step") =>
        {
            for &a in tape.arena.node_args(off, cnt) {
                mark_expr_active(tape, a, active)?;
            }
        }
        SymNode::Cast(IrTy::F32, inner) => mark_expr_active(tape, inner, active)?,
        SymNode::Select { then_val, else_val, .. } => {
            mark_expr_active(tape, then_val, active)?;
            mark_expr_active(tape, else_val, active)?;
        }
        SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_) | SymNode::LitI32(_)
        | SymNode::DVar(..) | SymNode::AdjVar(_) | SymNode::Binary(..)
        | SymNode::Construct(..) | SymNode::Call(..)
        | SymNode::Unary(IrUnaryOp::Not | IrUnaryOp::BitNot, _)
        | SymNode::Cast(
            IrTy::Void | IrTy::Bool | IrTy::I32
            | IrTy::U32 | IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4 | IrTy::UVec2 | IrTy::UVec3
            | IrTy::UVec4 | IrTy::IVec2 | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2 | IrTy::Mat3
            | IrTy::Mat4 | IrTy::Struct(_) | IrTy::Array(..),
            _,
        ) => {}
    }
    Ok(())
}

fn compute_active_block(
    tape: &PrimalTape<'_>,
    block: TapeBlock,
    active: &mut [bool; MAX_TAPE_SLOTS],
) -> Result<(), DiffError> {
    let mut cur = block.tail;
    while cur != TAPE_NONE {
        match *tape.stmts.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)? {
            TapeStmt::Bind { dst, expr } => {
                if *active.get(usize::from(dst)).ok_or(DiffError::TapeOverflow)? && tape.differentiable_slot(dst) {
                    mark_expr_active(tape, expr, active)?;
                }
            }
            TapeStmt::Branch { then_block, else_block, phi_start, phi_len, .. } => {
                for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)? {
                    if *active.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?
                        && tape.differentiable_slot(phi.phi_slot)
                    {
                        *active.get_mut(usize::from(phi.then_slot)).ok_or(DiffError::TapeOverflow)? = true;
                        *active.get_mut(usize::from(phi.else_slot)).ok_or(DiffError::TapeOverflow)? = true;
                    }
                }
                compute_active_block(tape, then_block, active)?;
                compute_active_block(tape, else_block, active)?;
            }
        }
        cur = *tape.prev.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)?;
    }
    Ok(())
}

fn compute_active_adjoints(tape: &PrimalTape<'_>) -> Result<[bool; MAX_TAPE_SLOTS], DiffError> {
    let mut active = [false; MAX_TAPE_SLOTS];
    if let Some(ret) = tape.ret_slot {
        *active.get_mut(usize::from(ret)).ok_or(DiffError::TapeOverflow)? = true;
    }
    compute_active_block(tape, tape.root_block, &mut active)?;
    Ok(active)
}

fn slot_adj_sym<'a>(
    tape: &PrimalTape<'a>,
    slot: u16,
    scratch: &mut DiffArena<'a>,
) -> Result<SymId, DiffError> {
    let info = *tape.slots.get(usize::from(slot)).ok_or(DiffError::TapeOverflow)?;
    match info.param_name {
        Some(name) => scratch.dvar(name, None, info.ty),
        None => scratch.adj_var(slot, info.ty),
    }
}

fn pullback_bind<'a>(
    tape: &PrimalTape<'a>,
    dst: u16,
    expr: SymId,
    scratch: &mut DiffArena<'a>,
    contribs: &mut PullbackContribs,
) -> Result<(), DiffError> {
    scratch.clear();
    contribs.clear();
    let dst_ty = tape.slots.get(usize::from(dst)).ok_or(DiffError::TapeOverflow)?.ty;
    if !is_diff_ty(dst_ty) {
        return Ok(());
    }
    let adj = slot_adj_sym(tape, dst, scratch)?;
    let top_primal = match tape.slots.get(usize::from(dst)).ok_or(DiffError::TapeOverflow)?.param_name {
        Some(name) => scratch.var(name, dst_ty)?,
        None => scratch.tape_var(dst, dst_ty)?,
    };
    pullback_sym(tape, expr, adj, Some(top_primal), scratch, contribs)
}

fn pullback_sym<'a>(
    tape: &PrimalTape<'a>,
    expr: SymId,
    adj: SymId,
    top_primal: Option<SymId>,
    scratch: &mut DiffArena<'a>,
    contribs: &mut PullbackContribs,
) -> Result<(), DiffError> {
    if scratch.is_zero(adj) {
        return Ok(());
    }
    match tape.arena.live_node(expr) {
        SymNode::LitF32(_)
        | SymNode::LitBool(_)
        | SymNode::LitU32(_)
        | SymNode::LitI32(_)
        | SymNode::DVar(_, _)
        | SymNode::AdjVar(_) => Ok(()),
        SymNode::Var(name) => {
            if let Some(slot) = tape.slot_of_param(name).filter(|&s| tape.differentiable_slot(s)) {
                contribs.add_full(slot, adj, scratch)?;
            }
            Ok(())
        }
        SymNode::TapeVar(slot) => {
            if tape.differentiable_slot(slot) {
                contribs.add_full(slot, adj, scratch)?;
            }
            Ok(())
        }
        SymNode::Unary(IrUnaryOp::Neg, inner) => {
            let neg_adj = scratch.neg(adj)?;
            pullback_sym(tape, inner, neg_adj, None, scratch, contribs)
        }
        SymNode::Unary(_, _) => Ok(()),
        SymNode::Binary(op, lhs, rhs) => {
            let lty = tape.arena.live_ty(lhs);
            let rty = tape.arena.live_ty(rhs);
            let aty = scratch.live_ty(adj);
            match op {
                IrBinOp::Add => {
                    if has_diff_dep(tape, lhs) {
                        let da = scratch.reduce_to_ty(adj, lty)?;
                        pullback_sym(tape, lhs, da, None, scratch, contribs)?;
                    }
                    if has_diff_dep(tape, rhs) {
                        let db = scratch.reduce_to_ty(adj, rty)?;
                        pullback_sym(tape, rhs, db, None, scratch, contribs)?;
                    }
                    Ok(())
                }
                IrBinOp::Sub => {
                    if has_diff_dep(tape, lhs) {
                        let da = scratch.reduce_to_ty(adj, lty)?;
                        pullback_sym(tape, lhs, da, None, scratch, contribs)?;
                    }
                    if has_diff_dep(tape, rhs) {
                        let na = scratch.neg(adj)?;
                        let db = scratch.reduce_to_ty(na, rty)?;
                        pullback_sym(tape, rhs, db, None, scratch, contribs)?;
                    }
                    Ok(())
                }
                IrBinOp::Mul => {
                    if has_diff_dep(tape, lhs) {
                        let b_c = copy_sym_to(&tape.arena, rhs, scratch)?;
                        let da = if is_vec_ty(aty) && lty == IrTy::F32 && is_vec_ty(rty) {
                            scratch.call("dot", &[adj, b_c], IrTy::F32)?
                        } else {
                            let p = scratch.mul(adj, b_c)?;
                            scratch.reduce_to_ty(p, lty)?
                        };
                        pullback_sym(tape, lhs, da, None, scratch, contribs)?;
                    }
                    if has_diff_dep(tape, rhs) {
                        let a_c = copy_sym_to(&tape.arena, lhs, scratch)?;
                        let db = if is_vec_ty(aty) && rty == IrTy::F32 && is_vec_ty(lty) {
                            scratch.call("dot", &[adj, a_c], IrTy::F32)?
                        } else {
                            let p = scratch.mul(adj, a_c)?;
                            scratch.reduce_to_ty(p, rty)?
                        };
                        pullback_sym(tape, rhs, db, None, scratch, contribs)?;
                    }
                    Ok(())
                }
                IrBinOp::Div => {
                    if has_diff_dep(tape, lhs) {
                        let b_c = copy_sym_to(&tape.arena, rhs, scratch)?;
                        let q = scratch.div(adj, b_c)?;
                        let da = scratch.reduce_to_ty(q, lty)?;
                        pullback_sym(tape, lhs, da, None, scratch, contribs)?;
                    }
                    if has_diff_dep(tape, rhs) {
                        let a_c = copy_sym_to(&tape.arena, lhs, scratch)?;
                        let b_c = copy_sym_to(&tape.arena, rhs, scratch)?;
                        let b2 = scratch.mul(b_c, b_c)?;
                        let db = if is_vec_ty(aty) && rty == IrTy::F32 && is_vec_ty(lty) {
                            let dp = scratch.call("dot", &[adj, a_c], IrTy::F32)?;
                            let ndp = scratch.neg(dp)?;
                            scratch.div(ndp, b2)?
                        } else {
                            let prod = scratch.mul(adj, a_c)?;
                            let nprod = scratch.neg(prod)?;
                            let q = scratch.div(nprod, b2)?;
                            scratch.reduce_to_ty(q, rty)?
                        };
                        pullback_sym(tape, rhs, db, None, scratch, contribs)?;
                    }
                    Ok(())
                }
                IrBinOp::Rem | IrBinOp::Eq | IrBinOp::Ne | IrBinOp::Lt | IrBinOp::Le
                | IrBinOp::Gt | IrBinOp::Ge | IrBinOp::And | IrBinOp::Or | IrBinOp::BitAnd
                | IrBinOp::BitOr | IrBinOp::BitXor | IrBinOp::Shl | IrBinOp::Shr => Ok(()),
            }
        }
        SymNode::Field(base, field) => {
            let base_ty = tape.arena.live_ty(base);
            let Some(n) = vec_len(base_ty) else {
                return Ok(());
            };
            let bytes = field.as_bytes();
            if bytes.is_empty() || bytes.len() > 4 {
                return Err(DiffError::UnsupportedExpr("invalid swizzle length"));
            }
            let direct_slot = match tape.arena.live_node(base) {
                SymNode::Var(name) => tape.slot_of_param(name),
                SymNode::TapeVar(s) => Some(s),
                SymNode::LitF32(_) | SymNode::LitBool(_) | SymNode::LitU32(_)
                | SymNode::LitI32(_) | SymNode::DVar(..) | SymNode::AdjVar(_)
                | SymNode::Unary(..) | SymNode::Binary(..) | SymNode::Field(..)
                | SymNode::Construct(..) | SymNode::Call(..) | SymNode::Cast(..)
                | SymNode::Select { .. } => None,
            };
            if let Some(slot) = direct_slot.filter(|&s| tape.differentiable_slot(s)) {
                for (k, &ch) in (0u8..).zip(bytes) {
                    let ci = comp_index(ch).ok_or(DiffError::UnsupportedExpr("swizzle pullback"))?;
                    if ci >= n {
                        return Err(DiffError::UnsupportedExpr("swizzle out of range"));
                    }
                    let comp_adj = if bytes.len() == 1 {
                        adj
                    } else {
                        scratch.field(adj, comp_name(k))?
                    };
                    contribs.add_comp(slot, ci, comp_adj, scratch)?;
                }
                return Ok(());
            }

            let mut comps = [SymId(0); 4];
            for c in comps.iter_mut().take(usize::from(n)) {
                *c = scratch.lit_f32(0.0)?;
            }
            for (k, &ch) in (0u8..).zip(bytes) {
                let ci = comp_index(ch).ok_or(DiffError::UnsupportedExpr("swizzle pullback"))?;
                if ci >= n {
                    return Err(DiffError::UnsupportedExpr("swizzle out of range"));
                }
                let comp_adj = if bytes.len() == 1 {
                    adj
                } else {
                    scratch.field(adj, comp_name(k))?
                };
                let value = comps.get_mut(usize::from(ci)).ok_or(DiffError::TapeOverflow)?;
                *value = scratch.add(*value, comp_adj)?;
            }
            let base_adj = scratch.construct(base_ty, comps.get(..usize::from(n)).ok_or(DiffError::TapeOverflow)?)?;
            pullback_sym(tape, base, base_adj, None, scratch, contribs)
        }
        SymNode::Construct(ty, off, cnt) => {
            if !is_vec_ty(ty) {
                return Ok(());
            }
            let args = tape.arena.node_args(off, cnt);
            if let &[arg] = args {
                if tape.arena.live_ty(arg) == IrTy::F32 {
                    let adj_s = scratch.reduce_to_ty(adj, IrTy::F32)?;
                    return pullback_sym(tape, arg, adj_s, None, scratch, contribs);
                }
            }
            let mut offset = 0usize;
            for &a in args {
                let aty = tape.arena.live_ty(a);
                match vec_len(aty) {
                    None => {
                        let Ok(component) = u8::try_from(offset) else { return Err(DiffError::TapeOverflow) };
                        let comp_adj = scratch.field(adj, comp_name(component))?;
                        pullback_sym(tape, a, comp_adj, None, scratch, contribs)?;
                        offset += 1;
                    }
                    Some(m) => {
                        let sub_adj = if offset == 0 && Some(m) == vec_len(ty) {
                            adj
                        } else {
                            let swiz = swizzle_range(offset, m)?;
                            scratch.field(adj, swiz)?
                        };
                        pullback_sym(tape, a, sub_adj, None, scratch, contribs)?;
                        offset += usize::from(m);
                    }
                }
            }
            Ok(())
        }
        SymNode::Cast(ty, inner) => {
            if ty == IrTy::F32 && tape.arena.live_ty(inner) == IrTy::F32 {
                pullback_sym(tape, inner, adj, None, scratch, contribs)
            } else {
                Ok(())
            }
        }
        SymNode::Select { kind, cond, then_val, else_val } => {
            let c_c = copy_sym_to(&tape.arena, cond, scratch)?;
            let z = scratch.zero(scratch.live_ty(adj))?;
            if has_diff_dep(tape, then_val) {
                let at = scratch.select(kind, c_c, adj, z)?;
                pullback_sym(tape, then_val, at, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, else_val) {
                let af = scratch.select(kind, c_c, z, adj)?;
                pullback_sym(tape, else_val, af, None, scratch, contribs)?;
            }
            Ok(())
        }
        SymNode::Call(name, off, cnt) => {
            pullback_call(tape, name, off, cnt, adj, top_primal, scratch, contribs)
        }
    }
}

fn pullback_call<'a>(
    tape: &PrimalTape<'a>,
    name: &'a str,
    off: u16,
    cnt: u8,
    adj: SymId,
    top_primal: Option<SymId>,
    scratch: &mut DiffArena<'a>,
    contribs: &mut PullbackContribs,
) -> Result<(), DiffError> {
    let args = tape.arena.node_args(off, cnt);
    if !args.iter().any(|&a| has_diff_dep(tape, a)) {
        return Ok(());
    }

    let ret_ty = scratch.live_ty(adj);
    match (name, args) {
        ("sin", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let c = scratch.call("cos", &[u], ret_ty)?;
            let du = scratch.mul(adj, c)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("cos", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let s = scratch.call("sin", &[u], ret_ty)?;
            let ns = scratch.neg(s)?;
            let du = scratch.mul(adj, ns)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("tan", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let c = scratch.call("cos", &[u], ret_ty)?;
            let c2 = scratch.mul(c, c)?;
            let du = scratch.div(adj, c2)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("exp", &[first]) => {
            let p = match top_primal {
                Some(tp) => tp,
                None => {
                    let u = copy_sym_to(&tape.arena, first, scratch)?;
                    scratch.call("exp", &[u], ret_ty)?
                }
            };
            let du = scratch.mul(adj, p)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("exp2", &[first]) => {
            let p = match top_primal {
                Some(tp) => tp,
                None => {
                    let u = copy_sym_to(&tape.arena, first, scratch)?;
                    scratch.call("exp2", &[u], ret_ty)?
                }
            };
            let ln2 = scratch.lit_f32(core::f32::consts::LN_2)?;
            let k = scratch.mul(p, ln2)?;
            let du = scratch.mul(adj, k)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("log" | "ln", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let du = scratch.div(adj, u)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("log2", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let ln2 = scratch.lit_f32(core::f32::consts::LN_2)?;
            let denom = scratch.mul(u, ln2)?;
            let du = scratch.div(adj, denom)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("sqrt", &[first]) => {
            let p = match top_primal {
                Some(tp) => tp,
                None => {
                    let u = copy_sym_to(&tape.arena, first, scratch)?;
                    scratch.call("sqrt", &[u], ret_ty)?
                }
            };
            let half = scratch.lit_f32(0.5)?;
            let num = scratch.mul(half, adj)?;
            let du = scratch.div(num, p)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("rsqrt", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let neg_half = scratch.lit_f32(-0.5)?;
            let num = scratch.mul(neg_half, adj)?;
            let sq = scratch.call("sqrt", &[u], ret_ty)?;
            let denom = scratch.mul(u, sq)?;
            let du = scratch.div(num, denom)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("abs", &[first]) => {
            let u = copy_sym_to(&tape.arena, first, scratch)?;
            let s = scratch.call("sign", &[u], ret_ty)?;
            let du = scratch.mul(s, adj)?;
            pullback_sym(tape, first, du, None, scratch, contribs)
        }
        ("pow", &[u_src, v_src]) => {
            let uty = tape.arena.live_ty(u_src);
            let vty = tape.arena.live_ty(v_src);
            if has_diff_dep(tape, u_src) {
                let u = copy_sym_to(&tape.arena, u_src, scratch)?;
                let v = copy_sym_to(&tape.arena, v_src, scratch)?;
                let one = scratch.one(scratch.live_ty(v))?;
                let vm1 = scratch.sub(v, one)?;
                let up = scratch.call("pow", &[u, vm1], ret_ty)?;
                let t = scratch.mul(v, up)?;
                let p = scratch.mul(adj, t)?;
                let du = scratch.reduce_to_ty(p, uty)?;
                pullback_sym(tape, u_src, du, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, v_src) {
                let u = copy_sym_to(&tape.arena, u_src, scratch)?;
                let p = match top_primal {
                    Some(tp) => tp,
                    None => {
                        let v = copy_sym_to(&tape.arena, v_src, scratch)?;
                        scratch.call("pow", &[u, v], ret_ty)?
                    }
                };
                let lu = scratch.call("log", &[u], ret_ty)?;
                let t = scratch.mul(p, lu)?;
                let prod = scratch.mul(adj, t)?;
                let dv = scratch.reduce_to_ty(prod, vty)?;
                pullback_sym(tape, v_src, dv, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("max", &[a_src, b_src]) => {
            let kind = if is_vec_ty(ret_ty) {
                SymSelectKind::ComponentCond
            } else {
                SymSelectKind::ScalarCond
            };
            let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
            let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
            let a_v = scratch.splat_if_needed(a_c, ret_ty)?;
            let b_v = scratch.splat_if_needed(b_c, ret_ty)?;
            let cond = scratch.binary(IrBinOp::Ge, a_v, b_v)?;
            let zero = scratch.zero(ret_ty)?;
            if has_diff_dep(tape, a_src) {
                let sel = scratch.select(kind, cond, adj, zero)?;
                let da = scratch.reduce_to_ty(sel, tape.arena.live_ty(a_src))?;
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let sel = scratch.select(kind, cond, zero, adj)?;
                let db = scratch.reduce_to_ty(sel, tape.arena.live_ty(b_src))?;
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("min", &[a_src, b_src]) => {
            let kind = if is_vec_ty(ret_ty) {
                SymSelectKind::ComponentCond
            } else {
                SymSelectKind::ScalarCond
            };
            let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
            let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
            let a_v = scratch.splat_if_needed(a_c, ret_ty)?;
            let b_v = scratch.splat_if_needed(b_c, ret_ty)?;
            let cond = scratch.binary(IrBinOp::Le, a_v, b_v)?;
            let zero = scratch.zero(ret_ty)?;
            if has_diff_dep(tape, a_src) {
                let sel = scratch.select(kind, cond, adj, zero)?;
                let da = scratch.reduce_to_ty(sel, tape.arena.live_ty(a_src))?;
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let sel = scratch.select(kind, cond, zero, adj)?;
                let db = scratch.reduce_to_ty(sel, tape.arena.live_ty(b_src))?;
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("clamp", &[x_src, lo_src, hi_src]) => {
            let kind = if is_vec_ty(ret_ty) {
                SymSelectKind::ComponentCond
            } else {
                SymSelectKind::ScalarCond
            };
            let x_c = copy_sym_to(&tape.arena, x_src, scratch)?;
            let lo_raw = copy_sym_to(&tape.arena, lo_src, scratch)?;
            let hi_raw = copy_sym_to(&tape.arena, hi_src, scratch)?;
            let lo_c = scratch.splat_if_needed(lo_raw, ret_ty)?;
            let hi_c = scratch.splat_if_needed(hi_raw, ret_ty)?;
            let zero = scratch.zero(ret_ty)?;

            if has_diff_dep(tape, x_src) {
                let dx = if is_vec_ty(ret_ty) {
                    let gt_lo = scratch.binary(IrBinOp::Gt, x_c, lo_c)?;
                    let lt_hi = scratch.binary(IrBinOp::Lt, x_c, hi_c)?;
                    let inner = scratch.select(SymSelectKind::ComponentCond, gt_lo, adj, zero)?;
                    scratch.select(SymSelectKind::ComponentCond, lt_hi, inner, zero)?
                } else {
                    let gt_lo = scratch.binary(IrBinOp::Gt, x_c, lo_c)?;
                    let lt_hi = scratch.binary(IrBinOp::Lt, x_c, hi_c)?;
                    let in_range = scratch.binary(IrBinOp::And, gt_lo, lt_hi)?;
                    scratch.select(SymSelectKind::ScalarCond, in_range, adj, zero)?
                };
                pullback_sym(tape, x_src, dx, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, lo_src) {
                let le_lo = scratch.binary(IrBinOp::Le, x_c, lo_c)?;
                let sel = scratch.select(kind, le_lo, adj, zero)?;
                let dlo = scratch.reduce_to_ty(sel, tape.arena.live_ty(lo_src))?;
                pullback_sym(tape, lo_src, dlo, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, hi_src) {
                let le_lo = scratch.binary(IrBinOp::Le, x_c, lo_c)?;
                let ge_hi = scratch.binary(IrBinOp::Ge, x_c, hi_c)?;
                let hi_sel = scratch.select(kind, ge_hi, adj, zero)?;
                let masked = scratch.select(kind, le_lo, zero, hi_sel)?;
                let dhi = scratch.reduce_to_ty(masked, tape.arena.live_ty(hi_src))?;
                pullback_sym(tape, hi_src, dhi, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("saturate", &[x_src]) => {
            let x_c = copy_sym_to(&tape.arena, x_src, scratch)?;
            let zero = scratch.zero(ret_ty)?;
            let one = scratch.one(ret_ty)?;
            let dx = if is_vec_ty(ret_ty) {
                let gt0 = scratch.binary(IrBinOp::Gt, x_c, zero)?;
                let lt1 = scratch.binary(IrBinOp::Lt, x_c, one)?;
                let inner = scratch.select(SymSelectKind::ComponentCond, gt0, adj, zero)?;
                scratch.select(SymSelectKind::ComponentCond, lt1, inner, zero)?
            } else {
                let gt0 = scratch.binary(IrBinOp::Gt, x_c, zero)?;
                let lt1 = scratch.binary(IrBinOp::Lt, x_c, one)?;
                let in_range = scratch.binary(IrBinOp::And, gt0, lt1)?;
                scratch.select(SymSelectKind::ScalarCond, in_range, adj, zero)?
            };
            pullback_sym(tape, x_src, dx, None, scratch, contribs)
        }
        ("mix" | "lerp", &[a_src, b_src, t_src]) => {
            let t_ty = tape.arena.live_ty(t_src);
            if has_diff_dep(tape, a_src) {
                let t_c = copy_sym_to(&tape.arena, t_src, scratch)?;
                let one = scratch.one(t_ty)?;
                let omt = scratch.sub(one, t_c)?;
                let prod = scratch.mul(adj, omt)?;
                let da = scratch.reduce_to_ty(prod, tape.arena.live_ty(a_src))?;
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let t_c = copy_sym_to(&tape.arena, t_src, scratch)?;
                let prod = scratch.mul(adj, t_c)?;
                let db = scratch.reduce_to_ty(prod, tape.arena.live_ty(b_src))?;
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, t_src) {
                let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
                let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
                let bma = scratch.sub(b_c, a_c)?;
                let dt = if is_vec_ty(ret_ty) && t_ty == IrTy::F32 {
                    scratch.call("dot", &[adj, bma], IrTy::F32)?
                } else {
                    let prod = scratch.mul(adj, bma)?;
                    scratch.reduce_to_ty(prod, t_ty)?
                };
                pullback_sym(tape, t_src, dt, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("fma", &[a_src, b_src, c_src]) => {
            let aty = tape.arena.live_ty(a_src);
            let bty = tape.arena.live_ty(b_src);
            let cty = tape.arena.live_ty(c_src);
            if has_diff_dep(tape, a_src) {
                let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
                let da = if is_vec_ty(ret_ty) && aty == IrTy::F32 && is_vec_ty(bty) {
                    scratch.call("dot", &[adj, b_c], IrTy::F32)?
                } else {
                    let p = scratch.mul(adj, b_c)?;
                    scratch.reduce_to_ty(p, aty)?
                };
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
                let db = if is_vec_ty(ret_ty) && bty == IrTy::F32 && is_vec_ty(aty) {
                    scratch.call("dot", &[adj, a_c], IrTy::F32)?
                } else {
                    let p = scratch.mul(adj, a_c)?;
                    scratch.reduce_to_ty(p, bty)?
                };
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, c_src) {
                let dc = scratch.reduce_to_ty(adj, cty)?;
                pullback_sym(tape, c_src, dc, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("smoothstep", &[e0_src, e1_src, x_src]) => {
            let e0_raw = copy_sym_to(&tape.arena, e0_src, scratch)?;
            let e1_raw = copy_sym_to(&tape.arena, e1_src, scratch)?;
            let x_c = copy_sym_to(&tape.arena, x_src, scratch)?;
            let e0_c = scratch.splat_if_needed(e0_raw, ret_ty)?;
            let e1_c = scratch.splat_if_needed(e1_raw, ret_ty)?;
            let span = scratch.sub(e1_c, e0_c)?;
            let xme0 = scratch.sub(x_c, e0_c)?;
            let raw_t = scratch.div(xme0, span)?;
            let z = scratch.zero(ret_ty)?;
            let o = scratch.one(ret_ty)?;
            let t = scratch.call("clamp", &[raw_t, z, o], ret_ty)?;
            let six = scratch.lit_f32(6.0)?;
            let omt = scratch.sub(o, t)?;
            let st = scratch.mul(six, t)?;
            let slope = scratch.mul(st, omt)?;
            let dt = scratch.mul(adj, slope)?;
            let g = scratch.div(dt, span)?;

            if has_diff_dep(tape, x_src) {
                let dx = scratch.reduce_to_ty(g, tape.arena.live_ty(x_src))?;
                pullback_sym(tape, x_src, dx, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, e0_src) {
                let tm1 = scratch.sub(t, o)?;
                let ge0 = scratch.mul(g, tm1)?;
                let de0 = scratch.reduce_to_ty(ge0, tape.arena.live_ty(e0_src))?;
                pullback_sym(tape, e0_src, de0, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, e1_src) {
                let gt = scratch.mul(g, t)?;
                let ngt = scratch.neg(gt)?;
                let de1 = scratch.reduce_to_ty(ngt, tape.arena.live_ty(e1_src))?;
                pullback_sym(tape, e1_src, de1, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("dot", &[a_src, b_src]) => {
            if has_diff_dep(tape, a_src) {
                let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
                let da = scratch.mul(b_c, adj)?;
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
                let db = scratch.mul(a_c, adj)?;
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("length", &[v_src]) => {
            let v_c = copy_sym_to(&tape.arena, v_src, scratch)?;
            let len_p = match top_primal {
                Some(tp) => tp,
                None => scratch.call("length", &[v_c], IrTy::F32)?,
            };
            let eps = scratch.lit_f32(1e-12)?;
            let safe_len = scratch.call("max", &[len_p, eps], IrTy::F32)?;
            let scale = scratch.div(adj, safe_len)?;
            let dv = scratch.mul(v_c, scale)?;
            pullback_sym(tape, v_src, dv, None, scratch, contribs)
        }
        ("distance", &[a_src, b_src]) => {
            let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
            let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
            let diff = scratch.sub(a_c, b_c)?;
            let dist_p = match top_primal {
                Some(tp) => tp,
                None => scratch.call("length", &[diff], IrTy::F32)?,
            };
            let eps = scratch.lit_f32(1e-12)?;
            let safe_len = scratch.call("max", &[dist_p, eps], IrTy::F32)?;
            let scale = scratch.div(adj, safe_len)?;
            let g = scratch.mul(diff, scale)?;
            if has_diff_dep(tape, a_src) {
                pullback_sym(tape, a_src, g, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let ng = scratch.neg(g)?;
                pullback_sym(tape, b_src, ng, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("normalize", &[v_src]) => {
            let v_c = copy_sym_to(&tape.arena, v_src, scratch)?;
            let v_hat = match top_primal {
                Some(tp) => tp,
                None => scratch.call("normalize", &[v_c], ret_ty)?,
            };
            let raw_len = scratch.call("length", &[v_c], IrTy::F32)?;
            let eps = scratch.lit_f32(1e-12)?;
            let safe_len = scratch.call("max", &[raw_len, eps], IrTy::F32)?;
            let proj = scratch.call("dot", &[v_hat, adj], IrTy::F32)?;
            let proj_vec = scratch.mul(v_hat, proj)?;
            let perp = scratch.sub(adj, proj_vec)?;
            let dv = scratch.div(perp, safe_len)?;
            pullback_sym(tape, v_src, dv, None, scratch, contribs)
        }
        ("cross", &[a_src, b_src]) => {
            if has_diff_dep(tape, a_src) {
                let b_c = copy_sym_to(&tape.arena, b_src, scratch)?;
                let da = scratch.call("cross", &[b_c, adj], IrTy::Vec3)?;
                pullback_sym(tape, a_src, da, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, b_src) {
                let a_c = copy_sym_to(&tape.arena, a_src, scratch)?;
                let db = scratch.call("cross", &[adj, a_c], IrTy::Vec3)?;
                pullback_sym(tape, b_src, db, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("reflect", &[i_src, n_src]) => {
            let n_c = copy_sym_to(&tape.arena, n_src, scratch)?;
            let yn = scratch.call("dot", &[adj, n_c], IrTy::F32)?;
            let two = scratch.lit_f32(2.0)?;
            if has_diff_dep(tape, i_src) {
                let two_yn = scratch.mul(two, yn)?;
                let scaled_n = scratch.mul(n_c, two_yn)?;
                let di = scratch.sub(adj, scaled_n)?;
                pullback_sym(tape, i_src, di, None, scratch, contribs)?;
            }
            if has_diff_dep(tape, n_src) {
                let i_c = copy_sym_to(&tape.arena, i_src, scratch)?;
                let ni = scratch.call("dot", &[n_c, i_c], IrTy::F32)?;
                let t1 = scratch.mul(i_c, yn)?;
                let t2 = scratch.mul(adj, ni)?;
                let sum = scratch.add(t1, t2)?;
                let neg_two = scratch.lit_f32(-2.0)?;
                let dn = scratch.mul(neg_two, sum)?;
                pullback_sym(tape, n_src, dn, None, scratch, contribs)?;
            }
            Ok(())
        }
        ("fract" | "frac", &[first]) => pullback_sym(tape, first, adj, None, scratch, contribs),
        ("floor" | "ceil" | "round" | "trunc" | "sign" | "step", _) => Ok(()),
        _ => Err(DiffError::unsupported_call(name)),
    }
}

// ----------------------------------------------------------------------------
// MSL & WGSL Reverse-Mode AD Emission (`emit_msl_bwd_diff`, `emit_wgsl_bwd_diff`)
// ----------------------------------------------------------------------------

/// Emits a **Metal Shading Language (MSL 3.2)** reverse-mode AD function (`bwd_<name>` +
/// `struct BwdGrad_<name>`) using [`AccumMode::LocalStruct`].
pub fn emit_msl_bwd_diff(func: &IrFn<'_>, out: &mut dyn Write) -> Result<(), DiffError> {
    emit_bwd_diff_inner(DiffLang::Msl, func, AccumMode::LocalStruct, out)
}

/// Emits a **WGSL** reverse-mode AD function (`fn bwd_<name>` + `struct BwdGrad_<name>`) using
/// [`AccumMode::LocalStruct`].
pub fn emit_wgsl_bwd_diff(func: &IrFn<'_>, out: &mut dyn Write) -> Result<(), DiffError> {
    emit_bwd_diff_inner(DiffLang::Wgsl, func, AccumMode::LocalStruct, out)
}

/// Emits a **Metal Shading Language (MSL 3.2)** reverse-mode AD function with explicit [`AccumMode`].
pub fn emit_msl_bwd_diff_with(
    func: &IrFn<'_>,
    mode: AccumMode,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_bwd_diff_inner(DiffLang::Msl, func, mode, out)
}

/// Emits a **WGSL** reverse-mode AD function with explicit [`AccumMode`].
pub fn emit_wgsl_bwd_diff_with(
    func: &IrFn<'_>,
    mode: AccumMode,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    emit_bwd_diff_inner(DiffLang::Wgsl, func, mode, out)
}

fn write_zero_lit(lang: DiffLang, out: &mut dyn Write, ty: IrTy) -> fmt::Result {
    match (lang, ty) {
        (DiffLang::Msl, IrTy::F32) => out.write_str("0.0f"),
        (DiffLang::Wgsl, IrTy::F32) => out.write_str("0.0"),
        (DiffLang::Msl, IrTy::Vec2) => out.write_str("float2(0.0f)"),
        (DiffLang::Wgsl, IrTy::Vec2) => out.write_str("vec2<f32>(0.0)"),
        (DiffLang::Msl, IrTy::Vec3) => out.write_str("float3(0.0f)"),
        (DiffLang::Wgsl, IrTy::Vec3) => out.write_str("vec3<f32>(0.0)"),
        (DiffLang::Msl, IrTy::Vec4) => out.write_str("float4(0.0f)"),
        (DiffLang::Wgsl, IrTy::Vec4) => out.write_str("vec4<f32>(0.0)"),
        (DiffLang::Msl | DiffLang::Wgsl, IrTy::Bool) => out.write_str("false"),
        (DiffLang::Msl | DiffLang::Wgsl, IrTy::U32) => out.write_str("0u"),
        (DiffLang::Msl, IrTy::I32) => out.write_str("0"),
        (DiffLang::Wgsl, IrTy::I32) => out.write_str("0i"),
        (lang, IrTy::Void | IrTy::UVec2 | IrTy::UVec3 | IrTy::UVec4 | IrTy::IVec2
            | IrTy::IVec3 | IrTy::IVec4 | IrTy::Mat2 | IrTy::Mat3 | IrTy::Mat4
            | IrTy::Struct(_) | IrTy::Array(..)) => match lang {
            DiffLang::Msl => out.write_str("0.0f"),
            DiffLang::Wgsl => out.write_str("0.0"),
        },
    }
}

fn write_slot_primal_name(tape: &PrimalTape<'_>, slot: u16, out: &mut dyn Write) -> fmt::Result {
    match tape.slots.get(usize::from(slot)).ok_or(fmt::Error)?.param_name {
        Some(name) => out.write_str(name),
        None => write!(out, "_t{slot}"),
    }
}

fn write_slot_adj_name(tape: &PrimalTape<'_>, slot: u16, out: &mut dyn Write) -> fmt::Result {
    match tape.slots.get(usize::from(slot)).ok_or(fmt::Error)?.param_name {
        Some(name) => write!(out, "d_{name}"),
        None => write!(out, "d__t{slot}"),
    }
}

fn emit_bwd_diff_inner(
    lang: DiffLang,
    func: &IrFn<'_>,
    mode: AccumMode,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    let tape = PrimalTape::record(func)?;
    let active = compute_active_adjoints(&tape)?;
    let ret_slot = tape.ret_slot.ok_or(DiffError::NonDifferentiableReturn)?;

    // 1. Emit result struct (`LocalStruct`) or WGSL CAS atomic-add helper (`AtomicBuffer`).
    match (lang, mode) {
        (DiffLang::Msl, AccumMode::LocalStruct) => {
            writeln!(out, "struct BwdGrad_{} {{", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                if p.diff {
                    write_indent(out, 1)?;
                    write_ty(lang, out, p.ty)?;
                    writeln!(out, " d_{};", p.name)?;
                }
            }
            writeln!(out, "}};")?;
            writeln!(out)?;
        }
        (DiffLang::Wgsl, AccumMode::LocalStruct) => {
            writeln!(out, "struct BwdGrad_{} {{", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                if p.diff {
                    write_indent(out, 1)?;
                    write!(out, "d_{}: ", p.name)?;
                    write_ty(lang, out, p.ty)?;
                    writeln!(out, ",")?;
                }
            }
            writeln!(out, "}}")?;
            writeln!(out)?;
        }
        (DiffLang::Msl, AccumMode::AtomicBuffer) => {}
        (DiffLang::Wgsl, AccumMode::AtomicBuffer) => {
            writeln!(
                out,
                "fn _bwd_{}_atomic_add_f32(slot: ptr<storage, atomic<u32>, read_write>, delta: f32) {{",
                tape.fn_name
            )?;
            writeln!(out, "    if (delta == 0.0) {{ return; }}")?;
            writeln!(out, "    var expected: u32 = atomicLoad(slot);")?;
            writeln!(out, "    loop {{")?;
            writeln!(out, "        let next: u32 = bitcast<u32>(bitcast<f32>(expected) + delta);")?;
            writeln!(out, "        let res = atomicCompareExchangeWeak(slot, expected, next);")?;
            writeln!(out, "        if (res.exchanged) {{ break; }}")?;
            writeln!(out, "        expected = res.old_value;")?;
            writeln!(out, "    }}")?;
            writeln!(out, "}}")?;
            writeln!(out)?;
        }
    }

    // 2. Emit function signature.
    match (lang, mode) {
        (DiffLang::Msl, AccumMode::LocalStruct) => {
            write!(out, "BwdGrad_{} bwd_{}(", tape.fn_name, tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                write_ty(lang, out, p.ty)?;
                write!(out, " {}, ", p.name)?;
            }
            write_ty(lang, out, tape.ret_ty)?;
            writeln!(out, " d_out) {{")?;
        }
        (DiffLang::Msl, AccumMode::AtomicBuffer) => {
            write!(out, "void bwd_{}_atomic(", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                write_ty(lang, out, p.ty)?;
                write!(out, " {}, ", p.name)?;
            }
            write_ty(lang, out, tape.ret_ty)?;
            writeln!(
                out,
                " d_out, device atomic<float>* grad_buf, uint base_offset) {{"
            )?;
        }
        (DiffLang::Wgsl, AccumMode::LocalStruct) => {
            write!(out, "fn bwd_{}(", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                write!(out, "{}: ", p.name)?;
                write_ty(lang, out, p.ty)?;
                out.write_str(", ")?;
            }
            out.write_str("d_out: ")?;
            write_ty(lang, out, tape.ret_ty)?;
            writeln!(out, ") -> BwdGrad_{} {{", tape.fn_name)?;
        }
        (DiffLang::Wgsl, AccumMode::AtomicBuffer) => {
            write!(out, "fn bwd_{}_atomic(", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                write!(out, "{}: ", p.name)?;
                write_ty(lang, out, p.ty)?;
                out.write_str(", ")?;
            }
            out.write_str("d_out: ")?;
            write_ty(lang, out, tape.ret_ty)?;
            writeln!(
                out,
                ", grad_buf: ptr<storage, array<atomic<u32>>, read_write>, base_offset: u32) {{"
            )?;
        }
    }

    // 3. Hoist branch-local primal tape slots and nested branch predicates so they remain in scope
    //    during the reverse pass.
    for (slot_idx, info) in tape.slots.iter().take(tape.slot_len).enumerate() {
        if info.param_name.is_none() && info.hoisted {
            write_indent(out, 1)?;
            match lang {
                DiffLang::Msl => {
                    write_ty(lang, out, info.ty)?;
                    write!(out, " _t{slot_idx} = ")?;
                }
                DiffLang::Wgsl => {
                    write!(out, "var _t{slot_idx}: ")?;
                    write_ty(lang, out, info.ty)?;
                    out.write_str(" = ")?;
                }
            }
            write_zero_lit(lang, out, info.ty)?;
            writeln!(out, ";")?;
        }
    }
    emit_hoisted_cond_decls(lang, &tape, tape.root_block, out)?;

    // 4. Emit forward primal pass.
    emit_tape_forward_block(lang, &tape, tape.root_block, 1, out)?;

    // 5. Declare adjoint variables (all differentiable params + active intermediate tape slots).
    for p in tape.params.iter().take(tape.param_len) {
        if !p.diff {
            continue;
        }
        write_indent(out, 1)?;
        match lang {
            DiffLang::Msl => {
                write_ty(lang, out, p.ty)?;
                write!(out, " d_{} = ", p.name)?;
            }
            DiffLang::Wgsl => {
                write!(out, "var d_{}: ", p.name)?;
                write_ty(lang, out, p.ty)?;
                out.write_str(" = ")?;
            }
        }
        if p.slot == ret_slot {
            out.write_str("d_out")?;
        } else {
            write_zero_lit(lang, out, p.ty)?;
        }
        writeln!(out, ";")?;
    }
    for (slot_idx, info) in tape.slots.iter().take(tape.slot_len).enumerate() {
        if info.param_name.is_some() || !*active.get(slot_idx).ok_or(DiffError::TapeOverflow)? || !is_diff_ty(info.ty) {
            continue;
        }
        write_indent(out, 1)?;
        match lang {
            DiffLang::Msl => {
                write_ty(lang, out, info.ty)?;
                write!(out, " d__t{slot_idx} = ")?;
            }
            DiffLang::Wgsl => {
                write!(out, "var d__t{slot_idx}: ")?;
                write_ty(lang, out, info.ty)?;
                out.write_str(" = ")?;
            }
        }
        if slot_idx == usize::from(ret_slot) {
            out.write_str("d_out")?;
        } else {
            write_zero_lit(lang, out, info.ty)?;
        }
        writeln!(out, ";")?;
    }

    // 6. Emit backward reverse-mode pullback pass.
    let mut scratch = DiffArena::new();
    let mut contribs = PullbackContribs::new();
    emit_tape_backward_block(
        lang,
        &tape,
        tape.root_block,
        &active,
        &mut scratch,
        &mut contribs,
        1,
        out,
    )?;

    // 7. Emit gradient return (`LocalStruct`) or associative atomic flush (`AtomicBuffer`).
    match (lang, mode) {
        (DiffLang::Msl, AccumMode::LocalStruct) => {
            write_indent(out, 1)?;
            writeln!(out, "BwdGrad_{} _grads;", tape.fn_name)?;
            for p in tape.params.iter().take(tape.param_len) {
                if p.diff {
                    write_indent(out, 1)?;
                    writeln!(out, "_grads.d_{} = d_{};", p.name, p.name)?;
                }
            }
            write_indent(out, 1)?;
            writeln!(out, "return _grads;")?;
        }
        (DiffLang::Wgsl, AccumMode::LocalStruct) => {
            write_indent(out, 1)?;
            write!(out, "return BwdGrad_{}(", tape.fn_name)?;
            let mut first = true;
            for p in tape.params.iter().take(tape.param_len) {
                if p.diff {
                    if !first {
                        out.write_str(", ")?;
                    }
                    first = false;
                    write!(out, "d_{}", p.name)?;
                }
            }
            writeln!(out, ");")?;
        }
        (DiffLang::Msl, AccumMode::AtomicBuffer) => {
            let mut offset = 0u32;
            for p in tape.params.iter().take(tape.param_len) {
                if !p.diff {
                    continue;
                }
                match vec_len(p.ty) {
                    None => {
                        write_indent(out, 1)?;
                        writeln!(
                            out,
                            "atomic_fetch_add_explicit(&grad_buf[base_offset + {offset}u], d_{}, memory_order_relaxed);",
                            p.name
                        )?;
                        offset += 1;
                    }
                    Some(n) => {
                        for c in 0..n {
                            write_indent(out, 1)?;
                            writeln!(
                                out,
                                "atomic_fetch_add_explicit(&grad_buf[base_offset + {offset}u], d_{}.{}, memory_order_relaxed);",
                                p.name,
                                comp_name(c)
                            )?;
                            offset += 1;
                        }
                    }
                }
            }
        }
        (DiffLang::Wgsl, AccumMode::AtomicBuffer) => {
            let mut offset = 0u32;
            for p in tape.params.iter().take(tape.param_len) {
                if !p.diff {
                    continue;
                }
                match vec_len(p.ty) {
                    None => {
                        write_indent(out, 1)?;
                        writeln!(
                            out,
                            "_bwd_{}_atomic_add_f32(&(*grad_buf)[base_offset + {offset}u], d_{});",
                            tape.fn_name, p.name
                        )?;
                        offset += 1;
                    }
                    Some(n) => {
                        for c in 0..n {
                            write_indent(out, 1)?;
                            writeln!(
                                out,
                                "_bwd_{}_atomic_add_f32(&(*grad_buf)[base_offset + {offset}u], d_{}.{});",
                                tape.fn_name,
                                p.name,
                                comp_name(c)
                            )?;
                            offset += 1;
                        }
                    }
                }
            }
        }
    }

    writeln!(out, "}}")?;
    Ok(())
}

fn emit_hoisted_cond_decls(
    lang: DiffLang,
    tape: &PrimalTape<'_>,
    block: TapeBlock,
    out: &mut dyn Write,
) -> fmt::Result {
    let mut cur = block.head;
    while cur != TAPE_NONE {
        if let TapeStmt::Branch { cond_id, cond_hoisted, then_block, else_block, .. } =
            *tape.stmts.get(usize::from(cur)).ok_or(fmt::Error)?
        {
            if cond_hoisted {
                write_indent(out, 1)?;
                match lang {
                    DiffLang::Msl => writeln!(out, "bool _c{cond_id} = false;")?,
                    DiffLang::Wgsl => writeln!(out, "var _c{cond_id}: bool = false;")?,
                }
            }
            emit_hoisted_cond_decls(lang, tape, then_block, out)?;
            emit_hoisted_cond_decls(lang, tape, else_block, out)?;
        }
        cur = *tape.next.get(usize::from(cur)).ok_or(fmt::Error)?;
    }
    Ok(())
}

fn emit_tape_forward_block(
    lang: DiffLang,
    tape: &PrimalTape<'_>,
    block: TapeBlock,
    depth: usize,
    out: &mut dyn Write,
) -> fmt::Result {
    let mut cur = block.head;
    while cur != TAPE_NONE {
        match *tape.stmts.get(usize::from(cur)).ok_or(fmt::Error)? {
            TapeStmt::Bind { dst, expr } => {
                let info = *tape.slots.get(usize::from(dst)).ok_or(fmt::Error)?;
                write_indent(out, depth)?;
                if info.hoisted {
                    write!(out, "_t{dst} = ")?;
                } else {
                    match lang {
                        DiffLang::Msl => {
                            out.write_str("const ")?;
                            write_ty(lang, out, info.ty)?;
                            write!(out, " _t{dst} = ")?;
                        }
                        DiffLang::Wgsl => {
                            write!(out, "let _t{dst}: ")?;
                            write_ty(lang, out, info.ty)?;
                            out.write_str(" = ")?;
                        }
                    }
                }
                tape.arena.emit_expr(lang, expr, out)?;
                writeln!(out, ";")?;
            }
            TapeStmt::Branch {
                cond_id,
                cond_expr,
                cond_hoisted,
                then_block,
                else_block,
                phi_start,
                phi_len,
            } => {
                write_indent(out, depth)?;
                if cond_hoisted {
                    write!(out, "_c{cond_id} = ")?;
                } else {
                    match lang {
                        DiffLang::Msl => write!(out, "const bool _c{cond_id} = ")?,
                        DiffLang::Wgsl => write!(out, "let _c{cond_id}: bool = ")?,
                    }
                }
                tape.arena.emit_expr(lang, cond_expr, out)?;
                writeln!(out, ";")?;

                let has_else = else_block.head != TAPE_NONE || phi_len > 0;

                write_indent(out, depth)?;
                writeln!(out, "if (_c{cond_id}) {{")?;
                emit_tape_forward_block(lang, tape, then_block, depth + 1, out)?;
                for phi in tape.phi_range(phi_start, phi_len).ok_or(fmt::Error)? {
                    write_indent(out, depth + 1)?;
                    write!(out, "_t{} = ", phi.phi_slot)?;
                    write_slot_primal_name(tape, phi.then_slot, out)?;
                    writeln!(out, ";")?;
                }
                write_indent(out, depth)?;
                if has_else {
                    writeln!(out, "}} else {{")?;
                    emit_tape_forward_block(lang, tape, else_block, depth + 1, out)?;
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(fmt::Error)? {
                        write_indent(out, depth + 1)?;
                        write!(out, "_t{} = ", phi.phi_slot)?;
                        write_slot_primal_name(tape, phi.else_slot, out)?;
                        writeln!(out, ";")?;
                    }
                    write_indent(out, depth)?;
                }
                writeln!(out, "}}")?;
            }
        }
        cur = *tape.next.get(usize::from(cur)).ok_or(fmt::Error)?;
    }
    Ok(())
}

fn emit_tape_backward_block<'a>(
    lang: DiffLang,
    tape: &PrimalTape<'a>,
    block: TapeBlock,
    active: &[bool; MAX_TAPE_SLOTS],
    scratch: &mut DiffArena<'a>,
    contribs: &mut PullbackContribs,
    depth: usize,
    out: &mut dyn Write,
) -> Result<(), DiffError> {
    let mut cur = block.tail;
    while cur != TAPE_NONE {
        match *tape.stmts.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)? {
            TapeStmt::Bind { dst, expr } => {
                if *active.get(usize::from(dst)).ok_or(DiffError::TapeOverflow)? && tape.differentiable_slot(dst) {
                    pullback_bind(tape, dst, expr, scratch, contribs)?;
                    for entry in contribs.iter() {
                        if let Some(full_id) = entry.full.filter(|&id| !scratch.is_zero(id)) {
                            write_indent(out, depth)?;
                            write_slot_adj_name(tape, entry.slot, out)?;
                            out.write_str(" += ")?;
                            scratch.emit_expr(lang, full_id, out)?;
                            writeln!(out, ";")?;
                        }
                        for (c, opt_id) in (0u8..).zip(&entry.comps) {
                            if let Some(cid) = (*opt_id).filter(|&id| !scratch.is_zero(id)) {
                                write_indent(out, depth)?;
                                write_slot_adj_name(tape, entry.slot, out)?;
                                write!(out, ".{} += ", comp_name(c))?;
                                scratch.emit_expr(lang, cid, out)?;
                                writeln!(out, ";")?;
                            }
                        }
                    }
                }
            }
            TapeStmt::Branch {
                cond_id,
                then_block,
                else_block,
                phi_start,
                phi_len,
                ..
            } => {
                let has_else = else_block.head != TAPE_NONE || phi_len > 0;

                write_indent(out, depth)?;
                writeln!(out, "if (_c{cond_id}) {{")?;
                for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)?.iter().rev() {
                    if *active.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?
                        && tape.differentiable_slot(phi.phi_slot)
                    {
                        write_indent(out, depth + 1)?;
                        write_slot_adj_name(tape, phi.then_slot, out)?;
                        out.write_str(" += ")?;
                        write_slot_adj_name(tape, phi.phi_slot, out)?;
                        writeln!(out, ";")?;
                    }
                }
                emit_tape_backward_block(
                    lang,
                    tape,
                    then_block,
                    active,
                    scratch,
                    contribs,
                    depth + 1,
                    out,
                )?;
                write_indent(out, depth)?;
                if has_else {
                    writeln!(out, "}} else {{")?;
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)?.iter().rev() {
                        if *active.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?
                            && tape.differentiable_slot(phi.phi_slot)
                        {
                            write_indent(out, depth + 1)?;
                            write_slot_adj_name(tape, phi.else_slot, out)?;
                            out.write_str(" += ")?;
                            write_slot_adj_name(tape, phi.phi_slot, out)?;
                            writeln!(out, ";")?;
                        }
                    }
                    emit_tape_backward_block(
                        lang,
                        tape,
                        else_block,
                        active,
                        scratch,
                        contribs,
                        depth + 1,
                        out,
                    )?;
                    write_indent(out, depth)?;
                }
                writeln!(out, "}}")?;
            }
        }
        cur = *tape.prev.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)?;
    }
    Ok(())
}

// ----------------------------------------------------------------------------
// #![no_std] CPU Reverse-Mode Evaluator (`eval_bwd_diff_fn`)
// ----------------------------------------------------------------------------

/// Evaluates reverse-mode automatic differentiation of `func` on CPU (`#![no_std]`) at `bindings`
/// with upstream cotangent `d_out`, executing the exact same [`PrimalTape`] and VJP pullbacks
/// emitted by [`emit_msl_bwd_diff`] and [`emit_wgsl_bwd_diff`].
pub fn eval_bwd_diff_fn<'a>(
    func: &IrFn<'a>,
    bindings: &[(&str, EvalVal)],
    d_out: EvalVal,
) -> Result<BwdGrads<'a>, DiffError> {
    let tape = PrimalTape::record(func)?;
    if !eval_val_matches_ty(d_out, tape.ret_ty) {
        return Err(DiffError::NonDifferentiableReturn);
    }
    let ret_slot = tape.ret_slot.ok_or(DiffError::NonDifferentiableReturn)?;

    let mut slot_vals = [EvalVal::F32(0.0); MAX_TAPE_SLOTS];
    let mut adj_vals = [EvalVal::F32(0.0); MAX_TAPE_SLOTS];
    for ((slot, adj), info) in slot_vals.iter_mut().zip(adj_vals.iter_mut())
        .zip(tape.slots.iter()).take(tape.slot_len)
    {
        let z = EvalVal::zero_of(info.ty);
        *slot = z;
        *adj = z;
    }

    for p in tape.params.iter().take(tape.param_len) {
        let val = bindings
            .iter()
            .rev()
            .find(|(k, _)| *k == p.name)
            .map(|(_, v)| *v)
            .ok_or(DiffError::UnknownParam)?;
        *slot_vals.get_mut(usize::from(p.slot)).ok_or(DiffError::TapeOverflow)? = val;
    }

    // 1. Forward pass: evaluate primal tape & record branch choices.
    let mut cond_vals = [false; MAX_TAPE_CONDS];
    eval_tape_forward_block(&tape, tape.root_block, &mut slot_vals, &mut cond_vals)?;

    // 2. Backward pass: seed return cotangent & walk tape in reverse with `Accum::accum`.
    let mut adj_active = [false; MAX_TAPE_SLOTS];
    *adj_vals.get_mut(usize::from(ret_slot)).ok_or(DiffError::TapeOverflow)? = d_out;
    *adj_active.get_mut(usize::from(ret_slot)).ok_or(DiffError::TapeOverflow)? = true;

    let mut scratch = DiffArena::new();
    let mut contribs = PullbackContribs::new();
    eval_tape_backward_block(
        &tape,
        tape.root_block,
        &slot_vals,
        &cond_vals,
        &mut adj_vals,
        &mut adj_active,
        &mut scratch,
        &mut contribs,
    )?;

    // 3. Collect all differentiable parameter gradients into `BwdGrads`.
    let mut grads = BwdGrads::new();
    for p in tape.params.iter().take(tape.param_len) {
        if p.diff {
            grads.push(p.name, *adj_vals.get(usize::from(p.slot)).ok_or(DiffError::TapeOverflow)?)?;
        }
    }
    Ok(grads)
}

fn eval_tape_forward_block(
    tape: &PrimalTape<'_>,
    block: TapeBlock,
    slot_vals: &mut [EvalVal; MAX_TAPE_SLOTS],
    cond_vals: &mut [bool; MAX_TAPE_CONDS],
) -> Result<(), DiffError> {
    let empty_adj = [EvalVal::F32(0.0); 1];
    let mut cur = block.head;
    while cur != TAPE_NONE {
        match *tape.stmts.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)? {
            TapeStmt::Bind { dst, expr } => {
                *slot_vals.get_mut(usize::from(dst)).ok_or(DiffError::TapeOverflow)? =
                    tape.arena.eval_with_tape(expr, tape, slot_vals, &empty_adj)?;
            }
            TapeStmt::Branch {
                cond_id,
                cond_expr,
                then_block,
                else_block,
                phi_start,
                phi_len,
                ..
            } => {
                let c_val = tape.arena.eval_with_tape(cond_expr, tape, slot_vals, &empty_adj)?;
                let taken = matches!(c_val, EvalVal::Bool(true));
                *cond_vals.get_mut(usize::from(cond_id)).ok_or(DiffError::TapeOverflow)? = taken;
                if taken {
                    eval_tape_forward_block(tape, then_block, slot_vals, cond_vals)?;
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)? {
                        *slot_vals.get_mut(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)? =
                            *slot_vals.get(usize::from(phi.then_slot)).ok_or(DiffError::TapeOverflow)?;
                    }
                } else {
                    eval_tape_forward_block(tape, else_block, slot_vals, cond_vals)?;
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)? {
                        *slot_vals.get_mut(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)? =
                            *slot_vals.get(usize::from(phi.else_slot)).ok_or(DiffError::TapeOverflow)?;
                    }
                }
            }
        }
        cur = *tape.next.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)?;
    }
    Ok(())
}

fn eval_tape_backward_block<'a>(
    tape: &PrimalTape<'a>,
    block: TapeBlock,
    slot_vals: &[EvalVal; MAX_TAPE_SLOTS],
    cond_vals: &[bool; MAX_TAPE_CONDS],
    adj_vals: &mut [EvalVal; MAX_TAPE_SLOTS],
    adj_active: &mut [bool; MAX_TAPE_SLOTS],
    scratch: &mut DiffArena<'a>,
    contribs: &mut PullbackContribs,
) -> Result<(), DiffError> {
    let mut cur = block.tail;
    while cur != TAPE_NONE {
        match *tape.stmts.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)? {
            TapeStmt::Bind { dst, expr } => {
                if *adj_active.get(usize::from(dst)).ok_or(DiffError::TapeOverflow)? && tape.differentiable_slot(dst) {
                    pullback_bind(tape, dst, expr, scratch, contribs)?;
                    for entry in contribs.iter() {
                        if let Some(full_id) = entry.full.filter(|&id| !scratch.is_zero(id)) {
                            let delta = scratch.eval_with_tape(full_id, tape, slot_vals, adj_vals)?;
                            accum_eval_val(adj_vals.get_mut(usize::from(entry.slot)).ok_or(DiffError::TapeOverflow)?, delta)?;
                            *adj_active.get_mut(usize::from(entry.slot)).ok_or(DiffError::TapeOverflow)? = true;
                        }
                        for (c, opt_id) in (0u8..).zip(&entry.comps) {
                            if let Some(cid) = (*opt_id).filter(|&id| !scratch.is_zero(id)) {
                                let delta = scratch
                                    .eval_with_tape(cid, tape, slot_vals, adj_vals)?
                                    .as_f32()
                                    .ok_or(DiffError::UnsupportedExpr("non-scalar comp delta"))?;
                                accum_eval_comp(adj_vals.get_mut(usize::from(entry.slot)).ok_or(DiffError::TapeOverflow)?, c, delta)?;
                                *adj_active.get_mut(usize::from(entry.slot)).ok_or(DiffError::TapeOverflow)? = true;
                            }
                        }
                    }
                }
            }
            TapeStmt::Branch {
                cond_id,
                then_block,
                else_block,
                phi_start,
                phi_len,
                ..
            } => {
                if *cond_vals.get(usize::from(cond_id)).ok_or(DiffError::TapeOverflow)? {
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)?.iter().rev() {
                        if *adj_active.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?
                            && tape.differentiable_slot(phi.phi_slot)
                        {
                            let v = *adj_vals.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?;
                            accum_eval_val(adj_vals.get_mut(usize::from(phi.then_slot)).ok_or(DiffError::TapeOverflow)?, v)?;
                            *adj_active.get_mut(usize::from(phi.then_slot)).ok_or(DiffError::TapeOverflow)? = true;
                        }
                    }
                    eval_tape_backward_block(
                        tape, then_block, slot_vals, cond_vals, adj_vals, adj_active, scratch,
                        contribs,
                    )?;
                } else {
                    for phi in tape.phi_range(phi_start, phi_len).ok_or(DiffError::TapeOverflow)?.iter().rev() {
                        if *adj_active.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?
                            && tape.differentiable_slot(phi.phi_slot)
                        {
                            let v = *adj_vals.get(usize::from(phi.phi_slot)).ok_or(DiffError::TapeOverflow)?;
                            accum_eval_val(adj_vals.get_mut(usize::from(phi.else_slot)).ok_or(DiffError::TapeOverflow)?, v)?;
                            *adj_active.get_mut(usize::from(phi.else_slot)).ok_or(DiffError::TapeOverflow)? = true;
                        }
                    }
                    eval_tape_backward_block(
                        tape, else_block, slot_vals, cond_vals, adj_vals, adj_active, scratch,
                        contribs,
                    )?;
                }
            }
        }
        cur = *tape.prev.get(usize::from(cur)).ok_or(DiffError::TapeOverflow)?;
    }
    Ok(())
}

// ============================================================================
// Unit Tests
// ============================================================================

#[test]
fn empty_loop_nests_consume_gradient_work_budget() {
    fn repeat<'a>(var: &'a str, body: &'a [IrStmt<'a>]) -> IrStmt<'a> {
        IrStmt::ForRange {
            var,
            start: IrExpr::LitU32(0),
            end: IrExpr::LitU32(32),
            body,
        }
    }
    let inner = [repeat("k", &[])];
    let middle = [repeat("j", &inner)];
    let body = [repeat("i", &middle), IrStmt::Return(Some(IrExpr::Var("x")))];
    let f = IrFn {
        name: "empty_loops",
        params: &[crate::emit::IrFnParam { name: "x", ty: IrTy::F32 }],
        ret: IrTy::F32,
        body: &body,
    };
    assert!(matches!(PrimalTape::record(&f), Err(DiffError::TapeOverflow)));
    assert_eq!(
        eval_symbolic_grad_fn(&f, "x", &[("x", EvalVal::F32(1.0))]),
        Err(DiffError::UnsupportedExpr("loop iteration limit")),
    );
}

#[test]
fn primal_bitcasts_preserve_nan_payloads_and_signed_zero() -> Result<(), DiffError> {
    for bits in [0xffc0_1234u32, 0x8000_0000, 0x7f80_0000] {
        let input = [IrExpr::LitU32(bits)];
        let float = [IrExpr::Call("asfloat", &input)];
        let mut arena = DiffArena::new();
        let env = TypeEnv::new();
        let value = arena.lower_expr(&float[0], &env)?;
        assert_eq!(arena.ty(value), Ok(IrTy::F32));
        let unsigned = arena.lower_expr(&IrExpr::Call("asuint", &float), &env)?;
        let signed = arena.lower_expr(&IrExpr::Call("asint", &float), &env)?;
        assert_eq!(arena.ty(unsigned), Ok(IrTy::U32));
        assert_eq!(arena.ty(signed), Ok(IrTy::I32));
        assert_eq!(arena.eval(unsigned, &[]), Ok(EvalVal::U32(bits)));
        assert_eq!(arena.eval(signed, &[]), Ok(EvalVal::I32(i32::from_ne_bytes(bits.to_ne_bytes()))));
        for (lang, prefix) in [
            (DiffLang::Msl, "as_type<uint>(as_type<float>("),
            (DiffLang::Wgsl, "bitcast<u32>(bitcast<f32>("),
        ] {
            let mut out = StackWriter::<64>::new();
            arena.emit_expr(lang, unsigned, &mut out)?;
            assert!(out.as_str().starts_with(prefix));
        }
    }
    Ok(())
}

#[test]
fn cpu_primal_numeric_edges() -> Result<(), DiffError> {
    use EvalVal::{F32, I32, U32};
    let mut arena = DiffArena::new();
    let zero = arena.lit_i32(0)?;
    let div = arena.binary(IrBinOp::Div, zero, zero)?;
    assert!(arena.eval(div, &[]).is_err());
    let rhs = arena.binary(IrBinOp::Eq, div, zero)?;
    for (op, skip) in [(IrBinOp::And, false), (IrBinOp::Or, true)] {
        let lhs = arena.lit_bool(skip)?;
        let guarded = arena.binary(op, lhs, rhs)?;
        assert_eq!(arena.eval(guarded, &[]), Ok(EvalVal::Bool(skip)));
        let equal = arena.binary(IrBinOp::Eq, guarded, lhs)?;
        let unequal = arena.binary(IrBinOp::Ne, guarded, lhs)?;
        assert_eq!(arena.eval(equal, &[]), Ok(EvalVal::Bool(true)));
        assert_eq!(arena.eval(unequal, &[]), Ok(EvalVal::Bool(false)));
        let other = arena.lit_bool(!skip)?;
        let required = arena.binary(op, other, rhs)?;
        assert!(arena.eval(required, &[]).is_err());
    }
    assert_eq!(eval_binary(IrBinOp::Div, I32(i32::MIN), I32(-1))?, I32(i32::MIN));
    assert_eq!(eval_binary(IrBinOp::Shr, I32(-2), U32(33))?, I32(-1));
    assert_eq!(eval_binary(IrBinOp::Shl, U32(1), U32(32))?, U32(1));
    assert_eq!(eval_call("fma", &[F32(f32::MAX), F32(2.0), F32(-f32::MAX)])?, F32(f32::MAX));
    assert!(eval_construct(IrTy::Vec3, &[F32(1.0), F32(2.0)]).is_err());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        DiffArena, DiffError, DiffSeeds, EvalVal, TypeEnv, emit_msl_diff_helper,
        emit_msl_symbolic_grad, emit_msl_symbolic_jvp, emit_wgsl_symbolic_grad,
        eval_symbolic_grad_fn,
    };
    use crate::emit::{IrBinOp, IrExpr, IrTy, StackWriter};
    use crate::math;
    use crate::prelude::{
        Vec2, Vec3, cos, dot, exp, length, normalize, pow, reflect, sin, sqrt, vec2, vec3,
    };

    #[gpu::helper]
    fn poly_trig(x: f32) -> f32 {
        x * x * x + sin(2.0 * x) - cos(x)
    }

    #[gpu::helper]
    fn fresnel_schlick(cos_t: f32, f0: Vec3) -> Vec3 {
        let m: f32 = (1.0 - cos_t).clamp(0.0, 1.0);
        let m2: f32 = m * m;
        let m5: f32 = m2 * m2 * m;
        f0 + (Vec3::splat(1.0) - f0) * m5
    }

    #[gpu::helper]
    fn beer_lambert(tint: Vec3, dist: f32) -> Vec3 {
        let absorb: Vec3 = (Vec3::splat(1.0) - tint) * 1.65;
        vec3(
            exp(-absorb.x * dist),
            exp(-absorb.y * dist),
            exp(-absorb.z * dist),
        )
    }

    #[gpu::helper]
    fn ggx_spec(n: Vec3, v: Vec3, l: Vec3, rough: f32, f0: Vec3) -> Vec3 {
        let h: Vec3 = normalize(v + l);
        let ndh: f32 = dot(n, h).max(0.0);
        let ndv: f32 = dot(n, v).max(0.001);
        let ndl: f32 = dot(n, l).max(0.0);
        let vdh: f32 = dot(v, h).max(0.0);
        let r: f32 = rough.max(0.045);
        let a: f32 = r * r;
        let a2: f32 = a * a;
        let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
        let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
        let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
        let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
        let f: Vec3 = fresnel_schlick(vdh, f0);
        f * (d * g / (4.0 * ndv * ndl + 0.0001))
    }

    #[gpu::helper]
    fn ggx_ndf_geom(n: Vec3, v: Vec3, l: Vec3, rough: f32) -> f32 {
        let h: Vec3 = normalize(v + l);
        let ndh: f32 = dot(n, h).max(0.0);
        let ndv: f32 = dot(n, v).max(0.001);
        let ndl: f32 = dot(n, l).max(0.0);
        let r: f32 = rough.max(0.045);
        let a: f32 = r * r;
        let a2: f32 = a * a;
        let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
        let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
        let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
        let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
        d * g / (4.0 * ndv * ndl + 0.0001)
    }

    #[gpu::helper]
    fn torus_sdf(p: Vec3, t: Vec2) -> f32 {
        let q_x: f32 = length(vec2(p.x, p.z)) - t.x;
        let q: Vec2 = vec2(q_x, p.y);
        length(q) - t.y
    }

    #[gpu::helper]
    fn sphere_sdf(p: Vec3, r: f32) -> f32 {
        length(p) - r
    }

    #[gpu::helper]
    fn piecewise_branch(x: f32) -> f32 {
        let mut y: f32 = 1.0;
        if x > 0.0 {
            y = x * x + y;
        } else {
            y = sin(x) - 2.0 * x;
        }
        y = y * x;
        y
    }

    fn vec3_err(a: Vec3, b: Vec3) -> f32 {
        math::abs(a.x - b.x)
            .max(math::abs(a.y - b.y))
            .max(math::abs(a.z - b.z))
    }

    #[test]
    fn poly_trig_msl_wgsl_emission_and_cpu_oracle() -> Result<(), DiffError> {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&poly_trig::IR, "x", &mut msl)?;
        let msl_s = msl.as_str();
        assert!(msl_s.contains("float d_poly_trig_d_x(float x)"), "bad MSL signature:\n{msl_s}");
        assert!(msl_s.contains("cos("), "missing cos in derivative:\n{msl_s}");
        assert!(msl_s.contains("sin("), "missing sin in derivative:\n{msl_s}");
        assert!(!msl_s.contains("0.0f *"), "dead 0.0f * left in MSL:\n{msl_s}");
        assert!(!msl_s.contains("1.0f *"), "dead 1.0f * left in MSL:\n{msl_s}");
        assert!(!msl_s.contains("+ 0.0f"), "dead + 0.0f left in MSL:\n{msl_s}");

        let mut wgsl = StackWriter::<4096>::new();
        emit_wgsl_symbolic_grad(&poly_trig::IR, "x", &mut wgsl)?;
        let wgsl_s = wgsl.as_str();
        assert!(
            wgsl_s.contains("fn d_poly_trig_d_x(x: f32) -> f32"),
            "bad WGSL signature:\n{wgsl_s}"
        );

        let h = 1e-3_f32;
        for &x in &[-1.25_f32, -0.3, 0.0, 0.75, 1.9] {
            let sym = eval_symbolic_grad_fn(&poly_trig::IR, "x", &[("x", EvalVal::F32(x))])?
                .as_f32()
                .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let exact = 3.0 * x * x + 2.0 * cos(2.0 * x) + sin(x);
            let fd = (poly_trig(x + h) - poly_trig(x - h)) / (2.0 * h);
            assert!((sym - exact).abs() < 1e-5, "at x={x}: sym={sym} exact={exact}");
            assert!((sym - fd).abs() < 1e-3, "at x={x}: sym={sym} fd={fd}");
        }
        Ok(())
    }

    #[test]
    fn fresnel_schlick_symbolic_grad_and_jvp_match_fd() -> Result<(), DiffError> {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_diff_helper(&fresnel_schlick::IR, "cos_t", Some("d_fresnel_d_cos_t"), &mut msl)?;
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 d_fresnel_d_cos_t(float cos_t, float3 f0)"),
            "unexpected Fresnel MSL:\n{msl_s}"
        );
        assert!(!msl_s.contains("0.0f *"), "unfolded zero multiply:\n{msl_s}");
        assert!(!msl_s.contains("+ 0.0f"), "unfolded zero add:\n{msl_s}");

        let mut jvp = StackWriter::<4096>::new();
        emit_msl_symbolic_jvp(&fresnel_schlick::IR, &mut jvp)?;
        assert!(
            jvp.as_str()
                .contains("float3 jvp_fresnel_schlick(float cos_t, float3 f0, float d_cos_t, float3 d_f0)"),
            "unexpected Fresnel JVP:\n{}",
            jvp.as_str()
        );

        let f0 = vec3(0.04, 0.18, 0.82);
        let h = 1e-3_f32;
        for &cos_t in &[0.15_f32, 0.45, 0.85, 1.25] {
            let sym = eval_symbolic_grad_fn(
                &fresnel_schlick::IR,
                "cos_t",
                &[("cos_t", EvalVal::F32(cos_t)), ("f0", EvalVal::Vec3(f0))],
            )?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
            let fd = (fresnel_schlick(cos_t + h, f0) - fresnel_schlick(cos_t - h, f0)) / (2.0 * h);
            let err = vec3_err(sym, fd);
            assert!(err < 1e-3, "Fresnel mismatch at cos_t={cos_t}: sym={sym:?} fd={fd:?}");
        }
        Ok(())
    }

    #[test]
    fn beer_lambert_scalar_and_component_grad_match_fd() -> Result<(), DiffError> {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&beer_lambert::IR, "dist", &mut msl)?;
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 d_beer_lambert_d_dist(float3 tint, float dist)"),
            "unexpected Beer-Lambert MSL:\n{msl_s}"
        );
        assert!(
            !msl_s.contains("d_absorb"),
            "constant `absorb` w.r.t. `dist` must emit zero tangent decl:\n{msl_s}"
        );

        let mut wgsl = StackWriter::<4096>::new();
        emit_wgsl_symbolic_grad(&beer_lambert::IR, "dist", &mut wgsl)?;
        assert!(wgsl.as_str().contains("fn d_beer_lambert_d_dist(tint: vec3<f32>, dist: f32) -> vec3<f32>"));

        let tint = vec3(0.25, 0.72, 0.90);
        let dist = 1.35_f32;
        let h = 1e-3_f32;

        let sym_d = eval_symbolic_grad_fn(
            &beer_lambert::IR,
            "dist",
            &[("tint", EvalVal::Vec3(tint)), ("dist", EvalVal::F32(dist))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fd_d = (beer_lambert(tint, dist + h) - beer_lambert(tint, dist - h)) / (2.0 * h);
        assert!(vec3_err(sym_d, fd_d) < 1e-4, "Beer-Lambert d/ddist: {sym_d:?} vs {fd_d:?}");

        // Component derivative `d/dtint.x`.
        let sym_tx = eval_symbolic_grad_fn(
            &beer_lambert::IR,
            "tint.x",
            &[("tint", EvalVal::Vec3(tint)), ("dist", EvalVal::F32(dist))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fd_tx = (beer_lambert(vec3(tint.x + h, tint.y, tint.z), dist)
            - beer_lambert(vec3(tint.x - h, tint.y, tint.z), dist))
            / (2.0 * h);
        assert!(vec3_err(sym_tx, fd_tx) < 1e-4, "Beer-Lambert d/dtint.x: {sym_tx:?} vs {fd_tx:?}");
        assert_eq!(sym_tx.y, 0.0);
        assert_eq!(sym_tx.z, 0.0);
        Ok(())
    }

    #[test]
    fn ggx_spec_emits_clean_msl_and_ndf_geom_grad_matches_fd() -> Result<(), DiffError> {
        // `ggx_spec` calls `fresnel_schlick(vdh, f0)` whose arguments don't depend on `rough`,
        // so symbolic differentiation w.r.t. `rough` eliminates `d_h`, `d_ndh`, `d_f` cleanly!
        let mut msl = StackWriter::<8192>::new();
        emit_msl_diff_helper(&ggx_spec::IR, "rough", Some("d_ggx_d_rough"), &mut msl)?;
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 d_ggx_d_rough(float3 n, float3 v, float3 l, float rough, float3 f0)"),
            "unexpected GGX MSL:\n{msl_s}"
        );
        assert!(!msl_s.contains("d_h"), "dead d_h emitted:\n{msl_s}");
        assert!(!msl_s.contains("d_f "), "dead d_f emitted:\n{msl_s}");

        let n = normalize(vec3(0.0, 1.0, 0.0));
        let v = normalize(vec3(0.3, 0.85, 0.42));
        let l = normalize(vec3(-0.25, 0.90, 0.35));
        let rough = 0.32_f32;
        let h = 1e-3_f32;
        assert!(ggx_spec(n, v, l, rough, Vec3::splat(0.04)).x > 0.0);

        let sym = eval_symbolic_grad_fn(
            &ggx_ndf_geom::IR,
            "rough",
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
        )?
        .as_f32()
        .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fd = (ggx_ndf_geom(n, v, l, rough + h) - ggx_ndf_geom(n, v, l, rough - h)) / (2.0 * h);
        assert!((sym - fd).abs() < 2e-3, "GGX d/drough mismatch: sym={sym} fd={fd}");
        Ok(())
    }

    #[test]
    fn sdf_vec3_analytic_surface_normals_match_fd_and_eikonal() -> Result<(), DiffError> {
        // 1. Torus SDF analytic gradient `grad_torus_sdf_p(float3 p, float2 t) -> float3`.
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&torus_sdf::IR, "p", &mut msl)?;
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 grad_torus_sdf_p(float3 p, float2 t)"),
            "unexpected torus grad MSL:\n{msl_s}"
        );
        // `q_x` does not depend on `p.y`, so `dy_q_x` must be completely eliminated!
        assert!(!msl_s.contains("dy_q_x"), "dead dy_q_x emitted:\n{msl_s}");

        let mut wgsl = StackWriter::<4096>::new();
        emit_wgsl_symbolic_grad(&torus_sdf::IR, "p", &mut wgsl)?;
        assert!(wgsl.as_str().contains("fn grad_torus_sdf_p(p: vec3<f32>, t: vec2<f32>) -> vec3<f32>"));

        let t = vec2(1.5, 0.45);
        let p = vec3(1.2, 0.35, 0.9);
        let h = 1e-3_f32;
        let grad_p = eval_symbolic_grad_fn(
            &torus_sdf::IR,
            "p",
            &[("p", EvalVal::Vec3(p)), ("t", EvalVal::Vec2(t))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fd_p = vec3(
            (torus_sdf(vec3(p.x + h, p.y, p.z), t) - torus_sdf(vec3(p.x - h, p.y, p.z), t))
                / (2.0 * h),
            (torus_sdf(vec3(p.x, p.y + h, p.z), t) - torus_sdf(vec3(p.x, p.y - h, p.z), t))
                / (2.0 * h),
            (torus_sdf(vec3(p.x, p.y, p.z + h), t) - torus_sdf(vec3(p.x, p.y, p.z - h), t))
                / (2.0 * h),
        );
        assert!(vec3_err(grad_p, fd_p) < 1e-3, "torus grad {grad_p:?} vs FD {fd_p:?}");
        // True Euclidean SDF obeys the Eikonal equation: `||grad f(p)|| == 1`.
        assert!((length(grad_p) - 1.0).abs() < 1e-4, "Eikonal violated: {}", length(grad_p));

        // 2. Sphere SDF: `grad_sphere_sdf_p(p, r) == normalize(p)`.
        let sp = vec3(0.6, -1.2, 0.9);
        assert!(sphere_sdf(sp, 1.0) > 0.0);
        let grad_sp = eval_symbolic_grad_fn(
            &sphere_sdf::IR,
            "p",
            &[("p", EvalVal::Vec3(sp)), ("r", EvalVal::F32(1.0))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        assert!(vec3_err(grad_sp, normalize(sp)) < 1e-5);
        Ok(())
    }

    #[test]
    fn mutable_and_if_else_branching_symbolic_grad_matches_fd() -> Result<(), DiffError> {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&piecewise_branch::IR, "x", &mut msl)?;
        let msl_s = msl.as_str();
        assert!(msl_s.contains("float d_y = 0.0f;"), "missing mutable d_y:\n{msl_s}");
        assert!(msl_s.contains("if ((x > 0.0f))"), "missing if branch:\n{msl_s}");

        let h = 1e-3_f32;
        for &x in &[-1.3_f32, -0.4, 0.65, 1.8] {
            let sym = eval_symbolic_grad_fn(&piecewise_branch::IR, "x", &[("x", EvalVal::F32(x))])?
                .as_f32()
                .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let fd = (piecewise_branch(x + h) - piecewise_branch(x - h)) / (2.0 * h);
            assert!((sym - fd).abs() < 2e-3, "piecewise mismatch at x={x}: sym={sym} fd={fd}");
        }
        Ok(())
    }

    #[test]
    fn diff_arena_algebraic_simplification_and_builtins() -> Result<(), DiffError> {
        let mut arena = DiffArena::new();
        let x = arena.var("x", IrTy::F32)?;
        let z = arena.lit_f32(0.0)?;
        let o = arena.lit_f32(1.0)?;

        let z_mul_x = arena.mul(z, x)?;
        assert!(arena.is_zero(z_mul_x));
        let o_mul_x = arena.mul(o, x)?;
        assert_eq!(o_mul_x, x);
        let x_add_z = arena.add(x, z)?;
        assert_eq!(x_add_z, x);
        let x_sub_x = arena.sub(x, x)?;
        assert!(arena.is_zero(x_sub_x));
        assert!(arena.simplifications() >= 4);

        // Verify `pow`, `sqrt`, `abs`, `mix`, `normalize`, `reflect` via `differentiate_expr`.
        let mut env = TypeEnv::new();
        env.insert("x", IrTy::F32)?;
        env.insert("v", IrTy::Vec3)?;
        env.insert("n", IrTy::Vec3)?;

        let dx = arena.lit_f32(1.0)?;
        let dv = arena.unit_basis(IrTy::Vec3, 0)?;
        let mut seeds = DiffSeeds::new();
        seeds.insert("x", dx)?;
        seeds.insert("v", dv)?;

        // `d/dx sqrt(pow(x, 3.0) + 1.0)`
        let ex_x = IrExpr::Var("x");
        let ex_3 = IrExpr::LitF32(3.0);
        let ex_1 = IrExpr::LitF32(1.0);
        let pow_args = [ex_x, ex_3];
        let ex_pow = IrExpr::Call("pow", &pow_args);
        let ex_sum = IrExpr::Binary(IrBinOp::Add, &ex_pow, &ex_1);
        let sqrt_args = [ex_sum];
        let ex_sqrt = IrExpr::Call("sqrt", &sqrt_args);

        let (_, d_sqrt) = arena.differentiate_expr(&ex_sqrt, &env, &seeds)?;
        let xv = 1.7_f32;
        let sym_val = arena.eval(d_sqrt, &[("x", EvalVal::F32(xv))])?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let exact = (3.0 * xv * xv) / (2.0 * sqrt(pow(xv, 3.0) + 1.0));
        assert!((sym_val - exact).abs() < 1e-5, "sym={sym_val} exact={exact}");

        // `d/dv.x reflect(v, normalize(n))`
        let ex_v = IrExpr::Var("v");
        let ex_n = IrExpr::Var("n");
        let norm_args = [ex_n];
        let ex_nn = IrExpr::Call("normalize", &norm_args);
        let refl_args = [ex_v, ex_nn];
        let ex_refl = IrExpr::Call("reflect", &refl_args);
        let (_, d_refl) = arena.differentiate_expr(&ex_refl, &env, &seeds)?;
        let vv = vec3(0.4, -0.7, 0.5);
        let nv = vec3(0.2, 0.9, -0.3);
        let sym_r = arena
            .eval(d_refl, &[("v", EvalVal::Vec3(vv)), ("n", EvalVal::Vec3(nv))])?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let h = 1e-3_f32;
        let fd_r = (reflect(vec3(vv.x + h, vv.y, vv.z), normalize(nv))
            - reflect(vec3(vv.x - h, vv.y, vv.z), normalize(nv)))
            / (2.0 * h);
        assert!(vec3_err(sym_r, fd_r) < 1e-3, "reflect deriv: {sym_r:?} vs {fd_r:?}");
        Ok(())
    }
}

#[cfg(test)]
mod bwd_tests {
    use super::{
        Accum, AccumMode, DiffError, EvalVal, emit_msl_bwd_diff, emit_msl_bwd_diff_with,
        emit_wgsl_bwd_diff, emit_wgsl_bwd_diff_with, eval_bwd_diff_fn, eval_symbolic_grad_fn,
    };
    use crate::emit::StackWriter;
    use crate::math;
    use crate::prelude::{
        Vec2, Vec3, Vec4, abs, cos, cross, distance, dot, exp, exp2, fma, fract, length, ln,
        log2, mix, normalize, pow, reflect, rsqrt, saturate, select, sin, smoothstep, sqrt,
        step, tan, to_f32, vec2, vec3, vec4,
    };

    #[gpu::helper]
    fn fresnel_schlick_bwd(cos_t: f32, f0: Vec3) -> Vec3 {
        let m: f32 = (1.0 - cos_t).clamp(0.0, 1.0);
        let m2: f32 = m * m;
        let m5: f32 = m2 * m2 * m;
        f0 + (Vec3::splat(1.0) - f0) * m5
    }

    #[gpu::helper]
    fn ggx_ndf_geom_bwd(n: Vec3, v: Vec3, l: Vec3, rough: f32) -> f32 {
        let h: Vec3 = normalize(v + l);
        let ndh: f32 = dot(n, h).max(0.0);
        let ndv: f32 = dot(n, v).max(0.001);
        let ndl: f32 = dot(n, l).max(0.0);
        let r: f32 = rough.max(0.045);
        let a: f32 = r * r;
        let a2: f32 = a * a;
        let denom: f32 = ndh * ndh * (a2 - 1.0) + 1.0;
        let d: f32 = a2 / (3.14159265 * denom * denom + 0.0001);
        let k: f32 = (r + 1.0) * (r + 1.0) * 0.125;
        let g: f32 = (ndv / (ndv * (1.0 - k) + k)) * (ndl / (ndl * (1.0 - k) + k));
        d * g / (4.0 * ndv * ndl + 0.0001)
    }

    #[gpu::helper]
    fn torus_sdf_bwd(p: Vec3, t: Vec2) -> f32 {
        let q_x: f32 = length(vec2(p.x, p.z)) - t.x;
        let q: Vec2 = vec2(q_x, p.y);
        length(q) - t.y
    }

    #[gpu::helper]
    fn piecewise_branch_bwd(x: f32) -> f32 {
        let mut y: f32 = 1.0;
        if x > 0.0 {
            y = x * x + y;
        } else {
            y = sin(x) - 2.0 * x;
        }
        y = y * x;
        y
    }

    #[gpu::helper]
    fn ssa_overwrite_chain(x: f32, y: f32) -> f32 {
        let mut a: f32 = x + y;
        let b: f32 = a * a;
        a = a * 2.0 + 1.0;
        if x > 0.5 {
            a = a * a;
        }
        a * b
    }

    #[gpu::helper]
    fn bounded_horner_loop(x: f32, c: f32) -> f32 {
        let mut acc: f32 = x;
        for i in 0u32..5u32 {
            let w: f32 = to_f32(i + 1u32) * 0.25;
            acc = acc * c + x * w;
        }
        acc
    }

    #[gpu::helper]
    fn fanout_diamond(x: f32, y: f32) -> f32 {
        let u: f32 = sin(x) + y * 0.7;
        let a: f32 = u * u;
        let b: f32 = exp(u * 0.5);
        let c: f32 = u / (y + 2.0);
        a + b + c
    }

    #[gpu::helper]
    fn ops_kitchen_sink(a: Vec3, b: Vec3, x: f32, t: f32) -> f32 {
        let c: Vec3 = cross(a, b);
        let nr: Vec3 = normalize(c + a * 0.25);
        let r: Vec3 = reflect(b, nr);
        let m: Vec3 = mix(a, r, saturate(t));
        let d0: f32 = dot(m, a) + distance(a, b);
        let s0: f32 = smoothstep(0.1, 0.9, t);
        let e0: f32 = fma(sin(x), cos(x), tan(x * 0.3));
        let e1: f32 = exp(x * 0.2) + exp2(x * 0.15) + ln(x + 2.0) + log2(x + 3.0);
        let e2: f32 = sqrt(x + 2.0) + rsqrt(x + 2.0) + pow(x + 1.5, 2.3) + abs(x - 0.8);
        let e3: f32 = x.min(1.5).max(-0.5) + fract(x * 0.7) + step(0.2, x);
        let pick: f32 = select(x > 0.0, e0 + e1, e2 - e3);
        d0 + s0 * pick + e2 + e3
    }

    #[gpu::helper]
    fn unbounded_while_fn(x: f32) -> f32 {
        let mut acc: f32 = x;
        while acc < 4.0 {
            acc = acc + 1.0;
        }
        acc
    }

    #[gpu::helper]
    fn dynamic_for_fn(x: f32, n: u32) -> f32 {
        let mut acc: f32 = x;
        for _i in 0u32..n {
            acc = acc * 1.1 + x;
        }
        acc
    }

    #[gpu::helper]
    fn over_limit_for_fn(x: f32) -> f32 {
        let mut acc: f32 = x;
        for _i in 0u32..40u32 {
            acc = acc + x * 0.01;
        }
        acc
    }

    #[gpu::helper]
    fn tape_overflow_fn(x: f32) -> f32 {
        let mut acc: f32 = x;
        for _i in 0u32..32u32 {
            let a: f32 = acc * 1.01;
            let b: f32 = a + 0.01;
            let c: f32 = b * 0.99;
            let d: f32 = c + x * 0.02;
            acc = d;
        }
        acc
    }

    fn vec2_err(a: Vec2, b: Vec2) -> f32 {
        math::abs(a.x - b.x).max(math::abs(a.y - b.y))
    }

    fn vec3_err(a: Vec3, b: Vec3) -> f32 {
        math::abs(a.x - b.x)
            .max(math::abs(a.y - b.y))
            .max(math::abs(a.z - b.z))
    }

    #[test]
    fn bwd_accum_trait_laws() {
        let mut s = f32::zero();
        s.accum(1.5);
        s.accum(-0.25);
        assert!((s - 1.25).abs() < 1e-6);

        let mut v2 = Vec2::zero();
        v2.accum(vec2(1.0, 2.0));
        v2.accum(vec2(-0.5, 3.5));
        assert!(vec2_err(v2, vec2(0.5, 5.5)) < 1e-6);

        let mut v3 = Vec3::zero();
        v3.accum(vec3(1.0, 2.0, 3.0));
        v3.accum(vec3(4.0, -1.0, 0.5));
        assert!(vec3_err(v3, vec3(5.0, 1.0, 3.5)) < 1e-6);

        let mut v4 = Vec4::zero();
        v4.accum(vec4(1.0, 2.0, 3.0, 4.0));
        v4.accum(vec4(-1.0, 0.5, -0.5, 2.0));
        assert!((v4.x - 0.0).abs() < 1e-6);
        assert!((v4.y - 2.5).abs() < 1e-6);
        assert!((v4.z - 2.5).abs() < 1e-6);
        assert!((v4.w - 6.0).abs() < 1e-6);
    }

    #[test]
    fn bwd_fresnel_and_ggx_match_forward_and_fd() -> Result<(), DiffError> {
        // 1. Fresnel Schlick: vector output with arbitrary upstream cotangent `d_out`.
        let cos_t = 0.42_f32;
        let f0 = vec3(0.04, 0.24, 0.86);
        let d_out = vec3(0.7, -0.4, 1.3);
        let grads = eval_bwd_diff_fn(
            &fresnel_schlick_bwd::IR,
            &[("cos_t", EvalVal::F32(cos_t)), ("f0", EvalVal::Vec3(f0))],
            EvalVal::Vec3(d_out),
        )?;
        assert_eq!(grads.len(), 2);

        let bwd_cos = grads
            .get("cos_t")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let bwd_f0 = grads
            .get("f0")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;

        let fwd_cos = eval_symbolic_grad_fn(
            &fresnel_schlick_bwd::IR,
            "cos_t",
            &[("cos_t", EvalVal::F32(cos_t)), ("f0", EvalVal::Vec3(f0))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let expected_cos = dot(d_out, fwd_cos);
        assert!(
            (bwd_cos - expected_cos).abs() < 1e-5,
            "Fresnel bwd cos_t={bwd_cos} vs fwd dot={expected_cos}"
        );

        let h = 1e-3_f32;
        let fd_cos = dot(
            d_out,
            (fresnel_schlick_bwd(cos_t + h, f0) - fresnel_schlick_bwd(cos_t - h, f0)) / (2.0 * h),
        );
        assert!((bwd_cos - fd_cos).abs() < 1e-3, "Fresnel bwd vs FD: {bwd_cos} vs {fd_cos}");

        let fd_f0 = vec3(
            dot(
                d_out,
                (fresnel_schlick_bwd(cos_t, vec3(f0.x + h, f0.y, f0.z))
                    - fresnel_schlick_bwd(cos_t, vec3(f0.x - h, f0.y, f0.z)))
                    / (2.0 * h),
            ),
            dot(
                d_out,
                (fresnel_schlick_bwd(cos_t, vec3(f0.x, f0.y + h, f0.z))
                    - fresnel_schlick_bwd(cos_t, vec3(f0.x, f0.y - h, f0.z)))
                    / (2.0 * h),
            ),
            dot(
                d_out,
                (fresnel_schlick_bwd(cos_t, vec3(f0.x, f0.y, f0.z + h))
                    - fresnel_schlick_bwd(cos_t, vec3(f0.x, f0.y, f0.z - h)))
                    / (2.0 * h),
            ),
        );
        assert!(vec3_err(bwd_f0, fd_f0) < 1e-3, "Fresnel bwd f0={bwd_f0:?} vs FD={fd_f0:?}");

        // 2. GGX NDF * Geometry: 4 parameters (10 scalars) in ONE reverse pass!
        let n = normalize(vec3(0.1, 0.96, 0.25));
        let v = normalize(vec3(0.32, 0.84, 0.43));
        let l = normalize(vec3(-0.24, 0.91, 0.34));
        let rough = 0.28_f32;
        let ggx_grads = eval_bwd_diff_fn(
            &ggx_ndf_geom_bwd::IR,
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
            EvalVal::F32(1.0),
        )?;
        assert_eq!(ggx_grads.len(), 4);

        let mut acc_rough = 0.0_f32;
        assert!(ggx_grads.accum_into_f32("rough", &mut acc_rough));
        let fwd_rough = eval_symbolic_grad_fn(
            &ggx_ndf_geom_bwd::IR,
            "rough",
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
        )?
        .as_f32()
        .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        assert!(
            (acc_rough - fwd_rough).abs() < 1e-4,
            "GGX rough bwd={acc_rough} vs fwd={fwd_rough}"
        );

        let bwd_v = ggx_grads
            .get("v")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fwd_v = eval_symbolic_grad_fn(
            &ggx_ndf_geom_bwd::IR,
            "v",
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        assert!(vec3_err(bwd_v, fwd_v) < 1e-4, "GGX v bwd={bwd_v:?} vs fwd={fwd_v:?}");

        let bwd_n = ggx_grads
            .get("n")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fwd_n = eval_symbolic_grad_fn(
            &ggx_ndf_geom_bwd::IR,
            "n",
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        assert!(vec3_err(bwd_n, fwd_n) < 1e-4, "GGX n bwd={bwd_n:?} vs fwd={fwd_n:?}");
        let fd_n = vec3(
            (ggx_ndf_geom_bwd(vec3(n.x + h, n.y, n.z), v, l, rough)
                - ggx_ndf_geom_bwd(vec3(n.x - h, n.y, n.z), v, l, rough))
                / (2.0 * h),
            (ggx_ndf_geom_bwd(vec3(n.x, n.y + h, n.z), v, l, rough)
                - ggx_ndf_geom_bwd(vec3(n.x, n.y - h, n.z), v, l, rough))
                / (2.0 * h),
            (ggx_ndf_geom_bwd(vec3(n.x, n.y, n.z + h), v, l, rough)
                - ggx_ndf_geom_bwd(vec3(n.x, n.y, n.z - h), v, l, rough))
                / (2.0 * h),
        );
        let rel_err = vec3_err(bwd_n, fd_n) / bwd_n.y.abs().max(1.0);
        assert!(rel_err < 1e-2, "GGX n bwd={bwd_n:?} vs FD={fd_n:?} (rel={rel_err})");
        Ok(())
    }

    #[test]
    fn bwd_sdf_and_all_expr_ops_match_forward_and_fd() -> Result<(), DiffError> {
        // Torus SDF: both `d_p` (Vec3 surface normal) and `d_t` (Vec2 radii sensitivities).
        let p = vec3(1.2, 0.35, 0.9);
        let t = vec2(1.5, 0.45);
        let sdf_grads = eval_bwd_diff_fn(
            &torus_sdf_bwd::IR,
            &[("p", EvalVal::Vec3(p)), ("t", EvalVal::Vec2(t))],
            EvalVal::F32(1.0),
        )?;
        let dp = sdf_grads
            .get("p")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let dt = sdf_grads
            .get("t")
            .ok_or(DiffError::UnknownParam)?
            .as_vec2()
            .ok_or(DiffError::UnsupportedExpr("expected vec2 gradient"))?;
        let fwd_dp = eval_symbolic_grad_fn(
            &torus_sdf_bwd::IR,
            "p",
            &[("p", EvalVal::Vec3(p)), ("t", EvalVal::Vec2(t))],
        )?
        .as_vec3()
        .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        assert!(vec3_err(dp, fwd_dp) < 1e-5, "torus dp bwd={dp:?} vs fwd={fwd_dp:?}");
        assert!((length(dp) - 1.0).abs() < 1e-4, "Eikonal violated: {}", length(dp));

        let h = 1e-3_f32;
        let fd_dt = vec2(
            (torus_sdf_bwd(p, vec2(t.x + h, t.y)) - torus_sdf_bwd(p, vec2(t.x - h, t.y)))
                / (2.0 * h),
            (torus_sdf_bwd(p, vec2(t.x, t.y + h)) - torus_sdf_bwd(p, vec2(t.x, t.y - h)))
                / (2.0 * h),
        );
        assert!(vec2_err(dt, fd_dt) < 1e-3, "torus dt bwd={dt:?} vs FD={fd_dt:?}");

        // Kitchen sink covering cross, normalize, reflect, mix, saturate, distance, smoothstep,
        // fma, trig, exp/exp2/ln/log2, sqrt/rsqrt/pow, abs/min/max/fract/step, and select.
        let a = vec3(0.6, -0.4, 0.8);
        let b = vec3(-0.3, 0.7, 0.5);
        let x = 0.55_f32;
        let u = 0.45_f32;
        let ks = eval_bwd_diff_fn(
            &ops_kitchen_sink::IR,
            &[
                ("a", EvalVal::Vec3(a)),
                ("b", EvalVal::Vec3(b)),
                ("x", EvalVal::F32(x)),
                ("t", EvalVal::F32(u)),
            ],
            EvalVal::F32(1.0),
        )?;

        let bwd_x = ks
            .get("x")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fd_x = (ops_kitchen_sink(a, b, x + h, u) - ops_kitchen_sink(a, b, x - h, u)) / (2.0 * h);
        assert!((bwd_x - fd_x).abs() < 5e-3, "kitchen_sink x: bwd={bwd_x} fd={fd_x}");

        let bwd_t = ks
            .get("t")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fd_t = (ops_kitchen_sink(a, b, x, u + h) - ops_kitchen_sink(a, b, x, u - h)) / (2.0 * h);
        assert!((bwd_t - fd_t).abs() < 5e-3, "kitchen_sink t: bwd={bwd_t} fd={fd_t}");

        let bwd_a = ks
            .get("a")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fd_a = vec3(
            (ops_kitchen_sink(vec3(a.x + h, a.y, a.z), b, x, u)
                - ops_kitchen_sink(vec3(a.x - h, a.y, a.z), b, x, u))
                / (2.0 * h),
            (ops_kitchen_sink(vec3(a.x, a.y + h, a.z), b, x, u)
                - ops_kitchen_sink(vec3(a.x, a.y - h, a.z), b, x, u))
                / (2.0 * h),
            (ops_kitchen_sink(vec3(a.x, a.y, a.z + h), b, x, u)
                - ops_kitchen_sink(vec3(a.x, a.y, a.z - h), b, x, u))
                / (2.0 * h),
        );
        assert!(vec3_err(bwd_a, fd_a) < 5e-3, "kitchen_sink a: bwd={bwd_a:?} fd={fd_a:?}");

        let bwd_b = ks
            .get("b")
            .ok_or(DiffError::UnknownParam)?
            .as_vec3()
            .ok_or(DiffError::UnsupportedExpr("expected vec3 gradient"))?;
        let fd_b = vec3(
            (ops_kitchen_sink(a, vec3(b.x + h, b.y, b.z), x, u)
                - ops_kitchen_sink(a, vec3(b.x - h, b.y, b.z), x, u))
                / (2.0 * h),
            (ops_kitchen_sink(a, vec3(b.x, b.y + h, b.z), x, u)
                - ops_kitchen_sink(a, vec3(b.x, b.y - h, b.z), x, u))
                / (2.0 * h),
            (ops_kitchen_sink(a, vec3(b.x, b.y, b.z + h), x, u)
                - ops_kitchen_sink(a, vec3(b.x, b.y, b.z - h), x, u))
                / (2.0 * h),
        );
        assert!(vec3_err(bwd_b, fd_b) < 5e-3, "kitchen_sink b: bwd={bwd_b:?} fd={fd_b:?}");
        Ok(())
    }

    #[test]
    fn bwd_if_branches_ssa_overwrites_bounded_loop_and_fanout_match_forward_and_fd() -> Result<(), DiffError> {
        let h = 1e-3_f32;

        // 1. If/else branching + post-branch self-referential overwrite.
        for &x in &[-1.3_f32, -0.4, 0.65, 1.8] {
            let bwd = eval_bwd_diff_fn(
                &piecewise_branch_bwd::IR,
                &[("x", EvalVal::F32(x))],
                EvalVal::F32(1.0),
            )?
            .get("x")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let fwd = eval_symbolic_grad_fn(
                &piecewise_branch_bwd::IR,
                "x",
                &[("x", EvalVal::F32(x))],
            )?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let fd = (piecewise_branch_bwd(x + h) - piecewise_branch_bwd(x - h)) / (2.0 * h);
            assert!((bwd - fwd).abs() < 1e-5, "branch x={x}: bwd={bwd} fwd={fwd}");
            assert!((bwd - fd).abs() < 2e-3, "branch x={x}: bwd={bwd} fd={fd}");
        }

        // 2. SSA overwrite chain + one-sided `if` without `else`.
        for &(x, y) in &[(0.2_f32, 0.7_f32), (1.1, 0.4)] {
            let g = eval_bwd_diff_fn(
                &ssa_overwrite_chain::IR,
                &[("x", EvalVal::F32(x)), ("y", EvalVal::F32(y))],
                EvalVal::F32(1.0),
            )?;
            let bx = g
                .get("x")
                .ok_or(DiffError::UnknownParam)?
                .as_f32()
                .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let by = g
                .get("y")
                .ok_or(DiffError::UnknownParam)?
                .as_f32()
                .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
            let fx = (ssa_overwrite_chain(x + h, y) - ssa_overwrite_chain(x - h, y)) / (2.0 * h);
            let fy = (ssa_overwrite_chain(x, y + h) - ssa_overwrite_chain(x, y - h)) / (2.0 * h);
            assert!((bx - fx).abs() < 5e-3, "ssa_chain dx at ({x},{y}): {bx} vs {fx}");
            assert!((by - fy).abs() < 5e-3, "ssa_chain dy at ({x},{y}): {by} vs {fy}");
        }

        // 3. Bounded `ForRange` (5 iterations) matching forward mode AND finite differences.
        let (x, c) = (0.75_f32, 0.6_f32);
        let loop_g = eval_bwd_diff_fn(
            &bounded_horner_loop::IR,
            &[("x", EvalVal::F32(x)), ("c", EvalVal::F32(c))],
            EvalVal::F32(1.0),
        )?;
        let bwd_lx = loop_g
            .get("x")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let bwd_lc = loop_g
            .get("c")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fwd_lx = eval_symbolic_grad_fn(
            &bounded_horner_loop::IR,
            "x",
            &[("x", EvalVal::F32(x)), ("c", EvalVal::F32(c))],
        )?
        .as_f32()
        .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fwd_lc = eval_symbolic_grad_fn(
            &bounded_horner_loop::IR,
            "c",
            &[("x", EvalVal::F32(x)), ("c", EvalVal::F32(c))],
        )?
        .as_f32()
        .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fd_lx = (bounded_horner_loop(x + h, c) - bounded_horner_loop(x - h, c)) / (2.0 * h);
        let fd_lc = (bounded_horner_loop(x, c + h) - bounded_horner_loop(x, c - h)) / (2.0 * h);
        assert!((bwd_lx - fwd_lx).abs() < 1e-5, "loop dx bwd={bwd_lx} vs fwd={fwd_lx}");
        assert!((bwd_lc - fwd_lc).abs() < 1e-5, "loop dc bwd={bwd_lc} vs fwd={fwd_lc}");
        assert!((bwd_lx - fd_lx).abs() < 1e-3, "loop dx bwd={bwd_lx} vs fd={fd_lx}");
        assert!((bwd_lc - fd_lc).abs() < 1e-3, "loop dc bwd={bwd_lc} vs fd={fd_lc}");

        // 4. Shared fan-out diamond variable accumulating across 3 branches via `Accum`.
        let (dx_in, dy_in) = (0.8_f32, 0.45_f32);
        assert_eq!(fanout_diamond(0.0, 0.0), 1.0);
        let fan_g = eval_bwd_diff_fn(
            &fanout_diamond::IR,
            &[("x", EvalVal::F32(dx_in)), ("y", EvalVal::F32(dy_in))],
            EvalVal::F32(2.0),
        )?;
        let bwd_fx = fan_g
            .get("x")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let bwd_fy = fan_g
            .get("y")
            .ok_or(DiffError::UnknownParam)?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fwd_fx = 2.0
            * eval_symbolic_grad_fn(
                &fanout_diamond::IR,
                "x",
                &[("x", EvalVal::F32(dx_in)), ("y", EvalVal::F32(dy_in))],
            )?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        let fwd_fy = 2.0
            * eval_symbolic_grad_fn(
                &fanout_diamond::IR,
                "y",
                &[("x", EvalVal::F32(dx_in)), ("y", EvalVal::F32(dy_in))],
            )?
            .as_f32()
            .ok_or(DiffError::UnsupportedExpr("expected f32 gradient"))?;
        assert!((bwd_fx - fwd_fx).abs() < 1e-5, "fanout dx bwd={bwd_fx} vs fwd={fwd_fx}");
        assert!((bwd_fy - fwd_fy).abs() < 1e-5, "fanout dy bwd={bwd_fy} vs fwd={fwd_fy}");
        Ok(())
    }

    #[test]
    fn bwd_refuses_unbounded_and_dynamic_loops_loudly() {
        // These inputs terminate on the host. Reverse lowering must still reject
        // unbounded trip counts and loops that exceed its fixed storage.
        assert_eq!(unbounded_while_fn(1.0), 4.0);
        assert!(dynamic_for_fn(1.0, 4) > 4.0);
        assert!((over_limit_for_fn(1.0) - 1.4).abs() < 1e-5);
        assert!(tape_overflow_fn(1.0) > 1.0);
        assert_eq!(
            eval_bwd_diff_fn(&unbounded_while_fn::IR, &[("x", EvalVal::F32(1.0))], EvalVal::F32(1.0))
                .err(),
            Some(DiffError::UnboundedReverseLoop)
        );
        assert_eq!(
            eval_bwd_diff_fn(
                &dynamic_for_fn::IR,
                &[("x", EvalVal::F32(1.0)), ("n", EvalVal::U32(4))],
                EvalVal::F32(1.0),
            )
            .err(),
            Some(DiffError::UnboundedReverseLoop)
        );
        assert_eq!(
            eval_bwd_diff_fn(&over_limit_for_fn::IR, &[("x", EvalVal::F32(1.0))], EvalVal::F32(1.0))
                .err(),
            Some(DiffError::UnboundedReverseLoop)
        );
        assert_eq!(
            eval_bwd_diff_fn(&tape_overflow_fn::IR, &[("x", EvalVal::F32(1.0))], EvalVal::F32(1.0))
                .err(),
            Some(DiffError::TapeOverflow)
        );

        let mut sink = StackWriter::<1024>::new();
        assert_eq!(
            emit_msl_bwd_diff(&unbounded_while_fn::IR, &mut sink),
            Err(DiffError::UnboundedReverseLoop)
        );
        assert_eq!(
            emit_wgsl_bwd_diff(&dynamic_for_fn::IR, &mut sink),
            Err(DiffError::UnboundedReverseLoop)
        );
    }

    #[test]
    fn bwd_msl_and_wgsl_codegen_local_struct_and_atomic_buffer() -> Result<(), DiffError> {
        // 1. MSL LocalStruct on multi-param GGX & branching function.
        let mut msl_local = StackWriter::<16384>::new();
        emit_msl_bwd_diff(&ggx_ndf_geom_bwd::IR, &mut msl_local)?;
        let s = msl_local.as_str();
        assert!(s.contains("struct BwdGrad_ggx_ndf_geom_bwd {"), "missing struct:\n{s}");
        assert!(
            s.contains(
                "BwdGrad_ggx_ndf_geom_bwd bwd_ggx_ndf_geom_bwd(float3 n, float3 v, float3 l, float rough, float d_out)"
            ),
            "bad MSL signature:\n{s}"
        );
        assert!(s.contains("_grads.d_rough = d_rough;"), "missing d_rough return:\n{s}");
        assert!(!s.contains("0.0f *"), "dead 0.0f * emitted:\n{s}");
        assert!(!s.contains("+ 0.0f"), "dead + 0.0f emitted:\n{s}");

        // 2. MSL AtomicBuffer on Torus SDF.
        let mut msl_atomic = StackWriter::<8192>::new();
        emit_msl_bwd_diff_with(&torus_sdf_bwd::IR, AccumMode::AtomicBuffer, &mut msl_atomic)?;
        let sa = msl_atomic.as_str();
        assert!(
            sa.contains("void bwd_torus_sdf_bwd_atomic(float3 p, float2 t, float d_out, device atomic<float>* grad_buf, uint base_offset)"),
            "bad MSL atomic signature:\n{sa}"
        );
        assert!(
            sa.contains("atomic_fetch_add_explicit(&grad_buf[base_offset + 0u], d_p.x, memory_order_relaxed);"),
            "missing atomic add p.x:\n{sa}"
        );
        assert!(
            sa.contains("atomic_fetch_add_explicit(&grad_buf[base_offset + 4u], d_t.y, memory_order_relaxed);"),
            "missing atomic add t.y:\n{sa}"
        );

        // 3. MSL branching tape (`_c0` recorded forward & replayed reversed).
        let mut msl_branch = StackWriter::<8192>::new();
        emit_msl_bwd_diff(&piecewise_branch_bwd::IR, &mut msl_branch)?;
        let sb = msl_branch.as_str();
        assert!(sb.contains("const bool _c0 ="), "missing forward branch predicate:\n{sb}");
        assert!(sb.matches("if (_c0)").count() == 2, "expected forward + backward if (_c0):\n{sb}");

        // 4. WGSL LocalStruct on Fresnel Schlick.
        let mut wgsl_local = StackWriter::<8192>::new();
        emit_wgsl_bwd_diff(&fresnel_schlick_bwd::IR, &mut wgsl_local)?;
        let wl = wgsl_local.as_str();
        assert!(wl.contains("struct BwdGrad_fresnel_schlick_bwd {"), "missing WGSL struct:\n{wl}");
        assert!(
            wl.contains("fn bwd_fresnel_schlick_bwd(cos_t: f32, f0: vec3<f32>, d_out: vec3<f32>) -> BwdGrad_fresnel_schlick_bwd"),
            "bad WGSL signature:\n{wl}"
        );
        assert!(
            wl.contains("return BwdGrad_fresnel_schlick_bwd(d_cos_t, d_f0);"),
            "missing WGSL struct return:\n{wl}"
        );

        // 5. WGSL AtomicBuffer on bounded `ForRange` loop.
        let mut wgsl_atomic = StackWriter::<16384>::new();
        emit_wgsl_bwd_diff_with(
            &bounded_horner_loop::IR,
            AccumMode::AtomicBuffer,
            &mut wgsl_atomic,
        )?;
        let wa = wgsl_atomic.as_str();
        assert!(
            wa.contains("fn _bwd_bounded_horner_loop_atomic_add_f32("),
            "missing WGSL CAS atomic helper:\n{wa}"
        );
        assert!(wa.contains("atomicCompareExchangeWeak("), "missing CAS op:\n{wa}");
        assert!(
            wa.contains("fn bwd_bounded_horner_loop_atomic(x: f32, c: f32, d_out: f32, grad_buf: ptr<storage, array<atomic<u32>>, read_write>, base_offset: u32)"),
            "bad WGSL atomic signature:\n{wa}"
        );
        Ok(())
    }
}
