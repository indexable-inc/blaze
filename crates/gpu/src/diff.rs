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
//! - **Expression-level `#![no_std]` symbolic arena**: [`DiffArena`] + [`DiffArena::differentiate_expr`]
//!   with constant folding, zero/identity elimination (`0 * x -> 0`, `1 * x -> x`, `x + 0 -> x`,
//!   `x - x -> 0`, basis-vector `dot`/swizzle collapsing), MSL/WGSL emission, and `#![no_std]`
//!   CPU evaluation ([`DiffArena::eval`] and [`eval_symbolic_grad_fn`]).

use core::fmt::{self, Write};

use crate::emit::{IrBinOp, IrExpr, IrFn, IrStmt, IrTy, IrUnaryOp, StackWriter};
use crate::math;
use crate::vec::{Vec2, Vec3, Vec4, vec2, vec3, vec4};

/// Target shading language for symbolic derivative emission.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum DiffLang {
    Msl,
    Wgsl,
}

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
}

impl DiffError {
    /// Constructs [`DiffError::UnsupportedCall`] copying up to 32 UTF-8 bytes of `callee`.
    pub fn unsupported_call(callee: &str) -> Self {
        let mut buf = [0u8; 32];
        let mut n = 0usize;
        for ch in callee.chars() {
            let mut tmp = [0u8; 4];
            let enc = ch.encode_utf8(&mut tmp).as_bytes();
            if n + enc.len() > buf.len() {
                break;
            }
            buf[n..n + enc.len()].copy_from_slice(enc);
            n += enc.len();
        }
        Self::UnsupportedCall { name: buf, len: n as u8 }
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
                let s = core::str::from_utf8(&name[..usize::from(len)]).unwrap_or("?");
                write!(f, "gpu::diff: unsupported call with non-zero derivative (`{s}`)")
            }
            Self::FormatError => f.write_str("gpu::diff: formatting error"),
        }
    }
}

/// Dense handle into a [`DiffArena`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct SymId(pub u16);

impl SymId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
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
            _ => None,
        }
    }

    #[inline]
    pub fn as_vec2(self) -> Option<Vec2> {
        match self {
            Self::Vec2(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub fn as_vec3(self) -> Option<Vec3> {
        match self {
            Self::Vec3(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub fn as_vec4(self) -> Option<Vec4> {
        match self {
            Self::Vec4(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    pub fn zero_of(ty: IrTy) -> Self {
        match ty {
            IrTy::F32 => Self::F32(0.0),
            IrTy::Vec2 => Self::Vec2(Vec2::splat(0.0)),
            IrTy::Vec3 => Self::Vec3(Vec3::splat(0.0)),
            IrTy::Vec4 => Self::Vec4(Vec4::splat(0.0)),
            IrTy::Bool => Self::Bool(false),
            IrTy::U32 => Self::U32(0),
            IrTy::I32 => Self::I32(0),
            _ => Self::F32(0.0),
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
        for i in 0..self.len {
            if self.entries[i].0 == name {
                self.entries[i].1 = ty;
                return Ok(());
            }
        }
        if self.len >= self.entries.len() {
            return Err(DiffError::ScopeFull);
        }
        self.entries[self.len] = (name, ty);
        self.len += 1;
        Ok(())
    }

    #[inline]
    pub fn get(&self, name: &str) -> Option<IrTy> {
        for i in (0..self.len).rev() {
            if self.entries[i].0 == name {
                return Some(self.entries[i].1);
            }
        }
        None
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
        for i in 0..self.len {
            if self.entries[i].0 == name {
                self.entries[i].1 = deriv;
                return Ok(());
            }
        }
        if self.len >= self.entries.len() {
            return Err(DiffError::ScopeFull);
        }
        self.entries[self.len] = (name, deriv);
        self.len += 1;
        Ok(())
    }

    #[inline]
    pub fn get(&self, name: &str) -> Option<SymId> {
        for i in (0..self.len).rev() {
            if self.entries[i].0 == name {
                return Some(self.entries[i].1);
            }
        }
        None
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
        _ => None,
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
fn comp_index(ch: u8) -> Option<usize> {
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

/// Fixed-capacity `#![no_std]` symbolic expression arena with algebraic simplification
/// (`0 * x -> 0`, `1 * x -> x`, `-1 * x -> -x`, `x + 0 -> x`, `x - x -> 0`, constant folding,
/// basis-vector projection and dot-product collapsing).
pub struct DiffArena<'a> {
    nodes: [SymNode<'a>; ARENA_MAX_NODES],
    tys: [IrTy; ARENA_MAX_NODES],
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
    pub fn node(&self, id: SymId) -> SymNode<'a> {
        self.nodes[id.index()]
    }

    #[inline]
    pub fn ty(&self, id: SymId) -> IrTy {
        self.tys[id.index()]
    }

    #[inline]
    pub fn args_slice(&self, offset: u16, count: u8) -> &[SymId] {
        let start = offset as usize;
        let end = start + count as usize;
        &self.args[start..end]
    }

    fn push(&mut self, node: SymNode<'a>, ty: IrTy) -> Result<SymId, DiffError> {
        if self.len >= ARENA_MAX_NODES {
            return Err(DiffError::ArenaFull);
        }
        let id = SymId(self.len as u16);
        self.nodes[self.len] = node;
        self.tys[self.len] = ty;
        self.len += 1;
        Ok(id)
    }

    fn push_args(&mut self, slice: &[SymId]) -> Result<(u16, u8), DiffError> {
        if self.args_len + slice.len() > ARENA_MAX_ARGS || slice.len() > u8::MAX as usize {
            return Err(DiffError::ArenaFull);
        }
        let off = self.args_len as u16;
        for &a in slice {
            self.args[self.args_len] = a;
            self.args_len += 1;
        }
        Ok((off, slice.len() as u8))
    }

    #[inline]
    pub fn lit_f32(&mut self, v: f32) -> Result<SymId, DiffError> {
        // Normalize `-0.0` to `+0.0`.
        let clean = if v == 0.0 { 0.0 } else { v };
        self.push(SymNode::LitF32(clean), IrTy::F32)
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

    /// Constructs an exact zero value of type `ty`.
    pub fn zero(&mut self, ty: IrTy) -> Result<SymId, DiffError> {
        match ty {
            IrTy::F32 => self.lit_f32(0.0),
            IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4 => {
                let z = self.lit_f32(0.0)?;
                let (off, cnt) = self.push_args(&[z])?;
                self.push(SymNode::Construct(ty, off, cnt), ty)
            }
            IrTy::U32 => self.lit_u32(0),
            IrTy::I32 => self.lit_i32(0),
            IrTy::Bool => self.lit_bool(false),
            _ => self.lit_f32(0.0),
        }
    }

    /// Constructs a scalar `1.0` or vector splat `VecN(1.0)`.
    pub fn one(&mut self, ty: IrTy) -> Result<SymId, DiffError> {
        match ty {
            IrTy::F32 => self.lit_f32(1.0),
            IrTy::Vec2 | IrTy::Vec3 | IrTy::Vec4 => {
                let o = self.lit_f32(1.0)?;
                let (off, cnt) = self.push_args(&[o])?;
                self.push(SymNode::Construct(ty, off, cnt), ty)
            }
            _ => self.lit_f32(1.0),
        }
    }

    /// Constructs a unit basis vector (e.g. `vec3(1.0, 0.0, 0.0)` for `comp == 0`).
    pub fn unit_basis(&mut self, ty: IrTy, comp: u8) -> Result<SymId, DiffError> {
        match vec_len(ty) {
            None => self.lit_f32(1.0),
            Some(n) => {
                let mut comps = [SymId(0); 4];
                for i in 0..(n as usize) {
                    comps[i] = self.lit_f32(if i == comp as usize { 1.0 } else { 0.0 })?;
                }
                self.construct(ty, &comps[..n as usize])
            }
        }
    }

    /// Returns `true` if `id` is algebraically known to be zero (scalar `0.0` or all-zero vector).
    pub fn is_zero(&self, id: SymId) -> bool {
        match self.nodes[id.index()] {
            SymNode::LitF32(v) => v == 0.0,
            SymNode::LitU32(0) | SymNode::LitI32(0) => true,
            SymNode::Construct(ty, off, cnt) if is_vec_ty(ty) && cnt > 0 => {
                self.args_slice(off, cnt).iter().all(|&a| self.is_zero(a))
            }
            _ => false,
        }
    }

    /// Returns `Some(f)` if `id` is a scalar `LitF32(f)`.
    #[inline]
    pub fn as_lit_f32(&self, id: SymId) -> Option<f32> {
        match self.nodes[id.index()] {
            SymNode::LitF32(v) => Some(v),
            _ => None,
        }
    }

    /// Returns `true` if `id` is scalar `1.0` or a vector whose components are all `1.0`.
    pub fn is_one(&self, id: SymId) -> bool {
        match self.nodes[id.index()] {
            SymNode::LitF32(v) => v == 1.0,
            SymNode::Construct(ty, off, cnt) if is_vec_ty(ty) && cnt > 0 => {
                self.args_slice(off, cnt).iter().all(|&a| self.is_one(a))
            }
            _ => false,
        }
    }

    /// Returns `true` if `id` is scalar `-1.0`.
    #[inline]
    pub fn is_neg_one_scalar(&self, id: SymId) -> bool {
        matches!(self.nodes[id.index()], SymNode::LitF32(v) if v == -1.0)
    }

    /// Structural equality check on two symbolic expression nodes (bounded depth for fast folding).
    pub fn sym_eq(&self, a: SymId, b: SymId) -> bool {
        self.sym_eq_depth(a, b, 6)
    }

    fn sym_eq_depth(&self, a: SymId, b: SymId, depth: u8) -> bool {
        if a == b {
            return true;
        }
        if depth == 0 {
            return false;
        }
        match (self.nodes[a.index()], self.nodes[b.index()]) {
            (SymNode::LitF32(x), SymNode::LitF32(y)) => x.to_bits() == y.to_bits(),
            (SymNode::LitBool(x), SymNode::LitBool(y)) => x == y,
            (SymNode::LitU32(x), SymNode::LitU32(y)) => x == y,
            (SymNode::LitI32(x), SymNode::LitI32(y)) => x == y,
            (SymNode::Var(x), SymNode::Var(y)) => x == y,
            (SymNode::DVar(x, cx), SymNode::DVar(y, cy)) => x == y && cx == cy,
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
                    && self
                        .args_slice(ox, cx)
                        .iter()
                        .zip(self.args_slice(oy, cy).iter())
                        .all(|(&x, &y)| self.sym_eq_depth(x, y, depth - 1))
            }
            (SymNode::Call(nx, ox, cx), SymNode::Call(ny, oy, cy)) => {
                nx == ny
                    && cx == cy
                    && self
                        .args_slice(ox, cx)
                        .iter()
                        .zip(self.args_slice(oy, cy).iter())
                        .all(|(&x, &y)| self.sym_eq_depth(x, y, depth - 1))
            }
            _ => false,
        }
    }

    /// If `id` is a unit basis vector (exactly one component `1.0` and all others `0.0`), returns
    /// `Some(comp_idx)`.
    pub fn as_unit_basis(&self, id: SymId) -> Option<(IrTy, u8)> {
        let SymNode::Construct(ty, off, cnt) = self.nodes[id.index()] else {
            return None;
        };
        let n = vec_len(ty)? as usize;
        if cnt as usize != n {
            return None;
        }
        let args = self.args_slice(off, cnt);
        let mut found: Option<u8> = None;
        for (i, &a) in args.iter().enumerate() {
            if self.is_one(a) {
                if found.is_some() {
                    return None;
                }
                found = Some(i as u8);
            } else if !self.is_zero(a) {
                return None;
            }
        }
        found.map(|c| (ty, c))
    }

    /// If `id` is a scalar-typed expression that should be promoted to `target_vec_ty` for a
    /// componentwise comparison (`x > lo`), splats it cleanly.
    fn splat_if_needed(&mut self, id: SymId, target_ty: IrTy) -> Result<SymId, DiffError> {
        if self.ty(id) == target_ty || !is_vec_ty(target_ty) {
            return Ok(id);
        }
        let (off, cnt) = self.push_args(&[id])?;
        self.push(SymNode::Construct(target_ty, off, cnt), target_ty)
    }

    /// Algebraic negation (`-0 -> 0`, `--x -> x`, `-(lit) -> (-lit)`).
    pub fn neg(&mut self, a: SymId) -> Result<SymId, DiffError> {
        if self.is_zero(a) {
            self.simplifications += 1;
            return Ok(a);
        }
        if let Some(v) = self.as_lit_f32(a) {
            self.simplifications += 1;
            return self.lit_f32(-v);
        }
        if let SymNode::Unary(IrUnaryOp::Neg, inner) = self.nodes[a.index()] {
            self.simplifications += 1;
            return Ok(inner);
        }
        let ty = self.ty(a);
        self.push(SymNode::Unary(IrUnaryOp::Neg, a), ty)
    }

    /// Algebraic addition (`0 + b -> b`, `a + 0 -> a`, `a + a -> 2 * a`, constant folding).
    pub fn add(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        let res_ty = combine_arith_ty(self.ty(a), self.ty(b));
        if self.is_zero(a) {
            self.simplifications += 1;
            return self.splat_if_needed(b, res_ty);
        }
        if self.is_zero(b) {
            self.simplifications += 1;
            return self.splat_if_needed(a, res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.simplifications += 1;
            return self.lit_f32(x + y);
        }
        if let SymNode::Unary(IrUnaryOp::Neg, inner_b) = self.nodes[b.index()]
            && self.sym_eq(a, inner_b)
        {
            self.simplifications += 1;
            return self.zero(res_ty);
        }
        if let SymNode::Unary(IrUnaryOp::Neg, inner_a) = self.nodes[a.index()]
            && self.sym_eq(inner_a, b)
        {
            self.simplifications += 1;
            return self.zero(res_ty);
        }
        if self.sym_eq(a, b) {
            self.simplifications += 1;
            let two = self.lit_f32(2.0)?;
            return self.mul(two, a);
        }
        self.push(SymNode::Binary(IrBinOp::Add, a, b), res_ty)
    }

    /// Algebraic subtraction (`a - 0 -> a`, `0 - b -> -b`, `a - a -> 0`, constant folding).
    pub fn sub(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        let res_ty = combine_arith_ty(self.ty(a), self.ty(b));
        if self.is_zero(b) {
            self.simplifications += 1;
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_zero(a) {
            self.simplifications += 1;
            let nb = self.neg(b)?;
            return self.splat_if_needed(nb, res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.simplifications += 1;
            return self.lit_f32(x - y);
        }
        if self.sym_eq(a, b) {
            self.simplifications += 1;
            return self.zero(res_ty);
        }
        self.push(SymNode::Binary(IrBinOp::Sub, a, b), res_ty)
    }

    /// Algebraic multiplication (`0 * x -> 0`, `1 * x -> x`, `-1 * x -> -x`, constant folding).
    pub fn mul(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        let res_ty = combine_arith_ty(self.ty(a), self.ty(b));
        if self.is_zero(a) || self.is_zero(b) {
            self.simplifications += 1;
            return self.zero(res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b)) {
            self.simplifications += 1;
            return self.lit_f32(x * y);
        }
        if self.is_one(a) {
            self.simplifications += 1;
            return self.splat_if_needed(b, res_ty);
        }
        if self.is_one(b) {
            self.simplifications += 1;
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_neg_one_scalar(a) {
            self.simplifications += 1;
            let nb = self.neg(b)?;
            return self.splat_if_needed(nb, res_ty);
        }
        if self.is_neg_one_scalar(b) {
            self.simplifications += 1;
            let na = self.neg(a)?;
            return self.splat_if_needed(na, res_ty);
        }
        // Fold `c1 * (c2 * x) -> (c1 * c2) * x`.
        if let Some(c1) = self.as_lit_f32(a)
            && let SymNode::Binary(IrBinOp::Mul, bl, br) = self.nodes[b.index()]
        {
            if let Some(c2) = self.as_lit_f32(bl) {
                self.simplifications += 1;
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, br);
            }
            if let Some(c2) = self.as_lit_f32(br) {
                self.simplifications += 1;
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, bl);
            }
        }
        if let Some(c2) = self.as_lit_f32(b)
            && let SymNode::Binary(IrBinOp::Mul, al, ar) = self.nodes[a.index()]
        {
            if let Some(c1) = self.as_lit_f32(al) {
                self.simplifications += 1;
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, ar);
            }
            if let Some(c1) = self.as_lit_f32(ar) {
                self.simplifications += 1;
                let prod = self.lit_f32(c1 * c2)?;
                return self.mul(prod, al);
            }
        }
        self.push(SymNode::Binary(IrBinOp::Mul, a, b), res_ty)
    }

    /// Algebraic division (`0 / x -> 0`, `x / 1 -> x`, `x / -1 -> -x`, constant folding).
    pub fn div(&mut self, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        let res_ty = combine_arith_ty(self.ty(a), self.ty(b));
        if self.is_zero(a) {
            self.simplifications += 1;
            return self.zero(res_ty);
        }
        if let (Some(x), Some(y)) = (self.as_lit_f32(a), self.as_lit_f32(b))
            && y != 0.0
        {
            self.simplifications += 1;
            return self.lit_f32(x / y);
        }
        if self.is_one(b) {
            self.simplifications += 1;
            return self.splat_if_needed(a, res_ty);
        }
        if self.is_neg_one_scalar(b) {
            self.simplifications += 1;
            let na = self.neg(a)?;
            return self.splat_if_needed(na, res_ty);
        }
        self.push(SymNode::Binary(IrBinOp::Div, a, b), res_ty)
    }

    /// Binary comparison or logical operator.
    pub fn binary(&mut self, op: IrBinOp, a: SymId, b: SymId) -> Result<SymId, DiffError> {
        match op {
            IrBinOp::Add => self.add(a, b),
            IrBinOp::Sub => self.sub(a, b),
            IrBinOp::Mul => self.mul(a, b),
            IrBinOp::Div => self.div(a, b),
            IrBinOp::Eq
            | IrBinOp::Ne
            | IrBinOp::Lt
            | IrBinOp::Le
            | IrBinOp::Gt
            | IrBinOp::Ge
            | IrBinOp::And
            | IrBinOp::Or => self.push(SymNode::Binary(op, a, b), IrTy::Bool),
            _ => {
                let res_ty = combine_arith_ty(self.ty(a), self.ty(b));
                self.push(SymNode::Binary(op, a, b), res_ty)
            }
        }
    }

    /// Field / vector swizzle with algebraic projection collapsing (`vec3(a, b, c).x -> a`,
    /// `vec3(0).xy -> vec2(0)`).
    pub fn field(&mut self, base: SymId, name: &'a str) -> Result<SymId, DiffError> {
        let fty = swizzle_ty(name);
        if self.is_zero(base) && is_diff_ty(self.ty(base)) {
            self.simplifications += 1;
            return self.zero(fty);
        }
        if let SymNode::Construct(cty, off, cnt) = self.nodes[base.index()]
            && is_vec_ty(cty)
        {
            let args_len = cnt as usize;
            let mut extracted = [SymId(0); 4];
            let mut ok = true;
            for (k, &b) in name.as_bytes().iter().enumerate() {
                if k >= 4 {
                    ok = false;
                    break;
                }
                let Some(ci) = comp_index(b) else {
                    ok = false;
                    break;
                };
                if args_len == 1 {
                    extracted[k] = self.args[off as usize];
                } else if ci < args_len && !is_vec_ty(self.ty(self.args[off as usize + ci])) {
                    extracted[k] = self.args[off as usize + ci];
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !name.is_empty() {
                self.simplifications += 1;
                if name.len() == 1 {
                    return Ok(extracted[0]);
                }
                return self.construct(fty, &extracted[..name.len()]);
            }
        }
        self.push(SymNode::Field(base, name), fty)
    }

    /// Vector or struct constructor (collapses all-zero vectors to canonical splat zero).
    pub fn construct(&mut self, ty: IrTy, items: &[SymId]) -> Result<SymId, DiffError> {
        if is_vec_ty(ty) && !items.is_empty() && items.iter().all(|&a| self.is_zero(a)) {
            self.simplifications += 1;
            return self.zero(ty);
        }
        let (off, cnt) = self.push_args(items)?;
        self.push(SymNode::Construct(ty, off, cnt), ty)
    }

    /// Builtin / helper call with algebraic simplification (`dot(v, e_i) -> v.i`, `dot(0, v) -> 0`,
    /// `pow(x, 0) -> 1`, `pow(x, 1) -> x`).
    pub fn call(&mut self, name: &'a str, items: &[SymId], ret_ty: IrTy) -> Result<SymId, DiffError> {
        if name == "dot" && items.len() == 2 {
            let (a, b) = (items[0], items[1]);
            if self.is_zero(a) || self.is_zero(b) {
                self.simplifications += 1;
                return self.lit_f32(0.0);
            }
            if let Some((_, comp)) = self.as_unit_basis(b) {
                self.simplifications += 1;
                return self.field(a, comp_name(comp));
            }
            if let Some((_, comp)) = self.as_unit_basis(a) {
                self.simplifications += 1;
                return self.field(b, comp_name(comp));
            }
        }
        if name == "pow" && items.len() == 2 {
            if let Some(p) = self.as_lit_f32(items[1]) {
                if p == 0.0 {
                    self.simplifications += 1;
                    return self.one(ret_ty);
                }
                if p == 1.0 {
                    self.simplifications += 1;
                    return Ok(items[0]);
                }
            }
        }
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
        if let SymNode::LitBool(b) = self.nodes[cond.index()] {
            self.simplifications += 1;
            return Ok(if b { then_val } else { else_val });
        }
        if self.sym_eq(then_val, else_val) {
            self.simplifications += 1;
            return Ok(then_val);
        }
        let ty = self.ty(then_val);
        self.push(SymNode::Select { kind, cond, then_val, else_val }, ty)
    }

    /// Lowers a primal [`IrExpr`] into this arena (without differentiation).
    pub fn lower_expr(&mut self, expr: &IrExpr<'a>, env: &TypeEnv<'a>) -> Result<SymId, DiffError> {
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
                let a = self.lower_expr(inner, env)?;
                match op {
                    IrUnaryOp::Neg => self.neg(a),
                    IrUnaryOp::Not => self.push(SymNode::Unary(IrUnaryOp::Not, a), IrTy::Bool),
                    IrUnaryOp::BitNot => {
                        let ty = self.ty(a);
                        self.push(SymNode::Unary(IrUnaryOp::BitNot, a), ty)
                    }
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                let a = self.lower_expr(lhs, env)?;
                let b = self.lower_expr(rhs, env)?;
                self.binary(*op, a, b)
            }
            IrExpr::Field(base, field) => {
                let b = self.lower_expr(base, env)?;
                self.field(b, field)
            }
            IrExpr::Construct(ty, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("constructor > 8 args"));
                }
                for (i, a) in args.iter().enumerate() {
                    lowered[i] = self.lower_expr(a, env)?;
                }
                self.construct(*ty, &lowered[..args.len()])
            }
            IrExpr::Call(name, args) => {
                let mut lowered = [SymId(0); 8];
                if args.len() > lowered.len() {
                    return Err(DiffError::UnsupportedExpr("call > 8 args"));
                }
                for (i, a) in args.iter().enumerate() {
                    lowered[i] = self.lower_expr(a, env)?;
                }
                let ret_ty = infer_call_ret_ty(name, &lowered[..args.len()], self);
                self.call(name, &lowered[..args.len()], ret_ty)
            }
            IrExpr::Cast(ty, inner) => {
                let a = self.lower_expr(inner, env)?;
                self.push(SymNode::Cast(*ty, a), *ty)
            }
            IrExpr::Index(_, _) => Err(DiffError::UnsupportedExpr("index")),
            IrExpr::Sample2d { .. } => Err(DiffError::UnsupportedExpr("sample2d")),
            IrExpr::Load2d { .. } => Err(DiffError::UnsupportedExpr("load2d")),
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
                    Some(seed_id) => seed_id,
                    None => self.zero(ty)?,
                };
                Ok((p, d))
            }
            IrExpr::Unary(op, inner) => {
                let (p, dp) = self.differentiate_expr(inner, env, seeds)?;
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
                        let ty = self.ty(p);
                        let np = self.push(SymNode::Unary(IrUnaryOp::BitNot, p), ty)?;
                        let nd = self.zero(ty)?;
                        Ok((np, nd))
                    }
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                let (a, da) = self.differentiate_expr(lhs, env, seeds)?;
                let (b, db) = self.differentiate_expr(rhs, env, seeds)?;
                let p = self.binary(*op, a, b)?;
                let d = match op {
                    IrBinOp::Add => self.add(da, db)?,
                    IrBinOp::Sub => self.sub(da, db)?,
                    IrBinOp::Mul => {
                        // Product rule: `d(a * b) = da * b + a * db`, specialized to
                        // `d(a * a) = 2 * a * da` when operands are structurally equal!
                        if self.sym_eq(a, b) && self.sym_eq(da, db) {
                            self.simplifications += 1;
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
                            self.simplifications += 1;
                            self.div(da, b)?
                        } else if self.is_zero(da) {
                            self.simplifications += 1;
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
                    _ => self.zero(self.ty(p))?,
                };
                Ok((p, d))
            }
            IrExpr::Field(base, field) => {
                let (b, db) = self.differentiate_expr(base, env, seeds)?;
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
                for (i, a) in args.iter().enumerate() {
                    let (pa, da) = self.differentiate_expr(a, env, seeds)?;
                    ps[i] = pa;
                    ds[i] = da;
                }
                let p = self.construct(*ty, &ps[..args.len()])?;
                let d = if is_diff_ty(*ty) {
                    self.construct(*ty, &ds[..args.len()])?
                } else {
                    self.zero(*ty)?
                };
                Ok((p, d))
            }
            IrExpr::Cast(ty, inner) => {
                let (a, da) = self.differentiate_expr(inner, env, seeds)?;
                let p = self.push(SymNode::Cast(*ty, a), *ty)?;
                let d = if *ty == IrTy::F32 && self.ty(a) == IrTy::F32 {
                    da
                } else {
                    self.zero(*ty)?
                };
                Ok((p, d))
            }
            IrExpr::Call(name, args) => self.differentiate_call(name, args, env, seeds),
            IrExpr::Index(_, _) => Err(DiffError::UnsupportedExpr("index")),
            IrExpr::Sample2d { .. } => Err(DiffError::UnsupportedExpr("sample2d")),
            IrExpr::Load2d { .. } => Err(DiffError::UnsupportedExpr("load2d")),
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
    ) -> Result<(SymId, SymId), DiffError> {
        let mut ps = [SymId(0); 8];
        let mut ds = [SymId(0); 8];
        if args.len() > ps.len() {
            return Err(DiffError::UnsupportedExpr("call > 8 args"));
        }
        let mut all_zero = true;
        for (i, a) in args.iter().enumerate() {
            let (pa, da) = self.differentiate_expr(a, env, seeds)?;
            ps[i] = pa;
            ds[i] = da;
            if !self.is_zero(da) {
                all_zero = false;
            }
        }
        let p_slice = &ps[..args.len()];
        let ret_ty = infer_call_ret_ty(name, p_slice, self);
        let primal = self.call(name, p_slice, ret_ty)?;

        // Fast path: if ALL arguments have zero derivative, ANY pure function (including user
        // helper calls like `fresnel_schlick(vdh, f0)` inside `ggx_spec` when differentiating
        // w.r.t. `rough`!) has exact derivative `0`.
        if all_zero {
            self.simplifications += 1;
            let z = self.zero(ret_ty)?;
            return Ok((primal, z));
        }

        let deriv = match (name, args.len()) {
            ("sin", 1) => {
                // `d(sin(u)) = cos(u) * du`
                let c = self.call("cos", &[ps[0]], ret_ty)?;
                self.mul(c, ds[0])?
            }
            ("cos", 1) => {
                // `d(cos(u)) = -sin(u) * du`
                let s = self.call("sin", &[ps[0]], ret_ty)?;
                let ns = self.neg(s)?;
                self.mul(ns, ds[0])?
            }
            ("tan", 1) => {
                // `d(tan(u)) = du / (cos(u) * cos(u))`
                let c = self.call("cos", &[ps[0]], ret_ty)?;
                let c2 = self.mul(c, c)?;
                self.div(ds[0], c2)?
            }
            ("exp", 1) => {
                // `d(exp(u)) = exp(u) * du`
                self.mul(primal, ds[0])?
            }
            ("exp2", 1) => {
                // `d(exp2(u)) = exp2(u) * ln(2) * du`
                let ln2 = self.lit_f32(core::f32::consts::LN_2)?;
                let k = self.mul(primal, ln2)?;
                self.mul(k, ds[0])?
            }
            ("log" | "ln", 1) => {
                // `d(ln(u)) = du / u`
                self.div(ds[0], ps[0])?
            }
            ("log2", 1) => {
                // `d(log2(u)) = du / (u * ln(2))`
                let ln2 = self.lit_f32(core::f32::consts::LN_2)?;
                let denom = self.mul(ps[0], ln2)?;
                self.div(ds[0], denom)?
            }
            ("sqrt", 1) => {
                // `d(sqrt(u)) = (0.5 * du) / sqrt(u)`
                let half = self.lit_f32(0.5)?;
                let num = self.mul(half, ds[0])?;
                self.div(num, primal)?
            }
            ("rsqrt", 1) => {
                // `d(u^{-1/2}) = -0.5 * du / (u * sqrt(u))`
                let neg_half = self.lit_f32(-0.5)?;
                let num = self.mul(neg_half, ds[0])?;
                let sq = self.call("sqrt", &[ps[0]], ret_ty)?;
                let denom = self.mul(ps[0], sq)?;
                self.div(num, denom)?
            }
            ("abs", 1) => {
                // `d(abs(u)) = sign(u) * du` (exact subgradient, works for scalar and vector!)
                let s = self.call("sign", &[ps[0]], ret_ty)?;
                self.mul(s, ds[0])?
            }
            ("pow", 2) => {
                let (u, v) = (ps[0], ps[1]);
                let (du, dv) = (ds[0], ds[1]);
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
                let b_cmp = self.splat_if_needed(ps[1], ret_ty)?;
                let da_v = self.splat_if_needed(ds[0], ret_ty)?;
                let db_v = self.splat_if_needed(ds[1], ret_ty)?;
                let cond = self.binary(IrBinOp::Ge, ps[0], b_cmp)?;
                self.select(kind, cond, da_v, db_v)?
            }
            ("min", 2) => {
                let kind = if is_vec_ty(ret_ty) {
                    SymSelectKind::ComponentCond
                } else {
                    SymSelectKind::ScalarCond
                };
                let b_cmp = self.splat_if_needed(ps[1], ret_ty)?;
                let da_v = self.splat_if_needed(ds[0], ret_ty)?;
                let db_v = self.splat_if_needed(ds[1], ret_ty)?;
                let cond = self.binary(IrBinOp::Le, ps[0], b_cmp)?;
                self.select(kind, cond, da_v, db_v)?
            }
            ("clamp", 3) => {
                let (x, lo, hi) = (ps[0], ps[1], ps[2]);
                let (dx, dlo, dhi) = (ds[0], ds[1], ds[2]);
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
                let x = ps[0];
                let dx = ds[0];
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
                let (a, b, t) = (ps[0], ps[1], ps[2]);
                let (da, db, dt) = (ds[0], ds[1], ds[2]);
                let one = self.one(self.ty(t))?;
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
                let t1 = self.mul(ds[0], ps[1])?;
                let t2 = self.mul(ps[0], ds[1])?;
                let s = self.add(t1, t2)?;
                self.add(s, ds[2])?
            }
            ("smoothstep", 3) => {
                // `t = clamp((x - e0) / (e1 - e0), 0, 1); d = 6 * t * (1 - t) * dt`
                let (e0, e1, x) = (ps[0], ps[1], ps[2]);
                let (de0, de1, dx) = (ds[0], ds[1], ds[2]);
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
                let t1 = self.call("dot", &[ds[0], ps[1]], IrTy::F32)?;
                let t2 = self.call("dot", &[ps[0], ds[1]], IrTy::F32)?;
                self.add(t1, t2)?
            }
            ("length", 1) => {
                // `d(length(v)) = dot(v, dv) / max(length(v), 1e-12)`
                let num = self.call("dot", &[ps[0], ds[0]], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[primal, eps], IrTy::F32)?;
                self.div(num, safe_len)?
            }
            ("distance", 2) => {
                // `d(length(a - b)) = dot(a - b, da - db) / max(length(a - b), 1e-12)`
                let diff = self.sub(ps[0], ps[1])?;
                let ddiff = self.sub(ds[0], ds[1])?;
                let num = self.call("dot", &[diff, ddiff], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[primal, eps], IrTy::F32)?;
                self.div(num, safe_len)?
            }
            ("normalize", 1) => {
                // `d(v / ||v||) = (dv - v_hat * dot(v_hat, dv)) / max(||v||, 1e-12)`
                let raw_len = self.call("length", &[ps[0]], IrTy::F32)?;
                let eps = self.lit_f32(1e-12)?;
                let safe_len = self.call("max", &[raw_len, eps], IrTy::F32)?;
                let proj = self.call("dot", &[primal, ds[0]], IrTy::F32)?;
                let proj_vec = self.mul(primal, proj)?;
                let perp = self.sub(ds[0], proj_vec)?;
                self.div(perp, safe_len)?
            }
            ("cross", 2) => {
                // `d(cross(a, b)) = cross(da, b) + cross(a, db)`
                let t1 = if self.is_zero(ds[0]) {
                    self.zero(IrTy::Vec3)?
                } else {
                    self.call("cross", &[ds[0], ps[1]], IrTy::Vec3)?
                };
                let t2 = if self.is_zero(ds[1]) {
                    self.zero(IrTy::Vec3)?
                } else {
                    self.call("cross", &[ps[0], ds[1]], IrTy::Vec3)?
                };
                self.add(t1, t2)?
            }
            ("reflect", 2) => {
                // `reflect(i, n) = i - 2 * dot(n, i) * n`
                // `d = di - 2 * ((dot(dn, i) + dot(n, di)) * n + dot(n, i) * dn)`
                let (i_v, n_v) = (ps[0], ps[1]);
                let (di, dn) = (ds[0], ds[1]);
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
            ("fract" | "frac", 1) => ds[0],
            _ => return Err(DiffError::unsupported_call(name)),
        };

        Ok((primal, deriv))
    }

    /// Emits `id` as valid MSL or WGSL source code directly into `out`.
    pub fn emit_expr(&self, lang: DiffLang, id: SymId, out: &mut dyn Write) -> fmt::Result {
        match self.nodes[id.index()] {
            SymNode::LitF32(v) => write_float_lit(lang, out, v),
            SymNode::LitBool(b) => out.write_str(if b { "true" } else { "false" }),
            SymNode::LitU32(v) => write!(out, "{v}u"),
            SymNode::LitI32(v) => match lang {
                DiffLang::Msl => write!(out, "{v}"),
                DiffLang::Wgsl => write!(out, "{v}i"),
            },
            SymNode::Var(name) => out.write_str(name),
            SymNode::DVar(name, ch) => {
                out.write_str(channel_prefix(ch))?;
                out.write_str(name)
            }
            SymNode::Unary(op, inner) => {
                let sym = match op {
                    IrUnaryOp::Neg => "-",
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
                for (i, &a) in self.args_slice(off, cnt).iter().enumerate() {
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
                for (i, &a) in self.args_slice(off, cnt).iter().enumerate() {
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
                _ => {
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
        self.eval_with_tangents(id, bindings, &[])
    }

    fn eval_with_tangents(
        &self,
        id: SymId,
        primals: &[(&str, EvalVal)],
        tangents: &[(&str, Option<u8>, EvalVal)],
    ) -> Result<EvalVal, DiffError> {
        match self.nodes[id.index()] {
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
            SymNode::Unary(op, inner) => {
                let v = self.eval_with_tangents(inner, primals, tangents)?;
                eval_unary(op, v)
            }
            SymNode::Binary(op, lhs, rhs) => {
                let a = self.eval_with_tangents(lhs, primals, tangents)?;
                let b = self.eval_with_tangents(rhs, primals, tangents)?;
                eval_binary(op, a, b)
            }
            SymNode::Field(base, field) => {
                let v = self.eval_with_tangents(base, primals, tangents)?;
                eval_field(v, field)
            }
            SymNode::Construct(ty, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.args_slice(off, cnt);
                for (i, &a) in sl.iter().enumerate() {
                    vals[i] = self.eval_with_tangents(a, primals, tangents)?;
                }
                eval_construct(ty, &vals[..sl.len()])
            }
            SymNode::Call(name, off, cnt) => {
                let mut vals = [EvalVal::F32(0.0); 8];
                let sl = self.args_slice(off, cnt);
                for (i, &a) in sl.iter().enumerate() {
                    vals[i] = self.eval_with_tangents(a, primals, tangents)?;
                }
                eval_call(name, &vals[..sl.len()])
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
        "dot" | "length" | "distance" => IrTy::F32,
        "cross" => IrTy::Vec3,
        _ => args.first().map_or(IrTy::F32, |&id| arena.ty(id)),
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
        for i in 0..self.len {
            if self.entries[i].name == name {
                self.entries[i].ty = ty;
                self.entries[i].diffs = diffs;
                return Ok(());
            }
        }
        if self.len >= self.entries.len() {
            return Err(DiffError::ScopeFull);
        }
        self.entries[self.len] = ScopeEntry { name, ty, diffs };
        self.len += 1;
        Ok(())
    }

    fn get(&self, name: &str) -> Option<&ScopeEntry<'a>> {
        for i in (0..self.len).rev() {
            if self.entries[i].name == name {
                return Some(&self.entries[i]);
            }
        }
        None
    }

    fn to_type_env(&self) -> Result<TypeEnv<'a>, DiffError> {
        let mut env = TypeEnv::new();
        for i in 0..self.len {
            env.insert(self.entries[i].name, self.entries[i].ty)?;
        }
        Ok(env)
    }

    fn seeds_for_channel(
        &self,
        ch: usize,
        arena: &mut DiffArena<'a>,
    ) -> Result<DiffSeeds<'a>, DiffError> {
        let mut seeds = DiffSeeds::new();
        for i in 0..self.len {
            let e = &self.entries[i];
            let sym = match e.diffs[ch] {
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

fn resolve_target<'a>(func: &IrFn<'a>, respect_to: &'a str) -> Result<DiffTarget<'a>, DiffError> {
    if let Some((base, comp_str)) = respect_to.split_once('.') {
        let param = func
            .params
            .iter()
            .find(|p| p.name == base)
            .ok_or(DiffError::UnknownParam)?;
        let n = vec_len(param.ty).ok_or(DiffError::NonDifferentiableParam)?;
        if comp_str.len() != 1 {
            return Err(DiffError::UnknownParam);
        }
        let comp = comp_index(comp_str.as_bytes()[0]).ok_or(DiffError::UnknownParam)? as u8;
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
            Ok(DiffTarget::VecGrad(param.name, param.ty, n as usize))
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
        let mut diffs = [VarDiff::Zero; 4];
        match target {
            DiffTarget::ScalarParam(pname) if p.name == pname => {
                diffs[0] = VarDiff::ConstF32(1.0);
            }
            DiffTarget::VecComp(pname, vty, comp) if p.name == pname => {
                diffs[0] = VarDiff::UnitBasis { ty: vty, comp };
            }
            DiffTarget::VecGrad(pname, vty, n) if p.name == pname => {
                for ch in 0..n {
                    diffs[ch] = VarDiff::UnitBasis { ty: vty, comp: ch as u8 };
                }
            }
            _ => {}
        }
        scope.set(p.name, p.ty, diffs)?;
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
            diffs[0] = VarDiff::TangentVar { channel: None };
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

#[allow(clippy::too_many_arguments)]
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
    let channels = scope.channels;
    for (stmt_idx, stmt) in stmts.iter().enumerate() {
        let is_last = is_top_level && stmt_idx + 1 == stmts.len();
        arena.clear();
        let env = scope.to_type_env()?;

        match stmt {
            IrStmt::Let { name, ty, mutable, init } => {
                let primal_id = arena.lower_expr(init, &env)?;
                let var_ty = ty.unwrap_or_else(|| arena.ty(primal_id));

                // Emit primal binding.
                write_indent(out, depth)?;
                write_primal_decl(lang, out, var_ty, name, *mutable)?;
                out.write_str(" = ")?;
                arena.emit_expr(lang, primal_id, out)?;
                writeln!(out, ";")?;

                // Differentiate initializer across active channels.
                let mut diffs = [VarDiff::Zero; 4];
                if is_diff_ty(var_ty) {
                    for ch in 0..channels {
                        arena.clear();
                        let seeds = scope.seeds_for_channel(ch, arena)?;
                        let (_, d_id) = arena.differentiate_expr(init, &env, &seeds)?;
                        let ch_tag = if channels > 1 { Some(ch as u8) } else { None };

                        if *mutable {
                            // Always materialize mutable tangent variable so later `if`/loop
                            // assignments can mutate it safely.
                            write_indent(out, depth)?;
                            write_tangent_decl(lang, out, var_ty, name, ch_tag, true)?;
                            out.write_str(" = ")?;
                            arena.emit_expr(lang, d_id, out)?;
                            writeln!(out, ";")?;
                            diffs[ch] = VarDiff::TangentVar { channel: ch_tag };
                        } else if arena.is_zero(d_id) {
                            diffs[ch] = VarDiff::Zero;
                        } else if let Some(c) = arena.as_lit_f32(d_id) {
                            diffs[ch] = VarDiff::ConstF32(c);
                        } else if let Some((bty, comp)) = arena.as_unit_basis(d_id) {
                            diffs[ch] = VarDiff::UnitBasis { ty: bty, comp };
                        } else {
                            write_indent(out, depth)?;
                            write_tangent_decl(lang, out, var_ty, name, ch_tag, false)?;
                            out.write_str(" = ")?;
                            arena.emit_expr(lang, d_id, out)?;
                            writeln!(out, ";")?;
                            diffs[ch] = VarDiff::TangentVar { channel: ch_tag };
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
                        if let Some(entry) = target_entry
                            && is_diff_ty(entry.ty)
                        {
                            for ch in 0..channels {
                                if let VarDiff::TangentVar { channel } = entry.diffs[ch] {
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
                        if let Some(entry) = target_entry
                            && is_diff_ty(entry.ty)
                        {
                            for ch in 0..channels {
                                if let VarDiff::TangentVar { channel } = entry.diffs[ch] {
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
                    _ => return Err(DiffError::UnsupportedExpr("complex assign target")),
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
            IrStmt::WorkgroupBarrier => {
                write_indent(out, depth)?;
                match lang {
                    DiffLang::Msl => writeln!(out, "threadgroup_barrier(mem_flags::mem_threadgroup);")?,
                    DiffLang::Wgsl => writeln!(out, "workgroupBarrier();")?,
                }
            }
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

#[allow(clippy::too_many_arguments)]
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
    primals: [(&'a str, EvalVal); 64],
    primal_len: usize,
    tangents: [(&'a str, Option<u8>, EvalVal); 128],
    tangent_len: usize,
}

impl<'a> EvalFrame<'a> {
    const fn new() -> Self {
        Self {
            primals: [("", EvalVal::F32(0.0)); 64],
            primal_len: 0,
            tangents: [("", None, EvalVal::F32(0.0)); 128],
            tangent_len: 0,
        }
    }

    fn set_primal(&mut self, name: &'a str, val: EvalVal) -> Result<(), DiffError> {
        for i in 0..self.primal_len {
            if self.primals[i].0 == name {
                self.primals[i].1 = val;
                return Ok(());
            }
        }
        if self.primal_len >= self.primals.len() {
            return Err(DiffError::ScopeFull);
        }
        self.primals[self.primal_len] = (name, val);
        self.primal_len += 1;
        Ok(())
    }

    fn set_tangent(&mut self, name: &'a str, ch: Option<u8>, val: EvalVal) -> Result<(), DiffError> {
        for i in 0..self.tangent_len {
            if self.tangents[i].0 == name && self.tangents[i].1 == ch {
                self.tangents[i].2 = val;
                return Ok(());
            }
        }
        if self.tangent_len >= self.tangents.len() {
            return Err(DiffError::ScopeFull);
        }
        self.tangents[self.tangent_len] = (name, ch, val);
        self.tangent_len += 1;
        Ok(())
    }

    fn primals_slice(&self) -> &[(&'a str, EvalVal)] {
        &self.primals[..self.primal_len]
    }

    fn tangents_slice(&self) -> &[(&'a str, Option<u8>, EvalVal)] {
        &self.tangents[..self.tangent_len]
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

        let mut diffs = [VarDiff::Zero; 4];
        match target {
            DiffTarget::ScalarParam(pname) if p.name == pname => {
                diffs[0] = VarDiff::ConstF32(1.0);
            }
            DiffTarget::VecComp(pname, vty, comp) if p.name == pname => {
                diffs[0] = VarDiff::UnitBasis { ty: vty, comp };
            }
            DiffTarget::VecGrad(pname, vty, n) if p.name == pname => {
                for ch in 0..n {
                    diffs[ch] = VarDiff::UnitBasis { ty: vty, comp: ch as u8 };
                }
            }
            _ => {}
        }
        scope.set(p.name, p.ty, diffs)?;
    }

    let mut arena = DiffArena::new();
    match eval_stmts(func.body, &mut scope, &mut frame, &mut arena, ret_ty, true)? {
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
) -> Result<Option<EvalVal>, DiffError> {
    let channels = scope.channels;
    for (stmt_idx, stmt) in stmts.iter().enumerate() {
        let is_last = is_top_level && stmt_idx + 1 == stmts.len();
        arena.clear();
        let env = scope.to_type_env()?;

        match stmt {
            IrStmt::Let { name, ty, mutable, init } => {
                let primal_id = arena.lower_expr(init, &env)?;
                let var_ty = ty.unwrap_or_else(|| arena.ty(primal_id));
                let p_val = arena.eval_with_tangents(
                    primal_id,
                    frame.primals_slice(),
                    frame.tangents_slice(),
                )?;

                let mut diffs = [VarDiff::Zero; 4];
                if is_diff_ty(var_ty) {
                    for ch in 0..channels {
                        arena.clear();
                        let seeds = scope.seeds_for_channel(ch, arena)?;
                        let (_, d_id) = arena.differentiate_expr(init, &env, &seeds)?;
                        let ch_tag = if channels > 1 { Some(ch as u8) } else { None };
                        if *mutable {
                            let d_val = arena.eval_with_tangents(
                                d_id,
                                frame.primals_slice(),
                                frame.tangents_slice(),
                            )?;
                            frame.set_tangent(name, ch_tag, d_val)?;
                            diffs[ch] = VarDiff::TangentVar { channel: ch_tag };
                        } else if arena.is_zero(d_id) {
                            diffs[ch] = VarDiff::Zero;
                        } else if let Some(c) = arena.as_lit_f32(d_id) {
                            diffs[ch] = VarDiff::ConstF32(c);
                        } else if let Some((bty, comp)) = arena.as_unit_basis(d_id) {
                            diffs[ch] = VarDiff::UnitBasis { ty: bty, comp };
                        } else {
                            let d_val = arena.eval_with_tangents(
                                d_id,
                                frame.primals_slice(),
                                frame.tangents_slice(),
                            )?;
                            frame.set_tangent(name, ch_tag, d_val)?;
                            diffs[ch] = VarDiff::TangentVar { channel: ch_tag };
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
                    if let Some(e) = entry
                        && is_diff_ty(e.ty)
                    {
                        for ch in 0..channels {
                            if let VarDiff::TangentVar { channel } = e.diffs[ch] {
                                arena.clear();
                                let seeds = scope.seeds_for_channel(ch, arena)?;
                                let (_, d_id) = arena.differentiate_expr(value, &env, &seeds)?;
                                let d_val = arena.eval_with_tangents(
                                    d_id,
                                    frame.primals_slice(),
                                    frame.tangents_slice(),
                                )?;
                                new_tangents[ch] = Some((channel, d_val));
                            }
                        }
                    }
                    arena.clear();
                    let p_id = arena.lower_expr(value, &env)?;
                    let p_val = arena.eval_with_tangents(
                        p_id,
                        frame.primals_slice(),
                        frame.tangents_slice(),
                    )?;
                    for item in new_tangents.into_iter().flatten() {
                        frame.set_tangent(name, item.0, item.1)?;
                    }
                    frame.set_primal(name, p_val)?;
                }
                _ => return Err(DiffError::UnsupportedExpr("eval complex assign")),
            },
            IrStmt::If { cond, then_body, else_body } => {
                let cond_id = arena.lower_expr(cond, &env)?;
                let c_val = arena.eval_with_tangents(
                    cond_id,
                    frame.primals_slice(),
                    frame.tangents_slice(),
                )?;
                let take_then = matches!(c_val, EvalVal::Bool(true));
                let mut branch_scope = *scope;
                let res = if take_then {
                    eval_stmts(then_body, &mut branch_scope, frame, arena, ret_ty, false)?
                } else {
                    eval_stmts(else_body, &mut branch_scope, frame, arena, ret_ty, false)?
                };
                if res.is_some() {
                    return Ok(res);
                }
            }
            IrStmt::Return(Some(expr)) => {
                return Ok(Some(eval_return_deriv(expr, &env, scope, frame, arena, ret_ty)?));
            }
            IrStmt::Expr(expr) if is_last && ret_ty != IrTy::Void => {
                return Ok(Some(eval_return_deriv(expr, &env, scope, frame, arena, ret_ty)?));
            }
            _ => {}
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
        arena.eval_with_tangents(d_id, frame.primals_slice(), frame.tangents_slice())
    } else {
        let mut comps = [0.0_f32; 4];
        for ch in 0..scope.channels {
            arena.clear();
            let seeds = scope.seeds_for_channel(ch, arena)?;
            let (_, d_id) = arena.differentiate_expr(expr, env, &seeds)?;
            let v = arena.eval_with_tangents(d_id, frame.primals_slice(), frame.tangents_slice())?;
            comps[ch] = v.as_f32().ok_or(DiffError::NonDifferentiableReturn)?;
        }
        match ret_ty {
            IrTy::Vec2 => Ok(EvalVal::Vec2(vec2(comps[0], comps[1]))),
            IrTy::Vec3 => Ok(EvalVal::Vec3(vec3(comps[0], comps[1], comps[2]))),
            IrTy::Vec4 => Ok(EvalVal::Vec4(vec4(comps[0], comps[1], comps[2], comps[3]))),
            _ => Err(DiffError::NonDifferentiableReturn),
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
                write_ty(lang, out, *elem)?;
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
                write_ty(lang, out, *elem)?;
                write!(out, ", {n}>")
            }
        },
    }
}

fn write_float_lit(lang: DiffLang, out: &mut dyn Write, v: f32) -> fmt::Result {
    let mut tmp = StackWriter::<64>::new();
    let abs_v = math::abs(v);
    if v != 0.0 && v.is_finite() && (abs_v < 1e-6 || abs_v >= 1e9) {
        write!(&mut tmp, "{v:e}")?;
    } else {
        write!(&mut tmp, "{v}")?;
    }
    let s = tmp.as_str();
    let suffix = match lang {
        DiffLang::Msl => "f",
        DiffLang::Wgsl => "",
    };
    if s.contains('.') || s.contains('e') || s.contains('E') {
        write!(out, "{s}{suffix}")
    } else {
        write!(out, "{s}.0{suffix}")
    }
}

fn msl_builtin_name(name: &str) -> &str {
    match name {
        "lerp" => "mix",
        "frac" => "fract",
        "ln" => "log",
        other => other,
    }
}

fn wgsl_builtin_name(name: &str) -> &str {
    match name {
        "lerp" => "mix",
        "frac" => "fract",
        "rsqrt" => "inverseSqrt",
        "ln" => "log",
        other => other,
    }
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
        (IrUnaryOp::Neg, EvalVal::I32(x)) => Ok(EvalVal::I32(-x)),
        (IrUnaryOp::Not, EvalVal::Bool(b)) => Ok(EvalVal::Bool(!b)),
        _ => Err(DiffError::UnsupportedExpr("eval unary")),
    }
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

        (IrBinOp::And, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x && y)),
        (IrBinOp::Or, EvalVal::Bool(x), EvalVal::Bool(y)) => Ok(EvalVal::Bool(x || y)),
        _ => Err(DiffError::UnsupportedExpr("eval binary")),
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
            _ => Err(DiffError::UnsupportedExpr("field index")),
        }
    };
    let bytes = field.as_bytes();
    match bytes.len() {
        1 => Ok(EvalVal::F32(get(bytes[0])?)),
        2 => Ok(EvalVal::Vec2(vec2(get(bytes[0])?, get(bytes[1])?))),
        3 => Ok(EvalVal::Vec3(vec3(get(bytes[0])?, get(bytes[1])?, get(bytes[2])?))),
        4 => Ok(EvalVal::Vec4(vec4(get(bytes[0])?, get(bytes[1])?, get(bytes[2])?, get(bytes[3])?))),
        _ => Err(DiffError::UnsupportedExpr("swizzle len")),
    }
}

fn eval_construct(ty: IrTy, args: &[EvalVal]) -> Result<EvalVal, DiffError> {
    let mut flat = [0.0_f32; 4];
    let mut n = 0usize;
    for &a in args {
        match a {
            EvalVal::F32(x) if n < 4 => {
                flat[n] = x;
                n += 1;
            }
            EvalVal::Vec2(v) if n + 2 <= 4 => {
                flat[n] = v.x;
                flat[n + 1] = v.y;
                n += 2;
            }
            EvalVal::Vec3(v) if n + 3 <= 4 => {
                flat[n] = v.x;
                flat[n + 1] = v.y;
                flat[n + 2] = v.z;
                n += 3;
            }
            EvalVal::Vec4(v) if n == 0 => {
                flat = [v.x, v.y, v.z, v.w];
                n = 4;
            }
            _ => return Err(DiffError::UnsupportedExpr("eval construct")),
        }
    }
    match ty {
        IrTy::Vec2 => {
            if n == 1 {
                Ok(EvalVal::Vec2(Vec2::splat(flat[0])))
            } else {
                Ok(EvalVal::Vec2(vec2(flat[0], flat[1])))
            }
        }
        IrTy::Vec3 => {
            if n == 1 {
                Ok(EvalVal::Vec3(Vec3::splat(flat[0])))
            } else {
                Ok(EvalVal::Vec3(vec3(flat[0], flat[1], flat[2])))
            }
        }
        IrTy::Vec4 => {
            if n == 1 {
                Ok(EvalVal::Vec4(Vec4::splat(flat[0])))
            } else {
                Ok(EvalVal::Vec4(vec4(flat[0], flat[1], flat[2], flat[3])))
            }
        }
        _ => Err(DiffError::UnsupportedExpr("eval construct ty")),
    }
}

fn eval_cast(ty: IrTy, v: EvalVal) -> Result<EvalVal, DiffError> {
    match (ty, v) {
        (IrTy::F32, EvalVal::F32(x)) => Ok(EvalVal::F32(x)),
        (IrTy::F32, EvalVal::U32(x)) => Ok(EvalVal::F32(math::to_f32(x))),
        (IrTy::F32, EvalVal::I32(x)) => Ok(EvalVal::F32(x as f32)),
        (IrTy::U32, EvalVal::F32(x)) => Ok(EvalVal::U32(math::to_u32(x))),
        _ => Err(DiffError::UnsupportedExpr("eval cast")),
    }
}

fn eval_select(cond: EvalVal, then_val: EvalVal, else_val: EvalVal) -> Result<EvalVal, DiffError> {
    match (cond, then_val, else_val) {
        (EvalVal::Bool(c), t, f) => Ok(if c { t } else { f }),
        (EvalVal::BoolVec2(c), EvalVal::Vec2(t), EvalVal::Vec2(f)) => {
            Ok(EvalVal::Vec2(vec2(if c[0] { t.x } else { f.x }, if c[1] { t.y } else { f.y })))
        }
        (EvalVal::BoolVec3(c), EvalVal::Vec3(t), EvalVal::Vec3(f)) => Ok(EvalVal::Vec3(vec3(
            if c[0] { t.x } else { f.x },
            if c[1] { t.y } else { f.y },
            if c[2] { t.z } else { f.z },
        ))),
        (EvalVal::BoolVec4(c), EvalVal::Vec4(t), EvalVal::Vec4(f)) => Ok(EvalVal::Vec4(vec4(
            if c[0] { t.x } else { f.x },
            if c[1] { t.y } else { f.y },
            if c[2] { t.z } else { f.z },
            if c[3] { t.w } else { f.w },
        ))),
        _ => Err(DiffError::UnsupportedExpr("eval select")),
    }
}

fn map_unary_f32(v: EvalVal, f: fn(f32) -> f32) -> Result<EvalVal, DiffError> {
    match v {
        EvalVal::F32(x) => Ok(EvalVal::F32(f(x))),
        EvalVal::Vec2(u) => Ok(EvalVal::Vec2(vec2(f(u.x), f(u.y)))),
        EvalVal::Vec3(u) => Ok(EvalVal::Vec3(vec3(f(u.x), f(u.y), f(u.z)))),
        EvalVal::Vec4(u) => Ok(EvalVal::Vec4(vec4(f(u.x), f(u.y), f(u.z), f(u.w)))),
        _ => Err(DiffError::UnsupportedExpr("eval unary fn")),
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
        _ => Err(DiffError::UnsupportedExpr("eval binary fn")),
    }
}

fn eval_call(name: &str, args: &[EvalVal]) -> Result<EvalVal, DiffError> {
    match (name, args.len()) {
        ("sin", 1) => map_unary_f32(args[0], math::sin),
        ("cos", 1) => map_unary_f32(args[0], math::cos),
        ("tan", 1) => map_unary_f32(args[0], math::tan),
        ("exp", 1) => map_unary_f32(args[0], math::exp),
        ("exp2", 1) => map_unary_f32(args[0], math::exp2),
        ("log" | "ln", 1) => map_unary_f32(args[0], math::ln),
        ("log2", 1) => map_unary_f32(args[0], math::log2),
        ("sqrt", 1) => map_unary_f32(args[0], math::sqrt),
        ("rsqrt", 1) => map_unary_f32(args[0], math::rsqrt),
        ("abs", 1) => map_unary_f32(args[0], math::abs),
        ("sign", 1) => map_unary_f32(args[0], math::sign),
        ("floor", 1) => map_unary_f32(args[0], math::floor),
        ("ceil", 1) => map_unary_f32(args[0], math::ceil),
        ("round", 1) => map_unary_f32(args[0], math::round),
        ("trunc", 1) => map_unary_f32(args[0], math::trunc),
        ("fract" | "frac", 1) => map_unary_f32(args[0], math::fract),
        ("saturate", 1) => map_unary_f32(args[0], math::saturate),
        ("pow", 2) => map_binary_f32(args[0], args[1], math::pow),
        ("max", 2) => map_binary_f32(args[0], args[1], f32::max),
        ("min", 2) => map_binary_f32(args[0], args[1], f32::min),
        ("clamp", 3) => {
            let hi_clamped = map_binary_f32(args[0], args[2], f32::min)?;
            map_binary_f32(hi_clamped, args[1], f32::max)
        }
        ("mix" | "lerp", 3) => {
            let diff = eval_binary(IrBinOp::Sub, args[1], args[0])?;
            let scaled = eval_binary(IrBinOp::Mul, diff, args[2])?;
            eval_binary(IrBinOp::Add, args[0], scaled)
        }
        ("fma", 3) => {
            let prod = eval_binary(IrBinOp::Mul, args[0], args[1])?;
            eval_binary(IrBinOp::Add, prod, args[2])
        }
        ("smoothstep", 3) => match (args[0], args[1], args[2]) {
            (EvalVal::F32(e0), EvalVal::F32(e1), EvalVal::F32(x)) => {
                Ok(EvalVal::F32(math::smoothstep(e0, e1, x)))
            }
            _ => Err(DiffError::UnsupportedExpr("eval smoothstep")),
        },
        ("dot", 2) => match (args[0], args[1]) {
            (EvalVal::Vec2(a), EvalVal::Vec2(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            (EvalVal::Vec4(a), EvalVal::Vec4(b)) => Ok(EvalVal::F32(math::dot(a, b))),
            _ => Err(DiffError::UnsupportedExpr("eval dot")),
        },
        ("length", 1) => match args[0] {
            EvalVal::Vec2(v) => Ok(EvalVal::F32(math::length(v))),
            EvalVal::Vec3(v) => Ok(EvalVal::F32(math::length(v))),
            EvalVal::Vec4(v) => Ok(EvalVal::F32(math::length(v))),
            _ => Err(DiffError::UnsupportedExpr("eval length")),
        },
        ("distance", 2) => match (args[0], args[1]) {
            (EvalVal::Vec2(a), EvalVal::Vec2(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            (EvalVal::Vec4(a), EvalVal::Vec4(b)) => Ok(EvalVal::F32(math::distance(a, b))),
            _ => Err(DiffError::UnsupportedExpr("eval distance")),
        },
        ("normalize", 1) => match args[0] {
            EvalVal::Vec2(v) => Ok(EvalVal::Vec2(math::normalize(v))),
            EvalVal::Vec3(v) => Ok(EvalVal::Vec3(math::normalize(v))),
            EvalVal::Vec4(v) => Ok(EvalVal::Vec4(math::normalize(v))),
            _ => Err(DiffError::UnsupportedExpr("eval normalize")),
        },
        ("cross", 2) => match (args[0], args[1]) {
            (EvalVal::Vec3(a), EvalVal::Vec3(b)) => Ok(EvalVal::Vec3(math::cross(a, b))),
            _ => Err(DiffError::UnsupportedExpr("eval cross")),
        },
        ("reflect", 2) => match (args[0], args[1]) {
            (EvalVal::Vec2(i), EvalVal::Vec2(n)) => Ok(EvalVal::Vec2(math::reflect(i, n))),
            (EvalVal::Vec3(i), EvalVal::Vec3(n)) => Ok(EvalVal::Vec3(math::reflect(i, n))),
            (EvalVal::Vec4(i), EvalVal::Vec4(n)) => Ok(EvalVal::Vec4(math::reflect(i, n))),
            _ => Err(DiffError::UnsupportedExpr("eval reflect")),
        },
        _ => Err(DiffError::unsupported_call(name)),
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
#[allow(dead_code)]
mod tests {
    use super::*;
    use crate::prelude::*;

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

    #[allow(unused_assignments)]
    #[gpu::helper]
    fn piecewise_branch(x: f32) -> f32 {
        let mut y: f32 = 0.0;
        if x > 0.0 {
            y = x * x + 1.0;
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
    fn poly_trig_msl_wgsl_emission_and_cpu_oracle() {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&poly_trig::IR, "x", &mut msl).expect("MSL poly_trig grad");
        let msl_s = msl.as_str();
        assert!(msl_s.contains("float d_poly_trig_d_x(float x)"), "bad MSL signature:\n{msl_s}");
        assert!(msl_s.contains("cos("), "missing cos in derivative:\n{msl_s}");
        assert!(msl_s.contains("sin("), "missing sin in derivative:\n{msl_s}");
        assert!(!msl_s.contains("0.0f *"), "dead 0.0f * left in MSL:\n{msl_s}");
        assert!(!msl_s.contains("1.0f *"), "dead 1.0f * left in MSL:\n{msl_s}");
        assert!(!msl_s.contains("+ 0.0f"), "dead + 0.0f left in MSL:\n{msl_s}");

        let mut wgsl = StackWriter::<4096>::new();
        emit_wgsl_symbolic_grad(&poly_trig::IR, "x", &mut wgsl).expect("WGSL poly_trig grad");
        let wgsl_s = wgsl.as_str();
        assert!(
            wgsl_s.contains("fn d_poly_trig_d_x(x: f32) -> f32"),
            "bad WGSL signature:\n{wgsl_s}"
        );

        let h = 1e-3_f32;
        for &x in &[-1.25_f32, -0.3, 0.0, 0.75, 1.9] {
            let sym = eval_symbolic_grad_fn(&poly_trig::IR, "x", &[("x", EvalVal::F32(x))])
                .expect("eval poly_trig grad")
                .as_f32()
                .unwrap();
            let exact = 3.0 * x * x + 2.0 * cos(2.0 * x) + sin(x);
            let fd = (poly_trig(x + h) - poly_trig(x - h)) / (2.0 * h);
            assert!((sym - exact).abs() < 1e-5, "at x={x}: sym={sym} exact={exact}");
            assert!((sym - fd).abs() < 1e-3, "at x={x}: sym={sym} fd={fd}");
        }
    }

    #[test]
    fn fresnel_schlick_symbolic_grad_and_jvp_match_fd() {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_diff_helper(&fresnel_schlick::IR, "cos_t", Some("d_fresnel_d_cos_t"), &mut msl)
            .expect("MSL fresnel grad");
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 d_fresnel_d_cos_t(float cos_t, float3 f0)"),
            "unexpected Fresnel MSL:\n{msl_s}"
        );
        assert!(!msl_s.contains("0.0f *"), "unfolded zero multiply:\n{msl_s}");
        assert!(!msl_s.contains("+ 0.0f"), "unfolded zero add:\n{msl_s}");

        let mut jvp = StackWriter::<4096>::new();
        emit_msl_symbolic_jvp(&fresnel_schlick::IR, &mut jvp).expect("MSL fresnel JVP");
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
            )
            .expect("eval fresnel grad")
            .as_vec3()
            .unwrap();
            let fd = (fresnel_schlick(cos_t + h, f0) - fresnel_schlick(cos_t - h, f0)) / (2.0 * h);
            let err = vec3_err(sym, fd);
            assert!(err < 1e-3, "Fresnel mismatch at cos_t={cos_t}: sym={sym:?} fd={fd:?}");
        }
    }

    #[test]
    fn beer_lambert_scalar_and_component_grad_match_fd() {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&beer_lambert::IR, "dist", &mut msl).expect("MSL beer_lambert grad");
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
        emit_wgsl_symbolic_grad(&beer_lambert::IR, "dist", &mut wgsl)
            .expect("WGSL beer_lambert grad");
        assert!(wgsl.as_str().contains("fn d_beer_lambert_d_dist(tint: vec3<f32>, dist: f32) -> vec3<f32>"));

        let tint = vec3(0.25, 0.72, 0.90);
        let dist = 1.35_f32;
        let h = 1e-3_f32;

        let sym_d = eval_symbolic_grad_fn(
            &beer_lambert::IR,
            "dist",
            &[("tint", EvalVal::Vec3(tint)), ("dist", EvalVal::F32(dist))],
        )
        .expect("eval beer_lambert d/ddist")
        .as_vec3()
        .unwrap();
        let fd_d = (beer_lambert(tint, dist + h) - beer_lambert(tint, dist - h)) / (2.0 * h);
        assert!(vec3_err(sym_d, fd_d) < 1e-4, "Beer-Lambert d/ddist: {sym_d:?} vs {fd_d:?}");

        // Component derivative `d/dtint.x`.
        let sym_tx = eval_symbolic_grad_fn(
            &beer_lambert::IR,
            "tint.x",
            &[("tint", EvalVal::Vec3(tint)), ("dist", EvalVal::F32(dist))],
        )
        .expect("eval beer_lambert d/dtint.x")
        .as_vec3()
        .unwrap();
        let fd_tx = (beer_lambert(vec3(tint.x + h, tint.y, tint.z), dist)
            - beer_lambert(vec3(tint.x - h, tint.y, tint.z), dist))
            / (2.0 * h);
        assert!(vec3_err(sym_tx, fd_tx) < 1e-4, "Beer-Lambert d/dtint.x: {sym_tx:?} vs {fd_tx:?}");
        assert_eq!(sym_tx.y, 0.0);
        assert_eq!(sym_tx.z, 0.0);
    }

    #[test]
    fn ggx_spec_emits_clean_msl_and_ndf_geom_grad_matches_fd() {
        // `ggx_spec` calls `fresnel_schlick(vdh, f0)` whose arguments don't depend on `rough`,
        // so symbolic differentiation w.r.t. `rough` eliminates `d_h`, `d_ndh`, `d_f` cleanly!
        let mut msl = StackWriter::<8192>::new();
        emit_msl_diff_helper(&ggx_spec::IR, "rough", Some("d_ggx_d_rough"), &mut msl)
            .expect("MSL ggx_spec grad");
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

        let sym = eval_symbolic_grad_fn(
            &ggx_ndf_geom::IR,
            "rough",
            &[
                ("n", EvalVal::Vec3(n)),
                ("v", EvalVal::Vec3(v)),
                ("l", EvalVal::Vec3(l)),
                ("rough", EvalVal::F32(rough)),
            ],
        )
        .expect("eval ggx_ndf_geom grad")
        .as_f32()
        .unwrap();
        let fd = (ggx_ndf_geom(n, v, l, rough + h) - ggx_ndf_geom(n, v, l, rough - h)) / (2.0 * h);
        assert!((sym - fd).abs() < 2e-3, "GGX d/drough mismatch: sym={sym} fd={fd}");
    }

    #[test]
    fn sdf_vec3_analytic_surface_normals_match_fd_and_eikonal() {
        // 1. Torus SDF analytic gradient `grad_torus_sdf_p(float3 p, float2 t) -> float3`.
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&torus_sdf::IR, "p", &mut msl).expect("MSL torus grad");
        let msl_s = msl.as_str();
        assert!(
            msl_s.contains("float3 grad_torus_sdf_p(float3 p, float2 t)"),
            "unexpected torus grad MSL:\n{msl_s}"
        );
        // `q_x` does not depend on `p.y`, so `dy_q_x` must be completely eliminated!
        assert!(!msl_s.contains("dy_q_x"), "dead dy_q_x emitted:\n{msl_s}");

        let mut wgsl = StackWriter::<4096>::new();
        emit_wgsl_symbolic_grad(&torus_sdf::IR, "p", &mut wgsl).expect("WGSL torus grad");
        assert!(wgsl.as_str().contains("fn grad_torus_sdf_p(p: vec3<f32>, t: vec2<f32>) -> vec3<f32>"));

        let t = vec2(1.5, 0.45);
        let p = vec3(1.2, 0.35, 0.9);
        let h = 1e-3_f32;
        let grad_p = eval_symbolic_grad_fn(
            &torus_sdf::IR,
            "p",
            &[("p", EvalVal::Vec3(p)), ("t", EvalVal::Vec2(t))],
        )
        .expect("eval torus grad")
        .as_vec3()
        .unwrap();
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
        let grad_sp = eval_symbolic_grad_fn(
            &sphere_sdf::IR,
            "p",
            &[("p", EvalVal::Vec3(sp)), ("r", EvalVal::F32(1.0))],
        )
        .expect("eval sphere grad")
        .as_vec3()
        .unwrap();
        assert!(vec3_err(grad_sp, normalize(sp)) < 1e-5);
    }

    #[test]
    fn mutable_and_if_else_branching_symbolic_grad_matches_fd() {
        let mut msl = StackWriter::<4096>::new();
        emit_msl_symbolic_grad(&piecewise_branch::IR, "x", &mut msl).expect("MSL piecewise grad");
        let msl_s = msl.as_str();
        assert!(msl_s.contains("float d_y = 0.0f;"), "missing mutable d_y:\n{msl_s}");
        assert!(msl_s.contains("if ((x > 0.0f))"), "missing if branch:\n{msl_s}");

        let h = 1e-3_f32;
        for &x in &[-1.3_f32, -0.4, 0.65, 1.8] {
            let sym = eval_symbolic_grad_fn(&piecewise_branch::IR, "x", &[("x", EvalVal::F32(x))])
                .expect("eval piecewise grad")
                .as_f32()
                .unwrap();
            let fd = (piecewise_branch(x + h) - piecewise_branch(x - h)) / (2.0 * h);
            assert!((sym - fd).abs() < 2e-3, "piecewise mismatch at x={x}: sym={sym} fd={fd}");
        }
    }

    #[test]
    fn diff_arena_algebraic_simplification_and_builtins() {
        let mut arena = DiffArena::new();
        let x = arena.var("x", IrTy::F32).unwrap();
        let z = arena.lit_f32(0.0).unwrap();
        let o = arena.lit_f32(1.0).unwrap();

        let z_mul_x = arena.mul(z, x).unwrap();
        assert!(arena.is_zero(z_mul_x));
        let o_mul_x = arena.mul(o, x).unwrap();
        assert_eq!(o_mul_x, x);
        let x_add_z = arena.add(x, z).unwrap();
        assert_eq!(x_add_z, x);
        let x_sub_x = arena.sub(x, x).unwrap();
        assert!(arena.is_zero(x_sub_x));
        assert!(arena.simplifications() >= 4);

        // Verify `pow`, `sqrt`, `abs`, `mix`, `normalize`, `reflect` via `differentiate_expr`.
        let mut env = TypeEnv::new();
        env.insert("x", IrTy::F32).unwrap();
        env.insert("v", IrTy::Vec3).unwrap();
        env.insert("n", IrTy::Vec3).unwrap();

        let dx = arena.lit_f32(1.0).unwrap();
        let dv = arena.unit_basis(IrTy::Vec3, 0).unwrap();
        let mut seeds = DiffSeeds::new();
        seeds.insert("x", dx).unwrap();
        seeds.insert("v", dv).unwrap();

        // `d/dx sqrt(pow(x, 3.0) + 1.0)`
        let ex_x = IrExpr::Var("x");
        let ex_3 = IrExpr::LitF32(3.0);
        let ex_1 = IrExpr::LitF32(1.0);
        let pow_args = [ex_x, ex_3];
        let ex_pow = IrExpr::Call("pow", &pow_args);
        let ex_sum = IrExpr::Binary(IrBinOp::Add, &ex_pow, &ex_1);
        let sqrt_args = [ex_sum];
        let ex_sqrt = IrExpr::Call("sqrt", &sqrt_args);

        let (_, d_sqrt) = arena.differentiate_expr(&ex_sqrt, &env, &seeds).unwrap();
        let xv = 1.7_f32;
        let sym_val = arena.eval(d_sqrt, &[("x", EvalVal::F32(xv))]).unwrap().as_f32().unwrap();
        let exact = (3.0 * xv * xv) / (2.0 * sqrt(pow(xv, 3.0) + 1.0));
        assert!((sym_val - exact).abs() < 1e-5, "sym={sym_val} exact={exact}");

        // `d/dv.x reflect(v, normalize(n))`
        let ex_v = IrExpr::Var("v");
        let ex_n = IrExpr::Var("n");
        let norm_args = [ex_n];
        let ex_nn = IrExpr::Call("normalize", &norm_args);
        let refl_args = [ex_v, ex_nn];
        let ex_refl = IrExpr::Call("reflect", &refl_args);
        let (_, d_refl) = arena.differentiate_expr(&ex_refl, &env, &seeds).unwrap();
        let vv = vec3(0.4, -0.7, 0.5);
        let nv = vec3(0.2, 0.9, -0.3);
        let sym_r = arena
            .eval(d_refl, &[("v", EvalVal::Vec3(vv)), ("n", EvalVal::Vec3(nv))])
            .unwrap()
            .as_vec3()
            .unwrap();
        let h = 1e-3_f32;
        let fd_r = (reflect(vec3(vv.x + h, vv.y, vv.z), normalize(nv))
            - reflect(vec3(vv.x - h, vv.y, vv.z), normalize(nv)))
            / (2.0 * h);
        assert!(vec3_err(sym_r, fd_r) < 1e-3, "reflect deriv: {sym_r:?} vs {fd_r:?}");
    }
}
