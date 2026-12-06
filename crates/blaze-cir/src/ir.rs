//! Structured Compute IR (`blaze-cir`): graph nodes, index spaces, shapes, scalar types,
//! algebraic reduction monoids, numeric contracts, verification, and static cost estimation.

use core::alloc::Allocator;
use core::fmt;
use core::ops::{BitAnd, BitOr};

use blaze_ids::{ContentId, Hasher};
use blaze_own::{AVec, Alloc, BrandedAlloc, DropWith, UnmanagedVec};

/// Structured iteration domain for elementwise and sparse/ragged compute operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IndexSpace {
    /// Contiguous 1D..ND dense iteration space of `len` logical elements.
    Dense { len: u32 },
    /// Variable-length row iteration space (e.g. ragged token batches / varlen attention).
    Ragged { rows: u32, max_row_len: u32 },
    /// Compressed sparse iteration space (CSR/CSC) with `rows` rows and `nnz` non-zeros.
    Sparse { rows: u32, nnz: u32 },
}

impl IndexSpace {
    /// Upper bound on logical elements visited by this index space.
    #[inline]
    pub const fn elem_bound(self) -> u64 {
        match self {
            Self::Dense { len } => len as u64,
            Self::Ragged { rows, max_row_len } => (rows as u64) * (max_row_len as u64),
            Self::Sparse { nnz, .. } => nnz as u64,
        }
    }

    /// Lossless bridge from legacy [`IndexSpace`] into Finch's 8-Looplet algebra ([`LoopletNode`]).
    ///
    /// - `Dense { len }` -> contiguous unit-stride [`LoopletKind::Lookup`] over `[0, len)`.
    /// - `Ragged { rows, max_row_len }` -> sequential [`LoopletKind::Stepper`] with row-stride hint.
    /// - `Sparse { rows, nnz }` -> galloping [`LoopletKind::Jumper`] with average gap stride hint.
    #[inline]
    pub const fn to_looplet(self) -> LoopletNode {
        match self {
            Self::Dense { len } => LoopletNode {
                lo: 0,
                hi: len,
                kind: LoopletKind::Lookup { buf_slot: 0, stride: 1, offset: 0 },
            },
            Self::Ragged { rows, max_row_len } => {
                let bound = rows.saturating_mul(max_row_len);
                let stride_hint = if max_row_len == 0 { 1 } else { max_row_len };
                LoopletNode {
                    lo: 0,
                    hi: bound,
                    kind: LoopletKind::Stepper {
                        idx_slot: 1,
                        val_slot: 0,
                        pos: 0,
                        nnz: bound,
                        stride_hint,
                    },
                }
            }
            Self::Sparse { rows, nnz } => {
                let stride_hint = if nnz == 0 {
                    if rows == 0 { 1 } else { rows }
                } else {
                    let q = rows / nnz;
                    if q == 0 { 1 } else { q }
                };
                LoopletNode {
                    lo: 0,
                    hi: rows,
                    kind: LoopletKind::Jumper {
                        idx_slot: 1,
                        val_slot: 0,
                        pos: 0,
                        nnz,
                        stride_hint,
                    },
                }
            }
        }
    }

    /// Materializes a standalone [`LoopletProgram`] for this [`IndexSpace`] bound to `val_slot`
    /// and (for ragged/sparse spaces) coordinate index slot `idx_slot`.
    pub fn to_looplet_program<'id, A: Allocator>(
        self,
        val_slot: u16,
        idx_slot: u16,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletProgram<'id> {
        let mut prog = LoopletProgram::new();
        let mut node = self.to_looplet();
        match &mut node.kind {
            LoopletKind::Lookup { buf_slot, .. } => *buf_slot = val_slot,
            LoopletKind::Stepper { idx_slot: i, val_slot: v, .. }
            | LoopletKind::Jumper { idx_slot: i, val_slot: v, .. } => {
                *i = idx_slot;
                *v = val_slot;
            }
            _ => {}
        }
        let root = prog.push(node, alloc);
        prog.set_root(root);
        prog
    }

    #[inline]
    fn hash_into(self, h: &mut Hasher) {
        match self {
            Self::Dense { len } => {
                h.update(&[0]).update(&len.to_le_bytes());
            }
            Self::Ragged { rows, max_row_len } => {
                h.update(&[1]).update(&rows.to_le_bytes()).update(&max_row_len.to_le_bytes());
            }
            Self::Sparse { rows, nnz } => {
                h.update(&[2]).update(&rows.to_le_bytes()).update(&nnz.to_le_bytes());
            }
        }
    }
}

/// Static tensor shape of rank 0..=4.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shape {
    pub dims: [u32; 4],
    pub rank: u8,
}

impl Shape {
    /// Rank-0 scalar shape (`elem_count() == 1`).
    #[inline]
    pub const fn scalar() -> Self {
        Self { dims: [1, 1, 1, 1], rank: 0 }
    }

    /// Rank-1 vector shape `[d0]`.
    #[inline]
    pub const fn d1(d0: u32) -> Self {
        Self { dims: [d0, 1, 1, 1], rank: 1 }
    }

    /// Rank-2 matrix shape `[d0, d1]`.
    #[inline]
    pub const fn d2(d0: u32, d1: u32) -> Self {
        Self { dims: [d0, d1, 1, 1], rank: 2 }
    }

    /// Rank-3 tensor shape `[d0, d1, d2]`.
    #[inline]
    pub const fn d3(d0: u32, d1: u32, d2: u32) -> Self {
        Self { dims: [d0, d1, d2, 1], rank: 3 }
    }

    /// Rank-4 tensor shape `[d0, d1, d2, d3]`.
    #[inline]
    pub const fn d4(d0: u32, d1: u32, d2: u32, d3: u32) -> Self {
        Self { dims: [d0, d1, d2, d3], rank: 4 }
    }

    /// Total number of elements in this shape (1 for a scalar).
    #[inline]
    pub const fn elem_count(self) -> u64 {
        let rank = if self.rank <= 4 { self.rank as usize } else { 4 };
        let mut total: u64 = 1;
        let mut i = 0;
        while i < rank {
            total = total.saturating_mul(self.dims[i] as u64);
            i += 1;
        }
        total
    }

    /// Extent along `axis`, or `None` if `axis >= self.rank`.
    #[inline]
    pub const fn dim(self, axis: u8) -> Option<u32> {
        if axis < self.rank && axis < 4 {
            Some(self.dims[axis as usize])
        } else {
            None
        }
    }

    /// Returns the shape obtained by reducing away `axis`, or `None` if `axis >= self.rank`.
    #[inline]
    pub const fn reduce_axis(self, axis: u8) -> Option<Self> {
        if axis >= self.rank || self.rank > 4 {
            return None;
        }
        let mut out_dims = [1u32; 4];
        let mut dst = 0usize;
        let mut src = 0usize;
        while src < self.rank as usize {
            if src != axis as usize {
                out_dims[dst] = self.dims[src];
                dst += 1;
            }
            src += 1;
        }
        Some(Self { dims: out_dims, rank: self.rank - 1 })
    }

    #[inline]
    fn hash_into(self, h: &mut Hasher) {
        h.update(&[self.rank]);
        let r = if self.rank <= 4 { self.rank as usize } else { 4 };
        for &d in &self.dims[..r] {
            h.update(&d.to_le_bytes());
        }
    }
}

/// Scalar element type for CIR tensors and accumulators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ScalarTy {
    F16 = 0,
    Bf16 = 1,
    Fp8 = 2,
    F32 = 3,
    F64 = 4,
    I32 = 5,
    U32 = 6,
    Bool = 7,
}

impl ScalarTy {
    /// Storage width in bytes for one scalar element.
    #[inline]
    pub const fn byte_width(self) -> u64 {
        match self {
            Self::Fp8 | Self::Bool => 1,
            Self::F16 | Self::Bf16 => 2,
            Self::F32 | Self::I32 | Self::U32 => 4,
            Self::F64 => 8,
        }
    }

    /// Returns `true` for floating-point scalar types.
    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F16 | Self::Bf16 | Self::Fp8 | Self::F32 | Self::F64)
    }

    /// Returns `true` if `self` is at least IEEE-754 single precision (`f32` or `f64`).
    #[inline]
    pub const fn is_at_least_f32(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }
}

/// Associative reduction monoid operation.
///
/// Discriminants (`0..=3`) match `blaze_ty::numeric_contract::MonoidKind` for zero-cost bridging.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MonoidOp {
    Add = 0,
    Mul = 1,
    Min = 2,
    Max = 3,
}

impl MonoidOp {
    /// Identity element for this monoid in `f32`.
    #[inline]
    pub const fn identity_f32(self) -> f32 {
        match self {
            Self::Add => 0.0,
            Self::Mul => 1.0,
            Self::Min => f32::INFINITY,
            Self::Max => f32::NEG_INFINITY,
        }
    }

    /// Applies the monoid binary operation to two `f32` values deterministically.
    #[inline]
    pub fn combine_f32(self, a: f32, b: f32) -> f32 {
        match self {
            Self::Add => a + b,
            Self::Mul => a * b,
            Self::Min => {
                if a.is_nan() || b.is_nan() {
                    f32::NAN
                } else if a < b {
                    a
                } else {
                    b
                }
            }
            Self::Max => {
                if a.is_nan() || b.is_nan() {
                    f32::NAN
                } else if a > b {
                    a
                } else {
                    b
                }
            }
        }
    }
}

/// Compact hardware capability bitset matching Blaze's compute target contracts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct DeviceCap(pub u32);

impl DeviceCap {
    pub const NONE: Self = Self(0);
    pub const CPU: Self = Self(1 << 0);
    pub const GPU: Self = Self(1 << 1);
    pub const UNIFIED_MEM: Self = Self(1 << 2);
    pub const TENSOR_CORES: Self = Self(1 << 3);
    pub const SHARED_MEM: Self = Self(1 << 4);
    pub const SUBGROUP_SHUFFLE: Self = Self(1 << 5);
    pub const FP8: Self = Self(1 << 6);
    pub const BF16: Self = Self(1 << 7);
    pub const F16: Self = Self(1 << 8);
    pub const F64: Self = Self(1 << 9);

    #[inline]
    pub const fn contains(self, required: Self) -> bool {
        (self.0 & required.0) == required.0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl BitOr for DeviceCap {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl BitAnd for DeviceCap {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

/// First-class numeric contract attached to every CIR compute node.
///
/// Controls whether algebraic rewrites that reorder floating-point reductions (such as online
/// softmax / FlashAttention tiling) are legally permitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NumericPolicy {
    /// Permit floating-point reassociation (`(a + b) + c == a + (b + c)`).
    pub reassociate: bool,
    /// Permit contracting multiply-add chains into single-rounding FMA.
    pub contract_fma: bool,
    /// Maximum tolerated ULP error on fast `exp`/`log` approximations (`0` = correctly rounded).
    pub fast_exp_ulp: u8,
    /// Require bit-identical evaluation order across runs and tile sizes.
    pub deterministic: bool,
    /// Minimum accumulator scalar type for reductions and dot products.
    pub accum: ScalarTy,
}

impl NumericPolicy {
    /// Strict IEEE-754 contract: no reassociation, no FMA contraction, deterministic order.
    pub const STRICT: Self = Self {
        reassociate: false,
        contract_fma: false,
        fast_exp_ulp: 0,
        deterministic: true,
        accum: ScalarTy::F32,
    };

    /// FlashAttention `f32`-accumulation contract: permits tiled online-softmax reassociation,
    /// FMA contraction, and up to 2 ULP fast `exp` error.
    pub const FLASH_F32: Self = Self {
        reassociate: true,
        contract_fma: true,
        fast_exp_ulp: 2,
        deterministic: false,
        accum: ScalarTy::F32,
    };

    /// Returns `true` iff this numeric contract legally permits online-softmax / tiled
    /// FlashAttention fusion (requires reassociation, non-deterministic reduction order, and at
    /// least `f32` accumulation).
    #[inline]
    pub const fn allows_online_fusion(self) -> bool {
        self.reassociate && !self.deterministic && self.accum.is_at_least_f32()
    }

    /// Returns `true` iff this numeric contract permits relaxed-precision matrix multiplication
    /// (e.g. Metal 4.1 Neural Accelerator FP32 matmul with `relaxed_precision = true`).
    #[inline]
    pub const fn allows_relaxed_matmul(self) -> bool {
        self.reassociate && self.contract_fma && self.fast_exp_ulp >= 2
    }

    /// Encodes boolean flags into a compact bitmask whose bit positions match
    /// `blaze_ty::numeric_contract::NumericFlags` (`REASSOCIATE = 1<<0`, `CONTRACT_FMA = 1<<1`,
    /// `DETERMINISTIC = 1<<7`).
    #[inline]
    pub const fn to_flags_bits(self) -> u16 {
        let mut bits = 0u16;
        if self.reassociate {
            bits |= 1 << 0;
        }
        if self.contract_fma {
            bits |= 1 << 1;
        }
        if self.deterministic {
            bits |= 1 << 7;
        }
        bits
    }

    #[inline]
    fn hash_into(self, h: &mut Hasher) {
        h.update(&self.to_flags_bits().to_le_bytes())
            .update(&[self.fast_exp_ulp, self.accum as u8]);
    }
}

/// Dense typed handle to a node inside a [`ComputeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct NodeId(pub u32);

impl NodeId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Elementwise operator executed by [`ComputeOp::Map`] and [`ComputeOp::FusedMapReduce`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ElemOp {
    /// Binary elementwise addition (`a + b`; or `a + a` when fused as self-binary).
    Add,
    /// Binary elementwise subtraction (`a - b`).
    Sub,
    /// Binary elementwise multiplication (`a * b`; or `a * a` when fused as self-binary).
    Mul,
    /// Unary scaling by `f32::from_bits(scale_bits)`.
    Scale(u32),
    /// Unary exponential `exp(x)`.
    Exp,
    /// Unary 2D causal upper-triangular mask (`col > row => -inf`, else `x`).
    NegInfMask,
    /// Unary cast to the enclosing node's `ComputeNode::ty`.
    Cast,
}

impl ElemOp {
    /// Constructs [`ElemOp::Scale`] from an `f32` factor.
    #[inline]
    pub const fn scale(factor: f32) -> Self {
        Self::Scale(factor.to_bits())
    }

    /// Expected operand arity (`1` for unary ops, `2` for binary ops).
    #[inline]
    pub const fn expected_arity(self) -> u8 {
        match self {
            Self::Add | Self::Sub | Self::Mul => 2,
            Self::Scale(_) | Self::Exp | Self::NegInfMask | Self::Cast => 1,
        }
    }

    #[inline]
    fn hash_into(self, h: &mut Hasher) {
        match self {
            Self::Add => {
                h.update(&[0]);
            }
            Self::Sub => {
                h.update(&[1]);
            }
            Self::Mul => {
                h.update(&[2]);
            }
            Self::Scale(bits) => {
                h.update(&[3]).update(&bits.to_le_bytes());
            }
            Self::Exp => {
                h.update(&[4]);
            }
            Self::NegInfMask => {
                h.update(&[5]);
            }
            Self::Cast => {
                h.update(&[6]);
            }
        }
    }
}

/// Boundary condition for 2D structured stencil operations ([`ComputeOp::Stencil2d`] and
/// [`ComputeOp::FusedMapStencil`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum BoundaryMode {
    /// Clamp out-of-bounds indices to the nearest edge cell (`[0, extent - 1]`).
    Clamp = 0,
    /// Periodic wrap-around (`rem_euclid(extent)`), exact for spectral/toroidal domains.
    Wrap = 1,
    /// Zero-derivative half-sample reflection across the domain boundary (`-1 -> 0`, `-2 -> 1`,
    /// `n -> n - 1`), preserving exact symmetric operator adjointness `S^T = S` for all radii.
    Neumann = 2,
}

impl BoundaryMode {
    /// Resolves a signed 1D stencil coordinate `idx` into `[0, extent)` according to `self`.
    #[inline]
    pub const fn resolve_index(self, idx: i32, extent: u32) -> usize {
        let n = extent as i32;
        if n <= 1 {
            return 0;
        }
        match self {
            Self::Clamp => {
                if idx < 0 {
                    0
                } else if idx >= n {
                    (n - 1) as usize
                } else {
                    idx as usize
                }
            }
            Self::Wrap => idx.rem_euclid(n) as usize,
            Self::Neumann => {
                let period = 2 * n;
                let m = idx.rem_euclid(period);
                let reflected = if m < n { m } else { period - 1 - m };
                reflected as usize
            }
        }
    }
}

/// Structured high-level compute operations preserved above flat LIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ComputeOp {
    /// External tensor parameter bound at runtime slot `slot`.
    Input { slot: u16, shape: Shape, ty: ScalarTy },
    /// Elementwise map over a structured [`IndexSpace`].
    Map { inputs: [NodeId; 2], arity: u8, kind: ElemOp, space: IndexSpace },
    /// Dense 2D matrix multiplication `[m, k] x [k, n]` (or `[m, k] x [n, k]^T` when
    /// `transpose_rhs == true`).
    MatMul { lhs: NodeId, rhs: NodeId, m: u32, n: u32, k: u32, transpose_rhs: bool },
    /// Numerically stable softmax along `axis` over `[rows, cols]`.
    Softmax { input: NodeId, axis: u8, rows: u32, cols: u32 },
    /// Algebraic monoid reduction along `axis`.
    Reduce { input: NodeId, op: MonoidOp, axis: u8 },
    /// Fused SRAM-streaming online-softmax FlashAttention node produced ONLY by algebraic
    /// e-graph rewriting when [`NumericPolicy::allows_online_fusion`] holds.
    FusedFlashAttention {
        q: NodeId,
        k: NodeId,
        v: NodeId,
        seq_len: u32,
        head_dim: u32,
        causal: bool,
        tile_k: u32,
        /// IEEE-754 `f32` bits of the pre-softmax attention logit scale.
        scale_bits: u32,
    },
    /// Fused elementwise map streamed directly into an algebraic monoid reduction with zero
    /// intermediate HBM allocation.
    FusedMapReduce { input: NodeId, map_op: ElemOp, reduce_op: MonoidOp, axis: u8 },
    /// Bounded wave-front / worklist expansion kernel (e.g. sparse BFS / BVH traversal).
    Worklist { initial: NodeId, max_waves: u32, capacity: u32 },
    /// Power-of-two 2D complex/real spectral transform over `[height, width]` or
    /// `[height, width, 2]` (`width, height <= 1024`, both powers of two).
    Fft2d { input: NodeId, width: u32, height: u32, inverse: bool },
    /// Symmetric 2D `(2*radius + 1) x (2*radius + 1)` structured stencil (`radius in 1..=4`)
    /// over `[height, width]` with explicit [`BoundaryMode`].
    Stencil2d { input: NodeId, width: u32, height: u32, radius: u8, boundary: BoundaryMode },
    /// Fused elementwise map streamed directly into a halo-cached 2D stencil with zero
    /// intermediate DRAM spill (produced by e-graph rewriting of `Stencil2d(Map(x, op))`).
    FusedMapStencil {
        input: NodeId,
        map_op: ElemOp,
        width: u32,
        height: u32,
        radius: u8,
        boundary: BoundaryMode,
    },
}

impl ComputeOp {
    /// Calls `f` for each distinct `NodeId` operand referenced by this operation.
    #[inline]
    pub fn for_each_input(self, mut f: impl FnMut(NodeId)) {
        match self {
            Self::Input { .. } => {}
            Self::Map { inputs, arity, .. } => {
                if arity >= 1 {
                    f(inputs[0]);
                }
                if arity >= 2 {
                    f(inputs[1]);
                }
            }
            Self::MatMul { lhs, rhs, .. } => {
                f(lhs);
                f(rhs);
            }
            Self::Softmax { input, .. }
            | Self::Reduce { input, .. }
            | Self::FusedMapReduce { input, .. }
            | Self::Fft2d { input, .. }
            | Self::Stencil2d { input, .. }
            | Self::FusedMapStencil { input, .. } => {
                f(input);
            }
            Self::FusedFlashAttention { q, k, v, .. } => {
                f(q);
                f(k);
                f(v);
            }
            Self::Worklist { initial, .. } => {
                f(initial);
            }
        }
    }

    fn hash_into(self, h: &mut Hasher) {
        match self {
            Self::Input { slot, shape, ty } => {
                h.update(&[0]).update(&slot.to_le_bytes());
                shape.hash_into(h);
                h.update(&[ty as u8]);
            }
            Self::Map { inputs, arity, kind, space } => {
                h.update(&[1, arity])
                    .update(&inputs[0].0.to_le_bytes())
                    .update(&inputs[1].0.to_le_bytes());
                kind.hash_into(h);
                space.hash_into(h);
            }
            Self::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                h.update(&[2, u8::from(transpose_rhs)])
                    .update(&lhs.0.to_le_bytes())
                    .update(&rhs.0.to_le_bytes())
                    .update(&m.to_le_bytes())
                    .update(&n.to_le_bytes())
                    .update(&k.to_le_bytes());
            }
            Self::Softmax { input, axis, rows, cols } => {
                h.update(&[3, axis])
                    .update(&input.0.to_le_bytes())
                    .update(&rows.to_le_bytes())
                    .update(&cols.to_le_bytes());
            }
            Self::Reduce { input, op, axis } => {
                h.update(&[4, op as u8, axis]).update(&input.0.to_le_bytes());
            }
            Self::FusedFlashAttention { q, k, v, seq_len, head_dim, causal, tile_k, scale_bits } => {
                h.update(&[5, u8::from(causal)])
                    .update(&q.0.to_le_bytes())
                    .update(&k.0.to_le_bytes())
                    .update(&v.0.to_le_bytes())
                    .update(&seq_len.to_le_bytes())
                    .update(&head_dim.to_le_bytes())
                    .update(&tile_k.to_le_bytes())
                    .update(&scale_bits.to_le_bytes());
            }
            Self::FusedMapReduce { input, map_op, reduce_op, axis } => {
                h.update(&[6, reduce_op as u8, axis]).update(&input.0.to_le_bytes());
                map_op.hash_into(h);
            }
            Self::Worklist { initial, max_waves, capacity } => {
                h.update(&[7])
                    .update(&initial.0.to_le_bytes())
                    .update(&max_waves.to_le_bytes())
                    .update(&capacity.to_le_bytes());
            }
            Self::Fft2d { input, width, height, inverse } => {
                h.update(&[8, u8::from(inverse)])
                    .update(&input.0.to_le_bytes())
                    .update(&width.to_le_bytes())
                    .update(&height.to_le_bytes());
            }
            Self::Stencil2d { input, width, height, radius, boundary } => {
                h.update(&[9, radius, boundary as u8])
                    .update(&input.0.to_le_bytes())
                    .update(&width.to_le_bytes())
                    .update(&height.to_le_bytes());
            }
            Self::FusedMapStencil { input, map_op, width, height, radius, boundary } => {
                h.update(&[10, radius, boundary as u8])
                    .update(&input.0.to_le_bytes())
                    .update(&width.to_le_bytes())
                    .update(&height.to_le_bytes());
                map_op.hash_into(h);
            }
        }
    }
}

/// One node in a [`ComputeGraph`]: operation, result shape, scalar type, and numeric contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComputeNode {
    pub op: ComputeOp,
    pub shape: Shape,
    pub ty: ScalarTy,
    pub policy: NumericPolicy,
}

/// Typed verification error returned by [`ComputeGraph::verify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CirError {
    /// A node or output references an out-of-bounds or non-topological [`NodeId`].
    InvalidNodeRef { consumer: Option<NodeId>, target: NodeId, node_count: u32 },
    /// A live node or graph output references a node marked dead.
    DeadNodeRef { consumer: Option<NodeId>, target: NodeId },
    /// A shape has rank > 4.
    InvalidRank { node: NodeId, rank: u8 },
    /// A node's operand arity does not match its operator.
    InvalidArity { node: NodeId, expected: u8, actual: u8 },
    /// Shape mismatch between producer and consumer.
    ShapeMismatch { node: NodeId, expected: Shape, actual: Shape },
    /// Reduction or softmax axis is out of range for the input rank.
    InvalidAxis { node: NodeId, axis: u8, rank: u8 },
    /// A fused node violates its own [`NumericPolicy`] contract (e.g. `FusedFlashAttention`
    /// under `STRICT` policy).
    PolicyViolation { node: NodeId },
    /// Invalid tiling or worklist bound (`0` tile size, waves, or capacity).
    InvalidBound { node: NodeId },
    /// Graph has no outputs registered.
    EmptyOutputs,
}

impl fmt::Display for CirError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidNodeRef { consumer, target, node_count } => write!(
                f,
                "CIR invalid node ref {target:?} (consumer {consumer:?}, node_count {node_count})"
            ),
            Self::DeadNodeRef { consumer, target } => {
                write!(f, "CIR live consumer {consumer:?} references dead node {target:?}")
            }
            Self::InvalidRank { node, rank } => {
                write!(f, "CIR node {node:?} has invalid rank {rank} (max 4)")
            }
            Self::InvalidArity { node, expected, actual } => {
                write!(f, "CIR node {node:?} expected arity {expected}, got {actual}")
            }
            Self::ShapeMismatch { node, expected, actual } => {
                write!(f, "CIR node {node:?} shape mismatch: expected {expected:?}, got {actual:?}")
            }
            Self::InvalidAxis { node, axis, rank } => {
                write!(f, "CIR node {node:?} axis {axis} out of range for rank {rank}")
            }
            Self::PolicyViolation { node } => {
                write!(f, "CIR node {node:?} violates its NumericPolicy contract")
            }
            Self::InvalidBound { node } => {
                write!(f, "CIR node {node:?} has invalid tile, worklist, FFT, or stencil bound")
            }
            Self::EmptyOutputs => f.write_str("CIR graph has no outputs"),
        }
    }
}

/// Proof token returned by [`ComputeGraph::verify`] witnessing that a graph passed structural,
/// DAG, shape, and numeric-contract verification (`verify-once`, Rule 74).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedGraph {
    node_count: u32,
    live_nodes: u32,
    output_count: u32,
    digest: ContentId,
}

impl VerifiedGraph {
    #[inline]
    pub const fn node_count(&self) -> u32 {
        self.node_count
    }

    #[inline]
    pub const fn live_nodes(&self) -> u32 {
        self.live_nodes
    }

    #[inline]
    pub const fn output_count(&self) -> u32 {
        self.output_count
    }

    /// Canonical BLAKE3 content digest of the verified live graph.
    #[inline]
    pub const fn digest(&self) -> ContentId {
        self.digest
    }
}

/// Structured Compute IR DAG backed by caller-supplied explicit allocators (`AVec`).
#[derive(Debug)]
pub struct ComputeGraph<'a> {
    nodes: AVec<'a, ComputeNode>,
    outputs: AVec<'a, NodeId>,
    dead: AVec<'a, bool>,
    alloc: Alloc<'a>,
}

impl<'a> ComputeGraph<'a> {
    /// Creates an empty [`ComputeGraph`] in `alloc`.
    #[inline]
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            nodes: AVec::new_in(alloc),
            outputs: AVec::new_in(alloc),
            dead: AVec::new_in(alloc),
            alloc,
        }
    }

    /// Allocator handle backing this graph.
    #[inline]
    pub const fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    /// All nodes in topological insertion order (including dead nodes retained for stable IDs).
    #[inline]
    pub fn nodes(&self) -> &[ComputeNode] {
        &self.nodes
    }

    /// Registered graph output node IDs.
    #[inline]
    pub fn outputs(&self) -> &[NodeId] {
        &self.outputs
    }

    /// Per-node dead flags parallel to [`Self::nodes`].
    #[inline]
    pub fn dead_flags(&self) -> &[bool] {
        &self.dead
    }

    /// Returns `true` if `id` is out-of-bounds or marked dead.
    #[inline]
    pub fn is_dead(&self, id: NodeId) -> bool {
        self.dead.get(id.index()).copied().unwrap_or(true)
    }

    /// Fetches a node by [`NodeId`], if in bounds.
    #[inline]
    pub fn node(&self, id: NodeId) -> Option<&ComputeNode> {
        self.nodes.get(id.index())
    }

    /// Number of currently live (non-dead) nodes.
    pub fn live_node_count(&self) -> usize {
        self.dead.iter().filter(|&&d| !d).count()
    }

    /// Appends a raw [`ComputeNode`] and returns its [`NodeId`].
    pub fn push_node(&mut self, node: ComputeNode) -> NodeId {
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.dead.push(false);
        id
    }

    /// Marks `id` as a graph output.
    pub fn add_output(&mut self, id: NodeId) {
        self.outputs.push(id);
    }

    /// Replaces the graph's output list with a single `id`.
    pub fn set_output(&mut self, id: NodeId) {
        self.outputs.clear();
        self.outputs.push(id);
    }

    /// Adds a typed tensor input parameter node.
    pub fn input(&mut self, slot: u16, shape: Shape, ty: ScalarTy, policy: NumericPolicy) -> NodeId {
        self.push_node(ComputeNode {
            op: ComputeOp::Input { slot, shape, ty },
            shape,
            ty,
            policy,
        })
    }

    /// Adds a unary elementwise map over `input`'s dense shape.
    pub fn map_unary(&mut self, input: NodeId, kind: ElemOp, policy: NumericPolicy) -> NodeId {
        let (shape, ty) = self.node_shape_ty(input);
        let space = IndexSpace::Dense { len: shape.elem_count() as u32 };
        self.push_node(ComputeNode {
            op: ComputeOp::Map { inputs: [input, input], arity: 1, kind, space },
            shape,
            ty,
            policy,
        })
    }

    /// Adds a unary scaling node (`input * factor`).
    pub fn scale(&mut self, input: NodeId, factor: f32, policy: NumericPolicy) -> NodeId {
        self.map_unary(input, ElemOp::scale(factor), policy)
    }

    /// Adds a unary exponential node (`exp(input)`).
    pub fn exp(&mut self, input: NodeId, policy: NumericPolicy) -> NodeId {
        self.map_unary(input, ElemOp::Exp, policy)
    }

    /// Adds a 2D causal upper-triangular `-inf` mask node.
    pub fn causal_mask(&mut self, input: NodeId, policy: NumericPolicy) -> NodeId {
        self.map_unary(input, ElemOp::NegInfMask, policy)
    }

    /// Adds a unary scalar cast node converting `input` to `target_ty`.
    pub fn cast(&mut self, input: NodeId, target_ty: ScalarTy, policy: NumericPolicy) -> NodeId {
        let (shape, _) = self.node_shape_ty(input);
        let space = IndexSpace::Dense { len: shape.elem_count() as u32 };
        self.push_node(ComputeNode {
            op: ComputeOp::Map { inputs: [input, input], arity: 1, kind: ElemOp::Cast, space },
            shape,
            ty: target_ty,
            policy,
        })
    }

    /// Adds a binary elementwise map (`Add`, `Sub`, `Mul`) over `lhs` and `rhs`.
    pub fn map_binary(
        &mut self,
        lhs: NodeId,
        rhs: NodeId,
        kind: ElemOp,
        policy: NumericPolicy,
    ) -> NodeId {
        let (shape, ty) = self.node_shape_ty(lhs);
        let space = IndexSpace::Dense { len: shape.elem_count() as u32 };
        self.push_node(ComputeNode {
            op: ComputeOp::Map { inputs: [lhs, rhs], arity: 2, kind, space },
            shape,
            ty,
            policy,
        })
    }

    /// Adds a dense 2D matrix multiplication (`lhs * rhs` or `lhs * rhs^T`).
    pub fn matmul(
        &mut self,
        lhs: NodeId,
        rhs: NodeId,
        transpose_rhs: bool,
        policy: NumericPolicy,
    ) -> NodeId {
        let (lhs_shape, ty) = self.node_shape_ty(lhs);
        let (rhs_shape, _) = self.node_shape_ty(rhs);
        let m = lhs_shape.dims[0];
        let k = lhs_shape.dims[1];
        let n = if transpose_rhs { rhs_shape.dims[0] } else { rhs_shape.dims[1] };
        self.push_node(ComputeNode {
            op: ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs },
            shape: Shape::d2(m, n),
            ty,
            policy,
        })
    }

    /// Adds a numerically stable softmax along `axis`.
    pub fn softmax(&mut self, input: NodeId, axis: u8, policy: NumericPolicy) -> NodeId {
        let (shape, ty) = self.node_shape_ty(input);
        let (rows, cols) = if shape.rank == 2 {
            (shape.dims[0], shape.dims[1])
        } else {
            (1, shape.dims[0])
        };
        self.push_node(ComputeNode {
            op: ComputeOp::Softmax { input, axis, rows, cols },
            shape,
            ty,
            policy,
        })
    }

    /// Adds an algebraic monoid reduction along `axis`.
    pub fn reduce(
        &mut self,
        input: NodeId,
        op: MonoidOp,
        axis: u8,
        policy: NumericPolicy,
    ) -> NodeId {
        let (in_shape, ty) = self.node_shape_ty(input);
        let out_shape = in_shape.reduce_axis(axis).unwrap_or_else(Shape::scalar);
        self.push_node(ComputeNode {
            op: ComputeOp::Reduce { input, op, axis },
            shape: out_shape,
            ty,
            policy,
        })
    }

    /// Adds a bounded worklist expansion node.
    pub fn worklist(
        &mut self,
        initial: NodeId,
        max_waves: u32,
        capacity: u32,
        policy: NumericPolicy,
    ) -> NodeId {
        let (shape, ty) = self.node_shape_ty(initial);
        self.push_node(ComputeNode {
            op: ComputeOp::Worklist { initial, max_waves, capacity },
            shape,
            ty,
            policy,
        })
    }

    /// Adds a power-of-two 2D complex/real FFT or inverse FFT over `[height, width]` or
    /// `[height, width, 2]`.
    pub fn fft2d(&mut self, input: NodeId, inverse: bool, policy: NumericPolicy) -> NodeId {
        let (shape, ty) = self.node_shape_ty(input);
        let height = shape.dims[0];
        let width = shape.dims[1];
        self.push_node(ComputeNode {
            op: ComputeOp::Fft2d { input, width, height, inverse },
            shape,
            ty,
            policy,
        })
    }

    /// Adds a symmetric 2D structured stencil (`radius in 1..=4`) over `[height, width]`.
    pub fn stencil2d(
        &mut self,
        input: NodeId,
        radius: u8,
        boundary: BoundaryMode,
        policy: NumericPolicy,
    ) -> NodeId {
        let (shape, ty) = self.node_shape_ty(input);
        let height = shape.dims[0];
        let width = shape.dims[1];
        self.push_node(ComputeNode {
            op: ComputeOp::Stencil2d { input, width, height, radius, boundary },
            shape,
            ty,
            policy,
        })
    }

    /// Internal mutation helper for e-graph passes replacing a node in-place.
    pub(crate) fn replace_node(&mut self, id: NodeId, node: ComputeNode) {
        self.nodes[id.index()] = node;
    }

    /// Internal mutation helper for dead intermediate elimination.
    pub(crate) fn set_dead(&mut self, id: NodeId, is_dead: bool) {
        self.dead[id.index()] = is_dead;
    }

    #[inline]
    fn node_shape_ty(&self, id: NodeId) -> (Shape, ScalarTy) {
        self.nodes
            .get(id.index())
            .map_or((Shape::scalar(), ScalarTy::F32), |n| (n.shape, n.ty))
    }

    /// Verifies structural invariants, acyclicity, shapes, and numeric contracts once,
    /// returning a [`VerifiedGraph`] proof token.
    pub fn verify(&self) -> Result<VerifiedGraph, CirError> {
        if self.outputs.is_empty() {
            return Err(CirError::EmptyOutputs);
        }
        let node_count = self.nodes.len() as u32;
        let mut live_nodes = 0u32;

        for (idx, node) in self.nodes.iter().enumerate() {
            let id = NodeId(idx as u32);
            if self.dead[idx] {
                continue;
            }
            live_nodes += 1;

            if node.shape.rank > 4 {
                return Err(CirError::InvalidRank { node: id, rank: node.shape.rank });
            }

            let mut ref_err: Option<CirError> = None;
            node.op.for_each_input(|dep| {
                if ref_err.is_some() {
                    return;
                }
                if dep.0 >= id.0 || dep.0 >= node_count {
                    ref_err = Some(CirError::InvalidNodeRef {
                        consumer: Some(id),
                        target: dep,
                        node_count,
                    });
                } else if self.dead[dep.index()] {
                    ref_err = Some(CirError::DeadNodeRef { consumer: Some(id), target: dep });
                }
            });
            if let Some(err) = ref_err {
                return Err(err);
            }

            self.verify_node_semantics(id, node)?;
        }

        for &out in &self.outputs {
            if out.0 >= node_count {
                return Err(CirError::InvalidNodeRef {
                    consumer: None,
                    target: out,
                    node_count,
                });
            }
            if self.dead[out.index()] {
                return Err(CirError::DeadNodeRef { consumer: None, target: out });
            }
        }

        Ok(VerifiedGraph {
            node_count,
            live_nodes,
            output_count: self.outputs.len() as u32,
            digest: self.content_id(),
        })
    }

    fn verify_node_semantics(&self, id: NodeId, node: &ComputeNode) -> Result<(), CirError> {
        match node.op {
            ComputeOp::Input { shape, .. } => {
                if shape != node.shape {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: shape,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::Map { inputs, arity, kind, .. } => {
                let expected = kind.expected_arity();
                if arity != expected {
                    return Err(CirError::InvalidArity { node: id, expected, actual: arity });
                }
                let s0 = self.nodes[inputs[0].index()].shape;
                if s0 != node.shape {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: s0,
                        actual: node.shape,
                    });
                }
                if arity == 2 {
                    let s1 = self.nodes[inputs[1].index()].shape;
                    if s1 != s0 {
                        return Err(CirError::ShapeMismatch {
                            node: id,
                            expected: s0,
                            actual: s1,
                        });
                    }
                }
                if matches!(kind, ElemOp::NegInfMask) && node.shape.rank != 2 {
                    return Err(CirError::InvalidRank { node: id, rank: node.shape.rank });
                }
            }
            ComputeOp::MatMul { lhs, rhs, m, n, k, transpose_rhs } => {
                let ls = self.nodes[lhs.index()].shape;
                let rs = self.nodes[rhs.index()].shape;
                let exp_l = Shape::d2(m, k);
                if ls != exp_l {
                    return Err(CirError::ShapeMismatch { node: id, expected: exp_l, actual: ls });
                }
                let exp_r = if transpose_rhs { Shape::d2(n, k) } else { Shape::d2(k, n) };
                if rs != exp_r {
                    return Err(CirError::ShapeMismatch { node: id, expected: exp_r, actual: rs });
                }
                let exp_o = Shape::d2(m, n);
                if node.shape != exp_o {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: exp_o,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::Softmax { input, axis, rows, cols } => {
                let ins = self.nodes[input.index()].shape;
                if axis >= ins.rank {
                    return Err(CirError::InvalidAxis { node: id, axis, rank: ins.rank });
                }
                let exp = if ins.rank == 2 { Shape::d2(rows, cols) } else { Shape::d1(cols) };
                if ins != exp {
                    return Err(CirError::ShapeMismatch { node: id, expected: exp, actual: ins });
                }
                if node.shape != ins {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: ins,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::Reduce { input, axis, .. }
            | ComputeOp::FusedMapReduce { input, axis, .. } => {
                let ins = self.nodes[input.index()].shape;
                let Some(exp) = ins.reduce_axis(axis) else {
                    return Err(CirError::InvalidAxis { node: id, axis, rank: ins.rank });
                };
                if node.shape != exp {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: exp,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::FusedFlashAttention { q, k, v, seq_len, head_dim, tile_k, .. } => {
                if !node.policy.allows_online_fusion() {
                    return Err(CirError::PolicyViolation { node: id });
                }
                if tile_k == 0 {
                    return Err(CirError::InvalidBound { node: id });
                }
                let exp = Shape::d2(seq_len, head_dim);
                for dep in [q, k, v] {
                    let s = self.nodes[dep.index()].shape;
                    if s != exp {
                        return Err(CirError::ShapeMismatch {
                            node: id,
                            expected: exp,
                            actual: s,
                        });
                    }
                }
                if node.shape != exp {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: exp,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::Worklist { max_waves, capacity, .. } => {
                if max_waves == 0 || capacity == 0 {
                    return Err(CirError::InvalidBound { node: id });
                }
            }
            ComputeOp::Fft2d { input, width, height, .. } => {
                if !width.is_power_of_two()
                    || !height.is_power_of_two()
                    || width > 1024
                    || height > 1024
                {
                    return Err(CirError::InvalidBound { node: id });
                }
                let ins = self.nodes[input.index()].shape;
                let valid_in =
                    ins == Shape::d2(height, width) || ins == Shape::d3(height, width, 2);
                if !valid_in {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: Shape::d2(height, width),
                        actual: ins,
                    });
                }
                if node.shape != ins {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: ins,
                        actual: node.shape,
                    });
                }
            }
            ComputeOp::Stencil2d { input, width, height, radius, .. }
            | ComputeOp::FusedMapStencil { input, width, height, radius, .. } => {
                if radius < 1 || radius > 4 || width == 0 || height == 0 {
                    return Err(CirError::InvalidBound { node: id });
                }
                let ins = self.nodes[input.index()].shape;
                let exp = Shape::d2(height, width);
                if ins != exp {
                    return Err(CirError::ShapeMismatch { node: id, expected: exp, actual: ins });
                }
                if node.shape != exp {
                    return Err(CirError::ShapeMismatch {
                        node: id,
                        expected: exp,
                        actual: node.shape,
                    });
                }
            }
        }
        Ok(())
    }

    /// Computes a deterministic BLAKE3 [`ContentId`] over all live nodes and outputs.
    pub fn content_id(&self) -> ContentId {
        let mut h = Hasher::new("blaze cir graph 1");
        h.update(&(self.nodes.len() as u32).to_le_bytes());
        for (idx, node) in self.nodes.iter().enumerate() {
            if self.dead[idx] {
                h.update(&[0]);
                continue;
            }
            h.update(&[1]);
            node.op.hash_into(&mut h);
            node.shape.hash_into(&mut h);
            h.update(&[node.ty as u8]);
            node.policy.hash_into(&mut h);
        }
        h.update(&(self.outputs.len() as u32).to_le_bytes());
        for &out in &self.outputs {
            h.update(&out.0.to_le_bytes());
        }
        h.finish()
    }

    /// Tensor footprint in bytes for `id`.
    #[inline]
    pub fn tensor_bytes(&self, id: NodeId) -> u64 {
        self.nodes
            .get(id.index())
            .map_or(0, |n| n.shape.elem_count().saturating_mul(n.ty.byte_width()))
    }

    /// Estimated total floating-point / arithmetic operations across all live nodes.
    pub fn estimated_flops(&self) -> u64 {
        let mut total = 0u64;
        for (idx, node) in self.nodes.iter().enumerate() {
            if self.dead[idx] {
                continue;
            }
            total = total.saturating_add(self.node_flops(node));
        }
        total
    }

    /// Estimated total HBM memory traffic (reads + writes in bytes) across all live nodes.
    pub fn estimated_hbm_bytes(&self) -> u64 {
        let mut total = 0u64;
        for (idx, node) in self.nodes.iter().enumerate() {
            if self.dead[idx] {
                continue;
            }
            total = total.saturating_add(self.node_hbm_bytes(node));
        }
        total
    }

    /// Estimated host-to-device + device-to-host I/O boundary bytes (live inputs + outputs).
    pub fn estimated_io_bytes(&self) -> u64 {
        let mut total = 0u64;
        for (idx, node) in self.nodes.iter().enumerate() {
            if !self.dead[idx] && matches!(node.op, ComputeOp::Input { .. }) {
                total = total.saturating_add(self.tensor_bytes(NodeId(idx as u32)));
            }
        }
        for &out in &self.outputs {
            if !self.is_dead(out) {
                total = total.saturating_add(self.tensor_bytes(out));
            }
        }
        total
    }

    /// Estimated `(flops, hbm_bytes)` pair across all live nodes.
    #[inline]
    pub fn estimate_flops_and_bytes(&self) -> (u64, u64) {
        (self.estimated_flops(), self.estimated_hbm_bytes())
    }

    /// Estimated FLOPs for one node.
    pub(crate) fn node_flops(&self, node: &ComputeNode) -> u64 {
        match node.op {
            ComputeOp::Input { .. } => 0,
            ComputeOp::Map { kind, space, .. } => {
                let elems = space.elem_bound().max(node.shape.elem_count());
                let per_elem = match kind {
                    ElemOp::Exp => 8,
                    ElemOp::Add
                    | ElemOp::Sub
                    | ElemOp::Mul
                    | ElemOp::Scale(_)
                    | ElemOp::NegInfMask
                    | ElemOp::Cast => 1,
                };
                elems.saturating_mul(per_elem)
            }
            ComputeOp::MatMul { m, n, k, .. } => {
                2u64.saturating_mul(m as u64).saturating_mul(n as u64).saturating_mul(k as u64)
            }
            ComputeOp::Softmax { rows, cols, .. } => {
                5u64.saturating_mul(rows as u64).saturating_mul(cols as u64)
            }
            ComputeOp::Reduce { input, .. } => {
                self.nodes.get(input.index()).map_or(0, |n| n.shape.elem_count())
            }
            ComputeOp::FusedMapReduce { input, map_op, .. } => {
                let elems = self.nodes.get(input.index()).map_or(0, |n| n.shape.elem_count());
                let per_elem = if matches!(map_op, ElemOp::Exp) { 9 } else { 2 };
                elems.saturating_mul(per_elem)
            }
            ComputeOp::FusedFlashAttention { seq_len, head_dim, .. } => {
                let n = seq_len as u64;
                let d = head_dim as u64;
                let n2 = n.saturating_mul(n);
                // QK^T (2 N^2 D) + online softmax (5 N^2) + PV (2 N^2 D).
                n2.saturating_mul(4u64.saturating_mul(d).saturating_add(5))
            }
            ComputeOp::Worklist { initial, max_waves, .. } => {
                let elems = self.nodes.get(initial.index()).map_or(0, |n| n.shape.elem_count());
                elems.saturating_mul(max_waves as u64)
            }
            ComputeOp::Fft2d { width, height, .. } => {
                // Exact 2D Radix-2 FFT complexity: 5 * N * log2(N) where N = width * height.
                let n = u64::from(width).saturating_mul(u64::from(height));
                let log2_n = u64::from(width.trailing_zeros())
                    .saturating_add(u64::from(height.trailing_zeros()));
                5u64.saturating_mul(n).saturating_mul(log2_n)
            }
            ComputeOp::Stencil2d { width, height, radius, .. } => {
                let elems = u64::from(width).saturating_mul(u64::from(height));
                let diam = u64::from(radius).saturating_mul(2).saturating_add(1);
                let kernel_ops = diam.saturating_mul(diam);
                elems.saturating_mul(kernel_ops)
            }
            ComputeOp::FusedMapStencil { map_op, width, height, radius, .. } => {
                let elems = u64::from(width).saturating_mul(u64::from(height));
                let diam = u64::from(radius).saturating_mul(2).saturating_add(1);
                let kernel_ops = diam.saturating_mul(diam);
                let map_ops = if matches!(map_op, ElemOp::Exp) { 8 } else { 1 };
                elems.saturating_mul(kernel_ops.saturating_add(map_ops))
            }
        }
    }

    /// Estimated HBM traffic (read + write bytes) for one node.
    pub(crate) fn node_hbm_bytes(&self, node: &ComputeNode) -> u64 {
        let out_bytes = node.shape.elem_count().saturating_mul(node.ty.byte_width());
        match node.op {
            ComputeOp::Input { .. } => 0,
            ComputeOp::Map { inputs, arity, .. } => {
                let mut read = 0u64;
                if arity >= 1 {
                    read = read.saturating_add(self.tensor_bytes(inputs[0]));
                }
                if arity >= 2 && inputs[1] != inputs[0] {
                    read = read.saturating_add(self.tensor_bytes(inputs[1]));
                }
                read.saturating_add(out_bytes)
            }
            ComputeOp::MatMul { lhs, rhs, .. } => self
                .tensor_bytes(lhs)
                .saturating_add(self.tensor_bytes(rhs))
                .saturating_add(out_bytes),
            ComputeOp::Softmax { input, .. }
            | ComputeOp::Reduce { input, .. }
            | ComputeOp::FusedMapReduce { input, .. }
            | ComputeOp::Fft2d { input, .. }
            | ComputeOp::Stencil2d { input, .. }
            | ComputeOp::FusedMapStencil { input, .. } => {
                self.tensor_bytes(input).saturating_add(out_bytes)
            }
            ComputeOp::FusedFlashAttention { q, k, v, .. } => {
                // Streams Q, K, V in on-chip SRAM tiles and writes O: O(N * D) HBM traffic,
                // never materializing the O(N^2) attention matrix!
                self.tensor_bytes(q)
                    .saturating_add(self.tensor_bytes(k))
                    .saturating_add(self.tensor_bytes(v))
                    .saturating_add(out_bytes)
            }
            ComputeOp::Worklist { initial, max_waves, .. } => {
                self.tensor_bytes(initial).saturating_mul(2).saturating_mul(max_waves as u64)
            }
        }
    }
}

// ============================================================================
// Finch 8-Looplet Algebra (OOPSLA '25): Structured Sparse & Dense Co-Iteration
// ============================================================================

/// Maximum recursion depth for looplet simplification and co-iteration (`bounded-progress`).
const MAX_LOOPLET_DEPTH: usize = 64;

/// Dense typed handle to a [`LoopletNode`] inside a [`LoopletProgram`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct LoopletId(pub u32);

impl LoopletId {
    #[inline]
    pub fn index(self) -> usize {
        let Ok(idx) = usize::try_from(self.0) else {
            return usize::MAX;
        };
        idx
    }
}

/// The 8 canonical Finch Looplet primitives unifying dense, constant-run, piecewise, sparse,
/// and lazily fused co-iteration loops.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoopletKind {
    /// Random-access dense lookup: `in[buf_slot][offset + i * stride]`.
    Lookup { buf_slot: u16, stride: u32, offset: u32 },
    /// Constant run over `[lo, hi)` holding `f32::from_bits(value_bits)`.
    Run { value_bits: u32 },
    /// Constant/sub-looplet `body` over `[lo, hi - 1)` followed by a single tail value at `hi - 1`.
    Spike { body: LoopletId, tail_bits: u32 },
    /// Runtime guard dispatching to `then_branch` when `cond_slot < threshold` else `else_branch`.
    Switch { cond_slot: u16, threshold: u32, then_branch: LoopletId, else_branch: LoopletId },
    /// Lazy suspended elementwise expression combining child looplets during co-iteration.
    Thunk { expr_op: ElemOp, lhs: LoopletId, rhs: Option<LoopletId> },
    /// Contiguous two-phase partition: `first` over `[lo, split)` then `second` over `[split, hi)`.
    Sequence { split: u32, first: LoopletId, second: LoopletId },
    /// Sequential forward-advancing sparse cursor (`O(1)` amortized step, ideal for dense/small-gap sparsity).
    Stepper { idx_slot: u16, val_slot: u16, pos: u32, nnz: u32, stride_hint: u32 },
    /// Galloping / binary-search sparse cursor (`O(log gap)` seek, ideal for large-stride sparsity).
    Jumper { idx_slot: u16, val_slot: u16, pos: u32, nnz: u32, stride_hint: u32 },
}

impl LoopletKind {
    /// Constructs a [`LoopletKind::Run`] from an `f32`, normalizing `-0.0` to `+0.0`.
    #[inline]
    pub const fn run_f32(value: f32) -> Self {
        let raw = value.to_bits();
        let bits = if (raw & 0x7fff_ffff) == 0 { 0 } else { raw };
        Self::Run { value_bits: bits }
    }

    /// Returns the constant `f32` value if this looplet is a [`LoopletKind::Run`].
    #[inline]
    pub const fn run_value(self) -> Option<f32> {
        match self {
            Self::Run { value_bits } => Some(f32::from_bits(value_bits)),
            _ => None,
        }
    }

    /// Returns `true` iff this looplet is an algebraic zero constant run (`Run(0.0)`).
    #[inline]
    pub const fn is_zero_run(self) -> bool {
        match self {
            Self::Run { value_bits } => (value_bits & 0x7fff_ffff) == 0,
            _ => false,
        }
    }

    /// Returns `true` iff this looplet is a multiplicative unit run (`Run(1.0)`).
    #[inline]
    pub const fn is_one_run(self) -> bool {
        match self {
            Self::Run { value_bits } => value_bits == 0x3f80_0000,
            _ => false,
        }
    }

    /// Canonical static name of this looplet primitive.
    #[inline]
    pub const fn kind_name(self) -> &'static str {
        match self {
            Self::Lookup { .. } => "Lookup",
            Self::Run { .. } => "Run",
            Self::Spike { .. } => "Spike",
            Self::Switch { .. } => "Switch",
            Self::Thunk { .. } => "Thunk",
            Self::Sequence { .. } => "Sequence",
            Self::Stepper { .. } => "Stepper",
            Self::Jumper { .. } => "Jumper",
        }
    }

    fn hash_into(self, h: &mut Hasher) {
        match self {
            Self::Lookup { buf_slot, stride, offset } => {
                h.update(&[0])
                    .update(&buf_slot.to_le_bytes())
                    .update(&stride.to_le_bytes())
                    .update(&offset.to_le_bytes());
            }
            Self::Run { value_bits } => {
                h.update(&[1]).update(&value_bits.to_le_bytes());
            }
            Self::Spike { body, tail_bits } => {
                h.update(&[2]).update(&body.0.to_le_bytes()).update(&tail_bits.to_le_bytes());
            }
            Self::Switch { cond_slot, threshold, then_branch, else_branch } => {
                h.update(&[3])
                    .update(&cond_slot.to_le_bytes())
                    .update(&threshold.to_le_bytes())
                    .update(&then_branch.0.to_le_bytes())
                    .update(&else_branch.0.to_le_bytes());
            }
            Self::Thunk { expr_op, lhs, rhs } => {
                h.update(&[4]);
                expr_op.hash_into(h);
                h.update(&lhs.0.to_le_bytes());
                match rhs {
                    Some(r) => {
                        h.update(&[1]).update(&r.0.to_le_bytes());
                    }
                    None => {
                        h.update(&[0]);
                    }
                }
            }
            Self::Sequence { split, first, second } => {
                h.update(&[5])
                    .update(&split.to_le_bytes())
                    .update(&first.0.to_le_bytes())
                    .update(&second.0.to_le_bytes());
            }
            Self::Stepper { idx_slot, val_slot, pos, nnz, stride_hint } => {
                h.update(&[6])
                    .update(&idx_slot.to_le_bytes())
                    .update(&val_slot.to_le_bytes())
                    .update(&pos.to_le_bytes())
                    .update(&nnz.to_le_bytes())
                    .update(&stride_hint.to_le_bytes());
            }
            Self::Jumper { idx_slot, val_slot, pos, nnz, stride_hint } => {
                h.update(&[7])
                    .update(&idx_slot.to_le_bytes())
                    .update(&val_slot.to_le_bytes())
                    .update(&pos.to_le_bytes())
                    .update(&nnz.to_le_bytes())
                    .update(&stride_hint.to_le_bytes());
            }
        }
    }
}

/// One interval-bounded looplet node `[lo, hi)` in a [`LoopletProgram`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct LoopletNode {
    pub lo: u32,
    pub hi: u32,
    pub kind: LoopletKind,
}

impl LoopletNode {
    /// Number of logical coordinates covered by `[lo, hi)`.
    #[inline]
    pub const fn len(self) -> u32 {
        self.hi.saturating_sub(self.lo)
    }

    /// Returns `true` iff `lo >= hi`.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.lo >= self.hi
    }

    fn hash_into(self, h: &mut Hasher) {
        h.update(&self.lo.to_le_bytes()).update(&self.hi.to_le_bytes());
        self.kind.hash_into(h);
    }
}

/// Algebraic simplification and co-iteration counters recorded by [`LoopletProgram`].
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct LoopletSimplifyStats {
    /// Count of zero-annihilator collapses (`Run(0) * x -> Run(0)`, `Scale(0)(x) -> Run(0)`).
    pub zero_collapses: u32,
    /// Count of constant-run folds (`Run(c) + Run(d) -> Run(c + d)`, identical `Sequence`/`Spike` merges).
    pub run_folds: u32,
    /// Count of algebraic identity eliminations (`Run(0) + x -> x`, `Run(1) * x -> x`).
    pub identity_eliminations: u32,
    /// Count of empty-interval `[lo, lo)` eliminations.
    pub empty_eliminations: u32,
    /// Count of Finch co-iteration `Jumper + Jumper` demotions (smaller-stride `Jumper` -> `Stepper`).
    pub jumper_demotions: u32,
}

/// Zero-stored-allocator Finch 8-Looplet IR program supporting algebraic simplification,
/// closed-form constant-run reduction, and sparse/dense co-iteration intersection.
pub struct LoopletProgram<'id> {
    nodes: UnmanagedVec<'id, LoopletNode>,
    root: Option<LoopletId>,
    stats: LoopletSimplifyStats,
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for LoopletProgram<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.nodes.drop_with(alloc);
    }
}

impl<'id> Default for LoopletProgram<'id> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<'id> LoopletProgram<'id> {
    /// Creates an empty [`LoopletProgram`] (zero allocation until nodes are pushed).
    #[inline]
    pub const fn new() -> Self {
        Self {
            nodes: UnmanagedVec::new(),
            root: None,
            stats: LoopletSimplifyStats {
                zero_collapses: 0,
                run_folds: 0,
                identity_eliminations: 0,
                empty_eliminations: 0,
                jumper_demotions: 0,
            },
        }
    }

    #[inline]
    pub fn nodes(&self) -> &[LoopletNode] {
        self.nodes.as_slice()
    }

    #[inline]
    pub fn node(&self, id: LoopletId) -> Option<&LoopletNode> {
        self.nodes.as_slice().get(id.index())
    }

    #[inline]
    pub const fn root(&self) -> Option<LoopletId> {
        self.root
    }

    #[inline]
    pub fn set_root(&mut self, id: LoopletId) {
        self.root = Some(id);
    }

    #[inline]
    pub const fn stats(&self) -> LoopletSimplifyStats {
        self.stats
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Appends a [`LoopletNode`] and returns its [`LoopletId`].
    #[inline]
    pub fn push<A: Allocator>(
        &mut self,
        node: LoopletNode,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        let raw_id = if let Ok(v) = u32::try_from(self.nodes.len()) { v } else { u32::MAX };
        let id = LoopletId(raw_id);
        self.nodes.push(alloc, node);
        id
    }

    /// Adds a dense [`LoopletKind::Lookup`] over `[lo, hi)`.
    pub fn lookup<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        buf_slot: u16,
        stride: u32,
        offset: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode { lo, hi, kind: LoopletKind::Lookup { buf_slot, stride, offset } },
            alloc,
        )
    }

    /// Adds a constant [`LoopletKind::Run`] over `[lo, hi)`.
    pub fn run<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        value: f32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(LoopletNode { lo, hi, kind: LoopletKind::run_f32(value) }, alloc)
    }

    /// Adds a [`LoopletKind::Spike`] (`body` over `[lo, hi - 1)` + `tail` at `hi - 1`).
    pub fn spike<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        body: LoopletId,
        tail: f32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        let raw = tail.to_bits();
        let tail_bits = if (raw & 0x7fff_ffff) == 0 { 0 } else { raw };
        self.push(LoopletNode { lo, hi, kind: LoopletKind::Spike { body, tail_bits } }, alloc)
    }

    /// Adds a runtime conditional [`LoopletKind::Switch`] over `[lo, hi)`.
    #[allow(clippy::too_many_arguments)]
    pub fn switch<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        cond_slot: u16,
        threshold: u32,
        then_branch: LoopletId,
        else_branch: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode {
                lo,
                hi,
                kind: LoopletKind::Switch { cond_slot, threshold, then_branch, else_branch },
            },
            alloc,
        )
    }

    /// Adds a unary lazy [`LoopletKind::Thunk`] over `[lo, hi)`.
    pub fn thunk_unary<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        expr_op: ElemOp,
        lhs: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode { lo, hi, kind: LoopletKind::Thunk { expr_op, lhs, rhs: None } },
            alloc,
        )
    }

    /// Adds a binary lazy [`LoopletKind::Thunk`] over `[lo, hi)`.
    pub fn thunk_binary<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        expr_op: ElemOp,
        lhs: LoopletId,
        rhs: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode { lo, hi, kind: LoopletKind::Thunk { expr_op, lhs, rhs: Some(rhs) } },
            alloc,
        )
    }

    /// Adds a contiguous two-phase [`LoopletKind::Sequence`] split at `split`.
    pub fn sequence<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        split: u32,
        first: LoopletId,
        second: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode { lo, hi, kind: LoopletKind::Sequence { split, first, second } },
            alloc,
        )
    }

    /// Adds a sequential sparse [`LoopletKind::Stepper`] over `[lo, hi)`.
    #[allow(clippy::too_many_arguments)]
    pub fn stepper<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        idx_slot: u16,
        val_slot: u16,
        pos: u32,
        nnz: u32,
        stride_hint: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode {
                lo,
                hi,
                kind: LoopletKind::Stepper {
                    idx_slot,
                    val_slot,
                    pos,
                    nnz,
                    stride_hint: stride_hint.max(1),
                },
            },
            alloc,
        )
    }

    /// Adds a galloping sparse [`LoopletKind::Jumper`] over `[lo, hi)`.
    #[allow(clippy::too_many_arguments)]
    pub fn jumper<A: Allocator>(
        &mut self,
        lo: u32,
        hi: u32,
        idx_slot: u16,
        val_slot: u16,
        pos: u32,
        nnz: u32,
        stride_hint: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        self.push(
            LoopletNode {
                lo,
                hi,
                kind: LoopletKind::Jumper {
                    idx_slot,
                    val_slot,
                    pos,
                    nnz,
                    stride_hint: stride_hint.max(1),
                },
            },
            alloc,
        )
    }

    /// Simplifies the program's root node (if set) and updates `self.root` to the canonical result.
    pub fn simplify_root<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> Option<LoopletId> {
        let root = self.root?;
        let simplified = self.simplify(root, alloc);
        self.root = Some(simplified);
        Some(simplified)
    }

    /// Algebraically simplifies `id` using Finch rewrite laws via an explicit bounded worklist
    /// (zero recursion):
    /// - Empty interval `[lo, hi)` (`lo >= hi`) -> `Run(0.0)`
    /// - Zero-collapse: `Run(0) * x -> Run(0)`, `x * Run(0) -> Run(0)`, `Scale(0)(x) -> Run(0)`
    /// - Constant folding: `Run(c) + Run(d) -> Run(c + d)`, `Run(c) - Run(d) -> Run(c - d)`,
    ///   `Run(c) * Run(d) -> Run(c * d)`, `Scale(s)(Run(c)) -> Run(c * s)`
    /// - Algebraic identities: `Run(0) + x -> x`, `x + Run(0) -> x`, `x - Run(0) -> x`,
    ///   `Run(1) * x -> x`, `x * Run(1) -> x`, `Scale(1)(x) -> x`
    /// - Piecewise merges: identical adjacent `Sequence(Run(c), Run(c)) -> Run(c)`,
    ///   degenerate `Spike(Run(c), c) -> Run(c)`, empty-half `Sequence` collapse.
    pub fn simplify<A: Allocator>(
        &mut self,
        root_id: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        enum Work {
            Visit {
                id: LoopletId,
                depth: usize,
            },
            FinishSpike {
                id: LoopletId,
                node: LoopletNode,
                orig_body: LoopletId,
                tail_bits: u32,
            },
            FinishSequence {
                id: LoopletId,
                node: LoopletNode,
                split: u32,
                orig_first: LoopletId,
                orig_second: LoopletId,
            },
            FinishSwitch {
                id: LoopletId,
                node: LoopletNode,
                cond_slot: u16,
                threshold: u32,
                orig_then: LoopletId,
                orig_else: LoopletId,
            },
            FinishThunk {
                id: LoopletId,
                node: LoopletNode,
                expr_op: ElemOp,
                orig_lhs: LoopletId,
                orig_rhs: Option<LoopletId>,
            },
        }

        let mut work: UnmanagedVec<'id, Work> = UnmanagedVec::new();
        let mut results: UnmanagedVec<'id, LoopletId> = UnmanagedVec::new();
        work.push(alloc, Work::Visit { id: root_id, depth: 0 });

        while let Some(step) = work.pop() {
            match step {
                Work::Visit { id, depth } => {
                    if depth >= MAX_LOOPLET_DEPTH {
                        results.push(alloc, id);
                        continue;
                    }
                    let Some(node) = self.nodes.as_slice().get(id.index()).copied() else {
                        results.push(alloc, id);
                        continue;
                    };
                    if node.lo >= node.hi {
                        if !node.kind.is_zero_run() {
                            self.stats.empty_eliminations += 1;
                            let z = self.run(node.lo, node.lo, 0.0, alloc);
                            results.push(alloc, z);
                        } else {
                            results.push(alloc, id);
                        }
                        continue;
                    }

                    match node.kind {
                        LoopletKind::Lookup { .. }
                        | LoopletKind::Run { .. }
                        | LoopletKind::Stepper { .. }
                        | LoopletKind::Jumper { .. } => {
                            results.push(alloc, id);
                        }
                        LoopletKind::Spike { body, tail_bits } => {
                            let tail = f32::from_bits(tail_bits);
                            if node.hi == node.lo.saturating_add(1) {
                                self.stats.run_folds += 1;
                                let r = self.run(node.lo, node.hi, tail, alloc);
                                results.push(alloc, r);
                            } else {
                                work.push(
                                    alloc,
                                    Work::FinishSpike { id, node, orig_body: body, tail_bits },
                                );
                                work.push(alloc, Work::Visit { id: body, depth: depth + 1 });
                            }
                        }
                        LoopletKind::Sequence { split, first, second } => {
                            if split <= node.lo {
                                self.stats.empty_eliminations += 1;
                                work.push(alloc, Work::Visit { id: second, depth: depth + 1 });
                            } else if split >= node.hi {
                                self.stats.empty_eliminations += 1;
                                work.push(alloc, Work::Visit { id: first, depth: depth + 1 });
                            } else {
                                work.push(
                                    alloc,
                                    Work::FinishSequence {
                                        id,
                                        node,
                                        split,
                                        orig_first: first,
                                        orig_second: second,
                                    },
                                );
                                work.push(alloc, Work::Visit { id: second, depth: depth + 1 });
                                work.push(alloc, Work::Visit { id: first, depth: depth + 1 });
                            }
                        }
                        LoopletKind::Switch { cond_slot, threshold, then_branch, else_branch } => {
                            work.push(
                                alloc,
                                Work::FinishSwitch {
                                    id,
                                    node,
                                    cond_slot,
                                    threshold,
                                    orig_then: then_branch,
                                    orig_else: else_branch,
                                },
                            );
                            work.push(alloc, Work::Visit { id: else_branch, depth: depth + 1 });
                            work.push(alloc, Work::Visit { id: then_branch, depth: depth + 1 });
                        }
                        LoopletKind::Thunk { expr_op, lhs, rhs } => {
                            work.push(
                                alloc,
                                Work::FinishThunk {
                                    id,
                                    node,
                                    expr_op,
                                    orig_lhs: lhs,
                                    orig_rhs: rhs,
                                },
                            );
                            if let Some(r) = rhs {
                                work.push(alloc, Work::Visit { id: r, depth: depth + 1 });
                            }
                            work.push(alloc, Work::Visit { id: lhs, depth: depth + 1 });
                        }
                    }
                }
                Work::FinishSpike { id, node, orig_body, tail_bits } => {
                    let s_body = results.pop().unwrap_or(orig_body);
                    let tail = f32::from_bits(tail_bits);
                    let out = if let Some(bn) = self.nodes.as_slice().get(s_body.index()).copied()
                        && let Some(c) = bn.kind.run_value()
                        && c.to_bits() == tail_bits
                    {
                        self.stats.run_folds += 1;
                        self.run(node.lo, node.hi, c, alloc)
                    } else if s_body != orig_body {
                        self.spike(node.lo, node.hi, s_body, tail, alloc)
                    } else {
                        id
                    };
                    results.push(alloc, out);
                }
                Work::FinishSequence { id, node, split, orig_first, orig_second } => {
                    let ss = results.pop().unwrap_or(orig_second);
                    let sf = results.pop().unwrap_or(orig_first);
                    let out = if let (Some(fn_), Some(sn_)) = (
                        self.nodes.as_slice().get(sf.index()).copied(),
                        self.nodes.as_slice().get(ss.index()).copied(),
                    ) && let (Some(cf), Some(cs)) = (fn_.kind.run_value(), sn_.kind.run_value())
                        && cf.to_bits() == cs.to_bits()
                    {
                        self.stats.run_folds += 1;
                        self.run(node.lo, node.hi, cf, alloc)
                    } else if sf != orig_first || ss != orig_second {
                        self.sequence(node.lo, node.hi, split, sf, ss, alloc)
                    } else {
                        id
                    };
                    results.push(alloc, out);
                }
                Work::FinishSwitch { id, node, cond_slot, threshold, orig_then, orig_else } => {
                    let se = results.pop().unwrap_or(orig_else);
                    let st = results.pop().unwrap_or(orig_then);
                    let out = if st == se {
                        self.stats.identity_eliminations += 1;
                        st
                    } else if let (Some(tn), Some(en)) = (
                        self.nodes.as_slice().get(st.index()).copied(),
                        self.nodes.as_slice().get(se.index()).copied(),
                    ) && let (Some(ct), Some(ce)) = (tn.kind.run_value(), en.kind.run_value())
                        && ct.to_bits() == ce.to_bits()
                    {
                        self.stats.run_folds += 1;
                        self.run(node.lo, node.hi, ct, alloc)
                    } else if st != orig_then || se != orig_else {
                        self.switch(node.lo, node.hi, cond_slot, threshold, st, se, alloc)
                    } else {
                        id
                    };
                    results.push(alloc, out);
                }
                Work::FinishThunk { id, node, expr_op, orig_lhs, orig_rhs } => {
                    let sr = if orig_rhs.is_some() { results.pop() } else { None };
                    let sl = results.pop().unwrap_or(orig_lhs);
                    let l_node = self.nodes.as_slice().get(sl.index()).copied();
                    let r_node = sr.and_then(|r| self.nodes.as_slice().get(r.index()).copied());

                    let mut simplified_out = None;
                    match expr_op {
                        ElemOp::Mul => {
                            let r_id = sr.unwrap_or(sl);
                            let r_kind = r_node.map(|n| n.kind).or_else(|| l_node.map(|n| n.kind));
                            let l_kind = l_node.map(|n| n.kind);
                            if l_kind.is_some_and(LoopletKind::is_zero_run)
                                || r_kind.is_some_and(LoopletKind::is_zero_run)
                            {
                                self.stats.zero_collapses += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, 0.0, alloc));
                            } else if let (Some(lc), Some(rc)) = (
                                l_kind.and_then(LoopletKind::run_value),
                                r_kind.and_then(LoopletKind::run_value),
                            ) {
                                self.stats.run_folds += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, lc * rc, alloc));
                            } else if l_kind.is_some_and(LoopletKind::is_one_run) {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(r_id);
                            } else if r_kind.is_some_and(LoopletKind::is_one_run) {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(sl);
                            }
                        }
                        ElemOp::Add => {
                            let r_id = sr.unwrap_or(sl);
                            let l_kind = l_node.map(|n| n.kind);
                            let r_kind = r_node.map(|n| n.kind).or(l_kind);
                            if let (Some(lc), Some(rc)) = (
                                l_kind.and_then(LoopletKind::run_value),
                                r_kind.and_then(LoopletKind::run_value),
                            ) {
                                self.stats.run_folds += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, lc + rc, alloc));
                            } else if l_kind.is_some_and(LoopletKind::is_zero_run) {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(r_id);
                            } else if r_kind.is_some_and(LoopletKind::is_zero_run) {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(sl);
                            }
                        }
                        ElemOp::Sub => {
                            let l_kind = l_node.map(|n| n.kind);
                            let r_kind = r_node.map(|n| n.kind).or(l_kind);
                            if let (Some(lc), Some(rc)) = (
                                l_kind.and_then(LoopletKind::run_value),
                                r_kind.and_then(LoopletKind::run_value),
                            ) {
                                self.stats.run_folds += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, lc - rc, alloc));
                            } else if r_kind.is_some_and(LoopletKind::is_zero_run) {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(sl);
                            }
                        }
                        ElemOp::Scale(bits) => {
                            if (bits & 0x7fff_ffff) == 0 {
                                self.stats.zero_collapses += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, 0.0, alloc));
                            } else if bits == 0x3f80_0000 {
                                self.stats.identity_eliminations += 1;
                                simplified_out = Some(sl);
                            } else if let Some(lc) = l_node.and_then(|n| n.kind.run_value()) {
                                self.stats.run_folds += 1;
                                simplified_out =
                                    Some(self.run(node.lo, node.hi, lc * f32::from_bits(bits), alloc));
                            }
                        }
                        ElemOp::Cast => {
                            if let Some(lc) = l_node.and_then(|n| n.kind.run_value()) {
                                self.stats.run_folds += 1;
                                simplified_out = Some(self.run(node.lo, node.hi, lc, alloc));
                            }
                        }
                        ElemOp::Exp | ElemOp::NegInfMask => {}
                    }

                    let out = if let Some(v) = simplified_out {
                        v
                    } else if sl != orig_lhs || sr != orig_rhs {
                        self.push(
                            LoopletNode {
                                lo: node.lo,
                                hi: node.hi,
                                kind: LoopletKind::Thunk { expr_op, lhs: sl, rhs: sr },
                            },
                            alloc,
                        )
                    } else {
                        id
                    };
                    results.push(alloc, out);
                }
            }
        }

        let final_id = results.pop().unwrap_or(root_id);
        work.drop_with(alloc);
        results.drop_with(alloc);
        final_id
    }

    /// Closed-form algebraic summation over `[lo, hi)` via an explicit worklist (zero recursion):
    /// - `sum_{lo..hi} Run(c) -> Some(c * (hi - lo))`
    /// - `sum_{lo..hi} Spike(body, tail) -> Some(sum_{lo..hi-1}(body) + tail)`
    /// - `sum_{lo..hi} Sequence(first, second) -> Some(sum(first) + sum(second))`
    ///
    /// Returns `None` if the looplet depends on runtime memory (`Lookup`, `Stepper`, `Jumper`, `Switch`).
    pub fn reduce_sum<A: Allocator>(
        &mut self,
        id: LoopletId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Option<f32> {
        let simplified = self.simplify(id, alloc);
        let mut total = 0.0_f32;
        let mut stack: UnmanagedVec<'id, (LoopletId, usize)> = UnmanagedVec::new();
        stack.push(alloc, (simplified, 0));
        let mut ok = true;

        while let Some((cur_id, depth)) = stack.pop() {
            if depth >= MAX_LOOPLET_DEPTH {
                ok = false;
                break;
            }
            let Some(node) = self.nodes.as_slice().get(cur_id.index()).copied() else {
                ok = false;
                break;
            };
            if node.lo >= node.hi {
                continue;
            }
            match node.kind {
                LoopletKind::Run { value_bits } => {
                    let count = node.hi.saturating_sub(node.lo) as f32;
                    total += f32::from_bits(value_bits) * count;
                }
                LoopletKind::Spike { body, tail_bits } => {
                    let tail = f32::from_bits(tail_bits);
                    total += tail;
                    if node.hi > node.lo.saturating_add(1) {
                        let Some(body_node) = self.nodes.as_slice().get(body.index()).copied() else {
                            ok = false;
                            break;
                        };
                        if let Some(c) = body_node.kind.run_value() {
                            let body_len = node.hi.saturating_sub(node.lo).saturating_sub(1) as f32;
                            total += c * body_len;
                        } else {
                            stack.push(alloc, (body, depth + 1));
                        }
                    }
                }
                LoopletKind::Sequence { first, second, .. } => {
                    stack.push(alloc, (second, depth + 1));
                    stack.push(alloc, (first, depth + 1));
                }
                LoopletKind::Lookup { .. }
                | LoopletKind::Switch { .. }
                | LoopletKind::Thunk { .. }
                | LoopletKind::Stepper { .. }
                | LoopletKind::Jumper { .. } => {
                    ok = false;
                    break;
                }
            }
        }

        stack.drop_with(alloc);
        ok.then_some(total)
    }

    /// Finch co-iteration combining two looplets `a` and `b` under `combine_op` (intersection for
    /// [`ElemOp::Mul`], union for [`ElemOp::Add`]/[`ElemOp::Sub`]) via an explicit bounded
    /// worklist (zero recursion):
    /// - Enforces algebraic zero-collapse (`Run(0) * x -> Run(0)`) and run folding.
    /// - Splits [`LoopletKind::Sequence`] and [`LoopletKind::Spike`] boundaries cleanly.
    /// - **Jumper-Demotion Rule (OOPSLA '25):** when co-iterating two [`LoopletKind::Jumper`]
    ///   looplets, demotes the smaller-stride (denser) `Jumper` to a [`LoopletKind::Stepper`]
    ///   while keeping the larger-stride (sparser) `Jumper` as the galloping leader!
    pub fn coiterate<A: Allocator>(
        &mut self,
        root_a: LoopletId,
        root_b: LoopletId,
        combine_op: ElemOp,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        enum Work {
            Visit { a: LoopletId, b: LoopletId, depth: usize },
            FinishSequence { lo: u32, hi: u32, split: u32 },
        }

        let mut work: UnmanagedVec<'id, Work> = UnmanagedVec::new();
        let mut results: UnmanagedVec<'id, LoopletId> = UnmanagedVec::new();
        work.push(alloc, Work::Visit { a: root_a, b: root_b, depth: 0 });

        while let Some(step) = work.pop() {
            match step {
                Work::Visit { a, b, depth } => {
                    let sa = self.simplify(a, alloc);
                    let sb = self.simplify(b, alloc);
                    let (Some(na), Some(nb)) = (
                        self.nodes.as_slice().get(sa.index()).copied(),
                        self.nodes.as_slice().get(sb.index()).copied(),
                    ) else {
                        results.push(alloc, sa);
                        continue;
                    };

                    let lo = na.lo.max(nb.lo);
                    let hi = na.hi.min(nb.hi);
                    if lo >= hi {
                        self.stats.empty_eliminations += 1;
                        let z = self.run(lo, lo, 0.0, alloc);
                        results.push(alloc, z);
                        continue;
                    }

                    // Fast algebraic short-circuits before structural splitting.
                    if combine_op == ElemOp::Mul
                        && (na.kind.is_zero_run() || nb.kind.is_zero_run())
                    {
                        self.stats.zero_collapses += 1;
                        let z = self.run(lo, hi, 0.0, alloc);
                        results.push(alloc, z);
                        continue;
                    }
                    if let (Some(ca), Some(cb)) = (na.kind.run_value(), nb.kind.run_value()) {
                        let folded = match combine_op {
                            ElemOp::Add => Some(ca + cb),
                            ElemOp::Sub => Some(ca - cb),
                            ElemOp::Mul => Some(ca * cb),
                            _ => None,
                        };
                        if let Some(val) = folded {
                            self.stats.run_folds += 1;
                            let r = self.run(lo, hi, val, alloc);
                            results.push(alloc, r);
                            continue;
                        }
                    }
                    if combine_op == ElemOp::Add {
                        if na.kind.is_zero_run() {
                            self.stats.identity_eliminations += 1;
                            let c = self.clamp_interval(sb, lo, hi, alloc);
                            results.push(alloc, c);
                            continue;
                        }
                        if nb.kind.is_zero_run() {
                            self.stats.identity_eliminations += 1;
                            let c = self.clamp_interval(sa, lo, hi, alloc);
                            results.push(alloc, c);
                            continue;
                        }
                    }

                    if depth < MAX_LOOPLET_DEPTH {
                        // Split Sequence boundaries to expose per-phase zero-runs and constant folds.
                        if let LoopletKind::Sequence { split, first, second } = na.kind
                            && split > lo
                            && split < hi
                        {
                            let b_left = self.clamp_interval(sb, lo, split, alloc);
                            let b_right = self.clamp_interval(sb, split, hi, alloc);
                            work.push(alloc, Work::FinishSequence { lo, hi, split });
                            work.push(alloc, Work::Visit { a: second, b: b_right, depth: depth + 1 });
                            work.push(alloc, Work::Visit { a: first, b: b_left, depth: depth + 1 });
                            continue;
                        }
                        if let LoopletKind::Sequence { split, first, second } = nb.kind
                            && split > lo
                            && split < hi
                        {
                            let a_left = self.clamp_interval(sa, lo, split, alloc);
                            let a_right = self.clamp_interval(sa, split, hi, alloc);
                            work.push(alloc, Work::FinishSequence { lo, hi, split });
                            work.push(alloc, Work::Visit { a: a_right, b: second, depth: depth + 1 });
                            work.push(alloc, Work::Visit { a: a_left, b: first, depth: depth + 1 });
                            continue;
                        }

                        // Split Spike at `hi - 1` so body-vs-body simplifies without a branch in the hot loop.
                        if let LoopletKind::Spike { body, tail_bits } = na.kind
                            && hi > lo.saturating_add(1)
                        {
                            let split = hi - 1;
                            let b_body = self.clamp_interval(sb, lo, split, alloc);
                            let b_tail = self.clamp_interval(sb, split, hi, alloc);
                            let a_tail = self.run(split, hi, f32::from_bits(tail_bits), alloc);
                            work.push(alloc, Work::FinishSequence { lo, hi, split });
                            work.push(alloc, Work::Visit { a: a_tail, b: b_tail, depth: depth + 1 });
                            work.push(alloc, Work::Visit { a: body, b: b_body, depth: depth + 1 });
                            continue;
                        }
                    }

                    // Finch OOPSLA '25 Jumper-Demotion Rule:
                    // Two simultaneous Jumpers demote the smaller-stride (denser) one to a Stepper so the
                    // larger-stride (sparser) Jumper leads galloping seeks without ping-ponging.
                    if let (
                        LoopletKind::Jumper {
                            idx_slot: a_idx,
                            val_slot: a_val,
                            pos: a_pos,
                            nnz: a_nnz,
                            stride_hint: a_stride,
                        },
                        LoopletKind::Jumper {
                            idx_slot: b_idx,
                            val_slot: b_val,
                            pos: b_pos,
                            nnz: b_nnz,
                            stride_hint: b_stride,
                        },
                    ) = (na.kind, nb.kind)
                    {
                        self.stats.jumper_demotions += 1;
                        let (lhs_id, rhs_id) = if a_stride <= b_stride {
                            let demoted_a =
                                self.stepper(lo, hi, a_idx, a_val, a_pos, a_nnz, a_stride, alloc);
                            let kept_b =
                                self.jumper(lo, hi, b_idx, b_val, b_pos, b_nnz, b_stride, alloc);
                            (demoted_a, kept_b)
                        } else {
                            let kept_a =
                                self.jumper(lo, hi, a_idx, a_val, a_pos, a_nnz, a_stride, alloc);
                            let demoted_b =
                                self.stepper(lo, hi, b_idx, b_val, b_pos, b_nnz, b_stride, alloc);
                            (kept_a, demoted_b)
                        };
                        let res = self.thunk_binary(lo, hi, combine_op, lhs_id, rhs_id, alloc);
                        results.push(alloc, res);
                        continue;
                    }

                    let thunk = self.thunk_binary(lo, hi, combine_op, sa, sb, alloc);
                    let simp = self.simplify(thunk, alloc);
                    results.push(alloc, simp);
                }
                Work::FinishSequence { lo, hi, split } => {
                    let right = results.pop().unwrap_or(root_b);
                    let left = results.pop().unwrap_or(root_a);
                    let seq = self.sequence(lo, hi, split, left, right, alloc);
                    let simp = self.simplify(seq, alloc);
                    results.push(alloc, simp);
                }
            }
        }

        let final_id = results.pop().unwrap_or(root_a);
        work.drop_with(alloc);
        results.drop_with(alloc);
        final_id
    }

    fn clamp_interval<A: Allocator>(
        &mut self,
        id: LoopletId,
        lo: u32,
        hi: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> LoopletId {
        let Some(node) = self.nodes.as_slice().get(id.index()).copied() else {
            return id;
        };
        if node.lo == lo && node.hi == hi {
            return id;
        }
        self.push(LoopletNode { lo, hi, kind: node.kind }, alloc)
    }

    /// Returns the number of input buffer pointer slots referenced across all nodes (`max_slot + 1`).
    pub fn input_slot_count(&self) -> usize {
        let mut count = 0usize;
        for node in self.nodes.as_slice() {
            match node.kind {
                LoopletKind::Lookup { buf_slot, .. } => {
                    count = count.max(usize::from(buf_slot) + 1);
                }
                LoopletKind::Switch { cond_slot, .. } => {
                    count = count.max(usize::from(cond_slot) + 1);
                }
                LoopletKind::Stepper { idx_slot, val_slot, .. }
                | LoopletKind::Jumper { idx_slot, val_slot, .. } => {
                    count = count.max(usize::from(idx_slot) + 1).max(usize::from(val_slot) + 1);
                }
                LoopletKind::Run { .. }
                | LoopletKind::Spike { .. }
                | LoopletKind::Thunk { .. }
                | LoopletKind::Sequence { .. } => {}
            }
        }
        count
    }

    /// Deterministic BLAKE3 [`ContentId`] over this [`LoopletProgram`].
    pub fn content_id(&self) -> ContentId {
        let mut h = Hasher::new("blaze cir looplet 1");
        let len_u32 = if let Ok(v) = u32::try_from(self.nodes.len()) { v } else { u32::MAX };
        h.update(&len_u32.to_le_bytes());
        for &node in self.nodes.as_slice() {
            node.hash_into(&mut h);
        }
        match self.root {
            Some(r) => {
                h.update(&[1]).update(&r.0.to_le_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
        h.finish()
    }
}
