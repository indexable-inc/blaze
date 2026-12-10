//! Stage A AIR GPU/ANE kernel RVSDG and shared compute vocabulary.
//!
//! RVSDG module tables use branded SoA storage ([`UnmanagedSoa`], [`UnmanagedVec`],
//! [`UnmanagedString`]) with explicit [`BrandedAlloc`] growth and [`DropWith`] teardown.
//! The separate [`ComputeGraph`] still uses allocator-carrying columns.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::ops::{BitAnd, BitOr};

use blaze_ids::Hasher;
use blaze_own::{BrandedAlloc, DropWith, UnmanagedSoa, UnmanagedString, UnmanagedVec};

#[path = "gpu_compute.rs"]
mod gpu_compute;
pub use gpu_compute::{
    ComputeGraph, ComputeGraphError, ComputeNode, ComputeNodeId, ComputeOp, LoopletId, LoopletKind,
    LoopletNode, LoopletProgram, LoopletSimplifyStats, VerifiedGraph,
};

/// Lossless widening `u32 -> usize` without `as` casts (blaze targets 32/64-bit platforms).
#[inline]
pub(crate) fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    (usize::from(u16::from_le_bytes([b2, b3])) << 16) | usize::from(u16::from_le_bytes([b0, b1]))
}

/// Saturating `usize -> u32` conversion for table indices/lengths.
#[inline]
pub(crate) fn usize_to_u32_sat(v: usize) -> u32 {
    let Ok(n) = u32::try_from(v) else { return u32::MAX };
    n
}

/// Saturating `usize -> u16` conversion for small port/parameter indices.
#[inline]
pub(crate) fn usize_to_u16_sat(v: usize) -> u16 {
    let Ok(n) = u16::try_from(v) else { return u16::MAX };
    n
}

/// Low 16 bits of a `u32`.
#[inline]
pub(crate) const fn u32_low_u16(v: u32) -> u16 {
    let [b0, b1, _, _] = v.to_le_bytes();
    u16::from_le_bytes([b0, b1])
}

/// Low 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u32(v: u64) -> u32 {
    let [b0, b1, b2, b3, _, _, _, _] = v.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

/// High 32 bits of a `u64`.
#[inline]
pub(crate) const fn u64_high_u32(v: u64) -> u32 {
    let [_, _, _, _, b4, b5, b6, b7] = v.to_le_bytes();
    u32::from_le_bytes([b4, b5, b6, b7])
}

/// Low 8 bits of a `u64`.
#[inline]
pub(crate) const fn u64_low_u8(v: u64) -> u8 {
    let [b0, ..] = v.to_le_bytes();
    b0
}

/// Lossless `const` widening `u32 -> u64`.
#[inline]
pub(crate) const fn u64_from_u32(v: u32) -> u64 {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
}

/// Contiguous slice `[start .. start + len)` inside one of [`AirGpuModule`]'s flat side tables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct RangeU32 {
    pub start: u32,
    pub len: u32,
}

impl RangeU32 {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub const fn new(start: u32, len: u32) -> Self {
        Self { start, len }
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn as_range(self) -> core::ops::Range<usize> {
        let s = u32_to_usize(self.start);
        s..s.saturating_add(u32_to_usize(self.len))
    }
}

/// Dense typed handle to a value port in [`AirGpuModule`]'s value SoA table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct ValId(pub u32);

impl ValId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Dense typed handle to an RVSDG node in [`AirGpuModule`]'s node SoA table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct NodeId(pub u32);

impl NodeId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Dense typed handle to an RVSDG region in [`AirGpuModule`]'s region SoA table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct RegionId(pub u32);

impl RegionId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Dense typed handle to a compile-time erased linear async event token in [`EventArray`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct EventId(pub u32);

impl EventId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Asynchronous hardware processor / execution engine participating in a Cypress [`EventArray`] edge.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ProcKind {
    /// Tensor Memory Accelerator / bulk async global-to-shared copy engine.
    TmaCopy = 0,
    /// Matrix Multiply-Accumulate / tensor core warp-group engine (WGMMA / UMMA / AMX).
    Mma = 1,
    /// General SIMT / vector ALU compute lane.
    Compute = 2,
    /// Inter-SM / inter-GPU RDMA / NVSHMEM / fabric async put engine.
    CommPut = 3,
}

/// Compile-time erased linear async synchronization op in a Cypress [`EventArray`].
///
/// Kernel verification must establish linearity and freedom from deadlock before lowering
/// erases this synchronization metadata.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum EventOp {
    /// Declares and signals linear async token `event` when `producer_node` completes on `proc_kind`.
    Signal { event: EventId, producer_node: NodeId, proc_kind: ProcKind },
    /// Awaits linear async token `event` before `consumer_node` begins executing on `proc_kind`.
    Wait { event: EventId, consumer_node: NodeId, proc_kind: ProcKind },
}

/// Compile-time erased linear async dependency table (Cypress PLDI '25 + Mojo `TilePipeline`).
///
/// Backed by zero-stored-allocator [`UnmanagedVec`] with explicit [`BrandedAlloc`] growth and
/// [`DropWith`] teardown.
pub struct EventArray<'id> {
    /// Ordered sequence of linear `Signal` and `Wait` event operations.
    pub ops: UnmanagedVec<'id, EventOp>,
    /// Next dense [`EventId`] allocated by [`Self::push_signal`].
    pub next_event: u32,
}

impl<'id> EventArray<'id> {
    /// Creates an empty zero-allocation linear event table.
    #[inline]
    pub const fn new() -> Self {
        Self { ops: UnmanagedVec::new(), next_event: 0 }
    }

    /// Total number of recorded `Signal` and `Wait` event operations.
    #[inline]
    pub fn len(&self) -> usize {
        self.ops.len()
    }

    /// Returns `true` if no async event operations have been recorded.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ops.len() == 0
    }

    /// Number of dense [`EventId`] tokens allocated via [`Self::push_signal`].
    #[inline]
    pub const fn event_count(&self) -> u32 {
        self.next_event
    }

    /// Read-only slice of recorded [`EventOp`]s.
    #[inline]
    pub fn as_slice(&self) -> &[EventOp] {
        self.ops.as_slice()
    }

    /// Mutable slice of recorded [`EventOp`]s.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [EventOp] {
        self.ops.as_mut_slice()
    }

    /// Allocates a fresh linear [`EventId`] and records `EventOp::Signal` for `producer_node`.
    pub fn push_signal<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        producer_node: NodeId,
        proc_kind: ProcKind,
    ) -> EventId {
        let event = EventId(self.next_event);
        self.next_event = self.next_event.saturating_add(1);
        self.ops.push(alloc, EventOp::Signal { event, producer_node, proc_kind });
        event
    }

    /// Records `EventOp::Wait` making `consumer_node` await `event` on `proc_kind`.
    pub fn push_wait<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        event: EventId,
        consumer_node: NodeId,
        proc_kind: ProcKind,
    ) {
        self.ops.push(alloc, EventOp::Wait { event, consumer_node, proc_kind });
    }

    /// Appends a raw [`EventOp`] directly without modifying [`Self::next_event`].
    pub fn push_op<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, op: EventOp) {
        self.ops.push(alloc, op);
    }

    /// Frees the underlying event buffer in `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.ops.free(alloc);
    }
}

impl<'id> Default for EventArray<'id> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EventArray<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Canonical scalar element types for GPU kernels and GPU/ANE compute graphs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ScalarTy {
    Bool = 0,
    I8 = 1,
    I16 = 2,
    I32 = 3,
    I64 = 4,
    U8 = 5,
    U16 = 6,
    U32 = 7,
    U64 = 8,
    Fp8 = 9,
    F16 = 10,
    Bf16 = 11,
    F32 = 12,
    F64 = 13,
}

impl ScalarTy {
    #[inline]
    pub const fn is_int(self) -> bool {
        matches!(
            self,
            Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
        )
    }

    #[inline]
    pub const fn is_signed_int(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    #[inline]
    pub const fn is_unsigned_int(self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64)
    }

    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::Fp8 | Self::F16 | Self::Bf16 | Self::F32 | Self::F64)
    }

    /// Returns true for at least IEEE-754 single precision.
    #[inline]
    pub const fn is_at_least_f32(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    /// Storage width in bytes for one scalar element.
    #[inline]
    pub const fn byte_width(self) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 | Self::Fp8 => 1,
            Self::I16 | Self::U16 | Self::F16 | Self::Bf16 => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }

    #[inline]
    pub const fn bytes(self) -> u64 {
        self.byte_width() as u64
    }

    /// Storage width in bits, including the byte used to store a boolean.
    #[inline]
    pub const fn bit_width(self) -> u32 {
        self.byte_width() * 8
    }

    #[inline]
    pub const fn align_log2(self) -> u8 {
        self.byte_width().trailing_zeros() as u8
    }

    /// Scalar formats accepted by the ANE tensor lowering, including formats it converts to FP16.
    #[inline]
    pub const fn is_ane_supported(self) -> bool {
        matches!(
            self,
            Self::Bool | Self::I32 | Self::U32 | Self::Fp8 | Self::F16 | Self::Bf16 | Self::F32
        )
    }

    /// Whether arbitrary bits of the storage width represent a valid scalar.
    #[inline]
    pub const fn is_pod_gpu(self) -> bool {
        !matches!(self, Self::Bool)
    }
}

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

    /// Bridge from [`IndexSpace`] into Finch's 8-Looplet algebra ([`LoopletNode`]).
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
            LoopletKind::Run { .. }
            | LoopletKind::Spike { .. }
            | LoopletKind::Switch { .. }
            | LoopletKind::Thunk { .. }
            | LoopletKind::Sequence { .. } => {}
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
        if axis < self.rank && axis < 4 { Some(self.dims[axis as usize]) } else { None }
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

/// Fixed-rank CuTe shape/stride layout in element units.
///
/// Matches `crates/gpu/src/layout.rs`: coordinates map to the sum of
/// `coordinate[i] * stride[i]`, and cosize is one past the largest element offset.
/// Inactive modes use unit shapes and zero strides. Arithmetic saturates at u32::MAX.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CuteLayoutAnnotation {
    pub rank: u8,
    pub shape: [u32; 4],
    pub stride: [u32; 4],
}

impl CuteLayoutAnnotation {
    /// General two-dimensional strided layout.
    #[inline]
    pub const fn new_2d(rows: u32, cols: u32, row_stride: u32, col_stride: u32) -> Self {
        Self { rank: 2, shape: [rows, cols, 1, 1], stride: [row_stride, col_stride, 0, 0] }
    }

    /// Contiguous row-major layout: the column coordinate varies fastest.
    #[inline]
    pub const fn row_major(rows: u32, cols: u32) -> Self {
        Self::new_2d(rows, cols, cols, 1)
    }

    /// Contiguous column-major layout: the row coordinate varies fastest.
    #[inline]
    pub const fn col_major(rows: u32, cols: u32) -> Self {
        Self::new_2d(rows, cols, 1, rows)
    }

    /// Evaluates a 2D coordinate in element units; the caller supplies in-bounds coordinates.
    #[inline]
    pub const fn eval_2d(self, row: u32, col: u32) -> u32 {
        row.saturating_mul(self.stride[0]).saturating_add(col.saturating_mul(self.stride[1]))
    }

    /// Codomain extent: `1 + sum((shape[i] - 1) * stride[i])`, or zero for an empty domain.
    /// A rank-zero scalar has cosize one.
    #[inline]
    pub const fn cosize(self) -> u32 {
        let rank = if self.rank <= 4 { self.rank as usize } else { 4 };
        let mut max_offset = 0u32;
        let mut i = 0;
        while i < rank {
            if self.shape[i] == 0 {
                return 0;
            }
            max_offset =
                max_offset.saturating_add((self.shape[i] - 1).saturating_mul(self.stride[i]));
            i += 1;
        }
        max_offset.saturating_add(1)
    }
}

/// CuTe XOR swizzle matching `crates/gpu/src/layout.rs`.
///
/// Preserves the low `base` bits and XORs `bits` source bits beginning at
/// `base + shift` into the field beginning at `base`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CuteSwizzleAnnotation {
    pub bits: u8,
    pub base: u8,
    pub shift: u8,
}

impl CuteSwizzleAnnotation {
    #[inline]
    pub const fn new(bits: u8, base: u8, shift: u8) -> Self {
        Self { bits, base, shift }
    }

    /// Applies the swizzle to an element offset. A zero width/displacement is the identity.
    /// As in the GPU layout implementation, out-of-word shift fields leave the offset unchanged.
    #[inline]
    pub const fn apply(self, offset: u32) -> u32 {
        if self.bits == 0 || self.shift == 0 {
            return offset;
        }
        let bits = self.bits as u32;
        let base = self.base as u32;
        let shift = self.shift as u32;
        if bits >= u32::BITS || base >= u32::BITS {
            return offset;
        }
        let src_shift = base.saturating_add(shift);
        if src_shift >= u32::BITS {
            return offset;
        }
        let mask = (1u32 << bits) - 1;
        offset ^ (((offset >> src_shift) & mask) << base)
    }
}

/// Explicit tile storage contract retained until target-specific scheduling.
///
/// Layout/swizzle offsets are in elements; `shared_bytes` is the declared shared-memory
/// footprint in bytes and must also cover any padding introduced by the swizzle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CuteTileAnnotation {
    pub layout: CuteLayoutAnnotation,
    pub swizzle: Option<CuteSwizzleAnnotation>,
    pub shared_bytes: u32,
}

impl CuteTileAnnotation {
    fn hash_into(self, h: &mut Hasher) {
        h.update(&[self.layout.rank]).update(&self.shared_bytes.to_le_bytes());
        for (extent, stride) in self.layout.shape.into_iter().zip(self.layout.stride) {
            h.update(&extent.to_le_bytes()).update(&stride.to_le_bytes());
        }
        match self.swizzle {
            Some(swizzle) => h.update(&[1, swizzle.bits, swizzle.base, swizzle.shift]),
            None => h.update(&[0]),
        };
    }
}

/// GPU/CPU pointer address space.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AddrSpace {
    Global,
    Shared,
    Private,
    Constant,
    Uniform,
}

/// High-level RVSDG value type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum AirGpuTy {
    Unit,
    /// Scalar boolean, integer, or floating-point value.
    Scalar(ScalarTy),
    /// SIMD vector with 2, 3, 4, 8, or 16 lanes (target support is checked during lowering).
    VecN {
        elem: ScalarTy,
        lanes: u8,
    },
    /// Structured GPU/ANE tensor with an optional CuTe tile storage annotation.
    Tensor {
        elem: ScalarTy,
        shape: Shape,
        tile: Option<CuteTileAnnotation>,
    },
    /// Explicit RVSDG linear state/effect token threading memory & barrier order.
    State,
    /// Typed buffer/slice pointer in `space`.
    Ptr {
        elem: ScalarTy,
        space: AddrSpace,
    },
    /// Ordered field types in the module's [`AirGpuModule::type_pool`].
    Tuple {
        fields: RangeU32,
    },
    /// Structured zero-allocation element stream for functional combinator fusion.
    Stream {
        elem: ScalarTy,
        len: u32,
    },
    /// Paired zipped stream produced by [`NodeKind::Zip`].
    ZippedStream {
        lhs: ScalarTy,
        rhs: ScalarTy,
        len: u32,
    },
    /// 2D compute tile descriptor.
    Tile {
        elem: ScalarTy,
        rows: u16,
        cols: u16,
    },
}

impl AirGpuTy {
    pub const BOOL: Self = Self::Scalar(ScalarTy::Bool);
    pub const I8: Self = Self::Scalar(ScalarTy::I8);
    pub const I16: Self = Self::Scalar(ScalarTy::I16);
    pub const U8: Self = Self::Scalar(ScalarTy::U8);
    pub const U16: Self = Self::Scalar(ScalarTy::U16);
    pub const FP8: Self = Self::Scalar(ScalarTy::Fp8);
    pub const F16: Self = Self::Scalar(ScalarTy::F16);
    pub const BF16: Self = Self::Scalar(ScalarTy::Bf16);
    pub const I32: Self = Self::Scalar(ScalarTy::I32);
    pub const U32: Self = Self::Scalar(ScalarTy::U32);
    pub const I64: Self = Self::Scalar(ScalarTy::I64);
    pub const U64: Self = Self::Scalar(ScalarTy::U64);
    pub const F32: Self = Self::Scalar(ScalarTy::F32);
    pub const F64: Self = Self::Scalar(ScalarTy::F64);

    #[inline]
    pub const fn scalar(self) -> Option<ScalarTy> {
        match self {
            Self::Scalar(s) => Some(s),
            Self::Unit
            | Self::VecN { .. }
            | Self::Tensor { .. }
            | Self::State
            | Self::Ptr { .. }
            | Self::Tuple { .. }
            | Self::Stream { .. }
            | Self::ZippedStream { .. }
            | Self::Tile { .. } => None,
        }
    }

    #[inline]
    pub const fn is_state(self) -> bool {
        matches!(self, Self::State)
    }

    #[inline]
    pub const fn stream_elem_and_len(self) -> Option<(ScalarTy, u32)> {
        match self {
            Self::Stream { elem, len } => Some((elem, len)),
            Self::Unit
            | Self::Scalar(_)
            | Self::VecN { .. }
            | Self::Tensor { .. }
            | Self::State
            | Self::Ptr { .. }
            | Self::Tuple { .. }
            | Self::ZippedStream { .. }
            | Self::Tile { .. } => None,
        }
    }
}

/// GPU/SIMD uniformity lattice tracked on every RVSDG value and region.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(u8)]
pub enum Uniformity {
    /// Identical across every thread in the dispatch/workgroup.
    #[default]
    Uniform = 0,
    /// May vary per thread/invocation (e.g. derived from `GpuThreadId`).
    Divergent = 1,
}

impl Uniformity {
    /// Lattice join: the least-uniform of `self` and `other`.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.is_uniform() && other.is_uniform() { Self::Uniform } else { Self::Divergent }
    }

    #[inline]
    pub const fn is_uniform(self) -> bool {
        matches!(self, Self::Uniform)
    }
}

/// Explicit RVSDG effect bitmask attached to values, nodes, and regions.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
#[repr(transparent)]
pub struct EffectMask(pub u8);

impl EffectMask {
    pub const PURE: Self = Self(0);
    pub const READ_MEM: Self = Self(1 << 0);
    pub const WRITE_MEM: Self = Self(1 << 1);
    pub const BARRIER: Self = Self(1 << 2);

    #[inline]
    pub const fn is_pure(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

impl BitOr for EffectMask {
    type Output = Self;

    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

impl BitAnd for EffectMask {
    type Output = Self;

    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

/// First-class numeric contract attached to every AIR compute node.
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

    /// Relaxed kernel arithmetic with the same f32 accumulation contract.
    pub const RELAXED: Self = Self::FLASH_F32;

    /// Kernel encoding: boolean flags in the low byte, fast-exp ULP budget in the high byte.
    #[inline]
    pub const fn to_bits(self) -> u16 {
        self.to_flags_bits() | u16::from_le_bytes([0, self.fast_exp_ulp])
    }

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

impl Default for NumericPolicy {
    #[inline]
    fn default() -> Self {
        Self::STRICT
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

/// GPU execution-grid builtin coordinate identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum GpuBuiltinKind {
    GlobalId = 0,
    LocalId = 1,
    WorkgroupId = 2,
    NumWorkgroups = 3,
}

/// Unary scalar operation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
    Not,
    Abs,
    Sqrt,
    Exp,
    Sin,
    Cos,
    Floor,
    Fract,
    Rsqrt,
    Cast(ScalarTy),
}

/// Binary scalar arithmetic, bitwise, or comparison operation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum BinaryOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Div = 3,
    Rem = 4,
    Min = 5,
    Max = 6,
    And = 7,
    Or = 8,
    Xor = 9,
    Shl = 10,
    Shr = 11,
    Eq = 12,
    Ne = 13,
    Lt = 14,
    Le = 15,
    Gt = 16,
    Ge = 17,
    Pow = 18,
    Atan2 = 19,
}

impl BinaryOp {
    #[inline]
    pub const fn is_comparison(self) -> bool {
        matches!(self, Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }
}

/// One switch case arm `(tag_value -> body_region)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SwitchArm {
    pub value: u64,
    pub region: RegionId,
}

/// One fused combinator stage inside [`NodeKind::FusedPipeline`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum FusedStage {
    /// Applies pure unary map region `(elem) -> elem'` inline.
    Map { region: RegionId },
    /// Applies pure binary zip-map region `(lhs_elem, rhs_elem) -> elem'` inline.
    ZipMap { region: RegionId },
    /// Applies pure predicate region `(elem) -> Bool`; skips downstream stages when `false`.
    Filter { region: RegionId },
}

/// Terminal consumer of a [`NodeKind::FusedPipeline`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum FusedSink {
    /// Reduces surviving stream elements with associative monoid `op` starting from `init`.
    Reduce { op: MonoidOp, init: ValId },
    /// Writes inclusive/exclusive prefix scan into `out_buf` and returns final accumulator.
    Scan { op: MonoidOp, init: ValId, out_buf: ValId, inclusive: bool },
    /// Stores surviving elements into `out_buf` and returns written element count (`u32`).
    Store { out_buf: ValId },
}

/// Role of an RVSDG region within its enclosing parent node.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum RegionKind {
    FuncRoot = 0,
    IfThen = 1,
    IfElse = 2,
    SwitchArm = 3,
    ForBody = 4,
    WhileCond = 5,
    WhileBody = 6,
    Combinator = 7,
    TileBody = 8,
}

/// Where a [`ValId`] is defined.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValDef {
    /// Formal input parameter `index` of `region`.
    RegionParam { region: RegionId, index: u16 },
    /// Output port `output` of RVSDG `node`.
    NodeOutput { node: NodeId, output: u16 },
}

/// Execution scope of a GPU barrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BarrierScope {
    Subgroup,
    Workgroup,
}

/// Unified RVSDG node operation.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum NodeKind {
    /// 32-bit signed integer constant.
    ConstI32(i32),
    /// 32-bit unsigned integer constant.
    ConstU32(u32),
    /// 64-bit signed integer constant.
    ConstI64(i64),
    /// 32-bit IEEE-754 float constant (raw bits).
    ConstF32(u32),
    /// Boolean constant.
    ConstBool(bool),
    /// Unary scalar operation.
    Unary { op: UnaryOp, arg: ValId },
    /// Binary scalar arithmetic/comparison operation.
    Binary { op: BinaryOp, lhs: ValId, rhs: ValId },
    /// Branchless scalar select (`cond ? if_true : if_false`).
    Select { cond: ValId, if_true: ValId, if_false: ValId },
    /// Indexed buffer load threading explicit RVSDG state token: `(buf, idx, state) -> (elem, state)`.
    Load { buf: ValId, idx: ValId, state: ValId },
    /// Indexed buffer store threading explicit RVSDG state token: `(buf, idx, val, state) -> state`.
    Store { buf: ValId, idx: ValId, val: ValId, state: ValId },
    /// Atomic unsigned 32-bit fetch-add on `buf[idx]` threading RVSDG state:
    /// `(buf, idx, val, state) -> (old_u32, state)`.
    AtomicAddU32 { buf: ValId, idx: ValId, val: ValId, state: ValId },
    /// Atomic unsigned 32-bit fetch-min on `buf[idx]` threading RVSDG state:
    /// `(buf, idx, val, state) -> (old_u32, state)`.
    AtomicMinU32 { buf: ValId, idx: ValId, val: ValId, state: ValId },
    /// Atomic unsigned 64-bit fetch-add on `buf[idx]` threading RVSDG state:
    /// `(buf, idx, val, state) -> (old_u64, state)`.
    AtomicAddU64 { buf: ValId, idx: ValId, val: ValId, state: ValId },
    /// Atomic unsigned 64-bit fetch-min on `buf[idx]` threading RVSDG state:
    /// `(buf, idx, val, state) -> (old_u64, state)`.
    AtomicMinU64 { buf: ValId, idx: ValId, val: ValId, state: ValId },
    /// Atomic 32-bit compare-and-swap on `buf[idx]` threading RVSDG state:
    /// `(buf, idx, expected, desired, state) -> (old_u32, state)`.
    AtomicCasU32 { buf: ValId, idx: ValId, expected: ValId, desired: ValId, state: ValId },
    /// Struct-of-Arrays column field load `(base_col_ptr, field_index, idx, state) -> (elem, state)`.
    SoaField { base: ValId, field_index: u16, idx: ValId, state: ValId },
    /// GPU global invocation ID along axis `0 = x`, `1 = y`, `2 = z` (`Uniformity::Divergent`).
    GpuThreadId { axis: u8 },
    /// GPU execution-grid builtin coordinate along axis `0 = x`, `1 = y`, `2 = z`.
    GpuBuiltin { kind: GpuBuiltinKind, axis: u8 },
    /// Execution and memory barrier threading state. The control context must be uniform
    /// across all participants in the scope.
    Barrier { state: ValId, scope: BarrierScope },
    /// Structured Gamma conditional (`If`): runs `then_region` or `else_region` on `inputs`.
    If { cond: ValId, inputs: RangeU32, then_region: RegionId, else_region: RegionId },
    /// Structured multi-way Gamma (`Switch`).
    Switch { scrutinee: ValId, inputs: RangeU32, arms: RangeU32, default_region: RegionId },
    /// Structured counted Theta loop (`For`): `iv` iterates `[start, end)` by `step`; `body_region`
    /// takes `(iv, init_vals...)` and yields updated `(init_vals...)`.
    For {
        start: ValId,
        end: ValId,
        step: ValId,
        init_vals: RangeU32,
        body_region: RegionId,
        unroll_hint: u8,
    },
    /// Structured general Theta loop (`While`): `cond_region` takes loop-carried vals and yields
    /// `Bool`; `body_region` takes loop-carried vals and yields updated loop-carried vals.
    While { init_vals: RangeU32, cond_region: RegionId, body_region: RegionId },
    /// Opens a zero-copy structured stream of `len` elements from buffer `buf`.
    Source { buf: ValId, len: u32, elem: ScalarTy, state: ValId },
    /// Pure elementwise map over a stream (`body_region`: `(elem) -> elem'` or `(lhs, rhs) -> elem'`).
    Map { input: ValId, body_region: RegionId },
    /// Pure predicate filter over a stream (`pred_region`: `(elem) -> Bool`).
    Filter { input: ValId, pred_region: RegionId },
    /// Zips two equal-length streams into a paired stream (`ZippedStream`).
    Zip { lhs: ValId, rhs: ValId },
    /// Associative monoid reduction of a stream to a scalar (`op`, `init`).
    Reduce { input: ValId, op: MonoidOp, init: ValId },
    /// Prefix scan of a stream into `out_buf` (`op`, `init`, `inclusive`).
    Scan { input: ValId, op: MonoidOp, init: ValId, out_buf: ValId, inclusive: bool },
    /// Tiled 2D compute region over `input`.
    Tile {
        input: ValId,
        tile_m: u16,
        tile_n: u16,
        tile_k: u16,
        body_region: RegionId,
        cute_tile: Option<CuteTileAnnotation>,
    },
    /// Structured tensor matmul `[m, k] x [k, n]` (or `[m, k] x [n, k]^T`).
    /// Tile dimensions and storage remain explicit for GPU/ANE target scheduling.
    MatMulTile {
        lhs: ValId,
        rhs: ValId,
        m: u32,
        n: u32,
        k: u32,
        transpose_rhs: bool,
        tile_m: u16,
        tile_n: u16,
        tile_k: u16,
        cute_tile: Option<CuteTileAnnotation>,
    },
    /// Structured online-softmax attention over Q/K/V tensors `[seq_len, head_dim]`.
    /// The enclosing node's numeric policy governs reassociation and accumulation.
    AttentionTile {
        q: ValId,
        k: ValId,
        v: ValId,
        seq_len: u32,
        head_dim: u32,
        causal: bool,
        tile_k: u32,
        scale_bits: u32,
        cute_tile: Option<CuteTileAnnotation>,
    },
    /// Zero-allocation fused single-loop combinator pipeline.
    FusedPipeline {
        source_buf: ValId,
        rhs_buf: Option<ValId>,
        len: u32,
        elem: ScalarTy,
        state: ValId,
        stages: RangeU32,
        sink: FusedSink,
    },
}

/// Top-level RVSDG function descriptor stored in [`AirGpuModule::funcs`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct AirGpuFunc {
    /// Byte slice into [`AirGpuModule::names`].
    pub name: RangeU32,
    /// Root RVSDG region (`RegionKind::FuncRoot`).
    pub root_region: RegionId,
    /// Whether this function is a GPU compute kernel entry point.
    pub is_gpu_kernel: bool,
    /// Workgroup dimensions `[x, y, z]` when `is_gpu_kernel` is `true`.
    pub workgroup_size: [u32; 3],
}

/// SoA column tuple for values: `(ty, uniformity, effects, def)`.
pub type ValColumns = (AirGpuTy, Uniformity, EffectMask, ValDef);

/// SoA column tuple for RVSDG nodes: `(kind, outputs, effects, uniformity, policy)`.
pub type NodeColumns = (NodeKind, RangeU32, EffectMask, Uniformity, NumericPolicy);

/// SoA column tuple for RVSDG regions: `(kind, params, nodes, results)`.
pub type RegionColumns = (RegionKind, RangeU32, RangeU32, RangeU32);

/// Unified RVSDG module backed by zero-stored-allocator branded SoA tables (`UnmanagedSoa` +
/// `UnmanagedVec` + `UnmanagedString`).
pub struct AirGpuModule<'id> {
    /// Function descriptors.
    pub funcs: UnmanagedVec<'id, AirGpuFunc>,
    /// CuTe storage contracts for shared-memory root bindings, keyed by parameter value.
    pub shared_tiles: UnmanagedVec<'id, (ValId, CuteTileAnnotation)>,
    /// UTF-8 name pool for function identifiers.
    pub names: UnmanagedString<'id>,
    /// SoA value table: `(AirGpuTy, Uniformity, EffectMask, ValDef)`.
    pub vals: UnmanagedSoa<'id, ValColumns>,
    /// SoA node table: `(NodeKind, RangeU32 /* outputs */, EffectMask, Uniformity, NumericPolicy)`.
    pub nodes: UnmanagedSoa<'id, NodeColumns>,
    /// SoA region table: `(RegionKind, RangeU32 /* params */, RangeU32 /* nodes */, RangeU32 /* results */)`.
    pub regions: UnmanagedSoa<'id, RegionColumns>,
    /// Flat `ValId` pool for region params, region results, node outputs, and structured inputs.
    pub val_pool: UnmanagedVec<'id, ValId>,
    /// Flat field type pool for tuple types.
    pub type_pool: UnmanagedVec<'id, AirGpuTy>,
    /// Flat `NodeId` pool for region node lists.
    pub node_pool: UnmanagedVec<'id, NodeId>,
    /// Flat `SwitchArm` pool for [`NodeKind::Switch`].
    pub switch_arms: UnmanagedVec<'id, SwitchArm>,
    /// Flat `FusedStage` pool for [`NodeKind::FusedPipeline`].
    pub fused_stages: UnmanagedVec<'id, FusedStage>,
    /// Compile-time erased Cypress linear async event table (`Signal` / `Wait` edges).
    pub events: EventArray<'id>,
}

impl<'id> AirGpuModule<'id> {
    /// Creates an empty zero-allocation RVSDG module.
    #[inline]
    pub const fn new() -> Self {
        Self {
            funcs: UnmanagedVec::new(),
            shared_tiles: UnmanagedVec::new(),
            names: UnmanagedString::new(),
            vals: UnmanagedSoa::new(),
            nodes: UnmanagedSoa::new(),
            regions: UnmanagedSoa::new(),
            val_pool: UnmanagedVec::new(),
            type_pool: UnmanagedVec::new(),
            node_pool: UnmanagedVec::new(),
            switch_arms: UnmanagedVec::new(),
            fused_stages: UnmanagedVec::new(),
            events: EventArray::new(),
        }
    }

    /// Number of functions in this module.
    #[inline]
    pub fn func_count(&self) -> usize {
        self.funcs.len()
    }

    /// Returns the declared tile storage for a shared-memory parameter.
    pub fn shared_tile(&self, param: ValId) -> Option<CuteTileAnnotation> {
        self.shared_tiles.as_slice().iter().find_map(|&(id, tile)| (id == param).then_some(tile))
    }

    /// Number of RVSDG nodes across all regions.
    #[inline]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Number of RVSDG regions.
    #[inline]
    pub fn region_count(&self) -> usize {
        self.regions.len()
    }

    /// Number of RVSDG values.
    #[inline]
    pub fn val_count(&self) -> usize {
        self.vals.len()
    }

    /// Name string of `func`.
    #[inline]
    pub fn func_name(&self, func: &AirGpuFunc) -> &str {
        self.names.as_str().get(func.name.as_range()).unwrap_or("")
    }

    // ---- Value column accessors ----

    #[inline]
    pub fn val_tys(&self) -> &[AirGpuTy] {
        self.vals.column::<0>()
    }

    #[inline]
    pub fn val_uniformities(&self) -> &[Uniformity] {
        self.vals.column::<1>()
    }

    #[inline]
    pub fn val_effects(&self) -> &[EffectMask] {
        self.vals.column::<2>()
    }

    #[inline]
    pub fn val_defs(&self) -> &[ValDef] {
        self.vals.column::<3>()
    }

    #[inline]
    pub fn val_ty(&self, v: ValId) -> Option<AirGpuTy> {
        self.val_tys().get(v.index()).copied()
    }

    #[inline]
    pub fn val_uniformity(&self, v: ValId) -> Option<Uniformity> {
        self.val_uniformities().get(v.index()).copied()
    }

    // ---- Node column accessors ----

    #[inline]
    pub fn node_kinds(&self) -> &[NodeKind] {
        self.nodes.column::<0>()
    }

    #[inline]
    pub fn node_output_ranges(&self) -> &[RangeU32] {
        self.nodes.column::<1>()
    }

    #[inline]
    pub fn node_effects(&self) -> &[EffectMask] {
        self.nodes.column::<2>()
    }

    #[inline]
    pub fn node_uniformities(&self) -> &[Uniformity] {
        self.nodes.column::<3>()
    }

    #[inline]
    pub fn node_policies(&self) -> &[NumericPolicy] {
        self.nodes.column::<4>()
    }

    #[inline]
    pub fn node_kind(&self, n: NodeId) -> Option<NodeKind> {
        self.node_kinds().get(n.index()).copied()
    }

    #[inline]
    pub fn node_outputs(&self, n: NodeId) -> &[ValId] {
        let Some(&range) = self.node_output_ranges().get(n.index()) else {
            return &[];
        };
        self.val_slice(range)
    }

    // ---- Region column accessors ----

    #[inline]
    pub fn region_kinds(&self) -> &[RegionKind] {
        self.regions.column::<0>()
    }

    #[inline]
    pub fn region_param_ranges(&self) -> &[RangeU32] {
        self.regions.column::<1>()
    }

    #[inline]
    pub fn region_node_ranges(&self) -> &[RangeU32] {
        self.regions.column::<2>()
    }

    #[inline]
    pub fn region_result_ranges(&self) -> &[RangeU32] {
        self.regions.column::<3>()
    }

    #[inline]
    pub fn region_params(&self, r: RegionId) -> &[ValId] {
        let Some(&range) = self.region_param_ranges().get(r.index()) else {
            return &[];
        };
        self.val_slice(range)
    }

    #[inline]
    pub fn region_nodes(&self, r: RegionId) -> &[NodeId] {
        let Some(&range) = self.region_node_ranges().get(r.index()) else {
            return &[];
        };
        self.node_slice(range)
    }

    #[inline]
    pub fn region_results(&self, r: RegionId) -> &[ValId] {
        let Some(&range) = self.region_result_ranges().get(r.index()) else {
            return &[];
        };
        self.val_slice(range)
    }

    // ---- Flat pool slices ----

    #[inline]
    pub fn val_slice(&self, range: RangeU32) -> &[ValId] {
        self.val_pool.as_slice().get(range.as_range()).unwrap_or(&[])
    }

    #[inline]
    pub fn type_slice(&self, range: RangeU32) -> &[AirGpuTy] {
        self.type_pool.as_slice().get(range.as_range()).unwrap_or(&[])
    }

    #[inline]
    pub fn node_slice(&self, range: RangeU32) -> &[NodeId] {
        self.node_pool.as_slice().get(range.as_range()).unwrap_or(&[])
    }

    #[inline]
    pub fn switch_arm_slice(&self, range: RangeU32) -> &[SwitchArm] {
        self.switch_arms.as_slice().get(range.as_range()).unwrap_or(&[])
    }

    #[inline]
    pub fn fused_stage_slice(&self, range: RangeU32) -> &[FusedStage] {
        self.fused_stages.as_slice().get(range.as_range()).unwrap_or(&[])
    }

    // ---- Builder mutation helpers ----

    /// Interns a function name string and returns its [`RangeU32`].
    pub fn push_name<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.names.len());
        self.names.push_str(alloc, name);
        RangeU32::new(start, usize_to_u32_sat(name.len()))
    }

    /// Appends a slice of `ValId`s to [`Self::val_pool`] and returns its range.
    pub fn push_val_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        vals: &[ValId],
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.val_pool.len());
        for &v in vals {
            self.val_pool.push(alloc, v);
        }
        RangeU32::new(start, usize_to_u32_sat(vals.len()))
    }

    /// Appends tuple field types and returns their range.
    pub fn push_type_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        types: &[AirGpuTy],
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.type_pool.len());
        self.type_pool.extend_from_slice(alloc, types);
        RangeU32::new(start, usize_to_u32_sat(types.len()))
    }

    /// Appends a slice of `NodeId`s to [`Self::node_pool`] and returns its range.
    pub fn push_node_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        nodes: &[NodeId],
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.node_pool.len());
        for &n in nodes {
            self.node_pool.push(alloc, n);
        }
        RangeU32::new(start, usize_to_u32_sat(nodes.len()))
    }

    /// Appends switch arms to [`Self::switch_arms`] and returns their range.
    pub fn push_switch_arms<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        arms: &[SwitchArm],
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.switch_arms.len());
        for &arm in arms {
            self.switch_arms.push(alloc, arm);
        }
        RangeU32::new(start, usize_to_u32_sat(arms.len()))
    }

    /// Appends fused stages to [`Self::fused_stages`] and returns their range.
    pub fn push_fused_stages<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        stages: &[FusedStage],
    ) -> RangeU32 {
        let start = usize_to_u32_sat(self.fused_stages.len());
        for &st in stages {
            self.fused_stages.push(alloc, st);
        }
        RangeU32::new(start, usize_to_u32_sat(stages.len()))
    }

    /// Allocates a new region slot with formal parameters `(ty, uniformity, effects)`.
    ///
    /// Nodes and results are sealed via [`Self::seal_region`].
    pub fn create_region<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        kind: RegionKind,
        param_specs: &[(AirGpuTy, Uniformity, EffectMask)],
    ) -> RegionId {
        let rid = RegionId(usize_to_u32_sat(self.regions.len()));
        let p_start = usize_to_u32_sat(self.val_pool.len());
        for (i, &(ty, unif, eff)) in param_specs.iter().enumerate() {
            let vid = ValId(usize_to_u32_sat(self.vals.len()));
            self.vals.push(
                alloc,
                (ty, unif, eff, ValDef::RegionParam { region: rid, index: usize_to_u16_sat(i) }),
            );
            self.val_pool.push(alloc, vid);
        }
        let params = RangeU32::new(p_start, usize_to_u32_sat(param_specs.len()));
        self.regions.push(alloc, (kind, params, RangeU32::EMPTY, RangeU32::EMPTY));
        rid
    }

    /// Seals `region` with its ordered node list and result values.
    pub fn seal_region<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        region: RegionId,
        nodes: &[NodeId],
        results: &[ValId],
    ) {
        let node_range = self.push_node_list(alloc, nodes);
        let res_range = self.push_val_list(alloc, results);
        if let Some(slot) = self.regions.column_mut::<2>().get_mut(region.index()) {
            *slot = node_range;
        }
        if let Some(slot) = self.regions.column_mut::<3>().get_mut(region.index()) {
            *slot = res_range;
        }
    }

    /// Appends an RVSDG node with output port specs `(ty, uniformity, effects)`.
    pub fn push_node<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        kind: NodeKind,
        effects: EffectMask,
        uniformity: Uniformity,
        policy: NumericPolicy,
        out_specs: &[(AirGpuTy, Uniformity, EffectMask)],
    ) -> NodeId {
        let nid = NodeId(usize_to_u32_sat(self.nodes.len()));
        let out_start = usize_to_u32_sat(self.val_pool.len());
        for (i, &(ty, unif, eff)) in out_specs.iter().enumerate() {
            let vid = ValId(usize_to_u32_sat(self.vals.len()));
            self.vals.push(
                alloc,
                (ty, unif, eff, ValDef::NodeOutput { node: nid, output: usize_to_u16_sat(i) }),
            );
            self.val_pool.push(alloc, vid);
        }
        let outputs = RangeU32::new(out_start, usize_to_u32_sat(out_specs.len()));
        self.nodes.push(alloc, (kind, outputs, effects, uniformity, policy));
        nid
    }

    /// Registers a function in [`Self::funcs`] and returns its index.
    pub fn push_func<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: &str,
        root_region: RegionId,
        is_gpu_kernel: bool,
        workgroup_size: [u32; 3],
    ) -> usize {
        let name_range = self.push_name(alloc, name);
        let idx = self.funcs.len();
        self.funcs.push(
            alloc,
            AirGpuFunc { name: name_range, root_region, is_gpu_kernel, workgroup_size },
        );
        idx
    }

    /// Returns the first output [`ValId`] of `node`, if any.
    #[inline]
    pub fn first_output(&self, node: NodeId) -> Option<ValId> {
        self.node_outputs(node).first().copied()
    }

    /// Declares and signals a fresh linear async [`EventId`] on [`Self::events`].
    #[inline]
    pub fn signal_event<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        producer_node: NodeId,
        proc_kind: ProcKind,
    ) -> EventId {
        self.events.push_signal(alloc, producer_node, proc_kind)
    }

    /// Records a linear async wait on [`Self::events`] making `consumer_node` await `event`.
    #[inline]
    pub fn wait_event<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        event: EventId,
        consumer_node: NodeId,
        proc_kind: ProcKind,
    ) {
        self.events.push_wait(alloc, event, consumer_node, proc_kind);
    }

    /// Recorded asynchronous signal and wait operations, in insertion order.
    #[inline]
    pub fn event_ops(&self) -> &[EventOp] {
        self.events.as_slice()
    }

    /// Visits every operand [`ValId`] referenced directly by `kind`.
    pub fn for_each_node_val(&self, kind: NodeKind, mut f: impl FnMut(ValId)) {
        match kind {
            NodeKind::ConstI32(_)
            | NodeKind::ConstU32(_)
            | NodeKind::ConstI64(_)
            | NodeKind::ConstF32(_)
            | NodeKind::ConstBool(_)
            | NodeKind::GpuThreadId { .. }
            | NodeKind::GpuBuiltin { .. } => {}
            NodeKind::Unary { arg, .. } => f(arg),
            NodeKind::Binary { lhs, rhs, .. } => {
                f(lhs);
                f(rhs);
            }
            NodeKind::Select { cond, if_true, if_false } => {
                f(cond);
                f(if_true);
                f(if_false);
            }
            NodeKind::Load { buf, idx, state }
            | NodeKind::SoaField { base: buf, idx, state, .. } => {
                f(buf);
                f(idx);
                f(state);
            }
            NodeKind::Store { buf, idx, val, state }
            | NodeKind::AtomicAddU32 { buf, idx, val, state }
            | NodeKind::AtomicMinU32 { buf, idx, val, state }
            | NodeKind::AtomicAddU64 { buf, idx, val, state }
            | NodeKind::AtomicMinU64 { buf, idx, val, state } => {
                f(buf);
                f(idx);
                f(val);
                f(state);
            }
            NodeKind::AtomicCasU32 { buf, idx, expected, desired, state } => {
                f(buf);
                f(idx);
                f(expected);
                f(desired);
                f(state);
            }
            NodeKind::Barrier { state, .. } => f(state),
            NodeKind::If { cond, inputs, .. } => {
                f(cond);
                for &v in self.val_slice(inputs) {
                    f(v);
                }
            }
            NodeKind::Switch { scrutinee, inputs, .. } => {
                f(scrutinee);
                for &v in self.val_slice(inputs) {
                    f(v);
                }
            }
            NodeKind::For { start, end, step, init_vals, .. } => {
                f(start);
                f(end);
                f(step);
                for &v in self.val_slice(init_vals) {
                    f(v);
                }
            }
            NodeKind::While { init_vals, .. } => {
                for &v in self.val_slice(init_vals) {
                    f(v);
                }
            }
            NodeKind::Source { buf, state, .. } => {
                f(buf);
                f(state);
            }
            NodeKind::Map { input, .. }
            | NodeKind::Filter { input, .. }
            | NodeKind::Tile { input, .. } => f(input),
            NodeKind::MatMulTile { lhs, rhs, .. } | NodeKind::Zip { lhs, rhs } => {
                f(lhs);
                f(rhs);
            }
            NodeKind::AttentionTile { q, k, v, .. } => {
                f(q);
                f(k);
                f(v);
            }
            NodeKind::Reduce { input, init, .. } => {
                f(input);
                f(init);
            }
            NodeKind::Scan { input, init, out_buf, .. } => {
                f(input);
                f(init);
                f(out_buf);
            }
            NodeKind::FusedPipeline { source_buf, rhs_buf, state, sink, .. } => {
                f(source_buf);
                if let Some(rb) = rhs_buf {
                    f(rb);
                }
                f(state);
                match sink {
                    FusedSink::Reduce { init, .. } => f(init),
                    FusedSink::Scan { init, out_buf, .. } => {
                        f(init);
                        f(out_buf);
                    }
                    FusedSink::Store { out_buf } => f(out_buf),
                }
            }
        }
    }

    /// Frees every SoA table and side pool owned by this module in `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.funcs.free(alloc);
        self.shared_tiles.free(alloc);
        self.names.free(alloc);
        self.vals.free(alloc);
        self.nodes.free(alloc);
        self.regions.free(alloc);
        self.val_pool.free(alloc);
        self.type_pool.free(alloc);
        self.node_pool.free(alloc);
        self.switch_arms.free(alloc);
        self.fused_stages.free(alloc);
        self.events.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AirGpuModule<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
