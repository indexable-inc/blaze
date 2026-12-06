//! Core RVSDG (Regionalized Value State Dependence Graph) representation for `blaze-hlir`.
//!
//! All tables use zero-stored-allocator SoA storage ([`UnmanagedSoa`], [`UnmanagedVec`],
//! [`UnmanagedString`]) with explicit [`BrandedAlloc`] growth and [`DropWith`] teardown.

use core::alloc::Allocator;
use core::ops::{BitAnd, BitOr};

use blaze_own::{BrandedAlloc, DropWith, UnmanagedSoa, UnmanagedString, UnmanagedVec};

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

/// Contiguous slice `[start .. start + len)` inside one of [`HlirModule`]'s flat side tables.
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

/// Dense typed handle to a value port in [`HlirModule`]'s value SoA table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct ValId(pub u32);

impl ValId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Dense typed handle to an RVSDG node in [`HlirModule`]'s node SoA table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct NodeId(pub u32);

impl NodeId {
    #[inline]
    pub fn index(self) -> usize {
        u32_to_usize(self.0)
    }
}

/// Dense typed handle to an RVSDG region in [`HlirModule`]'s region SoA table.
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
/// Verified linear and deadlock-free by [`crate::verify::verify_module`] so forgotten
/// `.commit()` / `.wait()` barriers are statically impossible, and erased to zero runtime
/// metadata overhead during lowering.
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
    #[blaze::consumes]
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
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Scalar element types shared across CPU LIR and structured GPU targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ScalarTy {
    Bool = 0,
    I32 = 1,
    U32 = 2,
    I64 = 3,
    U64 = 4,
    F32 = 5,
    F64 = 6,
}

impl ScalarTy {
    #[inline]
    pub const fn is_int(self) -> bool {
        matches!(self, Self::I32 | Self::U32 | Self::I64 | Self::U64)
    }

    #[inline]
    pub const fn is_signed_int(self) -> bool {
        matches!(self, Self::I32 | Self::I64)
    }

    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    #[inline]
    pub const fn byte_width(self) -> u32 {
        match self {
            Self::Bool => 1,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }

    #[inline]
    pub const fn align_log2(self) -> u8 {
        match self {
            Self::Bool => 0,
            Self::I32 | Self::U32 | Self::F32 => 2,
            Self::I64 | Self::U64 | Self::F64 => 3,
        }
    }
}

/// GPU/CPU pointer address space.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AddrSpace {
    Generic = 0,
    Device = 1,
    Workgroup = 2,
    Uniform = 3,
}

/// High-level RVSDG value type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum HlirTy {
    /// Scalar boolean, integer, or floating-point value.
    Scalar(ScalarTy),
    /// Explicit RVSDG linear state/effect token threading memory & barrier order.
    State,
    /// Typed buffer/slice pointer in `space`.
    Ptr { elem: ScalarTy, space: AddrSpace },
    /// Structured zero-allocation element stream for functional combinator fusion.
    Stream { elem: ScalarTy, len: u32 },
    /// Paired zipped stream produced by [`NodeKind::Zip`].
    ZippedStream { lhs: ScalarTy, rhs: ScalarTy, len: u32 },
    /// 2D compute tile descriptor.
    Tile { elem: ScalarTy, rows: u16, cols: u16 },
}

impl HlirTy {
    pub const BOOL: Self = Self::Scalar(ScalarTy::Bool);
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
            Self::State
            | Self::Ptr { .. }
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
            Self::Scalar(_)
            | Self::State
            | Self::Ptr { .. }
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
    /// Identical across every lane in a hardware subgroup/simdgroup.
    SubgroupUniform = 1,
    /// May vary per thread/invocation (e.g. derived from `GpuThreadId`).
    ThreadVarying = 2,
}

impl Uniformity {
    /// Lattice join: the least-uniform of `self` and `other`.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::ThreadVarying, _) | (_, Self::ThreadVarying) => Self::ThreadVarying,
            (Self::SubgroupUniform, _) | (_, Self::SubgroupUniform) => Self::SubgroupUniform,
            (Self::Uniform, Self::Uniform) => Self::Uniform,
        }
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

/// Numeric contract controlling floating-point reassociation and FMA contraction.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct NumericPolicy {
    pub reassociate: bool,
    pub contract_fma: bool,
    pub fast_exp_ulp: u8,
    pub deterministic: bool,
}

impl NumericPolicy {
    pub const STRICT: Self = Self {
        reassociate: false,
        contract_fma: false,
        fast_exp_ulp: 0,
        deterministic: true,
    };

    pub const RELAXED: Self = Self {
        reassociate: true,
        contract_fma: true,
        fast_exp_ulp: 2,
        deterministic: false,
    };

    #[inline]
    pub const fn to_bits(self) -> u16 {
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
        bits | u16::from_le_bytes([0, self.fast_exp_ulp])
    }
}

impl Default for NumericPolicy {
    #[inline]
    fn default() -> Self {
        Self::STRICT
    }
}

/// Associative reduction / scan monoid.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MonoidOp {
    Add = 0,
    Mul = 1,
    Min = 2,
    Max = 3,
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
    /// Struct-of-Arrays column field load `(base_col_ptr, field_index, idx, state) -> (elem, state)`.
    SoaField { base: ValId, field_index: u16, idx: ValId, state: ValId },
    /// GPU global invocation ID along axis `0 = x`, `1 = y`, `2 = z` (`Uniformity::ThreadVarying`).
    GpuThreadId { axis: u8 },
    /// GPU execution-grid builtin coordinate along axis `0 = x`, `1 = y`, `2 = z`.
    GpuBuiltin { kind: GpuBuiltinKind, axis: u8 },
    /// Workgroup execution & memory barrier (`state -> state`; requires `Uniform` control context).
    Barrier { state: ValId },
    /// Structured Gamma conditional (`If`): runs `then_region` or `else_region` on `inputs`.
    If {
        cond: ValId,
        inputs: RangeU32,
        then_region: RegionId,
        else_region: RegionId,
    },
    /// Structured multi-way Gamma (`Switch`).
    Switch {
        scrutinee: ValId,
        inputs: RangeU32,
        arms: RangeU32,
        default_region: RegionId,
    },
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
    While {
        init_vals: RangeU32,
        cond_region: RegionId,
        body_region: RegionId,
    },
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
    Tile { input: ValId, tile_m: u16, tile_n: u16, tile_k: u16, body_region: RegionId },
    /// Zero-allocation fused single-loop combinator pipeline produced by [`crate::fuse::fuse_module`].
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

/// Top-level RVSDG function descriptor stored in [`HlirModule::funcs`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct HlirFunc {
    /// Byte slice into [`HlirModule::names`].
    pub name: RangeU32,
    /// Root RVSDG region (`RegionKind::FuncRoot`).
    pub root_region: RegionId,
    /// Whether this function is a GPU compute kernel entry point.
    pub is_gpu_kernel: bool,
    /// Workgroup dimensions `[x, y, z]` when `is_gpu_kernel` is `true`.
    pub workgroup_size: [u32; 3],
}

/// SoA column tuple for values: `(ty, uniformity, effects, def)`.
pub type ValColumns = (HlirTy, Uniformity, EffectMask, ValDef);

/// SoA column tuple for RVSDG nodes: `(kind, outputs, effects, uniformity, policy)`.
pub type NodeColumns = (NodeKind, RangeU32, EffectMask, Uniformity, NumericPolicy);

/// SoA column tuple for RVSDG regions: `(kind, params, nodes, results)`.
pub type RegionColumns = (RegionKind, RangeU32, RangeU32, RangeU32);

/// Unified RVSDG module backed by zero-stored-allocator branded SoA tables (`UnmanagedSoa` +
/// `UnmanagedVec` + `UnmanagedString`).
pub struct HlirModule<'id> {
    /// Function descriptors.
    pub funcs: UnmanagedVec<'id, HlirFunc>,
    /// UTF-8 name pool for function identifiers.
    pub names: UnmanagedString<'id>,
    /// SoA value table: `(HlirTy, Uniformity, EffectMask, ValDef)`.
    pub vals: UnmanagedSoa<'id, ValColumns>,
    /// SoA node table: `(NodeKind, RangeU32 /* outputs */, EffectMask, Uniformity, NumericPolicy)`.
    pub nodes: UnmanagedSoa<'id, NodeColumns>,
    /// SoA region table: `(RegionKind, RangeU32 /* params */, RangeU32 /* nodes */, RangeU32 /* results */)`.
    pub regions: UnmanagedSoa<'id, RegionColumns>,
    /// Flat `ValId` pool for region params, region results, node outputs, and structured inputs.
    pub val_pool: UnmanagedVec<'id, ValId>,
    /// Flat `NodeId` pool for region node lists.
    pub node_pool: UnmanagedVec<'id, NodeId>,
    /// Flat `SwitchArm` pool for [`NodeKind::Switch`].
    pub switch_arms: UnmanagedVec<'id, SwitchArm>,
    /// Flat `FusedStage` pool for [`NodeKind::FusedPipeline`].
    pub fused_stages: UnmanagedVec<'id, FusedStage>,
    /// Compile-time erased Cypress linear async event table (`Signal` / `Wait` edges).
    pub events: EventArray<'id>,
}

impl<'id> HlirModule<'id> {
    /// Creates an empty zero-allocation RVSDG module.
    #[inline]
    pub const fn new() -> Self {
        Self {
            funcs: UnmanagedVec::new(),
            names: UnmanagedString::new(),
            vals: UnmanagedSoa::new(),
            nodes: UnmanagedSoa::new(),
            regions: UnmanagedSoa::new(),
            val_pool: UnmanagedVec::new(),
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
    pub fn func_name(&self, func: &HlirFunc) -> &str {
        self.names.as_str().get(func.name.as_range()).unwrap_or("")
    }

    // ---- Value column accessors ----

    #[inline]
    pub fn val_tys(&self) -> &[HlirTy] {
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
    pub fn val_ty(&self, v: ValId) -> Option<HlirTy> {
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
    pub fn push_name<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>, name: &str) -> RangeU32 {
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
        param_specs: &[(HlirTy, Uniformity, EffectMask)],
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
        out_specs: &[(HlirTy, Uniformity, EffectMask)],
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
            HlirFunc { name: name_range, root_region, is_gpu_kernel, workgroup_size },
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
            NodeKind::Store { buf, idx, val, state } => {
                f(buf);
                f(idx);
                f(val);
                f(state);
            }
            NodeKind::Barrier { state } => f(state),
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
            NodeKind::Zip { lhs, rhs } => {
                f(lhs);
                f(rhs);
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
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.funcs.free(alloc);
        self.names.free(alloc);
        self.vals.free(alloc);
        self.nodes.free(alloc);
        self.regions.free(alloc);
        self.val_pool.free(alloc);
        self.node_pool.free(alloc);
        self.switch_arms.free(alloc);
        self.fused_stages.free(alloc);
        self.events.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for HlirModule<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
