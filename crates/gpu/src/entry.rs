//! What an entry point's signature says, as data: each parameter's kind (from its type, through
//! [`Param`]), the varyings' fields (through [`Varying`]), what it returns (through [`Output`]),
//! and the slot each resource is bound at, assigned by [`layout`], the one home of that rule.
//!
//! `#[gpu::vertex]`, `#[gpu::fragment]` and `#[gpu::kernel]` write, next to the function, a module
//! of its name holding its [`EntryDesc`] (`ENTRY`) and one [`Slot`] per resource parameter, named
//! like the parameter. The host binds through those; the device backend reads the same constants by
//! const evaluation, so the two can't number differently.

use crate::mat::{Mat2, Mat3, Mat4};
use crate::vec::{IVec2, IVec3, IVec4, UVec2, UVec3, UVec4, Vec2, Vec3, Vec4};
use core::cell::UnsafeCell;
use core::marker::PhantomData;
use core::ops::Deref;
use core::sync::atomic::{AtomicBool, Ordering};

/// Which stage an entry point is.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Stage {
    Vertex,
    Fragment,
    /// A compute kernel, run by workgroups of `x * y * z` threads.
    Compute { x: u32, y: u32, z: u32 },
}

/// The scalar or vector type of a value that crosses an interface.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ValueTy {
    F32,
    Vec2,
    Vec3,
    Vec4,
    U32,
    UVec2,
    UVec3,
    UVec4,
    I32,
    IVec2,
    IVec3,
    IVec4,
}

impl ValueTy {
    /// Whether this type is an integer scalar or vector (which must use `Flat` interpolation).
    #[inline]
    pub const fn is_integer(self) -> bool {
        matches!(
            self,
            Self::U32
                | Self::UVec2
                | Self::UVec3
                | Self::UVec4
                | Self::I32
                | Self::IVec2
                | Self::IVec3
                | Self::IVec4
        )
    }
}

/// How a varying is carried from the vertex stage's corners to a fragment.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Interp {
    /// Interpolated with perspective (the default for unmarked varying fields).
    Perspective,
    /// Interpolated in screen space (`center_no_perspective` in MSL, `linear` in WGSL).
    Linear,
    /// The provoking vertex's value (`flat` in MSL and WGSL).
    Flat,
}

/// What one field of a varyings struct is.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FieldKind {
    /// The clip position out of the vertex stage, the fragment's window position into the fragment
    /// stage (`SV_Position`).
    Position,
    /// A user value at the next location.
    Value { ty: ValueTy, interp: Interp },
}

/// One field of a varyings struct, with the location [`layout_fields`] gave it (`None` for
/// [`FieldKind::Position`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: &'static str,
    pub kind: FieldKind,
    pub location: Option<u32>,
}

/// What one parameter of an entry point is.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The vertex's index in the draw (`SV_VertexID`).
    VertexIndex,
    /// The instance's index in the draw (`SV_InstanceID`).
    InstanceIndex,
    /// The interpolants, into the fragment stage.
    Varyings(&'static [Field]),
    /// A uniform buffer holding one `T` of this size (`&T`, `ConstantBuffer<T>`).
    Uniform { size: u32 },
    /// A read-only storage buffer of `T`s this far apart (`&[T]`, `StructuredBuffer<T>`).
    Storage { stride: u32 },
    /// A sampled 2D texture of four floats (`Texture2D<float4>`).
    Texture2d,
    /// A write-only 2D storage texture of four floats (`texture2d<float, access::write>` / `texture_storage_2d`).
    Texture2dWrite,
    /// A sampler (`SamplerState`).
    Sampler,
    /// The thread's identity, into a kernel (`SV_DispatchThreadID`, `SV_GroupThreadID`,
    /// `SV_GroupID`).
    Thread,
    /// A storage buffer of `T`s this far apart that a kernel reads and writes (`&RawOut<T>`,
    /// `RWStructuredBuffer<T>`).
    RawOut { stride: u32 },
    /// A top-level acceleration structure, for ray queries (`&Tlas`,
    /// `RaytracingAccelerationStructure`).
    Tlas,
}

/// What an entry point returns.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Out {
    /// A vertex stage's varyings.
    Varyings(&'static [Field]),
    /// A fragment stage's colour, into colour attachment 0 (`SV_Target`).
    Color,
    /// Nothing: a kernel's `()`.
    Nothing,
}

/// The argument table a resource is bound in: Metal's three, which Vulkan and WebGPU flatten
/// into one binding space per group.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Table {
    /// A built-in or the varyings: no slot.
    None,
    Buffer,
    Texture,
    Sampler,
}

/// Where a parameter is bound.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Slot {
    pub table: Table,
    pub index: u32,
}

impl Slot {
    /// The index, for an API that takes a `usize` (Metal's `atIndex:`).
    #[inline]
    pub const fn index(self) -> usize {
        self.index as usize
    }
}

/// Access marker for a read-only uniform/constant buffer (`&T`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct UniformAccess;

/// Access marker for a read-only storage buffer (`&[T]`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadOnly;

/// Access marker for a read-write storage buffer (`&RawOut<T>`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadWrite;

/// Access marker for a top-level ray-tracing acceleration structure (`&Tlas`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct TlasAccess;

/// Access marker for a sampled/readable 2D texture (`&Texture2d`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct TextureRead;

/// Access marker for a writable 2D storage texture (`&Texture2dWrite`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct TextureWrite;

/// Access marker for a texture sampler (`&Sampler`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct SamplerAccess;

/// A statically typed binding slot carrying the bound resource's element/resource type `T` and its
/// access mode `A` (e.g. [`UniformAccess`], [`ReadOnly`], [`ReadWrite`], [`TlasAccess`],
/// [`TextureRead`], [`TextureWrite`], [`SamplerAccess`]).
///
/// Generated inside `pub mod typed` for every `#[gpu::kernel]`, `#[gpu::vertex]`, and
/// `#[gpu::fragment]` entry point so host encoders enforce element types and access modes at
/// compile time.
pub struct TypedSlot<T: ?Sized, A> {
    slot: Slot,
    _marker: PhantomData<fn() -> (*const T, A)>,
}

impl<T: ?Sized, A> Copy for TypedSlot<T, A> {}

impl<T: ?Sized, A> Clone for TypedSlot<T, A> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized, A> core::fmt::Debug for TypedSlot<T, A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TypedSlot").field("slot", &self.slot).finish()
    }
}

impl<T: ?Sized, A> PartialEq for TypedSlot<T, A> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.slot == other.slot
    }
}

impl<T: ?Sized, A> Eq for TypedSlot<T, A> {}

impl<T: ?Sized, A> TypedSlot<T, A> {
    /// Wraps a raw [`Slot`] with compile-time element type `T` and access marker `A`.
    #[inline]
    pub const fn new(slot: Slot) -> Self {
        Self { slot, _marker: PhantomData }
    }

    /// The underlying untyped [`Slot`].
    #[inline]
    pub const fn slot(self) -> Slot {
        self.slot
    }

    /// The slot index, for an API that takes a `usize` (Metal's `atIndex:`).
    #[inline]
    pub const fn index(self) -> usize {
        self.slot.index()
    }
}

/// Maps a GPU resource pointee type (`T: Pod`, `[T]`, [`RawOut<T>`], [`crate::ray::Tlas`],
/// [`Texture2d`], [`Texture2dWrite`], [`Sampler`]) to its compile-time [`TypedSlot`] element type
/// and access marker.
pub trait ResourceParam {
    type Elem: ?Sized;
    type Access;
}

impl<T: Pod> ResourceParam for T {
    type Elem = T;
    type Access = UniformAccess;
}

impl<T: Pod> ResourceParam for [T] {
    type Elem = [T];
    type Access = ReadOnly;
}

impl<T: Pod> ResourceParam for RawOut<T> {
    type Elem = [T];
    type Access = ReadWrite;
}

impl ResourceParam for crate::ray::Tlas {
    type Elem = crate::ray::Tlas;
    type Access = TlasAccess;
}

impl ResourceParam for Texture2d {
    type Elem = Texture2d;
    type Access = TextureRead;
}

impl ResourceParam for Texture2dWrite {
    type Elem = Texture2dWrite;
    type Access = TextureWrite;
}

impl ResourceParam for Sampler {
    type Elem = Sampler;
    type Access = SamplerAccess;
}

/// One parameter: its name in the Rust signature, its kind and its slot.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ParamDesc {
    pub name: &'static str,
    pub kind: Kind,
    pub slot: Slot,
}

/// An entry point, as its signature says: the host's binding table and the device backend's
/// interface.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct EntryDesc {
    /// The function's name, which is also its name in the device library.
    pub name: &'static str,
    pub stage: Stage,
    pub params: &'static [ParamDesc],
    pub out: Out,
    /// Where the buffer of the storage buffers' sizes in bytes is bound ([`sizes_slot`]), which
    /// the device reads for a slice's length; `None` when the entry binds no storage buffer. The
    /// host writes there one `u32` per storage parameter, in parameter order.
    pub sizes: Option<Slot>,
}

impl EntryDesc {
    /// A kernel's workgroup size, `[x, y, z]`: what the host dispatches by. `None` for a graphics
    /// stage.
    pub const fn threads(&self) -> Option<[u32; 3]> {
        match self.stage {
            Stage::Compute { x, y, z } => Some([x, y, z]),
            Stage::Vertex | Stage::Fragment => None,
        }
    }

    /// The parameter named `name`, if there is one.
    pub const fn param(&self, name: &str) -> Option<&ParamDesc> {
        let mut i = 0;
        while i < self.params.len() {
            if str_eq(self.params[i].name, name) {
                return Some(&self.params[i]);
            }
            i += 1;
        }
        None
    }

    /// Flat Vulkan/WGSL `(group, binding)` for parameter `param_index`: resources are numbered
    /// sequentially `0, 1, 2, ...` in group `0` in parameter order, while built-ins and varyings
    /// return `None`.
    pub const fn wgsl_binding(&self, param_index: usize) -> Option<(u32, u32)> {
        if param_index >= self.params.len() {
            return None;
        }
        if matches!(self.params[param_index].slot.table, Table::None) {
            return None;
        }
        let mut binding = 0u32;
        let mut i = 0usize;
        while i < param_index {
            if !matches!(self.params[i].slot.table, Table::None) {
                binding += 1;
            }
            i += 1;
        }
        Some((0, binding))
    }

    /// Flat Vulkan/WGSL `(group, binding)` for the storage-buffer sizes table, immediately after
    /// the last resource parameter in group `0`, or `None` when this entry binds no storage buffer.
    pub const fn wgsl_sizes_binding(&self) -> Option<(u32, u32)> {
        if self.sizes.is_none() {
            return None;
        }
        let mut binding = 0u32;
        let mut i = 0usize;
        while i < self.params.len() {
            if !matches!(self.params[i].slot.table, Table::None) {
                binding += 1;
            }
            i += 1;
        }
        Some((0, binding))
    }
}

/// The most threads a workgroup holds: Metal's `maxTotalThreadsPerThreadgroup` on every GPU
/// family, and WebGPU's `maxComputeInvocationsPerWorkgroup` limit is at most it.
pub const MAX_THREADS: u32 = 1024;

/// What a stage may take and return; `#[gpu::vertex]`, `#[gpu::fragment]` and `#[gpu::kernel]`
/// evaluate it on the entry they write, so a signature that breaks it fails to compile with the
/// rule it broke.
pub const fn check(e: &EntryDesc) {
    if let Stage::Compute { x, y, z } = e.stage {
        assert!(x > 0 && y > 0 && z > 0, "a kernel's workgroup has at least one thread on each axis");
        assert!(
            x <= MAX_THREADS / y / z,
            "a kernel's workgroup holds at most 1024 threads (Metal's limit on every GPU family)"
        );
    }
    let mut i = 0;
    while i < e.params.len() {
        match (e.stage, e.params[i].kind) {
            (Stage::Vertex, Kind::Varyings(_)) => panic!("a vertex stage takes no varyings: they are what it returns"),
            (Stage::Fragment, Kind::VertexIndex | Kind::InstanceIndex) => {
                panic!("a fragment stage takes no VertexIndex or InstanceIndex: carry it in a Flat varying")
            }
            (Stage::Compute { .. }, Kind::VertexIndex | Kind::InstanceIndex | Kind::Varyings(_)) => {
                panic!("a kernel takes no VertexIndex, InstanceIndex or varyings: its identity is a Thread")
            }
            (Stage::Vertex | Stage::Fragment, Kind::Thread) => panic!("only a kernel (#[gpu::kernel]) takes a Thread"),
            (Stage::Vertex | Stage::Fragment, Kind::RawOut { .. }) => {
                panic!("only a kernel (#[gpu::kernel]) writes a RawOut: a graphics stage's writes are its outputs")
            }
            (Stage::Vertex | Stage::Fragment, Kind::Texture2dWrite) => {
                panic!("only a kernel (#[gpu::kernel]) writes a Texture2dWrite: a graphics stage's writes are its outputs")
            }
            (Stage::Vertex, Kind::VertexIndex | Kind::InstanceIndex)
            | (Stage::Fragment, Kind::Varyings(_))
            | (Stage::Compute { .. }, Kind::Thread | Kind::RawOut { .. } | Kind::Texture2dWrite)
            | (Stage::Vertex | Stage::Fragment | Stage::Compute { .. },
               Kind::Uniform { .. } | Kind::Storage { .. } | Kind::Texture2d | Kind::Sampler | Kind::Tlas) => {}
        }
        i += 1;
    }
    match (e.stage, e.out) {
        (Stage::Vertex, Out::Varyings(fields)) => {
            let (mut i, mut positions) = (0, 0);
            while i < fields.len() {
                if let FieldKind::Position = fields[i].kind {
                    positions += 1;
                }
                i += 1;
            }
            assert!(positions == 1, "a vertex stage's varyings need exactly one Position field");
        }
        (Stage::Vertex, Out::Color) => panic!("a vertex stage returns a #[derive(gpu::Varyings)] struct, not a colour"),
        (Stage::Fragment, Out::Color) => {}
        (Stage::Fragment, Out::Varyings(_) | Out::Nothing) => panic!("a fragment stage returns a colour (Vec4)"),
        (Stage::Vertex, Out::Nothing) => panic!("a vertex stage returns a #[derive(gpu::Varyings)] struct"),
        (Stage::Compute { .. }, Out::Nothing) => {}
        (Stage::Compute { .. }, Out::Varyings(_) | Out::Color) => {
            panic!("a kernel returns nothing: what it makes it writes to a RawOut")
        }
    }
}

const fn str_eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Metal's buffer argument table holds 31 entries.
pub const MAX_BUFFERS: u32 = 31;
/// Metal's texture argument table, on the smallest GPU family.
pub const MAX_TEXTURES: u32 = 31;
/// Metal's sampler argument table.
pub const MAX_SAMPLERS: u32 = 16;

/// The slots of one entry point's parameters: each resource the next free index of its table,
/// in parameter order, counted per entry point (never across a whole program). A
/// signature with more resources than a table holds fails to compile, naming the table.
pub const fn layout<const N: usize>(names: [&'static str; N], kinds: [Kind; N]) -> [ParamDesc; N] {
    let none = Slot { table: Table::None, index: 0 };
    let mut out = [ParamDesc { name: "", kind: Kind::VertexIndex, slot: none }; N];
    let (mut buffers, mut textures, mut samplers) = (0u32, 0u32, 0u32);
    let mut i = 0;
    while i < N {
        let slot = match kinds[i] {
            Kind::VertexIndex | Kind::InstanceIndex | Kind::Varyings(_) | Kind::Thread => none,
            // Metal binds an acceleration structure in the buffer table, and wgpu's Metal backend
            // counts it with a bind group's buffers in entry order.
            Kind::Uniform { .. } | Kind::Storage { .. } | Kind::RawOut { .. } | Kind::Tlas => {
                buffers += 1;
                assert!(buffers <= MAX_BUFFERS, "an entry point binds more buffers than Metal's 31");
                Slot { table: Table::Buffer, index: buffers - 1 }
            }
            Kind::Texture2d | Kind::Texture2dWrite => {
                textures += 1;
                assert!(textures <= MAX_TEXTURES, "an entry point binds more textures than Metal's 31");
                Slot { table: Table::Texture, index: textures - 1 }
            }
            Kind::Sampler => {
                samplers += 1;
                assert!(samplers <= MAX_SAMPLERS, "an entry point binds more samplers than Metal's 16");
                Slot { table: Table::Sampler, index: samplers - 1 }
            }
        };
        out[i] = ParamDesc { name: names[i], kind: kinds[i], slot };
        i += 1;
    }
    out
}

/// Where an entry point with these parameters binds the sizes of its storage buffers: the buffer
/// slot after its last buffer, when it has a storage buffer (`&[T]` or `&RawOut<T>`); the one
/// home of that rule, which the device backend reads back from `EntryDesc::sizes` by const
/// evaluation. A slice's length on the device is its buffer's size over its stride, and Metal
/// gives a shader no buffer's size, so the host passes them.
pub const fn sizes_slot(params: &[ParamDesc]) -> Option<Slot> {
    let (mut storage, mut next) = (false, 0u32);
    let mut i = 0;
    while i < params.len() {
        if let Kind::Storage { .. } | Kind::RawOut { .. } = params[i].kind {
            storage = true;
        }
        if let Table::Buffer = params[i].slot.table {
            let index = params[i].slot.index;
            assert!(index < MAX_BUFFERS, "buffer slot exceeds Metal's table");
            if index >= next {
                next = index + 1;
            }
        }
        i += 1;
    }
    if !storage {
        return None;
    }
    assert!(
        next < MAX_BUFFERS,
        "an entry point binds storage buffers in all 31 of Metal's buffer slots, leaving none for their sizes"
    );
    Some(Slot { table: Table::Buffer, index: next })
}

/// The locations of a varyings struct's fields: each value the next location in field order, the
/// position none. A struct with two positions fails to compile.
pub const fn layout_fields<const N: usize>(names: [&'static str; N], kinds: [FieldKind; N]) -> [Field; N] {
    let mut out = [Field { name: "", kind: FieldKind::Position, location: None }; N];
    let (mut next, mut positions) = (0u32, 0u32);
    let mut i = 0;
    while i < N {
        let location = match kinds[i] {
            FieldKind::Position => {
                positions += 1;
                assert!(positions <= 1, "a varyings struct has more than one Position");
                None
            }
            FieldKind::Value { ty, interp } => {
                // Integers are not interpolated: Metal, Vulkan and WebGPU each refuse one that isn't flat.
                if ty.is_integer() {
                    assert!(
                        matches!(interp, Interp::Flat),
                        "an integer varying must be Flat<T>: integers are not interpolated"
                    );
                }
                next += 1;
                Some(next - 1)
            }
        };
        out[i] = Field { name: names[i], kind: kinds[i], location };
        i += 1;
    }
    out
}

/// A type that may be an entry point's parameter; [`Param::KIND`] says what it is.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a GPU entry point's parameter",
    note = "a parameter is a built-in (VertexIndex, InstanceIndex, Thread), the varyings, or a resource: \
            &T (a uniform), &[T] (read-only storage), &RawOut<T> (storage a kernel writes; &mut [T] would \
            hand every thread a &mut to one buffer), &Texture2d, &Sampler or &Tlas"
)]
pub trait Param {
    const KIND: Kind;
}

/// A type that may be a field of a varyings struct.
pub trait Varying {
    const KIND: FieldKind;
}

/// A struct of interpolants (`#[derive(gpu::Varyings)]`): its fields, with their locations.
pub trait Varyings {
    const FIELDS: &'static [Field];
}

/// A type an entry point may return.
pub trait Output {
    const OUT: Out;
}

pub use blaze_silicon::abi::Pod;

macro_rules! pod {
    ($($t:ty),+) => {$(
        // SAFETY: a `#[repr(C)]` vector/matrix struct of plain `Pod` numbers of one size, so no padding.
        unsafe impl Pod for $t {}
    )+};
}
pod!(Vec2, Vec3, Vec4, UVec2, UVec3, UVec4, IVec2, IVec3, IVec4, Mat2, Mat3, Mat4);

/// A value that crosses an interface by itself: its [`ValueTy`].
pub trait Value: Copy {
    const TY: ValueTy;
}

macro_rules! value {
    ($($t:ty => $v:ident),+) => {$(
        impl Value for $t {
            const TY: ValueTy = ValueTy::$v;
        }
        impl Varying for $t {
            const KIND: FieldKind = FieldKind::Value { ty: ValueTy::$v, interp: Interp::Perspective };
        }
    )+};
}
value!(
    f32 => F32,
    Vec2 => Vec2,
    Vec3 => Vec3,
    Vec4 => Vec4,
    u32 => U32,
    UVec2 => UVec2,
    UVec3 => UVec3,
    UVec4 => UVec4,
    i32 => I32,
    IVec2 => IVec2,
    IVec3 => IVec3,
    IVec4 => IVec4
);

impl Output for Vec4 {
    const OUT: Out = Out::Color;
}

impl Output for () {
    const OUT: Out = Out::Nothing;
}

/// The vertex's index in the draw.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct VertexIndex(pub u32);

impl VertexIndex {
    #[inline]
    pub const fn get(self) -> u32 {
        self.0
    }
}

impl Param for VertexIndex {
    const KIND: Kind = Kind::VertexIndex;
}

/// The instance's index in the draw.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct InstanceIndex(pub u32);

impl InstanceIndex {
    #[inline]
    pub const fn get(self) -> u32 {
        self.0
    }
}

impl Param for InstanceIndex {
    const KIND: Kind = Kind::InstanceIndex;
}

/// A kernel thread's identity: where it is in the grid, in its workgroup, and which workgroup.
/// Only the kernel ABI (and [`crate::cpu`] dispatch) makes one: it is not `Copy` or `Clone` and has
/// no public constructor, so safe disjoint views ([`crate::compute::Out`],
/// [`crate::compute::SharedWrite`]) can key on it.
#[derive(Debug, PartialEq, Eq)]
pub struct Thread {
    global: UVec3,
    local: UVec3,
    group: UVec3,
    subgroup: u32,
}

impl Thread {
    #[inline]
    pub(crate) const fn new(global: UVec3, local: UVec3, group: UVec3, threads: UVec3) -> Thread {
        let subgroup = Self::linear_index(local, threads) / 32;
        Thread { global, local, group, subgroup }
    }

    /// A Thread for this crate's tests; nothing else makes one outside the kernel ABI and CPU
    /// dispatcher.
    #[cfg(test)]
    pub(crate) fn new_for_tests(global: UVec3, local: UVec3, group: UVec3) -> Thread {
        // Synthetic coordinates have no workgroup shape. Model a single row.
        Thread { global, local, group, subgroup: local.x / 32 }
    }

    /// The thread's position in the whole grid (`SV_DispatchThreadID`): `group * threads + local`.
    #[inline]
    pub const fn global(&self) -> UVec3 {
        self.global
    }

    /// The thread's position in its workgroup (`SV_GroupThreadID`).
    #[inline]
    pub const fn local(&self) -> UVec3 {
        self.local
    }

    /// The workgroup's position in the grid (`SV_GroupID`).
    #[inline]
    pub const fn group(&self) -> UVec3 {
        self.group
    }

    /// Linear index of this thread within a workgroup of size `threads`.
    /// Panics if the supplied dimensions overflow the GPU's 32-bit index.
    #[inline]
    pub const fn local_index(&self, threads: UVec3) -> usize {
        Self::linear_index(self.local, threads) as usize
    }

    const fn linear_index(local: UVec3, threads: UVec3) -> u32 {
        let row = local.z.checked_mul(threads.y).expect("workgroup row overflow")
            .checked_add(local.y).expect("workgroup row overflow");
        row.checked_mul(threads.x).expect("workgroup index overflow")
            .checked_add(local.x).expect("workgroup index overflow")
    }

    /// The workgroup's position in the grid (`SV_GroupID`), statically typed as
    /// workgroup-[`crate::spmd::Uniform`].
    #[inline]
    pub const fn workgroup_id_uniform(&self) -> crate::spmd::Uniform<UVec3> {
        crate::spmd::Uniform::from_raw(self.group)
    }

    /// The subgroup/warp index within the workgroup, statically typed as
    /// [`crate::spmd::SubgroupUniform`].
    ///
    /// Lowers to the hardware subgroup-ID built-in on device; on the CPU oracle, derives the
    /// 32-lane subgroup index from the linear workgroup-local index.
    #[inline]
    pub const fn subgroup_id_uniform(&self) -> crate::spmd::SubgroupUniform<u32> {
        crate::spmd::SubgroupUniform::from_raw(self.subgroup)
    }

    /// The thread's global grid position (`SV_DispatchThreadID`), statically typed as per-lane
    /// [`crate::spmd::Varying`].
    #[inline]
    pub const fn global_varying(&self) -> crate::spmd::Varying<UVec3> {
        crate::spmd::Varying::from_raw(self.global)
    }

    /// The thread's workgroup-local position (`SV_GroupThreadID`), statically typed as per-lane
    /// [`crate::spmd::Varying`].
    #[inline]
    pub const fn local_varying(&self) -> crate::spmd::Varying<UVec3> {
        crate::spmd::Varying::from_raw(self.local)
    }
}

impl Param for Thread {
    const KIND: Kind = Kind::Thread;
}

/// A storage buffer of `T`s that a kernel reads and writes: indexing is checked against
/// [`RawOut::len`] (a failed check ends the invocation); what a check can't see — two threads
/// touching one element in one launch — is why [`RawOut::read`] and [`RawOut::write`] are `unsafe`.
///
/// On the host, construct a slice-backed view via [`RawOut::from_slice`], with zero heap
/// allocations and borrow-checked lifetime safety.
#[repr(transparent)]
pub struct RawOut<T>([UnsafeCell<T>]);

impl<T: Pod> RawOut<T> {
    /// Views a host mutable slice as a `&RawOut<T>` for CPU kernel execution.
    #[inline]
    pub fn from_slice(slice: &mut [T]) -> &Self {
        let ptr = (&raw mut *slice) as *const [UnsafeCell<T>] as *const Self;
        // SAFETY: `RawOut<T>` is `#[repr(transparent)]` over `[UnsafeCell<T>]`, and `UnsafeCell<T>`
        // is `#[repr(transparent)]` over `T`. Exclusive access to `&mut [T]` guarantees no other
        // references exist for the returned shared borrow lifetime.
        unsafe { &*ptr }
    }

    /// How many `T`s the buffer holds.
    #[inline]
    pub fn len(&self) -> usize {
        self.count()
    }

    /// Whether the buffer holds none.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Element `i`. Past the end, the invocation ends.
    ///
    /// # Safety
    ///
    /// No other thread of this launch writes element `i`.
    #[inline]
    pub unsafe fn read(&self, i: usize) -> T {
        assert!(i < self.len(), "RawOut::read past the end");
        // SAFETY: Caller guarantees no concurrent write to element `i`; bounds checked above.
        unsafe { self.load(i) }
    }

    /// Writes `v` at element `i`. Past the end, the invocation ends.
    ///
    /// # Safety
    ///
    /// No other thread of this launch reads or writes element `i`.
    #[inline]
    pub unsafe fn write(&self, i: usize, v: T) {
        assert!(i < self.len(), "RawOut::write past the end");
        // SAFETY: Caller guarantees exclusive access to element `i`; bounds checked above.
        unsafe { self.store(i, v) }
    }

    // The three methods lowered by path on the device backend, backed by the host slice on CPU.

    #[inline(never)]
    fn count(&self) -> usize {
        self.0.len()
    }

    #[inline(never)]
    unsafe fn load(&self, i: usize) -> T {
        let ptr = self.0[i].get();
        // SAFETY: Caller ensures no concurrent write to `self.0[i]` and `T: Copy`.
        unsafe { *ptr }
    }

    #[inline(never)]
    unsafe fn store(&self, i: usize, v: T) {
        let ptr = self.0[i].get();
        // SAFETY: Caller ensures exclusive access to `self.0[i]`.
        unsafe { *ptr = v; }
    }
}

impl<T: Pod> Param for &RawOut<T> {
    const KIND: Kind = Kind::RawOut { stride: core::mem::size_of::<T>() as u32 };
}

/// `SV_Position`: written by the vertex stage as the clip position, read by the fragment stage as
/// the fragment's window position (x and y the pixel's centre in pixels, z its depth, w 1/w).
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct Position(pub Vec4);

impl Varying for Position {
    const KIND: FieldKind = FieldKind::Position;
}

/// A varying the fragment stage gets from the provoking vertex, not interpolated.
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct Flat<T>(pub T);

impl<T: Value> Varying for Flat<T> {
    const KIND: FieldKind = FieldKind::Value { ty: T::TY, interp: Interp::Flat };
}

/// A varying interpolated in screen space, without perspective.
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct Linear<T>(pub T);

impl<T: Value> Varying for Linear<T> {
    const KIND: FieldKind = FieldKind::Value { ty: T::TY, interp: Interp::Linear };
}

impl<T> Deref for Flat<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> Deref for Linear<T> {
    type Target = T;
    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Pod> Param for &T {
    const KIND: Kind = Kind::Uniform { size: core::mem::size_of::<T>() as u32 };
}

impl<T: Pod> Param for &[T] {
    const KIND: Kind = Kind::Storage { stride: core::mem::size_of::<T>() as u32 };
}

/// Texture filtering mode for [`Sampler`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Filter {
    Nearest,
    Linear,
}

/// Texture coordinate addressing mode for [`Sampler`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AddressMode {
    ClampToEdge,
    Repeat,
    MirroredRepeat,
}

/// A texture sampler with filtering and addressing modes.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Sampler {
    pub filter: Filter,
    pub address_u: AddressMode,
    pub address_v: AddressMode,
}

impl Sampler {
    pub const NEAREST_CLAMP: Self = Self::new(Filter::Nearest, AddressMode::ClampToEdge);
    pub const LINEAR_CLAMP: Self = Self::new(Filter::Linear, AddressMode::ClampToEdge);
    pub const LINEAR_REPEAT: Self = Self::new(Filter::Linear, AddressMode::Repeat);

    /// Creates a sampler with the same addressing mode on U and V.
    #[inline]
    pub const fn new(filter: Filter, address: AddressMode) -> Self {
        Self { filter, address_u: address, address_v: address }
    }

    /// Creates a sampler with independent U and V addressing modes.
    #[inline]
    pub const fn with_address(filter: Filter, address_u: AddressMode, address_v: AddressMode) -> Self {
        Self { filter, address_u, address_v }
    }
}

impl Default for Sampler {
    #[inline]
    fn default() -> Self {
        Self::LINEAR_CLAMP
    }
}

/// A sampled 2D RGBA32F texture (with optional mip chain).
///
/// On the host, construct one backed by a caller slice via [`Texture2d::from_rgba32f`] or
/// [`Texture2d::from_rgba32f_mips`], returning a [`HostTexture2d`] guard that dereferences to
/// `&Texture2d` with zero heap allocations.
pub struct Texture2d {
    width: u32,
    height: u32,
    mip_levels: u32,
    ptr: *const Vec4,
    len: usize,
}

/// Lifetime-bound host handle owning a slice-backed [`Texture2d`].
pub struct HostTexture2d<'a> {
    inner: Texture2d,
    _borrow: PhantomData<&'a [Vec4]>,
}

// SAFETY: `HostTexture2d` holds an immutable borrow of `&'a [Vec4]` (`Vec4: Sync`), never mutated.
unsafe impl Send for HostTexture2d<'_> {}
// SAFETY: `HostTexture2d` is read-only and shares only immutable `&[Vec4]` reads.
unsafe impl Sync for HostTexture2d<'_> {}

impl Deref for HostTexture2d<'_> {
    type Target = Texture2d;
    #[inline]
    fn deref(&self) -> &Texture2d {
        &self.inner
    }
}

impl Texture2d {
    /// Constructs a single-mip RGBA32F host texture from a tightly packed row-major `pixels` slice
    /// of length at least `width * height`.
    pub fn from_rgba32f(width: u32, height: u32, pixels: &[Vec4]) -> HostTexture2d<'_> {
        Self::from_rgba32f_mips(width, height, 1, pixels)
    }

    /// Constructs a mip-chained RGBA32F host texture where mip levels `0..mip_levels` are stored
    /// contiguously in `pixels` (level `l` has dimensions `(width >> l).max(1) × (height >> l).max(1)`).
    pub fn from_rgba32f_mips(width: u32, height: u32, mip_levels: u32, pixels: &[Vec4]) -> HostTexture2d<'_> {
        assert!(width > 0 && height > 0, "Texture2d dimensions must be non-zero");
        assert!(mip_levels > 0, "Texture2d must have at least one mip level");
        let needed = mip_chain_texels(width, height, mip_levels);
        assert!(
            pixels.len() >= needed,
            "Texture2d pixel slice too small: need {needed} texels, got {}",
            pixels.len()
        );
        HostTexture2d {
            inner: Texture2d {
                width,
                height,
                mip_levels,
                ptr: pixels.as_ptr(),
                len: needed,
            },
            _borrow: PhantomData,
        }
    }

    /// Width of mip level 0 in texels.
    #[inline]
    pub const fn width(&self) -> u32 {
        self.width
    }

    /// Height of mip level 0 in texels.
    #[inline]
    pub const fn height(&self) -> u32 {
        self.height
    }

    /// Number of mip levels stored in this texture.
    #[inline]
    pub const fn mip_levels(&self) -> u32 {
        self.mip_levels
    }

    /// Returns `(mip_width, mip_height, mip_texels)` for `level` (clamped to `mip_levels - 1`).
    pub(crate) fn mip_slice(&self, level: u32) -> (u32, u32, &[Vec4]) {
        let clamped = if level >= self.mip_levels { self.mip_levels - 1 } else { level };
        let mut offset = 0usize;
        let mut w = self.width;
        let mut h = self.height;
        let mut cur = 0u32;
        while cur < clamped {
            offset += (w as usize) * (h as usize);
            w = (w >> 1).max(1);
            h = (h >> 1).max(1);
            cur += 1;
        }
        let count = (w as usize) * (h as usize);
        // SAFETY: `Texture2d` can only be constructed via `HostTexture2d<'a>` from a valid
        // `&'a [Vec4]` of length at least `self.len`, and `offset + count <= self.len`.
        let all = unsafe { core::slice::from_raw_parts(self.ptr, self.len) };
        (w, h, &all[offset..offset + count])
    }

    /// Loads the unfiltered texel at mip 0 for unsigned pixel coordinate `coord` (returns
    /// `Vec4::splat(0.0)` out of bounds).
    /// Lowers to `tex.read(uint2(coord))` in MSL and `textureLoad(tex, coord, 0)` in WGSL.
    #[inline]
    pub fn load_texel(&self, coord: UVec2) -> Vec4 {
        let (w, h, data) = self.mip_slice(0);
        if coord.x >= w || coord.y >= h {
            return Vec4::splat(0.0);
        }
        data[(coord.y as usize) * (w as usize) + (coord.x as usize)]
    }
}

/// Total number of texels required for a 2D mip chain of `mip_levels` starting at `width × height`.
pub const fn mip_chain_texels(width: u32, height: u32, mip_levels: u32) -> usize {
    let mut total = 0usize;
    let mut w = width;
    let mut h = height;
    let mut i = 0u32;
    while i < mip_levels {
        let level = (w as usize).checked_mul(h as usize).expect("texture mip size overflow");
        total = total.checked_add(level).expect("texture mip chain size overflow");
        w = if (w >> 1) > 0 { w >> 1 } else { 1 };
        h = if (h >> 1) > 0 { h >> 1 } else { 1 };
        i += 1;
    }
    total
}

impl Param for &Texture2d {
    const KIND: Kind = Kind::Texture2d;
}

/// A writable 2D RGBA32F storage texture (`texture2d<float, access::write>` in Metal,
/// `texture_storage_2d<rgba8unorm, write>` in WGSL).
///
/// Compute kernels write directly into swapchain drawables or offscreen textures via
/// [`Texture2dWrite::store`] with zero intermediate blit pass.
pub struct Texture2dWrite {
    width: u32,
    height: u32,
    ptr: *mut Vec4,
    writing: AtomicBool,
}

/// Lifetime-bound host handle owning a mutable slice-backed [`Texture2dWrite`].
pub struct HostTexture2dWrite<'a> {
    inner: Texture2dWrite,
    _borrow: PhantomData<&'a mut [Vec4]>,
}

// SAFETY: `HostTexture2dWrite` uniquely borrows `&'a mut [Vec4]` for host CPU execution.
unsafe impl Send for HostTexture2dWrite<'_> {}
// SAFETY: The only access to the borrowed pixels is through synchronized stores.
unsafe impl Sync for HostTexture2dWrite<'_> {}

impl Deref for HostTexture2dWrite<'_> {
    type Target = Texture2dWrite;
    #[inline]
    fn deref(&self) -> &Texture2dWrite {
        &self.inner
    }
}

impl Texture2dWrite {
    /// Constructs a host writable 2D texture over a caller-owned row-major `pixels` slice.
    pub fn from_rgba32f_mut(width: u32, height: u32, pixels: &mut [Vec4]) -> HostTexture2dWrite<'_> {
        let needed = (width as usize).saturating_mul(height as usize);
        assert!(width > 0 && height > 0, "Texture2dWrite dimensions must be non-zero");
        assert!(
            pixels.len() >= needed,
            "Texture2dWrite pixel slice too small: need {needed} texels, got {}",
            pixels.len()
        );
        HostTexture2dWrite {
            inner: Texture2dWrite {
                width,
                height,
                ptr: pixels.as_mut_ptr(),
                writing: AtomicBool::new(false),
            },
            _borrow: PhantomData,
        }
    }

    /// Writes `color` to pixel coordinate `coord` (bounds-checked no-op if out of bounds).
    /// Lowers to `tex.write(color, coord)` in MSL and `textureStore(tex, coord, color)` in WGSL.
    #[inline]
    pub fn store(&self, coord: UVec2, color: Vec4) {
        if coord.x < self.width && coord.y < self.height {
            let idx = (coord.y as usize) * (self.width as usize) + (coord.x as usize);
            // Safe host callers may share a handle and target the very same pixel.
            while self.writing.compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed).is_err() {
                core::hint::spin_loop();
            }
            // SAFETY: Construction validates width * height against the borrowed slice.
            // The bounds above put idx in that slice and the lock excludes other stores.
            unsafe { self.ptr.add(idx).write(color) };
            self.writing.store(false, Ordering::Release);
        }
    }
}

impl Param for &Texture2dWrite {
    const KIND: Kind = Kind::Texture2dWrite;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[should_panic(expected = "workgroup index overflow")]
    fn local_index_cannot_wrap_to_another_lane() {
        use crate::vec::uvec3;
        let zero = uvec3(0, 0, 0);
        let thread = Thread::new_for_tests(zero, uvec3(1, 1, 0), zero);
        let _ = thread.local_index(uvec3(u32::MAX, 2, 1));
    }

    #[test]
    #[should_panic(expected = "at most 1024 threads")]
    fn workgroup_volume_cannot_wrap_to_zero() {
        check(&EntryDesc {
            name: "oversized",
            stage: Stage::Compute { x: 1 << 31, y: 1 << 31, z: 4 },
            params: &[],
            out: Out::Nothing,
            sizes: None,
        });
    }

    #[test]
    #[should_panic(expected = "buffer slot exceeds")]
    fn sizes_slot_cannot_wrap_into_a_resource_slot() {
        let _ = sizes_slot(&[ParamDesc {
            name: "src",
            kind: Kind::Storage { stride: 4 },
            slot: Slot { table: Table::Buffer, index: u32::MAX },
        }]);
    }

    #[test]
    #[should_panic(expected = "texture mip")]
    fn mip_chain_rejects_unrepresentable_offsets() {
        mip_chain_texels(u32::MAX, u32::MAX, 2);
    }

    #[test]
    fn shared_host_stores_publish_whole_texels() {
        let mut pixels = [Vec4::splat(0.0); 2];
        let texture = Texture2dWrite::from_rgba32f_mut(2, 1, &mut pixels);
        std::thread::scope(|scope| {
            let shared = &texture;
            for value in [1.0, 2.0] {
                scope.spawn(move || {
                    for _ in 0..1024 {
                        shared.store(crate::vec::uvec2(1, 0), Vec4::splat(value));
                    }
                });
            }
        });
        assert_eq!(pixels[0], Vec4::splat(0.0));
        assert!(pixels[1] == Vec4::splat(1.0) || pixels[1] == Vec4::splat(2.0));
    }
}

impl Param for &Sampler {
    const KIND: Kind = Kind::Sampler;
}

/// The code of an entry point, for a device build to find; never called through.
#[derive(Copy, Clone, Debug)]
pub struct Code(pub *const ());

// SAFETY: the pointer is only an identity (which function), never dereferenced or called through,
// so sharing it between threads can't race.
unsafe impl Sync for Code {}

/// An entry point: its descriptor and its function.
#[derive(Copy, Clone, Debug)]
pub struct Entry {
    pub desc: &'static EntryDesc,
    pub code: Code,
}

/// A crate's entry points, the static `gpu::entries!` writes at the crate root as `GPU_ENTRIES`:
/// what a device build of the crate compiles.
#[derive(Copy, Clone, Debug)]
pub struct Entries(pub &'static [Entry]);

impl Entries {
    /// The entry named `name`, if the crate has it.
    pub fn get(&self, name: &str) -> Option<&'static EntryDesc> {
        self.0.iter().find(|e| e.desc.name == name).map(|e| e.desc)
    }
}
