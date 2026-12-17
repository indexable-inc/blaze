//! What an entry point's signature says, as data: each parameter's kind (from its type, through
//! [`Param`]), the varyings' fields (through [`Varying`]), what it returns (through [`Output`]),
//! and the slot each resource is bound at, assigned by [`layout`], the one home of that rule.
//!
//! `#[gpu::vertex]`, `#[gpu::fragment]` and `#[gpu::kernel]` write, next to the function, a module
//! of its name holding its [`EntryDesc`] (`ENTRY`) and one [`Slot`] per resource parameter, named
//! like the parameter. The host binds through those; the device backend reads the same constants by
//! const evaluation, so the two can't number differently.

use crate::usize_from_u32;
use crate::vec::{UVec2, UVec3, Vec4};
use core::cell::Cell;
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
        usize_from_u32(self.index)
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
        let mut params = self.params;
        while let Some((param, rest)) = params.split_first() {
            if str_eq(param.name, name) {
                return Some(param);
            }
            params = rest;
        }
        None
    }

    /// Flat Vulkan/WGSL `(group, binding)` for parameter `param_index`: resources are numbered
    /// sequentially `0, 1, 2, ...` in group `0` in parameter order, while built-ins and varyings
    /// return `None`.
    pub const fn wgsl_binding(&self, param_index: usize) -> Option<(u32, u32)> {
        let Some((before, tail)) = self.params.split_at_checked(param_index) else { return None };
        let Some(param) = tail.first() else { return None };
        if matches!(param.slot.table, Table::None) {
            return None;
        }
        Self::binding_before(before)
    }

    /// Flat Vulkan/WGSL `(group, binding)` for the storage-buffer sizes table, immediately after
    /// the last resource parameter in group `0`, or `None` when this entry binds no storage buffer.
    pub const fn wgsl_sizes_binding(&self) -> Option<(u32, u32)> {
        if self.sizes.is_none() {
            return None;
        }
        Self::binding_before(self.params)
    }

    const fn binding_before(mut params: &[ParamDesc]) -> Option<(u32, u32)> {
        let mut binding = 0u32;
        while let Some((param, rest)) = params.split_first() {
            if !matches!(param.slot.table, Table::None) {
                let Some(next) = binding.checked_add(1) else { return None };
                binding = next;
            }
            params = rest;
        }
        Some((0, binding))
    }
}

/// The most threads a workgroup holds: Metal's `maxTotalThreadsPerThreadgroup` on every GPU
/// family, and WebGPU's `maxComputeInvocationsPerWorkgroup` limit is at most it.
pub const MAX_THREADS: u32 = 1024;

pub(crate) const fn check_workgroup([x, y, z]: [u32; 3]) -> Result<(), &'static str> {
    if x == 0 || y == 0 || z == 0 {
        return Err("a kernel's workgroup has at least one thread on each axis");
    }
    if x > MAX_THREADS / y / z {
        return Err("a kernel's workgroup holds at most 1024 threads (Metal's limit on every GPU family)");
    }
    Ok(())
}

/// What a stage may take and return; `#[gpu::vertex]`, `#[gpu::fragment]` and `#[gpu::kernel]`
/// evaluate it on the entry they write, so a signature that breaks it fails to compile with the
/// rule it broke.
pub const fn check(e: &EntryDesc) -> Result<(), &'static str> {
    if let Stage::Compute { x, y, z } = e.stage {
        if let Err(reason) = check_workgroup([x, y, z]) {
            return Err(reason);
        }
    }
    let mut params = e.params;
    let mut storage = false;
    while let Some((param, rest)) = params.split_first() {
        params = rest;
        let kind = param.kind;
        if matches!(kind, Kind::Uniform { size: 0 } | Kind::Storage { stride: 0 } | Kind::RawOut { stride: 0 }) {
            return Err("GPU element size must fit a nonzero u32");
        }
        if matches!(kind, Kind::Storage { .. } | Kind::RawOut { .. }) {
            storage = true;
        }
        match (e.stage, kind) {
            (Stage::Vertex, Kind::Varyings(_)) => return Err("a vertex stage takes no varyings: they are what it returns"),
            (Stage::Fragment, Kind::VertexIndex | Kind::InstanceIndex) => {
                return Err("a fragment stage takes no VertexIndex or InstanceIndex: carry it in a Flat varying")
            }
            (Stage::Compute { .. }, Kind::VertexIndex | Kind::InstanceIndex | Kind::Varyings(_)) => {
                return Err("a kernel takes no VertexIndex, InstanceIndex or varyings: its identity is a Thread")
            }
            (Stage::Vertex | Stage::Fragment, Kind::Thread) => return Err("only a kernel (#[gpu::kernel]) takes a Thread"),
            (Stage::Vertex | Stage::Fragment, Kind::RawOut { .. }) => {
                return Err("only a kernel (#[gpu::kernel]) writes a RawOut: a graphics stage's writes are its outputs")
            }
            (Stage::Vertex | Stage::Fragment, Kind::Texture2dWrite) => {
                return Err("only a kernel (#[gpu::kernel]) writes a Texture2dWrite: a graphics stage's writes are its outputs")
            }
            (Stage::Vertex, Kind::VertexIndex | Kind::InstanceIndex)
            | (Stage::Fragment, Kind::Varyings(_))
            | (Stage::Compute { .. }, Kind::Thread | Kind::RawOut { .. } | Kind::Texture2dWrite)
            | (Stage::Vertex | Stage::Fragment | Stage::Compute { .. },
               Kind::Uniform { .. } | Kind::Storage { .. } | Kind::Texture2d | Kind::Sampler | Kind::Tlas) => {}
        }
    }
    if storage {
        let (Some(slot), Some(Slot { table: Table::Buffer, index })) = (sizes_slot(e.params), e.sizes) else {
            return Err("storage buffers require a free buffer slot for their sizes");
        };
        if slot.index != index {
            return Err("storage sizes slot must follow the last buffer");
        }
    }
    match (e.stage, e.out) {
        (Stage::Vertex, Out::Varyings(mut fields)) => {
            let mut positions = 0usize;
            while let Some((field, rest)) = fields.split_first() {
                if let FieldKind::Position = field.kind {
                    positions += 1;
                }
                fields = rest;
            }
            if positions != 1 {
                return Err("a vertex stage's varyings need exactly one Position field");
            }
        }
        (Stage::Vertex, Out::Color) => return Err("a vertex stage returns a #[derive(gpu::Varyings)] struct, not a colour"),
        (Stage::Fragment, Out::Color) => {}
        (Stage::Fragment, Out::Varyings(_) | Out::Nothing) => return Err("a fragment stage returns a colour (Vec4)"),
        (Stage::Vertex, Out::Nothing) => return Err("a vertex stage returns a #[derive(gpu::Varyings)] struct"),
        (Stage::Compute { .. }, Out::Nothing) => {}
        (Stage::Compute { .. }, Out::Varyings(_) | Out::Color) => {
            return Err("a kernel returns nothing: what it makes it writes to a RawOut")
        }
    }
    Ok(())
}

const fn str_eq(a: &str, b: &str) -> bool {
    let (mut a, mut b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    while let (Some((&x, xs)), Some((&y, ys))) = (a.split_first(), b.split_first()) {
        if x != y {
            return false;
        }
        a = xs;
        b = ys;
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
pub const fn layout<const N: usize>(
    names: [&'static str; N],
    kinds: [Kind; N],
) -> Result<[ParamDesc; N], &'static str> {
    let none = Slot { table: Table::None, index: 0 };
    let mut out = [ParamDesc { name: "", kind: Kind::VertexIndex, slot: none }; N];
    let (mut buffers, mut textures, mut samplers) = (0u32, 0u32, 0u32);
    let mut names = names.as_slice();
    let mut kinds = kinds.as_slice();
    let mut slots = out.as_mut_slice();
    while let Some((dest, rest)) = slots.split_first_mut() {
        let (Some((&name, more_names)), Some((&kind, more_kinds))) = (names.split_first(), kinds.split_first())
        else { return Err("incomplete parameter layout") };
        let slot = match kind {
            Kind::Uniform { size: 0 } | Kind::Storage { stride: 0 } | Kind::RawOut { stride: 0 } => {
                return Err("GPU element size must fit a nonzero u32");
            }
            Kind::VertexIndex | Kind::InstanceIndex | Kind::Varyings(_) | Kind::Thread => none,
            // Metal binds an acceleration structure in the buffer table, and wgpu's Metal backend
            // counts it with a bind group's buffers in entry order.
            Kind::Uniform { .. } | Kind::Storage { .. } | Kind::RawOut { .. } | Kind::Tlas => {
                buffers += 1;
                if buffers > MAX_BUFFERS {
                    return Err("an entry point binds more buffers than Metal's 31");
                }
                Slot { table: Table::Buffer, index: buffers - 1 }
            }
            Kind::Texture2d | Kind::Texture2dWrite => {
                textures += 1;
                if textures > MAX_TEXTURES {
                    return Err("an entry point binds more textures than Metal's 31");
                }
                Slot { table: Table::Texture, index: textures - 1 }
            }
            Kind::Sampler => {
                samplers += 1;
                if samplers > MAX_SAMPLERS {
                    return Err("an entry point binds more samplers than Metal's 16");
                }
                Slot { table: Table::Sampler, index: samplers - 1 }
            }
        };
        *dest = ParamDesc { name, kind, slot };
        slots = rest;
        names = more_names;
        kinds = more_kinds;
    }
    Ok(out)
}

/// Where an entry point with these parameters binds the sizes of its storage buffers: the buffer
/// slot after its last buffer, when it has a storage buffer (`&[T]` or `&RawOut<T>`); the one
/// home of that rule, which the device backend reads back from `EntryDesc::sizes` by const
/// evaluation. A slice's length on the device is its buffer's size over its stride, and Metal
/// gives a shader no buffer's size, so the host passes them.
pub const fn sizes_slot(params: &[ParamDesc]) -> Option<Slot> {
    let (mut storage, mut next) = (false, 0u32);
    let mut params = params;
    while let Some((param, rest)) = params.split_first() {
        if let Kind::Storage { .. } | Kind::RawOut { .. } = param.kind {
            storage = true;
        }
        if let Table::Buffer = param.slot.table {
            let index = param.slot.index;
            if index >= MAX_BUFFERS {
                return None;
            }
            if index >= next {
                next = index + 1;
            }
        }
        params = rest;
    }
    if !storage || next >= MAX_BUFFERS {
        return None;
    }
    Some(Slot { table: Table::Buffer, index: next })
}

/// The locations of a varyings struct's fields: each value the next location in field order, the
/// position none. A struct with two positions fails to compile.
pub const fn layout_fields<const N: usize>(
    names: [&'static str; N],
    kinds: [FieldKind; N],
) -> Result<[Field; N], &'static str> {
    let mut out = [Field { name: "", kind: FieldKind::Position, location: None }; N];
    let (mut next, mut positions) = (0u32, 0u32);
    let mut names = names.as_slice();
    let mut kinds = kinds.as_slice();
    let mut fields = out.as_mut_slice();
    while let Some((dest, rest)) = fields.split_first_mut() {
        let (Some((&name, more_names)), Some((&kind, more_kinds))) = (names.split_first(), kinds.split_first())
        else { return Err("incomplete varying layout") };
        let location = match kind {
            FieldKind::Position => {
                positions += 1;
                if positions > 1 {
                    return Err("a varyings struct has more than one Position");
                }
                None
            }
            FieldKind::Value { ty, interp } => {
                // Integers are not interpolated: Metal, Vulkan and WebGPU each refuse one that isn't flat.
                if ty.is_integer() && !matches!(interp, Interp::Flat) {
                    return Err("an integer varying must be Flat<T>: integers are not interpolated");
                }
                let Some(end) = next.checked_add(1) else {
                    return Err("varying location exceeds u32");
                };
                let location = next;
                next = end;
                Some(location)
            }
        };
        *dest = Field { name, kind, location };
        fields = rest;
        names = more_names;
        kinds = more_kinds;
    }
    Ok(out)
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

/// A value that crosses an interface by itself: its [`ValueTy`].
pub trait Value: Copy {
    const TY: ValueTy;
}

impl Value for f32 {
    const TY: ValueTy = ValueTy::F32;
}

impl Value for u32 {
    const TY: ValueTy = ValueTy::U32;
}

impl Value for i32 {
    const TY: ValueTy = ValueTy::I32;
}

impl Varying for f32 {
    const KIND: FieldKind = FieldKind::Value { ty: Self::TY, interp: Interp::Perspective };
}

impl Varying for u32 {
    const KIND: FieldKind = FieldKind::Value { ty: Self::TY, interp: Interp::Perspective };
}

impl Varying for i32 {
    const KIND: FieldKind = FieldKind::Value { ty: Self::TY, interp: Interp::Perspective };
}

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
        let subgroup = match Self::linear_index(local, threads) {
            Some(index) => index / 32,
            None => u32::MAX,
        };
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
    /// Returns None for out-of-range coordinates or a nonrepresentable device index.
    #[inline]
    pub const fn local_index(&self, threads: UVec3) -> Option<usize> {
        match Self::linear_index(self.local, threads) {
            Some(index) => Some(usize_from_u32(index)),
            None => None,
        }
    }

    const fn linear_index(local: UVec3, threads: UVec3) -> Option<u32> {
        if local.x >= threads.x || local.y >= threads.y || local.z >= threads.z {
            return None;
        }
        let Some(z) = local.z.checked_mul(threads.y) else { return None };
        let Some(row) = z.checked_add(local.y) else { return None };
        let Some(base) = row.checked_mul(threads.x) else { return None };
        base.checked_add(local.x)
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
/// [`RawOut::len`]; what a check can't see — two threads
/// touching one element in one launch — is why [`RawOut::read`] and [`RawOut::write`] are `unsafe`.
///
/// On the host, construct a slice-backed view via [`RawOut::from_slice`], with zero heap
/// allocations and borrow-checked lifetime safety.
#[repr(transparent)]
pub struct RawOut<T>([Cell<T>]);

impl<T: Pod> RawOut<T> {
    /// Views a host mutable slice as a `&RawOut<T>` for CPU kernel execution.
    #[inline]
    pub fn from_slice(slice: &mut [T]) -> &Self {
        let cells = Cell::from_mut(slice).as_slice_of_cells();
        // SAFETY: RawOut is transparent over [Cell<T>], with identical slice metadata,
        // alignment and validity. The shared reborrow retains the input lifetime.
        unsafe { core::mem::transmute::<&[Cell<T>], &Self>(cells) }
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

    /// Element `i`. Out-of-bounds host reads return an all-zero value.
    ///
    /// # Safety
    ///
    /// No other thread of this launch writes element `i`.
    // SAFETY: The caller excludes racing writes on device. On host, Cell prevents
    // sharing this view across threads and the host loader checks the slice index.
    #[inline]
    pub unsafe fn read(&self, i: usize) -> T {
        if i < self.len() {
            self.load(i)
        } else {
            Self::zero()
        }
    }

    /// Writes `v` at element `i`. Out-of-bounds host writes do nothing.
    ///
    /// # Safety
    ///
    /// No other thread of this launch reads or writes element `i`.
    // SAFETY: The caller owns the device slot for this launch. Host writes use
    // a non-Sync Cell within the exclusively borrowed, bounds-checked slice.
    #[inline]
    pub unsafe fn write(&self, i: usize, v: T) {
        if i < self.len() {
            self.store(i, v);
        }
    }

    #[inline]
    fn zero() -> T {
        // SAFETY: Pod requires every bit pattern to be valid, including all zeros.
        unsafe { core::mem::zeroed() }
    }

    // The three methods lowered by path on the device backend, backed by the host slice on CPU.

    #[inline(never)]
    fn count(&self) -> usize {
        self.0.len()
    }

    #[inline(never)]
    fn load(&self, i: usize) -> T {
        match self.0.get(i) {
            Some(cell) => cell.get(),
            None => Self::zero(),
        }
    }

    #[inline(never)]
    fn store(&self, i: usize, v: T) {
        if let Some(cell) = self.0.get(i) {
            cell.set(v);
        }
    }
}

// The sizes table counts bytes in u32 and the device divides by this stride.
const fn resource_size<T: Pod>() -> u32 {
    let bytes = core::mem::size_of::<T>();
    // Zero is invalid for every resource kind and is rejected by entry validation.
    let [a, b, c, d, 0, 0, 0, 0] = crate::u64_from_usize(bytes).to_le_bytes() else {
        return 0;
    };
    u32::from_le_bytes([a, b, c, d])
}

impl<T: Pod> Param for &RawOut<T> {
    const KIND: Kind = Kind::RawOut { stride: resource_size::<T>() };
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

impl<T: Pod> Param for &T {
    const KIND: Kind = Kind::Uniform { size: resource_size::<T>() };
}

impl<T: Pod> Param for &[T] {
    const KIND: Kind = Kind::Storage { stride: resource_size::<T>() };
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
    /// of length at least `width * height`. Invalid inputs produce an empty texture
    /// whose reads return zero. Use `from_rgba32f_mips` with one level to get the cause.
    pub fn from_rgba32f(width: u32, height: u32, pixels: &[Vec4]) -> HostTexture2d<'_> {
        match Self::from_rgba32f_mips(width, height, 1, pixels) {
            Ok(texture) => texture,
            Err(_) => HostTexture2d {
                inner: Texture2d { width: 0, height: 0, mip_levels: 0, ptr: pixels.as_ptr(), len: 0 },
                _borrow: PhantomData,
            },
        }
    }

    /// Constructs a mip chain with consecutive levels, each dimension halving down to one.
    pub fn from_rgba32f_mips(
        width: u32,
        height: u32,
        mip_levels: u32,
        pixels: &[Vec4],
    ) -> Result<HostTexture2d<'_>, &'static str> {
        let needed = mip_chain_texels(width, height, mip_levels).ok_or("invalid texture dimensions or mip size overflow")?;
        if pixels.len() < needed {
            return Err("Texture2d pixel slice too small");
        }
        Ok(HostTexture2d {
            inner: Texture2d { width, height, mip_levels, ptr: pixels.as_ptr(), len: needed },
            _borrow: PhantomData,
        })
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
        let Some(last) = self.mip_levels.checked_sub(1) else {
            return (0, 0, &[]);
        };
        let level = level.min(last);
        // The constructor validated the whole chain. Use the same checked walk
        // for prefixes, including the constant-size 1x1 tail.
        let Some((offset, w, h)) = mip_prefix(self.width, self.height, level) else {
            return (0, 0, &[]);
        };
        let Some(end) = usize_from_u32(w).checked_mul(usize_from_u32(h)).and_then(|n| offset.checked_add(n)) else {
            return (0, 0, &[]);
        };
        // SAFETY: HostTexture2d retains an immutable borrow of at least self.len texels.
        let all = unsafe { core::slice::from_raw_parts(self.ptr, self.len) };
        match all.get(offset..end) {
            Some(data) => (w, h, data),
            None => (0, 0, &[]),
        }
    }

    pub(crate) fn texel(data: &[Vec4], width: usize, x: usize, y: usize) -> Vec4 {
        if x < width {
            if let Some(index) = y.checked_mul(width).and_then(|row| row.checked_add(x)) {
                if let Some(pixel) = data.get(index) {
                    return *pixel;
                }
            }
        }
        Vec4::splat(0.0)
    }

    /// Loads the unfiltered texel at mip 0 for unsigned pixel coordinate `coord` (returns
    /// `Vec4::splat(0.0)` out of bounds).
    /// Lowers to `tex.read(uint2(coord))` in MSL and `textureLoad(tex, coord, 0)` in WGSL.
    #[inline]
    pub fn load_texel(&self, coord: UVec2) -> Vec4 {
        let (w, _, data) = self.mip_slice(0);
        Self::texel(data, usize_from_u32(w), usize_from_u32(coord.x), usize_from_u32(coord.y))
    }
}

/// Total texels required for a nonempty mip chain, or None for invalid dimensions or overflow.
pub const fn mip_chain_texels(width: u32, height: u32, mip_levels: u32) -> Option<usize> {
    if width == 0 || height == 0 || mip_levels == 0 {
        return None;
    }
    match mip_prefix(width, height, mip_levels) {
        Some((total, _, _)) => Some(total),
        None => None,
    }
}

// Return the length of the prefix and the dimensions of the following mip.
const fn mip_prefix(mut w: u32, mut h: u32, mut levels: u32) -> Option<(usize, u32, u32)> {
    let mut total = 0usize;
    while levels > 0 && (w > 1 || h > 1) {
        let Some(count) = usize_from_u32(w).checked_mul(usize_from_u32(h)) else { return None };
        let Some(end) = total.checked_add(count) else { return None };
        total = end;
        if w > 1 { w >>= 1; }
        if h > 1 { h >>= 1; }
        levels -= 1;
    }
    match total.checked_add(usize_from_u32(levels)) {
        Some(end) => Some((end, w, h)),
        None => None,
    }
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

impl AsRef<Texture2dWrite> for HostTexture2dWrite<'_> {
    #[inline]
    fn as_ref(&self) -> &Texture2dWrite {
        &self.inner
    }
}

impl Texture2dWrite {
    /// Constructs a host writable 2D texture over a caller-owned row-major `pixels` slice.
    pub fn from_rgba32f_mut(
        width: u32,
        height: u32,
        pixels: &mut [Vec4],
    ) -> Result<HostTexture2dWrite<'_>, &'static str> {
        let needed = mip_chain_texels(width, height, 1).ok_or("invalid writable texture dimensions")?;
        if pixels.len() < needed {
            return Err("Texture2dWrite pixel slice too small");
        }
        Ok(HostTexture2dWrite {
            inner: Texture2dWrite {
                width,
                height,
                ptr: pixels.as_mut_ptr(),
                writing: AtomicBool::new(false),
            },
            _borrow: PhantomData,
        })
    }

    /// Writes `color` to pixel coordinate `coord` (bounds-checked no-op if out of bounds).
    /// Lowers to `tex.write(color, coord)` in MSL and `textureStore(tex, coord, color)` in WGSL.
    #[inline]
    pub fn store(&self, coord: UVec2, color: Vec4) {
        if coord.x < self.width && coord.y < self.height {
            let Some(idx) = usize_from_u32(coord.y)
                .checked_mul(usize_from_u32(self.width))
                .and_then(|row| row.checked_add(usize_from_u32(coord.x)))
            else {
                return;
            };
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
    use super::{
        EntryDesc, Kind, Out, ParamDesc, Slot, Stage, Table, Texture2d, Texture2dWrite, Thread,
        check, layout, mip_chain_texels, sizes_slot,
    };
    use crate::usize_from_u32;
    use crate::vec::Vec4;

    #[test]
    fn local_index_cannot_wrap_to_another_lane() {
        use crate::vec::uvec3;
        let zero = uvec3(0, 0, 0);
        let thread = Thread::new_for_tests(zero, uvec3(1, 1, 0), zero);
        assert_eq!(thread.local_index(uvec3(u32::MAX, 2, 1)), None);
        assert_eq!(thread.local_index(uvec3(1, 2, 1)), None);
        assert_eq!(thread.local_index(uvec3(2, 2, 0)), None);
        assert_eq!(thread.local_index(uvec3(2, 2, 1)), Some(3));
    }

    #[test]
    fn workgroup_volume_cannot_wrap_to_zero() {
        assert!(check(&EntryDesc {
            name: "oversized",
            stage: Stage::Compute { x: 1 << 31, y: 1 << 31, z: 4 },
            params: &[],
            out: Out::Nothing,
            sizes: None,
        }).is_err());
    }

    #[test]
    fn rejects_invalid_resource_sizes_and_exhausted_binding_tables() {
        assert!(layout(["bad"], [Kind::Storage { stride: 0 }]).is_err());
        assert!(layout(["s"; 17], [Kind::Sampler; 17]).is_err());
        assert!(layout(["t"; 32], [Kind::Texture2d; 32]).is_err());
        assert!(layout(["u"; 32], [Kind::Uniform { size: 4 }; 32]).is_err());
    }

    #[test]
    fn sizes_slot_cannot_wrap_into_a_resource_slot() {
        assert!(sizes_slot(&[ParamDesc {
            name: "src",
            kind: Kind::Storage { stride: 4 },
            slot: Slot { table: Table::Buffer, index: u32::MAX },
        }]).is_none());
    }

    #[test]
    fn mip_chain_rejects_unrepresentable_offsets() {
        assert_eq!(mip_chain_texels(u32::MAX, u32::MAX, 2), None);
        assert_eq!(mip_chain_texels(1, 1, u32::MAX), Some(usize_from_u32(u32::MAX)));
        assert!(Texture2d::from_rgba32f_mips(1, 1, 2, &[Vec4::splat(1.0)]).is_err());
        let empty = Texture2d::from_rgba32f(2, 2, &[]);
        assert_eq!(empty.load_texel(crate::vec::uvec2(0, 0)), Vec4::splat(0.0));
    }

    #[test]
    fn shared_host_stores_publish_whole_texels() -> Result<(), &'static str> {
        let mut pixels = [Vec4::splat(0.0); 2];
        let texture = Texture2dWrite::from_rgba32f_mut(2, 1, &mut pixels)?;
        std::thread::scope(|scope| {
            let shared = &texture;
            for value in [1.0, 2.0] {
                scope.spawn(move || {
                    for _ in 0..1024 {
                        shared.as_ref().store(crate::vec::uvec2(1, 0), Vec4::splat(value));
                    }
                });
            }
        });
        assert_eq!(pixels[0], Vec4::splat(0.0));
        assert!(pixels[1] == Vec4::splat(1.0) || pixels[1] == Vec4::splat(2.0));
        Ok(())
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
