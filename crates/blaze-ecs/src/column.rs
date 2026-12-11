//! 100% safe contiguous Structure-of-Arrays (SoA) dense & sparse component columns
//! (`#![forbid(unsafe_code)]`, zero `<A: Allocator>`, `using alloc: Alloc<'_>`).
//!
//! - [`TypedColumn<T>`]: zero-stored-allocator `#[blaze::linear]` dense SoA column over
//!   `blaze_own::cap::Vec<T>` with per-row `changed_ticks` and optional Flecs 4.2 `CanToggle`
//!   [`CapBitCol`] enable mask.
//! - [`SparseColumn<T>`]: zero-stored-allocator `#[blaze::linear]` out-of-table sparse storage
//!   for Flecs 4.2 `Sparse` components and data-bearing `(Comp, Target)` pairs (zero archetype
//!   table moves!).

use core::any::{Any, TypeId};

use blaze_data::Value;
use blaze_json::{Limits as JsonLimits, WriteOptions as JsonWriteOptions};
use blaze_own::cap::{
    BitCol as CapBitCol, FlatMap as CapFlatMap, String as CapString, Vec as CapVec,
};
use blaze_own::{ABox, Alloc, AllocFailure, Arena, Box as OwnBox, Bump, DropWith};

use super::error::EcsError;
use super::guarded::{Guarded, bitcol_swap_remove, guard};
use super::id::{ComponentId, Entity, OnInstantiate, TableId};
use super::reflect::{ReflectComponent, ReflectError, TypeReflect};

/// Optional safe reflection vtable stored per reflected [`TypedColumn`] / [`SparseColumn`].
pub(crate) struct ReflectVtable<T: 'static> {
    pub(crate) to_value: for<'a> fn(&T, Alloc<'a>) -> Result<Value<Alloc<'a>>, ReflectError>,
    pub(crate) patch_value:
        for<'a> fn(&mut T, &Value<Alloc<'a>>, Alloc<'a>) -> Result<(), ReflectError>,
    pub(crate) from_value: for<'a> fn(&Value<Alloc<'a>>, Alloc<'a>) -> Result<T, ReflectError>,
}

impl<T: 'static> Clone for ReflectVtable<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: 'static> Copy for ReflectVtable<T> {}

/// Optional deterministic binary codec for full binary snapshot save & restore.
pub struct BinaryCodec<T: 'static> {
    pub encode: for<'a> fn(&T, &mut CapVec<u8>, Alloc<'a>) -> Result<(), EcsError>,
    pub decode: fn(&[u8]) -> Result<T, EcsError>,
}

impl<T: 'static> Clone for BinaryCodec<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: 'static> Copy for BinaryCodec<T> {}

/// Deterministic `#![no_std]` binary snapshot codec trait for ECS components.
///
/// Components implementing [`SnapshotCodec`] (or [`ReflectComponent`]) round-trip losslessly
/// through [`crate::World::save_snapshot`] and [`crate::World::restore_snapshot`].
pub trait SnapshotCodec: Sized + 'static {
    /// Append canonical deterministic bytes for `&self` onto `out`.
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_>;
    /// Decode `Self` from the exact bytes previously produced by [`Self::encode_snapshot`].
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError>;
}

/// Build a [`BinaryCodec<T>`] from any [`SnapshotCodec`] implementation.
pub(crate) fn snapshot_codec_vtable<T: SnapshotCodec>() -> BinaryCodec<T> {
    fn enc<'a, T: SnapshotCodec>(
        val: &T,
        out: &mut CapVec<u8>,
        alloc: Alloc<'a>,
    ) -> Result<(), EcsError> {
        with alloc = alloc { val.encode_snapshot(out) }
    }
    BinaryCodec { encode: enc::<T>, decode: T::decode_snapshot }
}

impl SnapshotCodec for u32 {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 4] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 4 bytes for u32" })?;
        Ok(u32::from_le_bytes(arr))
    }
}

impl SnapshotCodec for i32 {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 4] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 4 bytes for i32" })?;
        Ok(i32::from_le_bytes(arr))
    }
}

impl SnapshotCodec for u64 {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 8] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 8 bytes for u64" })?;
        Ok(u64::from_le_bytes(arr))
    }
}

impl SnapshotCodec for i64 {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 8] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 8 bytes for i64" })?;
        Ok(i64::from_le_bytes(arr))
    }
}

impl SnapshotCodec for f32 {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_bits().to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 4] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 4 bytes for f32" })?;
        Ok(f32::from_bits(u32::from_le_bytes(arr)))
    }
}

impl SnapshotCodec for bool {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_push(u8::from(*self)).map_err(|r| EcsError::Alloc(r.why))
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        match bytes {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(EcsError::InvalidSnapshot { reason: "expected 0 or 1 for bool" }),
        }
    }
}

impl SnapshotCodec for Entity {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.raw().to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr: [u8; 8] = bytes
            .try_into()
            .map_err(|_| EcsError::InvalidSnapshot { reason: "expected 8 bytes for Entity" })?;
        Ok(Entity::from_raw(u64::from_le_bytes(arr)))
    }
}

impl SnapshotCodec for super::id::Parent {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.0.encode_snapshot(out)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Entity::decode_snapshot(bytes).map(super::id::Parent)
    }
}

impl SnapshotCodec for super::id::ParentDepth {
    fn encode_snapshot(&self, out: &mut CapVec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.0.encode_snapshot(out)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        u32::decode_snapshot(bytes).map(super::id::ParentDepth)
    }
}

/// Construct a [`ReflectVtable`] for any [`ReflectComponent`] type `T`.
pub(crate) fn reflect_vtable<T: ReflectComponent>() -> ReflectVtable<T> {
    fn to_val<'a, T: ReflectComponent>(
        v: &T,
        alloc: Alloc<'a>,
    ) -> Result<Value<Alloc<'a>>, ReflectError> {
        with alloc = alloc { v.reflect_to_value() }
    }
    fn patch_val<'a, T: ReflectComponent>(
        v: &mut T,
        patch: &Value<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ReflectError> {
        with alloc = alloc { v.patch_value(patch) }
    }
    fn from_val<'a, T: ReflectComponent>(
        val: &Value<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<T, ReflectError> {
        with alloc = alloc { T::from_patch_value(val) }
    }
    ReflectVtable {
        to_value: to_val::<T>,
        patch_value: patch_val::<T>,
        from_value: from_val::<T>,
    }
}

/// Validate that `val` decodes cleanly as `T` before mutating any world table.
pub(crate) fn validate_reflected_value<'a, T: ReflectComponent>(
    val: &Value<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<(), ReflectError> {
    with alloc = alloc {
        let _ = T::from_patch_value(val)?;
    }
    Ok(())
}

/// Type-erased contiguous SoA column stored inside an archetype [`super::table::Table`].
pub trait AnyColumn {
    /// Number of stored component values (matches the owning table's entity count).
    fn len(&self) -> usize;

    /// Whether the column contains zero values.
    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `TypeId` of the stored component type `T`.
    fn type_id(&self) -> TypeId;

    /// Downcast handle for shared typed slice access (`&TypedColumn<T>`).
    fn as_any(&self) -> &dyn Any;

    /// Downcast handle for exclusive typed slice access (`&mut TypedColumn<T>`).
    fn as_any_mut(&mut self) -> &mut dyn Any;

    /// Last world tick at which `row` was written or added (`0` if unrecorded).
    fn changed_tick(&self, row: usize) -> u64;

    /// Highest `changed_tick` across all rows in this column (enables O(1) table skip).
    fn max_tick(&self) -> u64;

    /// Stamp `row` with `tick` and advance the column's `max_tick`.
    fn set_changed_tick(&mut self, row: usize, tick: u64);

    /// Whether this column has Flecs 4.2 `CanToggle` per-row enable bits active.
    fn is_toggleable(&self) -> bool;

    /// Enable Flecs 4.2 `CanToggle` on this column (initializing all existing rows to enabled).
    fn enable_toggle(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_>;

    /// Set the enabled bit at `row` (returns `ComponentNotToggleable` if not toggleable).
    fn set_row_enabled(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        enabled: bool,
    ) -> Result<(), EcsError>;

    /// Whether `row` is enabled (`true` if column is not toggleable).
    fn is_row_enabled(&self, row: usize) -> bool;

    /// Borrow the per-row enable bitmask if `CanToggle` is active.
    fn enabled_bits(&self) -> Option<&CapBitCol>;

    /// Remove and drop the value at `row` using O(1) swap-remove.
    fn swap_remove_drop(&mut self, table: TableId, row: usize) -> Result<(), EcsError>;

    /// Move the value at `row` out of `self` (via O(1) swap-remove) and push it into `dst`,
    /// preserving the exact value, `changed_tick`, and `enabled` bit without cloning.
    fn move_row_to(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        dst: &mut dyn AnyColumn,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_>;

    /// Duplicate the value at `row` into `dst` if this column's component registered a duplicator.
    fn copy_row_to(
        &self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        dst: &mut dyn AnyColumn,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;

    /// Whether this column has live [`ReflectComponent`] reflection hooks enabled.
    fn is_reflected(&self) -> bool;

    /// Reflect the value at `row` into a [`Value`], returning `Ok(None)` if this column is opaque.
    fn row_to_value<'a>(
        &self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        alloc: Alloc<'a>,
    ) -> Result<Option<Value<Alloc<'a>>>, ReflectError>;

    /// Patch the value at `row` in-place from `patch` using this column's reflection vtable.
    fn patch_row_from_value<'a>(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        patch: &Value<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ReflectError>;

    /// Decode a new component value from `val` and push it onto the back of this column.
    fn push_from_value<'a>(
        &mut self,
        cid: ComponentId,
        val: &Value<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ReflectError>;

    /// Encode the value at `row` into deterministic snapshot bytes (uses registered
    /// [`BinaryCodec`] first, then falls back to reflected JSON bytes). Returns `Ok(false)` if
    /// neither codec nor reflection is registered.
    fn encode_row(
        &self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        out: &mut CapVec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;

    /// Decode a component value from snapshot bytes and push it with `tick` and `enabled`.
    fn push_decoded_row(
        &mut self,
        cid: ComponentId,
        bytes: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;
}

/// Concrete zero-stored-allocator contiguous SoA column for component type `T`.
#[blaze::linear]
pub struct TypedColumn<T: 'static> {
    data: CapVec<T>,
    changed_ticks: CapVec<u64>,
    enabled: Option<CapBitCol>,
    max_tick: u64,
    duplicator: Option<fn(&T) -> T>,
    reflect: Option<ReflectVtable<T>>,
    codec: Option<BinaryCodec<T>>,
}

impl<T: 'static> TypedColumn<T> {
    /// Create an empty column with zero allocations.
    #[inline]
    pub const fn new(duplicator: Option<fn(&T) -> T>) -> Self {
        Self {
            data: CapVec::new(),
            changed_ticks: CapVec::new(),
            enabled: None,
            max_tick: 0,
            duplicator,
            reflect: None,
            codec: None,
        }
    }

    #[inline]
    pub(crate) fn enable_copy(&mut self)
    where
        T: Copy,
    {
        fn copy_val<T: Copy>(v: &T) -> T {
            *v
        }
        self.duplicator = Some(copy_val::<T>);
    }

    #[inline]
    pub(crate) fn enable_reflect(&mut self)
    where
        T: ReflectComponent,
    {
        self.reflect = Some(reflect_vtable::<T>());
    }

    #[inline]
    pub(crate) fn enable_codec(&mut self, codec: BinaryCodec<T>) {
        self.codec = Some(codec);
    }

    /// Enable Flecs 4.2 `CanToggle` on this column, marking all existing rows as enabled.
    pub fn enable_toggle_mask(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        if self.enabled.is_some() {
            return Ok(());
        }
        let bits = CapBitCol::try_from_elem(true, self.data.len())?;
        if let Some(old) = blaze_own::replace_linear(&mut self.enabled, Some(bits)) {
            old.free();
        }
        Ok(())
    }

    /// Push a new value onto the back of the column with `changed_tick = 0` and enabled = `true`.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.push_full(value, 0, true)
    }

    /// Push a new value stamped with `tick` and enabled = `true`.
    #[inline]
    pub fn push_tick(&mut self, value: T, tick: u64) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.push_full(value, tick, true)
    }

    /// Push a new value stamped with `tick` and explicit `enabled` state.
    pub fn push_full(&mut self, value: T, tick: u64, enabled: bool) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        self.changed_ticks.try_push(tick).map_err(|refused| EcsError::Alloc(refused.why))?;
        if let Some(bits) = self.enabled.as_mut() {
            if let Err(err) = bits.try_push(enabled) {
                let _ = self.changed_ticks.pop();
                return Err(EcsError::Alloc(err));
            }
        }
        if let Err(refused) = self.data.try_push(value) {
            let _ = self.changed_ticks.pop();
            if let Some(bits) = self.enabled.as_mut() {
                let _ = bits.pop();
            }
            return Err(EcsError::Alloc(refused.why));
        }
        if tick > self.max_tick {
            self.max_tick = tick;
        }
        Ok(())
    }

    /// Replace an existing value at `row`.
    #[inline]
    pub fn set(&mut self, table: TableId, row: usize, value: T) -> Result<(), EcsError> {
        let len = self.data.len();
        let slot =
            self.data.get_mut(row).ok_or(EcsError::RowOutOfBounds {
                table,
                row,
                len,
            })?;
        *slot = value;
        Ok(())
    }

    /// Replace an existing value at `row` and stamp its change `tick`.
    #[inline]
    pub fn set_tick(
        &mut self,
        table: TableId,
        row: usize,
        value: T,
        tick: u64,
    ) -> Result<(), EcsError> {
        let len = self.data.len();
        let slot =
            self.data.get_mut(row).ok_or(EcsError::RowOutOfBounds {
                table,
                row,
                len,
            })?;
        *slot = value;
        if let Some(t) = self.changed_ticks.get_mut(row) {
            *t = tick;
        }
        if tick > self.max_tick {
            self.max_tick = tick;
        }
        Ok(())
    }

    /// Number of stored elements.
    #[inline]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Whether the column is empty.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Per-row change tick slice (1:1 aligned with [`Self::as_slice`]).
    #[inline]
    pub fn changed_ticks(&self) -> &[u64] {
        self.changed_ticks.as_slice()
    }

    /// Highest change tick stored in this column (`0` if untouched).
    #[inline]
    pub fn max_tick_val(&self) -> u64 {
        self.max_tick
    }

    /// Shared reference to the value at `row`.
    #[inline]
    pub fn get(&self, row: usize) -> Option<&T> {
        self.data.as_slice().get(row)
    }

    /// Mutable reference to the value at `row`.
    #[inline]
    pub fn get_mut(&mut self, row: usize) -> Option<&mut T> {
        self.data.get_mut(row)
    }

    /// Contiguous read-only slice over all values in this column.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.data.as_slice()
    }

    /// Contiguous mutable slice over all values in this column.
    #[inline]
    pub fn as_slice_mut(&mut self) -> &mut [T] {
        self.data.as_mut_slice()
    }

    /// Disjoint borrow of the read-only slice and optional `CanToggle` enable bitmask.
    #[inline]
    pub(crate) fn slice_and_enabled(&self) -> (&[T], Option<&CapBitCol>) {
        (self.data.as_slice(), self.enabled.as_ref())
    }

    /// Disjoint borrow of the mutable slice and optional `CanToggle` enable bitmask.
    #[inline]
    pub(crate) fn slice_mut_and_enabled(&mut self) -> (&mut [T], Option<&CapBitCol>) {
        (self.data.as_mut_slice(), self.enabled.as_ref())
    }

    /// Whether `row` is enabled (`true` when not toggleable).
    #[inline]
    pub fn is_enabled(&self, row: usize) -> bool {
        match self.enabled.as_ref() {
            Some(bits) => bits.get(row).unwrap_or(false),
            None => true,
        }
    }

    /// Remove and return `(value, changed_tick, enabled)` at `row` using O(1) swap-remove.
    pub fn swap_remove_full(&mut self, table: TableId, row: usize) -> Result<(T, u64, bool), EcsError> {
        let len = self.data.len();
        if row >= len {
            return Err(EcsError::RowOutOfBounds { table, row, len });
        }
        let val = self.data.remove_swap(row);
        let tick = if row < self.changed_ticks.len() {
            self.changed_ticks.remove_swap(row)
        } else {
            0
        };
        let enabled = match self.enabled.as_mut() {
            Some(bits) => bitcol_swap_remove(bits, row).unwrap_or(true),
            None => true,
        };
        Ok((val, tick, enabled))
    }

    /// Remove and return the value at `row` using O(1) swap-remove.
    pub fn swap_remove(&mut self, table: TableId, row: usize) -> Result<T, EcsError> {
        self.swap_remove_full(table, row).map(|(v, _, _)| v)
    }

    /// Free all buffers via the active `using alloc: Alloc<'_>` capability.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a, T: 'static> DropWith<Alloc<'a>> for TypedColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { data, changed_ticks, enabled, .. } = self;
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
    }
}

impl<'a, T: 'static> DropWith<Bump<'a>> for TypedColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { data, changed_ticks, enabled, .. } = self;
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
    }
}

impl<'a, T: 'static> DropWith<Arena<'a>> for TypedColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { data, changed_ticks, enabled, .. } = self;
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
    }
}

/// Safe non-linear wrapper around `TypedColumn<T>` so it can live inside `ABox<'a, dyn AnyColumn + 'a>`
/// while deterministically tearing down all `CapVec`/`CapBitCol` buffers on drop.
pub(crate) struct GuardedColumn<'a, T: 'static> {
    inner: Guarded<'a, TypedColumn<T>>,
}

impl<'a, T: 'static> AnyColumn for GuardedColumn<'a, T> {
    #[inline]
    fn len(&self) -> usize {
        self.inner.0.len()
    }

    #[inline]
    fn type_id(&self) -> TypeId {
        TypeId::of::<T>()
    }

    #[inline]
    fn as_any(&self) -> &dyn Any {
        &self.inner.0
    }

    #[inline]
    fn as_any_mut(&mut self) -> &mut dyn Any {
        &mut self.inner.0
    }

    #[inline]
    fn changed_tick(&self, row: usize) -> u64 {
        self.inner.0.changed_ticks.as_slice().get(row).copied().unwrap_or(0)
    }

    #[inline]
    fn max_tick(&self) -> u64 {
        self.inner.0.max_tick
    }

    #[inline]
    fn set_changed_tick(&mut self, row: usize, tick: u64) {
        if let Some(slot) = self.inner.0.changed_ticks.get_mut(row) {
            *slot = tick;
        }
        if tick > self.inner.0.max_tick {
            self.inner.0.max_tick = tick;
        }
    }

    #[inline]
    fn is_toggleable(&self) -> bool {
        self.inner.0.enabled.is_some()
    }

    fn enable_toggle(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.inner.0.enable_toggle_mask()
    }

    fn set_row_enabled(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        enabled: bool,
    ) -> Result<(), EcsError> {
        let len = self.inner.0.data.len();
        if row >= len {
            return Err(EcsError::RowOutOfBounds { table, row, len });
        }
        let bits = self.inner.0.enabled.as_mut().ok_or(EcsError::ComponentNotToggleable(cid))?;
        if row >= bits.len() {
            return Err(EcsError::RowOutOfBounds { table, row, len: bits.len() });
        }
        bits.set(row, enabled);
        Ok(())
    }

    #[inline]
    fn is_row_enabled(&self, row: usize) -> bool {
        self.inner.0.is_enabled(row)
    }

    #[inline]
    fn enabled_bits(&self) -> Option<&CapBitCol> {
        self.inner.0.enabled.as_ref()
    }

    fn swap_remove_drop(&mut self, table: TableId, row: usize) -> Result<(), EcsError> {
        let _ = self.inner.0.swap_remove(table, row)?;
        Ok(())
    }

    fn move_row_to(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        dst: &mut dyn AnyColumn,
    ) -> Result<(), EcsError>
    using alloc: Alloc<'_> {
        let dst_typed = dst
            .as_any_mut()
            .downcast_mut::<TypedColumn<T>>()
            .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
        let (value, tick, enabled) = self.inner.0.swap_remove_full(table, row)?;
        dst_typed.push_full(value, tick, enabled)
    }

    fn copy_row_to(
        &self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        dst: &mut dyn AnyColumn,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some(dup) = self.inner.0.duplicator else {
            return Ok(false);
        };
        let len = self.inner.0.data.len();
        let src_val = self
            .inner
            .0
            .data
            .as_slice()
            .get(row)
            .ok_or(EcsError::RowOutOfBounds { table, row, len })?;
        let tick = self.changed_tick(row);
        let enabled = self.is_row_enabled(row);
        let dst_typed = dst
            .as_any_mut()
            .downcast_mut::<TypedColumn<T>>()
            .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
        dst_typed.push_full(dup(src_val), tick, enabled)?;
        Ok(true)
    }

    #[inline]
    fn is_reflected(&self) -> bool {
        self.inner.0.reflect.is_some()
    }

    fn row_to_value<'b>(
        &self,
        table: TableId,
        row: usize,
        _cid: ComponentId,
        alloc: Alloc<'b>,
    ) -> Result<Option<Value<Alloc<'b>>>, ReflectError> {
        let Some(vtable) = self.inner.0.reflect else {
            return Ok(None);
        };
        let len = self.inner.0.data.len();
        let val = self
            .inner
            .0
            .data
            .as_slice()
            .get(row)
            .ok_or(ReflectError::Ecs(EcsError::RowOutOfBounds { table, row, len }))?;
        (vtable.to_value)(val, alloc).map(Some)
    }

    fn patch_row_from_value<'b>(
        &mut self,
        table: TableId,
        row: usize,
        cid: ComponentId,
        patch: &Value<Alloc<'b>>,
        alloc: Alloc<'b>,
    ) -> Result<(), ReflectError> {
        let Some(vtable) = self.inner.0.reflect else {
            return Err(ReflectError::NotReflected(cid));
        };
        let len = self.inner.0.data.len();
        let slot = self
            .inner
            .0
            .data
            .get_mut(row)
            .ok_or(ReflectError::Ecs(EcsError::RowOutOfBounds { table, row, len }))?;
        (vtable.patch_value)(slot, patch, alloc)
    }

    fn push_from_value<'b>(
        &mut self,
        cid: ComponentId,
        val: &Value<Alloc<'b>>,
        alloc: Alloc<'b>,
    ) -> Result<(), ReflectError> {
        let Some(vtable) = self.inner.0.reflect else {
            return Err(ReflectError::NotReflected(cid));
        };
        let item = (vtable.from_value)(val, alloc)?;
        with alloc = alloc {
            self.inner.0.push(item).map_err(ReflectError::from)
        }
    }

    fn encode_row(
        &self,
        table: TableId,
        row: usize,
        _cid: ComponentId,
        out: &mut CapVec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let len = self.inner.0.data.len();
        let val = self
            .inner
            .0
            .data
            .as_slice()
            .get(row)
            .ok_or(EcsError::RowOutOfBounds { table, row, len })?;
        if let Some(codec) = self.inner.0.codec {
            out.try_push(1u8).map_err(|r| EcsError::Alloc(r.why))?;
            (codec.encode)(val, out, alloc)?;
            return Ok(true);
        }
        if let Some(vtable) = self.inner.0.reflect {
            let rv = (vtable.to_value)(val, alloc)
                .map_err(|_| EcsError::InvalidSnapshot { reason: "failed to reflect component" })?;
            let json = blaze_json::to_string_in(&rv, JsonWriteOptions::COMPACT, alloc)
                .map_err(|_| EcsError::InvalidSnapshot { reason: "failed to encode reflected json" })?;
            out.try_push(2u8).map_err(|r| EcsError::Alloc(r.why))?;
            out.try_extend_from_slice(json.as_str().as_bytes())?;
            return Ok(true);
        }
        Ok(false)
    }

    fn push_decoded_row(
        &mut self,
        _cid: ComponentId,
        bytes: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some((&tag, payload)) = bytes.split_first() else {
            return Err(EcsError::InvalidSnapshot { reason: "empty component payload" });
        };
        match tag {
            1u8 => {
                let Some(codec) = self.inner.0.codec else {
                    return Ok(false);
                };
                let item = (codec.decode)(payload)?;
                self.inner.0.push_full(item, tick, enabled)?;
                Ok(true)
            }
            2u8 => {
                let Some(vtable) = self.inner.0.reflect else {
                    return Ok(false);
                };
                let val = blaze_json::read_in(payload, JsonLimits::SHIPPED, alloc).map_err(|_| {
                    EcsError::InvalidSnapshot { reason: "invalid reflected json payload" }
                })?;
                let item = (vtable.from_value)(&val, alloc).map_err(|_| {
                    EcsError::InvalidSnapshot { reason: "reflected component decode failed" }
                })?;
                self.inner.0.push_full(item, tick, enabled)?;
                Ok(true)
            }
            _ => Err(EcsError::InvalidSnapshot { reason: "unknown component payload tag" }),
        }
    }
}

// =============================================================================
// Flecs 4.2 Sparse Component & Data-Bearing Pair Storage (Zero Archetype Moves!)
// =============================================================================

/// Type-erased out-of-table sparse storage for Flecs 4.2 `Sparse` components and data-bearing
/// `(Component, Target)` pairs.
pub trait AnySparseColumn {
    /// Number of entities storing a value in this sparse map.
    fn len(&self) -> usize;

    /// Downcast handle to `&SparseColumn<T>`.
    fn as_any(&self) -> &dyn Any;

    /// Downcast handle to `&mut SparseColumn<T>`.
    fn as_any_mut(&mut self) -> &mut dyn Any;

    /// Entities currently stored in this sparse column.
    fn entities(&self) -> &[Entity];

    /// Whether `entity` has a value stored here.
    fn contains(&self, entity: Entity) -> bool;

    /// Remove `entity`'s value if present, returning `true` if removed.
    fn remove_entity(&mut self, entity: Entity) -> bool;

    /// Change tick for `entity` (`0` if absent).
    fn entity_changed_tick(&self, entity: Entity) -> u64;

    /// Whether `entity`'s value is enabled (`true` if not toggleable).
    fn is_entity_enabled(&self, entity: Entity) -> bool;

    /// Enable `CanToggle` on this sparse column.
    fn enable_toggle(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_>;

    /// Set enabled bit for `entity`.
    fn set_entity_enabled(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        enabled: bool,
    ) -> Result<(), EcsError>;

    /// Copy `src`'s value to `dst` if copyable.
    fn copy_entity_to(&mut self, src: Entity, dst: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;

    /// Encode `entity`'s value into deterministic snapshot bytes.
    fn encode_entity(
        &self,
        entity: Entity,
        cid: ComponentId,
        out: &mut CapVec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;

    /// Decode snapshot bytes and insert for `entity` with `tick` and `enabled`.
    fn decode_and_insert(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        bytes: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_>;
}

/// Zero-stored-allocator dense-packed sparse storage (`Entity -> T`) with O(log N) lookup and
/// O(1) swap-remove.
#[blaze::linear]
pub struct SparseColumn<T: 'static> {
    entities: CapVec<Entity>,
    data: CapVec<T>,
    changed_ticks: CapVec<u64>,
    enabled: Option<CapBitCol>,
    index: CapFlatMap<Entity, usize>,
    max_tick: u64,
    duplicator: Option<fn(&T) -> T>,
    reflect: Option<ReflectVtable<T>>,
    codec: Option<BinaryCodec<T>>,
}

impl<T: 'static> SparseColumn<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            entities: CapVec::new(),
            data: CapVec::new(),
            changed_ticks: CapVec::new(),
            enabled: None,
            index: CapFlatMap::new(),
            max_tick: 0,
            duplicator: None,
            reflect: None,
            codec: None,
        }
    }

    #[inline]
    pub(crate) fn enable_copy(&mut self)
    where
        T: Copy,
    {
        fn copy_val<T: Copy>(v: &T) -> T {
            *v
        }
        self.duplicator = Some(copy_val::<T>);
    }

    #[inline]
    pub(crate) fn enable_reflect(&mut self)
    where
        T: ReflectComponent,
    {
        self.reflect = Some(reflect_vtable::<T>());
    }

    #[inline]
    pub(crate) fn enable_codec(&mut self, codec: BinaryCodec<T>) {
        self.codec = Some(codec);
    }

    pub fn enable_toggle_mask(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        if self.enabled.is_some() {
            return Ok(());
        }
        let bits = CapBitCol::try_from_elem(true, self.data.len())?;
        if let Some(old) = blaze_own::replace_linear(&mut self.enabled, Some(bits)) {
            old.free();
        }
        Ok(())
    }

    /// Insert or replace `entity`'s value, returning `Ok(true)` if newly added.
    pub fn set_full(
        &mut self,
        entity: Entity,
        value: T,
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        if let Some(&idx) = self.index.get(&entity) {
            if let Some(slot) = self.data.get_mut(idx) {
                *slot = value;
            }
            if let Some(t) = self.changed_ticks.get_mut(idx) {
                *t = tick;
            }
            if let Some(bits) = self.enabled.as_mut() {
                if idx < bits.len() {
                    bits.set(idx, enabled);
                }
            }
            if tick > self.max_tick {
                self.max_tick = tick;
            }
            return Ok(false);
        }
        let idx = self.data.len();
        self.entities.try_push(entity).map_err(|r| EcsError::Alloc(r.why))?;
        if let Err(r) = self.changed_ticks.try_push(tick) {
            let _ = self.entities.pop();
            return Err(EcsError::Alloc(r.why));
        }
        if let Some(bits) = self.enabled.as_mut() {
            if let Err(err) = bits.try_push(enabled) {
                let _ = self.entities.pop();
                let _ = self.changed_ticks.pop();
                return Err(EcsError::Alloc(err));
            }
        }
        if let Err(r) = self.index.try_insert(entity, idx) {
            let _ = self.entities.pop();
            let _ = self.changed_ticks.pop();
            if let Some(bits) = self.enabled.as_mut() {
                let _ = bits.pop();
            }
            return Err(EcsError::Alloc(r.why));
        }
        if let Err(r) = self.data.try_push(value) {
            let _ = self.index.remove(&entity);
            let _ = self.entities.pop();
            let _ = self.changed_ticks.pop();
            if let Some(bits) = self.enabled.as_mut() {
                let _ = bits.pop();
            }
            return Err(EcsError::Alloc(r.why));
        }
        if tick > self.max_tick {
            self.max_tick = tick;
        }
        Ok(true)
    }

    #[inline]
    pub fn get(&self, entity: Entity) -> Option<&T> {
        let &idx = self.index.get(&entity)?;
        self.data.as_slice().get(idx)
    }

    #[inline]
    pub fn get_mut(&mut self, entity: Entity) -> Option<&mut T> {
        let &idx = self.index.get(&entity)?;
        self.data.get_mut(idx)
    }

    /// Remove `entity`'s value in O(log N) index update + O(1) swap-remove.
    pub fn remove(&mut self, entity: Entity) -> Option<T> {
        let idx = self.index.remove(&entity)?;
        let val = self.data.remove_swap(idx);
        let _ = self.entities.remove_swap(idx);
        if idx < self.changed_ticks.len() {
            let _ = self.changed_ticks.remove_swap(idx);
        }
        if let Some(bits) = self.enabled.as_mut() {
            let _ = bitcol_swap_remove(bits, idx);
        }
        if let Some(&moved_ent) = self.entities.as_slice().get(idx) {
            if let Some(slot) = self.index.get_mut(&moved_ent) {
                *slot = idx;
            }
        }
        Some(val)
    }
}

impl<'a, T: 'static> DropWith<Alloc<'a>> for SparseColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { entities, data, changed_ticks, enabled, index, .. } = self;
        entities.drop_with(cx);
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
        index.drop_with(cx);
    }
}

impl<'a, T: 'static> DropWith<Bump<'a>> for SparseColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { entities, data, changed_ticks, enabled, index, .. } = self;
        entities.drop_with(cx);
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
        index.drop_with(cx);
    }
}

impl<'a, T: 'static> DropWith<Arena<'a>> for SparseColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { entities, data, changed_ticks, enabled, index, .. } = self;
        entities.drop_with(cx);
        data.drop_with(cx);
        changed_ticks.drop_with(cx);
        enabled.drop_with(cx);
        index.drop_with(cx);
    }
}

pub(crate) struct GuardedSparseColumn<'a, T: 'static> {
    inner: Guarded<'a, SparseColumn<T>>,
}

impl<'a, T: 'static> AnySparseColumn for GuardedSparseColumn<'a, T> {
    #[inline]
    fn len(&self) -> usize {
        self.inner.0.data.len()
    }

    #[inline]
    fn as_any(&self) -> &dyn Any {
        &self.inner.0
    }

    #[inline]
    fn as_any_mut(&mut self) -> &mut dyn Any {
        &mut self.inner.0
    }

    #[inline]
    fn entities(&self) -> &[Entity] {
        self.inner.0.entities.as_slice()
    }

    #[inline]
    fn contains(&self, entity: Entity) -> bool {
        self.inner.0.index.contains_key(&entity)
    }

    #[inline]
    fn remove_entity(&mut self, entity: Entity) -> bool {
        self.inner.0.remove(entity).is_some()
    }

    #[inline]
    fn entity_changed_tick(&self, entity: Entity) -> u64 {
        let Some(&idx) = self.inner.0.index.get(&entity) else { return 0 };
        self.inner.0.changed_ticks.as_slice().get(idx).copied().unwrap_or(0)
    }

    #[inline]
    fn is_entity_enabled(&self, entity: Entity) -> bool {
        let Some(&idx) = self.inner.0.index.get(&entity) else { return false };
        match self.inner.0.enabled.as_ref() {
            Some(bits) => bits.get(idx).unwrap_or(false),
            None => true,
        }
    }

    fn enable_toggle(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.inner.0.enable_toggle_mask()
    }

    fn set_entity_enabled(
        &mut self,
        entity: Entity,
        cid: ComponentId,
        enabled: bool,
    ) -> Result<(), EcsError> {
        let &idx = self.inner.0.index.get(&entity).ok_or(EcsError::MissingComponent(cid))?;
        let bits = self.inner.0.enabled.as_mut().ok_or(EcsError::ComponentNotToggleable(cid))?;
        if idx >= bits.len() {
            return Err(EcsError::MissingComponent(cid));
        }
        bits.set(idx, enabled);
        Ok(())
    }

    fn copy_entity_to(&mut self, src: Entity, dst: Entity) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some(dup) = self.inner.0.duplicator else {
            return Ok(false);
        };
        let Some(&src_idx) = self.inner.0.index.get(&src) else {
            return Ok(false);
        };
        let Some(val) = self.inner.0.data.as_slice().get(src_idx) else {
            return Ok(false);
        };
        let cloned = dup(val);
        let tick = self.inner.0.changed_ticks.as_slice().get(src_idx).copied().unwrap_or(0);
        let enabled = match self.inner.0.enabled.as_ref() {
            Some(bits) => bits.get(src_idx).unwrap_or(true),
            None => true,
        };
        let _ = self.inner.0.set_full(dst, cloned, tick, enabled)?;
        Ok(true)
    }

    fn encode_entity(
        &self,
        entity: Entity,
        cid: ComponentId,
        out: &mut CapVec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let val = self.inner.0.get(entity).ok_or(EcsError::MissingComponent(cid))?;
        if let Some(codec) = self.inner.0.codec {
            out.try_push(1u8).map_err(|r| EcsError::Alloc(r.why))?;
            (codec.encode)(val, out, alloc)?;
            return Ok(true);
        }
        if let Some(vtable) = self.inner.0.reflect {
            let rv = (vtable.to_value)(val, alloc)
                .map_err(|_| EcsError::InvalidSnapshot { reason: "failed to reflect sparse component" })?;
            let json = blaze_json::to_string_in(&rv, JsonWriteOptions::COMPACT, alloc).map_err(|_| {
                EcsError::InvalidSnapshot { reason: "failed to encode sparse reflected json" }
            })?;
            out.try_push(2u8).map_err(|r| EcsError::Alloc(r.why))?;
            out.try_extend_from_slice(json.as_str().as_bytes())?;
            return Ok(true);
        }
        Ok(false)
    }

    fn decode_and_insert(
        &mut self,
        entity: Entity,
        _cid: ComponentId,
        bytes: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some((&tag, payload)) = bytes.split_first() else {
            return Err(EcsError::InvalidSnapshot { reason: "empty sparse component payload" });
        };
        match tag {
            1u8 => {
                let Some(codec) = self.inner.0.codec else {
                    return Ok(false);
                };
                let item = (codec.decode)(payload)?;
                let _ = self.inner.0.set_full(entity, item, tick, enabled)?;
                Ok(true)
            }
            2u8 => {
                let Some(vtable) = self.inner.0.reflect else {
                    return Ok(false);
                };
                let val = blaze_json::read_in(payload, JsonLimits::SHIPPED, alloc).map_err(|_| {
                    EcsError::InvalidSnapshot { reason: "invalid sparse reflected json payload" }
                })?;
                let item = (vtable.from_value)(&val, alloc).map_err(|_| {
                    EcsError::InvalidSnapshot { reason: "sparse reflected decode failed" }
                })?;
                let _ = self.inner.0.set_full(entity, item, tick, enabled)?;
                Ok(true)
            }
            _ => Err(EcsError::InvalidSnapshot { reason: "unknown sparse payload tag" }),
        }
    }
}

// =============================================================================
// Safe Downcast Helpers & ComponentMeta
// =============================================================================

/// Downcast an [`AnyColumn`] to a shared slice `&[T]`.
#[inline]
pub(crate) fn downcast_slice<T: 'static>(
    col: &dyn AnyColumn,
    cid: ComponentId,
) -> Result<&[T], EcsError> {
    let typed = col
        .as_any()
        .downcast_ref::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
    Ok(typed.as_slice())
}

/// Downcast an [`AnyColumn`] to a mutable slice `&mut [T]`.
#[inline]
pub(crate) fn downcast_slice_mut<T: 'static>(
    col: &mut dyn AnyColumn,
    cid: ComponentId,
) -> Result<&mut [T], EcsError> {
    let typed = col
        .as_any_mut()
        .downcast_mut::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
    Ok(typed.as_slice_mut())
}

/// Downcast an [`AnyColumn`] to a shared slice `&[T]` and optional `CanToggle` enable bitmask.
#[inline]
pub(crate) fn downcast_slice_and_enabled<T: 'static>(
    col: &dyn AnyColumn,
    cid: ComponentId,
) -> Result<(&[T], Option<&CapBitCol>), EcsError> {
    let typed = col
        .as_any()
        .downcast_ref::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
    Ok(typed.slice_and_enabled())
}

/// Downcast an [`AnyColumn`] to a mutable slice `&mut [T]` and optional `CanToggle` enable bitmask.
#[inline]
pub(crate) fn downcast_slice_mut_and_enabled<T: 'static>(
    col: &mut dyn AnyColumn,
    cid: ComponentId,
) -> Result<(&mut [T], Option<&CapBitCol>), EcsError> {
    let typed = col
        .as_any_mut()
        .downcast_mut::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })?;
    Ok(typed.slice_mut_and_enabled())
}

/// Downcast an [`AnyColumn`] to a mutable `&mut TypedColumn<T>`.
#[inline]
pub(crate) fn downcast_typed_mut<T: 'static>(
    col: &mut dyn AnyColumn,
    cid: ComponentId,
) -> Result<&mut TypedColumn<T>, EcsError> {
    col.as_any_mut()
        .downcast_mut::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })
}

/// Downcast an [`AnyColumn`] to a shared `&TypedColumn<T>`.
#[inline]
pub(crate) fn downcast_typed<T: 'static>(
    col: &dyn AnyColumn,
    cid: ComponentId,
) -> Result<&TypedColumn<T>, EcsError> {
    col.as_any()
        .downcast_ref::<TypedColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })
}

/// Downcast an [`AnySparseColumn`] to `&SparseColumn<T>`.
#[inline]
pub(crate) fn downcast_sparse<T: 'static>(
    col: &dyn AnySparseColumn,
    cid: ComponentId,
) -> Result<&SparseColumn<T>, EcsError> {
    col.as_any()
        .downcast_ref::<SparseColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })
}

/// Downcast an [`AnySparseColumn`] to `&mut SparseColumn<T>`.
#[inline]
pub(crate) fn downcast_sparse_mut<T: 'static>(
    col: &mut dyn AnySparseColumn,
    cid: ComponentId,
) -> Result<&mut SparseColumn<T>, EcsError> {
    col.as_any_mut()
        .downcast_mut::<SparseColumn<T>>()
        .ok_or(EcsError::ComponentTypeMismatch { component: cid })
}

/// Metadata stored per registered component type inside a `World`.
#[blaze::linear]
pub struct ComponentMeta {
    pub id: ComponentId,
    pub name: CapString,
    pub type_id: TypeId,
    /// Size in bytes of the registered component type (`core::mem::size_of::<T>()`).
    pub size: usize,
    /// Optional Blaze record schema ID hook.
    pub schema_id: Option<u64>,
    /// Flecs 4.2 `OnInstantiate` policy (`Copy`, `Inherit`, or `DontInherit`).
    pub on_instantiate: OnInstantiate,
    /// Flecs 4.2 `Sparse` storage flag (data stored out-of-table with 0 archetype moves).
    pub is_sparse: bool,
    /// Flecs 4.2 `CanToggle` flag (per-table `BitCol` enable/disable without moving tables).
    pub can_toggle: bool,
    pub(crate) make_column: for<'a> fn(Alloc<'a>) -> Result<ABox<'a, dyn AnyColumn + 'a>, AllocFailure>,
    pub(crate) make_sparse:
        for<'a> fn(Alloc<'a>) -> Result<ABox<'a, dyn AnySparseColumn + 'a>, AllocFailure>,
    pub(crate) enable_copy_col: Option<fn(&mut dyn AnyColumn)>,
    pub(crate) enable_reflect_col: Option<fn(&mut dyn AnyColumn)>,
    pub(crate) enable_codec_col: Option<fn(&mut dyn AnyColumn)>,
    pub(crate) enable_copy_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    pub(crate) enable_reflect_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    pub(crate) enable_codec_sparse: Option<fn(&mut dyn AnySparseColumn)>,
    pub can_copy: bool,
    /// Whether live `bstd::data` reflection is enabled for this component.
    pub reflected: bool,
    /// Optional deterministic comptime [`TypeReflect`] metadata.
    pub type_reflect: Option<&'static TypeReflect>,
    pub(crate) schema_fn: Option<for<'a> fn(Alloc<'a>) -> Result<Value<Alloc<'a>>, AllocFailure>>,
    pub(crate) validate_value_fn:
        Option<for<'a> fn(&Value<Alloc<'a>>, Alloc<'a>) -> Result<(), ReflectError>>,
}

impl ComponentMeta {
    /// Human-readable component name.
    #[inline]
    pub fn name(&self) -> &str {
        self.name.as_str()
    }

    /// Return this component's reflected schema [`Value`], or `Ok(None)` if not reflected.
    #[inline]
    pub fn schema<'a>(&self) -> Result<Option<Value<Alloc<'a>>>, AllocFailure>
    using alloc: Alloc<'a> {
        match self.schema_fn {
            Some(f) => f(alloc).map(Some),
            None => Ok(None),
        }
    }

    /// Construct a fresh empty dense column configured with this component's hooks & traits.
    pub(crate) fn create_column<'a>(&self) -> Result<ABox<'a, dyn AnyColumn + 'a>, EcsError>
    using alloc: Alloc<'a> {
        let mut col = (self.make_column)(alloc)?;
        if let Some(enable) = self.enable_copy_col {
            enable(col.as_mut());
        }
        if let Some(enable) = self.enable_reflect_col {
            enable(col.as_mut());
        }
        if let Some(enable) = self.enable_codec_col {
            enable(col.as_mut());
        }
        if self.can_toggle {
            col.enable_toggle()?;
        }
        Ok(col)
    }

    /// Construct a fresh empty sparse column configured with this component's hooks & traits.
    pub(crate) fn create_sparse_column<'a>(
        &self,
    ) -> Result<ABox<'a, dyn AnySparseColumn + 'a>, EcsError>
    using alloc: Alloc<'a> {
        let mut col = (self.make_sparse)(alloc)?;
        if let Some(enable) = self.enable_copy_sparse {
            enable(col.as_mut());
        }
        if let Some(enable) = self.enable_reflect_sparse {
            enable(col.as_mut());
        }
        if let Some(enable) = self.enable_codec_sparse {
            enable(col.as_mut());
        }
        if self.can_toggle {
            col.enable_toggle()?;
        }
        Ok(col)
    }

    /// Validate that `val` decodes cleanly as this component before mutating any table.
    #[inline]
    pub(crate) fn validate_value<'a>(
        &self,
        val: &Value<Alloc<'a>>,
        alloc: Alloc<'a>,
    ) -> Result<(), ReflectError> {
        match self.validate_value_fn {
            Some(f) => f(val, alloc),
            None => Err(ReflectError::NotReflected(self.id)),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ComponentMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for ComponentMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for ComponentMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, .. } = self;
        name.drop_with(cx);
    }
}

/// Helper column factory for any component type `T`.
pub(crate) fn make_column_plain<'a, T: 'static>(
    alloc: Alloc<'a>,
) -> Result<ABox<'a, dyn AnyColumn + 'a>, AllocFailure> {
    let wrapped = GuardedColumn { inner: guard(TypedColumn::<T>::new(None), alloc) };
    let boxed: ABox<'a, GuardedColumn<'a, T>> =
        OwnBox::try_new_in(wrapped, alloc).map_err(|r| r.why)?;
    let dyn_box: ABox<'a, dyn AnyColumn + 'a> = boxed;
    Ok(dyn_box)
}

/// Helper sparse column factory for any component type `T`.
pub(crate) fn make_sparse_plain<'a, T: 'static>(
    alloc: Alloc<'a>,
) -> Result<ABox<'a, dyn AnySparseColumn + 'a>, AllocFailure> {
    let wrapped = GuardedSparseColumn { inner: guard(SparseColumn::<T>::new(), alloc) };
    let boxed: ABox<'a, GuardedSparseColumn<'a, T>> =
        OwnBox::try_new_in(wrapped, alloc).map_err(|r| r.why)?;
    let dyn_box: ABox<'a, dyn AnySparseColumn + 'a> = boxed;
    Ok(dyn_box)
}

/// Type-erased hook that enables `Copy` duplication on a `TypedColumn<T>`.
pub(crate) fn enable_copy_any<T: Copy + 'static>(col: &mut dyn AnyColumn) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<TypedColumn<T>>() {
        typed.enable_copy();
    }
}

/// Type-erased hook that enables `Copy` duplication on a `SparseColumn<T>`.
pub(crate) fn enable_copy_sparse_any<T: Copy + 'static>(col: &mut dyn AnySparseColumn) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<SparseColumn<T>>() {
        typed.enable_copy();
    }
}

/// Type-erased hook that enables live reflection on a `TypedColumn<T>`.
pub(crate) fn enable_reflect_any<T: ReflectComponent + 'static>(col: &mut dyn AnyColumn) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<TypedColumn<T>>() {
        typed.enable_reflect();
    }
}

/// Type-erased hook that enables live reflection on a `SparseColumn<T>`.
pub(crate) fn enable_reflect_sparse_any<T: ReflectComponent + 'static>(
    col: &mut dyn AnySparseColumn,
) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<SparseColumn<T>>() {
        typed.enable_reflect();
    }
}

/// Type-erased hook that enables [`SnapshotCodec`] binary serialization on a `TypedColumn<T>`.
pub(crate) fn enable_codec_any<T: SnapshotCodec>(col: &mut dyn AnyColumn) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<TypedColumn<T>>() {
        typed.enable_codec(snapshot_codec_vtable::<T>());
    }
}

/// Type-erased hook that enables [`SnapshotCodec`] binary serialization on a `SparseColumn<T>`.
pub(crate) fn enable_codec_sparse_any<T: SnapshotCodec>(col: &mut dyn AnySparseColumn) {
    if let Some(typed) = col.as_any_mut().downcast_mut::<SparseColumn<T>>() {
        typed.enable_codec(snapshot_codec_vtable::<T>());
    }
}
