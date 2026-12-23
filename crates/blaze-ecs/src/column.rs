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
    self, BitCol as CapBitCol, FlatMap as CapFlatMap, String as CapString,
};
use blaze_own::{Alloc, AllocFailure, Box as OwnBox, DropWith};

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
    pub encode: for<'a> fn(&T, &mut cap::Vec<u8>, Alloc<'a>) -> Result<(), EcsError>,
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
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_>;
    /// Decode `Self` from the exact bytes previously produced by [`Self::encode_snapshot`].
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError>;
}

// Both storage modes use the same tagged payload, with distinct diagnostics.
#[derive(Clone, Copy)]
enum Storage {
    Dense,
    Sparse,
}

impl Storage {
    fn invalid(self, dense: &'static str, sparse: &'static str) -> EcsError {
        let reason = match self {
            Self::Dense => dense,
            Self::Sparse => sparse,
        };
        EcsError::InvalidSnapshot { reason }
    }

    fn encode<T: 'static>(
        self,
        val: &T,
        codec: Option<BinaryCodec<T>>,
        reflect: Option<ReflectVtable<T>>,
        out: &mut cap::Vec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        if let Some(codec) = codec {
            out.try_push(1u8).map_err(|r| EcsError::Alloc(r.why))?;
            (codec.encode)(val, out, alloc)?;
        } else if let Some(vtable) = reflect {
            let Ok(rv) = (vtable.to_value)(val, alloc) else {
                return Err(self.invalid("failed to reflect component", "failed to reflect sparse component"));
            };
            let Ok(json) = blaze_json::to_string_in(&rv, JsonWriteOptions::COMPACT, alloc) else {
                return Err(self.invalid("failed to encode reflected json", "failed to encode sparse reflected json"));
            };
            out.try_push(2u8).map_err(|r| EcsError::Alloc(r.why))?;
            out.try_extend_from_slice(json.as_str().as_bytes())?;
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    fn decode<T: 'static>(
        self,
        bytes: &[u8],
        codec: Option<BinaryCodec<T>>,
        reflect: Option<ReflectVtable<T>>,
        insert: impl FnOnce(T) -> Result<(), EcsError>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let Some((&tag, payload)) = bytes.split_first() else {
            return Err(self.invalid("empty component payload", "empty sparse component payload"));
        };
        match tag {
            1 => {
                let Some(codec) = codec else { return Ok(false) };
                insert((codec.decode)(payload)?)?;
            }
            2 => {
                let Some(vtable) = reflect else { return Ok(false) };
                let Ok(val) = blaze_json::read_in(payload, JsonLimits::SHIPPED, alloc) else {
                    return Err(self.invalid("invalid reflected json payload", "invalid sparse reflected json payload"));
                };
                let Ok(item) = (vtable.from_value)(&val, alloc) else {
                    return Err(self.invalid("reflected component decode failed", "sparse reflected decode failed"));
                };
                insert(item)?;
            }
            _ => return Err(self.invalid("unknown component payload tag", "unknown sparse payload tag")),
        }
        Ok(true)
    }
}

/// Build a [`BinaryCodec<T>`] from any [`SnapshotCodec`] implementation.
pub(crate) fn snapshot_codec_vtable<T: SnapshotCodec>() -> BinaryCodec<T> {
    fn enc<'a, T: SnapshotCodec>(
        val: &T,
        out: &mut cap::Vec<u8>,
        alloc: Alloc<'a>,
    ) -> Result<(), EcsError> {
        with alloc = alloc { val.encode_snapshot(out) }
    }
    BinaryCodec { encode: enc::<T>, decode: T::decode_snapshot }
}

pub(super) fn scalar_bytes<const N: usize>(bytes: &[u8], reason: &'static str) -> Result<[u8; N], EcsError> {
    let Ok(arr) = bytes.try_into() else {
        return Err(EcsError::InvalidSnapshot { reason });
    };
    Ok(arr)
}

impl SnapshotCodec for u32 {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Ok(Self::from_le_bytes(scalar_bytes(bytes, "expected 4 bytes for u32")?))
    }
}

impl SnapshotCodec for i32 {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Ok(Self::from_le_bytes(scalar_bytes(bytes, "expected 4 bytes for i32")?))
    }
}

impl SnapshotCodec for u64 {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Ok(Self::from_le_bytes(scalar_bytes(bytes, "expected 8 bytes for u64")?))
    }
}

impl SnapshotCodec for i64 {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Ok(Self::from_le_bytes(scalar_bytes(bytes, "expected 8 bytes for i64")?))
    }
}

impl SnapshotCodec for f32 {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.to_le_bytes()).map_err(EcsError::Alloc)
    }

    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Ok(Self::from_le_bytes(scalar_bytes(bytes, "expected 4 bytes for f32")?))
    }
}

impl SnapshotCodec for bool {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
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
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        out.try_extend_from_slice(&self.raw().to_le_bytes()).map_err(EcsError::Alloc)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        let arr = scalar_bytes(bytes, "expected 8 bytes for Entity")?;
        Ok(Entity::from_raw(u64::from_le_bytes(arr)))
    }
}

impl SnapshotCodec for super::id::Parent {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.0.encode_snapshot(out)
    }
    fn decode_snapshot(bytes: &[u8]) -> Result<Self, EcsError> {
        Entity::decode_snapshot(bytes).map(super::id::Parent)
    }
}

impl SnapshotCodec for super::id::ParentDepth {
    fn encode_snapshot(&self, out: &mut cap::Vec<u8>) -> Result<(), EcsError> using alloc: Alloc<'_> {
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
    /// Reserve all parallel storage before an archetype move consumes its source row.
    fn reserve_row(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_>;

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
        out: &mut cap::Vec<u8>,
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
    data: cap::Vec<T>,
    changed_ticks: cap::Vec<u64>,
    enabled: Option<CapBitCol>,
    max_tick: u64,
    duplicator: Option<fn(&T) -> T>,
    reflect: Option<ReflectVtable<T>>,
    codec: Option<BinaryCodec<T>>,
}

fn enable_rows(mask: &mut Option<CapBitCol>, rows: usize) -> Result<(), EcsError>
using alloc: Alloc<'_> {
    if mask.is_none() {
        let bits = CapBitCol::try_from_elem(true, rows)?;
        if let Some(old) = blaze_own::replace_linear(mask, Some(bits)) {
            old.free();
        }
    }
    Ok(())
}

impl<T: 'static> TypedColumn<T> {
    #[inline]
    pub(crate) fn enable_copy(&mut self)
    where
        T: Copy,
    {
        self.duplicator = Some(|v| *v);
    }

    #[inline]
    pub(crate) fn enable_reflect(&mut self)
    where
        T: ReflectComponent,
    {
        self.reflect = Some(reflect_vtable::<T>());
    }

    /// Enable Flecs 4.2 `CanToggle` with all existing rows enabled.
    pub fn enable_toggle_mask(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        enable_rows(&mut self.enabled, self.data.len())
    }

    /// Create an empty column with zero allocations.
    #[inline]
    pub const fn new(duplicator: Option<fn(&T) -> T>) -> Self {
        Self {
            data: cap::Vec::new(),
            changed_ticks: cap::Vec::new(),
            enabled: None,
            max_tick: 0,
            duplicator,
            reflect: None,
            codec: None,
        }
    }

    fn reserve_row(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.data.try_reserve(1)?;
        self.changed_ticks.try_reserve(1)?;
        if let Some(bits) = self.enabled.as_mut() {
            bits.try_reserve(1)?;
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
        *self.checked_mut(table, row)? = value;
        Ok(())
    }

    #[inline]
    fn checked(&self, table: TableId, row: usize) -> Result<&T, EcsError> {
        self.get(row).ok_or(EcsError::RowOutOfBounds { table, row, len: self.len() })
    }

    #[inline]
    fn checked_mut(&mut self, table: TableId, row: usize) -> Result<&mut T, EcsError> {
        let len = self.len();
        self.get_mut(row).ok_or(EcsError::RowOutOfBounds { table, row, len })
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
        self.set(table, row, value)?;
        self.stamp(row, tick);
        Ok(())
    }

    #[inline]
    fn stamp(&mut self, row: usize, tick: u64) {
        if let Some(slot) = self.changed_ticks.get_mut(row) {
            *slot = tick;
            self.max_tick = self.max_tick.max(tick);
        }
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
            None => row < self.data.len(),
        }
    }

    /// Remove and return `(value, changed_tick, enabled)` at `row` using O(1) swap-remove.
    pub fn swap_remove_full(&mut self, table: TableId, row: usize) -> Result<(T, u64, bool), EcsError> {
        let len = self.data.len();
        if row >= len {
            return Err(EcsError::RowOutOfBounds { table, row, len });
        }
        if self.changed_ticks.len() != len || self.enabled.as_ref().is_some_and(|b| b.len() != len) {
            return Err(EcsError::InvalidTable(table));
        }
        let enabled = match self.enabled.as_mut() {
            Some(bits) => bitcol_swap_remove(bits, row).ok_or(EcsError::InvalidTable(table))?,
            None => true,
        };
        let val = self.data.remove_swap(row);
        let tick = self.changed_ticks.remove_swap(row);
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

impl<C: crate::guarded::Release, T: 'static> DropWith<C> for TypedColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { data, changed_ticks, enabled, .. } = self;
        cx.buffer(data);
        cx.buffer(changed_ticks);
        cx.toggles(enabled);
    }
}

/// Safe non-linear wrapper around `TypedColumn<T>` so it can live inside `OwnBox<dyn AnyColumn + 'a, Alloc<'a>>`
/// while deterministically tearing down all `cap::Vec`/`CapBitCol` buffers on drop.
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
        self.inner.0.stamp(row, tick);
    }

    #[inline]
    fn is_toggleable(&self) -> bool {
        self.inner.0.enabled.is_some()
    }

    fn enable_toggle(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.inner.0.enable_toggle_mask()
    }

    fn reserve_row(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        self.inner.0.reserve_row()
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
        let dst_typed = downcast_typed_mut::<T>(dst, cid)?;
        dst_typed.reserve_row()?;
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
        let src_val = self.inner.0.checked(table, row)?;
        let tick = self.changed_tick(row);
        let enabled = self.is_row_enabled(row);
        let dst_typed = downcast_typed_mut::<T>(dst, cid)?;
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
        let val = self.inner.0.checked(table, row)?;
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
        let slot = self.inner.0.checked_mut(table, row)?;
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
        out: &mut cap::Vec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let val = self.inner.0.checked(table, row)?;
        Storage::Dense.encode(val, self.inner.0.codec, self.inner.0.reflect, out)
    }

    fn push_decoded_row(
        &mut self,
        _cid: ComponentId,
        bytes: &[u8],
        tick: u64,
        enabled: bool,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let col = &mut self.inner.0;
        Storage::Dense.decode(bytes, col.codec, col.reflect, |item| {
            with alloc = alloc { col.push_full(item, tick, enabled) }
        })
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

    /// Reflect a stored value. Columns without reflection hooks are opaque.
    fn entity_to_value<'b>(
        &self,
        _entity: Entity,
        _alloc: Alloc<'b>,
    ) -> Result<Option<Value<Alloc<'b>>>, ReflectError> {
        Ok(None)
    }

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
        out: &mut cap::Vec<u8>,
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
    entities: cap::Vec<Entity>,
    data: cap::Vec<T>,
    changed_ticks: cap::Vec<u64>,
    enabled: Option<CapBitCol>,
    index: CapFlatMap<Entity, usize>,
    max_tick: u64,
    duplicator: Option<fn(&T) -> T>,
    reflect: Option<ReflectVtable<T>>,
    codec: Option<BinaryCodec<T>>,
}

impl<T: 'static> SparseColumn<T> {
    /// Enable Flecs 4.2 `CanToggle` with all existing rows enabled.
    pub fn enable_toggle_mask(&mut self) -> Result<(), EcsError> using alloc: Alloc<'_> {
        enable_rows(&mut self.enabled, self.data.len())
    }

    #[inline]
    pub const fn new() -> Self {
        Self {
            entities: cap::Vec::new(),
            data: cap::Vec::new(),
            changed_ticks: cap::Vec::new(),
            enabled: None,
            index: CapFlatMap::new(),
            max_tick: 0,
            duplicator: None,
            reflect: None,
            codec: None,
        }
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
            let _: Option<usize> = self.index.remove(&entity);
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

    pub(crate) fn get_mut_at_tick(&mut self, entity: Entity, tick: u64) -> Option<&mut T> {
        let &idx = self.index.get(&entity)?;
        let value = self.data.get_mut(idx)?;
        *self.changed_ticks.get_mut(idx)? = tick;
        self.max_tick = self.max_tick.max(tick);
        Some(value)
    }

    /// Remove `entity`'s value in O(log N) index update + O(1) swap-remove.
    pub fn remove(&mut self, entity: Entity) -> Option<T> {
        let idx = self.index.remove(&entity)?;
        let val = self.data.remove_swap(idx);
        let _: Entity = self.entities.remove_swap(idx);
        if idx < self.changed_ticks.len() {
            let _: u64 = self.changed_ticks.remove_swap(idx);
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

impl<C: crate::guarded::Release, T: 'static> DropWith<C> for SparseColumn<T> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { entities, data, changed_ticks, enabled, index, .. } = self;
        cx.buffer(entities);
        cx.buffer(data);
        cx.buffer(changed_ticks);
        cx.toggles(enabled);
        cx.buffer(index.into_vec());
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

    fn entity_to_value<'b>(
        &self,
        entity: Entity,
        alloc: Alloc<'b>,
    ) -> Result<Option<Value<Alloc<'b>>>, ReflectError> {
        let Some(vtable) = self.inner.0.reflect else { return Ok(None) };
        let Some(value) = self.inner.0.get(entity) else { return Ok(None) };
        (vtable.to_value)(value, alloc).map(Some)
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
        out: &mut cap::Vec<u8>,
    ) -> Result<bool, EcsError>
    using alloc: Alloc<'_> {
        let val = self.inner.0.get(entity).ok_or(EcsError::MissingComponent(cid))?;
        Storage::Sparse.encode(val, self.inner.0.codec, self.inner.0.reflect, out)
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
        let col = &mut self.inner.0;
        Storage::Sparse.decode(bytes, col.codec, col.reflect, |item| {
            with alloc = alloc { col.set_full(entity, item, tick, enabled).map(|_| ()) }
        })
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
    Ok(downcast_typed::<T>(col, cid)?.as_slice())
}

/// Downcast an [`AnyColumn`] to a mutable slice `&mut [T]`.
#[inline]
pub(crate) fn downcast_slice_mut<T: 'static>(
    col: &mut dyn AnyColumn,
    cid: ComponentId,
) -> Result<&mut [T], EcsError> {
    Ok(downcast_typed_mut::<T>(col, cid)?.as_slice_mut())
}

/// Downcast an [`AnyColumn`] to a shared slice `&[T]` and optional `CanToggle` enable bitmask.
#[inline]
pub(crate) fn downcast_slice_and_enabled<T: 'static>(
    col: &dyn AnyColumn,
    cid: ComponentId,
) -> Result<(&[T], Option<&CapBitCol>), EcsError> {
    Ok(downcast_typed::<T>(col, cid)?.slice_and_enabled())
}

/// Downcast an [`AnyColumn`] to a mutable slice `&mut [T]` and optional `CanToggle` enable bitmask.
#[inline]
pub(crate) fn downcast_slice_mut_and_enabled<T: 'static>(
    col: &mut dyn AnyColumn,
    cid: ComponentId,
) -> Result<(&mut [T], Option<&CapBitCol>), EcsError> {
    Ok(downcast_typed_mut::<T>(col, cid)?.slice_mut_and_enabled())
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
    pub(crate) factory: &'static dyn ColumnFactory,
    pub(crate) copy_hook: Option<ColumnHook>,
    pub(crate) reflect_hook: Option<ColumnHook>,
    pub(crate) codec_hook: Option<ColumnHook>,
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
    pub(crate) fn create_column<'a>(&self) -> Result<OwnBox<dyn AnyColumn + 'a, Alloc<'a>>, EcsError>
    using alloc: Alloc<'a> {
        let mut col = self.factory.dense(alloc)?;
        if let Some(hook) = self.copy_hook {
            hook.dense(self.id, col.as_mut())?;
        }
        if let Some(hook) = self.reflect_hook {
            hook.dense(self.id, col.as_mut())?;
        }
        if let Some(hook) = self.codec_hook {
            hook.dense(self.id, col.as_mut())?;
        }
        if self.can_toggle {
            col.enable_toggle()?;
        }
        Ok(col)
    }

    /// Construct a fresh empty sparse column configured with this component's hooks & traits.
    pub(crate) fn create_sparse_column<'a>(
        &self,
    ) -> Result<OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>, EcsError>
    using alloc: Alloc<'a> {
        let mut col = self.factory.sparse(alloc)?;
        if let Some(hook) = self.copy_hook {
            hook.sparse(self.id, col.as_mut())?;
        }
        if let Some(hook) = self.reflect_hook {
            hook.sparse(self.id, col.as_mut())?;
        }
        if let Some(hook) = self.codec_hook {
            hook.sparse(self.id, col.as_mut())?;
        }
        if self.can_toggle {
            col.enable_toggle()?;
        }
        Ok(col)
    }

    /// Validate that `val` decodes cleanly as this component before mutating any table.
    #[inline]
    pub fn validate_value<'a>(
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

impl<C: crate::guarded::Release> DropWith<C> for ComponentMeta {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { name, .. } = self;
        cx.buffer(name.into_bytes());
    }
}

// Trait methods carry the ECS effect contract across type erasure. Each registration
// installs a dense/sparse pair, including upgrades of already allocated columns.
pub(crate) trait ColumnFactory: Sync {
    fn dense<'a>(&self, alloc: Alloc<'a>) -> Result<OwnBox<dyn AnyColumn + 'a, Alloc<'a>>, AllocFailure>;
    fn sparse<'a>(&self, alloc: Alloc<'a>) -> Result<OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>, AllocFailure>;
}

struct Factory<T>(core::marker::PhantomData<fn() -> T>);

pub(crate) fn column_factory<T: 'static>() -> &'static dyn ColumnFactory {
    &Factory::<T>(core::marker::PhantomData)
}

impl<T: 'static> ColumnFactory for Factory<T> {
    fn dense<'a>(&self, alloc: Alloc<'a>) -> Result<OwnBox<dyn AnyColumn + 'a, Alloc<'a>>, AllocFailure> {
        let wrapped = GuardedColumn { inner: guard(TypedColumn::<T>::new(None), alloc) };
        let boxed: OwnBox<GuardedColumn<'a, T>, Alloc<'a>> =
            OwnBox::try_new_in(wrapped, alloc).map_err(|r| r.why)?;
        let dyn_box: OwnBox<dyn AnyColumn + 'a, Alloc<'a>> = boxed;
        Ok(dyn_box)
    }

    fn sparse<'a>(&self, alloc: Alloc<'a>) -> Result<OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>>, AllocFailure> {
        let wrapped = GuardedSparseColumn { inner: guard(SparseColumn::<T>::new(), alloc) };
        let boxed: OwnBox<GuardedSparseColumn<'a, T>, Alloc<'a>> =
            OwnBox::try_new_in(wrapped, alloc).map_err(|r| r.why)?;
        let dyn_box: OwnBox<dyn AnySparseColumn + 'a, Alloc<'a>> = boxed;
        Ok(dyn_box)
    }
}

pub(crate) type ColumnHook = &'static dyn ConfigureColumn;

pub(crate) trait ConfigureColumn: Sync {
    fn dense(&self, cid: ComponentId, col: &mut dyn AnyColumn) -> Result<(), EcsError>;
    fn sparse(&self, cid: ComponentId, col: &mut dyn AnySparseColumn) -> Result<(), EcsError>;
}

struct CopyColumns<T>(core::marker::PhantomData<fn() -> T>);
struct ReflectColumns<T>(core::marker::PhantomData<fn() -> T>);
struct CodecColumns<T>(core::marker::PhantomData<fn() -> T>);

pub(crate) fn copy_hook<T: Copy + 'static>() -> ColumnHook {
    &CopyColumns::<T>(core::marker::PhantomData)
}

pub(crate) fn reflect_hook<T: ReflectComponent>() -> ColumnHook {
    &ReflectColumns::<T>(core::marker::PhantomData)
}

pub(crate) fn codec_hook<T: SnapshotCodec>() -> ColumnHook {
    &CodecColumns::<T>(core::marker::PhantomData)
}

impl<T: Copy + 'static> ConfigureColumn for CopyColumns<T> {
    fn dense(&self, cid: ComponentId, col: &mut dyn AnyColumn) -> Result<(), EcsError> {
        downcast_typed_mut::<T>(col, cid)?.enable_copy();
        Ok(())
    }

    fn sparse(&self, cid: ComponentId, col: &mut dyn AnySparseColumn) -> Result<(), EcsError> {
        downcast_sparse_mut::<T>(col, cid)?.duplicator = Some(|v| *v);
        Ok(())
    }
}

impl<T: ReflectComponent> ConfigureColumn for ReflectColumns<T> {
    fn dense(&self, cid: ComponentId, col: &mut dyn AnyColumn) -> Result<(), EcsError> {
        downcast_typed_mut::<T>(col, cid)?.enable_reflect();
        Ok(())
    }

    fn sparse(&self, cid: ComponentId, col: &mut dyn AnySparseColumn) -> Result<(), EcsError> {
        downcast_sparse_mut::<T>(col, cid)?.reflect = Some(reflect_vtable::<T>());
        Ok(())
    }
}

impl<T: SnapshotCodec> ConfigureColumn for CodecColumns<T> {
    fn dense(&self, cid: ComponentId, col: &mut dyn AnyColumn) -> Result<(), EcsError> {
        downcast_typed_mut::<T>(col, cid)?.codec = Some(snapshot_codec_vtable::<T>());
        Ok(())
    }

    fn sparse(&self, cid: ComponentId, col: &mut dyn AnySparseColumn) -> Result<(), EcsError> {
        downcast_sparse_mut::<T>(col, cid)?.codec = Some(snapshot_codec_vtable::<T>());
        Ok(())
    }
}
