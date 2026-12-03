//! Zero-UB comptime struct-layout schema representation, deterministic diffing, rollback-safe
//! raw-byte state migration, and comptime reflection bridge (`for const f in fields_of::<T>()`).
//!
//! All types here are strictly `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`,
//! and content-addressed with item-relative deterministic BLAKE3 hashes (zero host paths or
//! memory addresses — rule 21 `keys-cover-every-input`, rule 25 `deterministic-output`).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::mem::{align_of, needs_drop, size_of};

use blaze_format_core::{Part, SchemaHash, schema_of};
use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{
    Alloc, AllocFailure, Arena, Bump, DropWith, String as OwnString, TextHead, Vec as OwnVec,
};

use crate::StateError;
use crate::patch::{AssetId, FnSigHash, GenEpoch, PageId, SlotId, StateId};
use crate::plant::HotPatchPlant;
use crate::schema::PrimTy;

/// BLAKE3 domain for content-addressing [`TypeLayoutId`] values.
pub const TYPE_LAYOUT_DOMAIN: &str = "blaze hot type layout 1";

/// BLAKE3 domain for content-addressing [`RawMigrationPlan`] digests.
pub const RAW_PLAN_DOMAIN: &str = "blaze hot raw migration plan 1";

/// Maximum fields permitted in one [`RawStructLayout`] (rule 18 `bounded-progress`).
pub const MAX_LAYOUT_FIELDS: usize = 512;

/// Maximum variants permitted in one [`RawEnumLayout`] (rule 18 `bounded-progress`).
pub const MAX_LAYOUT_VARIANTS: usize = 512;

/// Deterministic, content-addressed 128-bit type/layout identity (item-relative, zero host
/// paths or addresses — rule 21 `keys-cover-every-input`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TypeLayoutId(pub u128);

impl TypeLayoutId {
    /// Construct from a raw 128-bit hash value.
    #[inline]
    pub const fn from_raw(raw: u128) -> Self {
        Self(raw)
    }

    /// Derive a deterministic [`TypeLayoutId`] from a 32-byte BLAKE3 [`SchemaHash`].
    #[inline]
    pub const fn from_schema_hash(hash: SchemaHash) -> Self {
        let b = hash.0.0;
        Self(u128::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12],
            b[13], b[14], b[15],
        ]))
    }

    /// Derive a deterministic [`TypeLayoutId`] from a 32-byte BLAKE3 [`ContentId`].
    #[inline]
    pub const fn from_content_id(id: ContentId) -> Self {
        let b = id.0;
        Self(u128::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12],
            b[13], b[14], b[15],
        ]))
    }

    /// Compile-time deterministic [`TypeLayoutId`] for a primitive [`PrimTy`].
    #[inline]
    pub const fn of_prim(prim: PrimTy) -> Self {
        Self::from_schema_hash(prim.type_hash())
    }

    /// Compile-time deterministic [`TypeLayoutId`] for a named item-relative type (e.g. `"u64"`,
    /// `"Vec<f32>"`, `"MyHandle"`).
    #[inline]
    pub const fn const_from_name(item_relative_name: &str) -> Self {
        let h = schema_of(&[
            Part::Str(TYPE_LAYOUT_DOMAIN),
            Part::Str("named"),
            Part::Str(item_relative_name),
        ]);
        Self::from_schema_hash(h)
    }

    /// Compile-time deterministic [`TypeLayoutId`] from arbitrary canonical [`Part`]s.
    #[inline]
    pub const fn const_from_parts(parts: &[Part<'_>]) -> Self {
        Self::from_schema_hash(schema_of(parts))
    }
}

impl fmt::Display for TypeLayoutId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ty:{:032x}", self.0)
    }
}

/// Bitflags describing the hot-reload safety semantics of one struct field.
///
/// Never zero-initialize a field unless [`FieldFlags::ZEROABLE`] or [`FieldFlags::POD`] is
/// explicitly set (e.g., `NonNull<T>` or invariants-carrying handles MUST NOT set either).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FieldFlags(u8);

impl FieldFlags {
    /// No flags set (non-zeroable, no default, no drop, movable).
    pub const NONE: Self = Self(0);
    /// Plain Old Data: every bit pattern is valid, trivial copy, trivial discard, zeroable.
    pub const POD: Self = Self(1 << 0);
    /// All-zero bit pattern is a valid value of this type (e.g. integers, floats, `Option<NonNull>`).
    pub const ZEROABLE: Self = Self(1 << 1);
    /// Field provides an explicit default initializer hook (`Default` or `= expr`).
    pub const HAS_DEFAULT: Self = Self(1 << 2);
    /// Field owns a resource requiring [`RawMigrationHooks::drop_removed`] when dropped or rolled back.
    pub const NEEDS_DROP: Self = Self(1 << 3);
    /// Field is address-sensitive / pinned / self-referential and MUST NOT be relocated.
    pub const IMMOVABLE: Self = Self(1 << 4);

    /// Raw bitmask representation for deterministic hashing.
    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    /// Construct from raw bits, masking unknown bits.
    #[inline]
    pub const fn from_bits_truncate(bits: u8) -> Self {
        Self(bits & 0b0001_1111)
    }

    /// Combine two flag sets (`self | other`).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Return `true` if every bit in `other` is set in `self`.
    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn is_pod(self) -> bool {
        self.contains(Self::POD)
    }

    #[inline]
    pub const fn is_zeroable(self) -> bool {
        self.contains(Self::ZEROABLE) || self.contains(Self::POD)
    }

    #[inline]
    pub const fn has_default(self) -> bool {
        self.contains(Self::HAS_DEFAULT)
    }

    #[inline]
    pub const fn needs_drop(self) -> bool {
        self.contains(Self::NEEDS_DROP)
    }

    #[inline]
    pub const fn is_immovable(self) -> bool {
        self.contains(Self::IMMOVABLE)
    }
}

/// Struct-level hot-reload safety flags.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LayoutFlags(u8);

impl LayoutFlags {
    pub const NONE: Self = Self(0);
    /// Entire struct is Plain Old Data.
    pub const POD: Self = Self(1 << 0);
    /// Entire struct is pinned / self-referential and MUST NOT be relocated on layout change.
    pub const IMMOVABLE: Self = Self(1 << 1);

    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn is_pod(self) -> bool {
        (self.0 & Self::POD.0) != 0
    }

    #[inline]
    pub const fn is_immovable(self) -> bool {
        (self.0 & Self::IMMOVABLE.0) != 0
    }
}

/// Loud, zero-alloc typed refusal for any unsound or unsupported hot-reload mutation
/// (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotReloadRefused {
    /// An added field is neither zeroable/POD nor equipped with `HAS_DEFAULT`.
    AddedFieldNeedsDefault {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
    },
    /// A surviving field changed its type, size, or alignment with no registered converter hook.
    FieldTypeChanged {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
        old_type: TypeLayoutId,
        new_type: TypeLayoutId,
    },
    /// An `IMMOVABLE` struct or field would be relocated by a layout mutation.
    ImmovableTypeChanged {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
    },
    /// A function's ABI signature hash changed across hot reload (refused to prevent UB/segfault).
    SignatureChanged {
        fn_name: TextHead<96>,
        expected: FnSigHash,
        actual: FnSigHash,
    },
    /// An edited callee was inlined into a live caller that was not invalidated/updated in the
    /// same atomic reload batch.
    StaleInlinedCaller {
        caller_fn: TextHead<96>,
        callee_slot: SlotId,
    },
    /// Live `#[hot_state]` instance currently has active borrows and cannot be migrated yet.
    ActiveBorrowConflict {
        type_name: TextHead<96>,
        active_borrows: u32,
    },
    /// Arithmetic overflow computing field end offset (`offset + size`) or total struct layout.
    LayoutSizeOverflow {
        type_name: TextHead<96>,
    },
    /// Zero or non-power-of-two alignment in a struct or field schema.
    AlignmentUnsupported {
        type_name: TextHead<96>,
        align: usize,
    },
    /// Raw buffer length did not match the verified layout size.
    BufferSizeMismatch {
        type_name: TextHead<96>,
        expected: usize,
        actual: usize,
    },
    /// Raw buffer start address is not aligned to the required struct alignment.
    BufferAlignmentMismatch {
        type_name: TextHead<96>,
        align: usize,
        addr: usize,
    },
    /// Duplicate field name inside one struct layout schema.
    DuplicateFieldName {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
    },
    /// Field byte span extends past `struct_size` or violates field alignment.
    FieldOutOfBounds {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
        end: usize,
        struct_size: usize,
    },
    /// Two non-zero-sized fields in one struct layout overlap in byte range.
    OverlappingFields {
        type_name: TextHead<96>,
        field_a: TextHead<96>,
        field_b: TextHead<96>,
    },
    /// Default initializer hook failed during raw migration (old state preserved via rollback).
    InitHookFailed {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
        detail: TextHead<96>,
    },
    /// Explicit field converter hook failed during raw migration (old state preserved via rollback).
    ConvertHookFailed {
        type_name: TextHead<96>,
        field_name: TextHead<96>,
        detail: TextHead<96>,
    },
    /// Slot ID referenced by a patch or caller table does not exist in the live session.
    SlotNotRegistered {
        slot_id: SlotId,
    },
    /// State ID referenced by a reload delta is not registered in the live session.
    StateNotRegistered {
        state_id: StateId,
    },
    /// Asset/blob ID referenced by a reload delta is not registered in the live session.
    AssetNotRegistered {
        asset_id: AssetId,
    },
    /// Attempted to retire or decommit a JIT code page while active frames still hold its epoch.
    PageStillActive {
        page_id: PageId,
        active_callers: u32,
    },
    /// Bounded table or layout walk cap exceeded (rule 18 `bounded-progress`).
    BoundExceeded {
        what: TextHead<96>,
        limit: usize,
    },
    /// Allocator refused an allocation.
    Alloc(AllocFailure),
    /// Wrapped [`StateError`] from CBOR/schema subsystem.
    State(StateError),
}

impl HotReloadRefused {
    #[inline]
    pub fn added_field_needs_default(type_name: &str, field_name: &str) -> Self {
        Self::AddedFieldNeedsDefault {
            type_name: TextHead::of(type_name),
            field_name: TextHead::of(field_name),
        }
    }

    #[inline]
    pub fn field_type_changed(
        type_name: &str,
        field_name: &str,
        old_type: TypeLayoutId,
        new_type: TypeLayoutId,
    ) -> Self {
        Self::FieldTypeChanged {
            type_name: TextHead::of(type_name),
            field_name: TextHead::of(field_name),
            old_type,
            new_type,
        }
    }

    #[inline]
    pub fn immovable_type_changed(type_name: &str, field_name: &str) -> Self {
        Self::ImmovableTypeChanged {
            type_name: TextHead::of(type_name),
            field_name: TextHead::of(field_name),
        }
    }

    #[inline]
    pub fn signature_changed(fn_name: &str, expected: FnSigHash, actual: FnSigHash) -> Self {
        Self::SignatureChanged {
            fn_name: TextHead::of(fn_name),
            expected,
            actual,
        }
    }

    #[inline]
    pub fn init_hook_failed(type_name: &str, field_name: &str, detail: &str) -> Self {
        Self::InitHookFailed {
            type_name: TextHead::of(type_name),
            field_name: TextHead::of(field_name),
            detail: TextHead::of(detail),
        }
    }

    #[inline]
    pub fn convert_hook_failed(type_name: &str, field_name: &str, detail: &str) -> Self {
        Self::ConvertHookFailed {
            type_name: TextHead::of(type_name),
            field_name: TextHead::of(field_name),
            detail: TextHead::of(detail),
        }
    }

    #[inline]
    pub fn bound_exceeded(what: &str, limit: usize) -> Self {
        Self::BoundExceeded { what: TextHead::of(what), limit }
    }
}

impl From<AllocFailure> for HotReloadRefused {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl From<StateError> for HotReloadRefused {
    #[inline]
    fn from(err: StateError) -> Self {
        Self::State(err)
    }
}

impl fmt::Display for HotReloadRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HotReloadRefused::AddedFieldNeedsDefault { type_name, field_name } => write!(
                f,
                "hot reload refused: added field `{type_name}.{field_name}` is non-zeroable and has no default"
            ),
            HotReloadRefused::FieldTypeChanged { type_name, field_name, old_type, new_type } => {
                write!(
                    f,
                    "hot reload refused: field `{type_name}.{field_name}` changed type ({old_type} -> {new_type}) without converter hook"
                )
            }
            HotReloadRefused::ImmovableTypeChanged { type_name, field_name } => {
                if field_name.kept().is_empty() {
                    write!(
                        f,
                        "hot reload refused: immovable type `{type_name}` cannot be relocated"
                    )
                } else {
                    write!(
                        f,
                        "hot reload refused: immovable field `{type_name}.{field_name}` cannot be relocated"
                    )
                }
            }
            HotReloadRefused::SignatureChanged { fn_name, expected, actual } => write!(
                f,
                "hot reload refused: function `{fn_name}` ABI signature changed (expected {expected}, got {actual})"
            ),
            HotReloadRefused::StaleInlinedCaller { caller_fn, callee_slot } => write!(
                f,
                "hot reload refused: caller `{caller_fn}` inlined edited callee slot {} and was not invalidated",
                callee_slot.0
            ),
            HotReloadRefused::ActiveBorrowConflict { type_name, active_borrows } => write!(
                f,
                "hot reload refused: state `{type_name}` has {active_borrows} active borrow(s)"
            ),
            HotReloadRefused::LayoutSizeOverflow { type_name } => {
                write!(f, "hot reload refused: layout size overflow in `{type_name}`")
            }
            HotReloadRefused::AlignmentUnsupported { type_name, align } => write!(
                f,
                "hot reload refused: unsupported alignment {align} in `{type_name}` (must be power of two)"
            ),
            HotReloadRefused::BufferSizeMismatch { type_name, expected, actual } => write!(
                f,
                "hot reload refused: buffer size mismatch for `{type_name}` (expected {expected} bytes, got {actual})"
            ),
            HotReloadRefused::BufferAlignmentMismatch { type_name, align, addr } => write!(
                f,
                "hot reload refused: buffer for `{type_name}` at 0x{addr:x} is not {align}-byte aligned"
            ),
            HotReloadRefused::DuplicateFieldName { type_name, field_name } => write!(
                f,
                "hot reload refused: duplicate field name `{type_name}.{field_name}`"
            ),
            HotReloadRefused::FieldOutOfBounds { type_name, field_name, end, struct_size } => {
                write!(
                    f,
                    "hot reload refused: field `{type_name}.{field_name}` ends at {end}, past struct size {struct_size}"
                )
            }
            HotReloadRefused::OverlappingFields { type_name, field_a, field_b } => write!(
                f,
                "hot reload refused: overlapping fields `{type_name}.{field_a}` and `{type_name}.{field_b}`"
            ),
            HotReloadRefused::InitHookFailed { type_name, field_name, detail } => write!(
                f,
                "hot reload refused: default init failed for `{type_name}.{field_name}`: {detail}"
            ),
            HotReloadRefused::ConvertHookFailed { type_name, field_name, detail } => write!(
                f,
                "hot reload refused: converter failed for `{type_name}.{field_name}`: {detail}"
            ),
            HotReloadRefused::SlotNotRegistered { slot_id } => {
                write!(f, "hot reload refused: slot {} is not registered", slot_id.0)
            }
            HotReloadRefused::StateNotRegistered { state_id } => {
                write!(f, "hot reload refused: state {} is not registered", state_id.0)
            }
            HotReloadRefused::AssetNotRegistered { asset_id } => {
                write!(f, "hot reload refused: asset {} is not registered", asset_id.0)
            }
            HotReloadRefused::PageStillActive { page_id, active_callers } => write!(
                f,
                "hot reload refused: code page {} still has {active_callers} active caller(s)",
                page_id.0
            ),
            HotReloadRefused::BoundExceeded { what, limit } => {
                write!(f, "hot reload refused: `{what}` exceeded bound of {limit}")
            }
            HotReloadRefused::Alloc(err) => {
                write!(f, "hot reload refused: allocation failed ({err})")
            }
            HotReloadRefused::State(err) => write!(f, "hot reload refused: {err}"),
        }
    }
}

impl core::error::Error for HotReloadRefused {}

/// Compile-time / static reflected field metadata bridging Blaze's
/// `inline for f in bstd::reflect::fields_of::<T>()` directly into [`RawStructLayout`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReflectedFieldInfo {
    pub name: &'static str,
    pub index: usize,
    pub offset: usize,
    pub size: usize,
    pub align: usize,
    pub type_id: TypeLayoutId,
    pub ty_name: &'static str,
    pub flags: FieldFlags,
}

impl ReflectedFieldInfo {
    /// Construct a [`ReflectedFieldInfo`] at compile time from a concrete field type `F`,
    /// reading exact `size_of::<F>()`, `align_of::<F>()`, and `needs_drop::<F>()` automatically.
    #[inline]
    pub const fn of<F>(
        name: &'static str,
        index: usize,
        offset: usize,
        ty_name: &'static str,
        flags: FieldFlags,
    ) -> Self {
        let drop_flag = if needs_drop::<F>() { FieldFlags::NEEDS_DROP } else { FieldFlags::NONE };
        Self {
            name,
            index,
            offset,
            size: size_of::<F>(),
            align: align_of::<F>(),
            type_id: TypeLayoutId::const_from_name(ty_name),
            ty_name,
            flags: flags.union(drop_flag),
        }
    }

    /// Construct a [`ReflectedFieldInfo`] for a primitive field using its canonical [`PrimTy`] hash.
    #[inline]
    pub const fn of_prim<F>(
        name: &'static str,
        index: usize,
        offset: usize,
        prim: PrimTy,
        flags: FieldFlags,
    ) -> Self {
        let drop_flag = if needs_drop::<F>() { FieldFlags::NEEDS_DROP } else { FieldFlags::NONE };
        Self {
            name,
            index,
            offset,
            size: size_of::<F>(),
            align: align_of::<F>(),
            type_id: TypeLayoutId::of_prim(prim),
            ty_name: prim.name(),
            flags: flags.union(drop_flag),
        }
    }

    /// Construct a [`ReflectedFieldInfo`] directly from a single-home
    /// [`blaze_data::FieldDesc`] (emitted by `#[blaze::reflect]` + `inline for f in fields_of::<T>()`).
    #[inline]
    pub const fn from_field_desc(desc: blaze_data::FieldDesc, flags: FieldFlags) -> Self {
        let type_id = match desc.type_tag {
            blaze_data::TypeTag::Bool => TypeLayoutId::of_prim(PrimTy::Bool),
            blaze_data::TypeTag::Char => TypeLayoutId::of_prim(PrimTy::Char),
            blaze_data::TypeTag::U8 => TypeLayoutId::of_prim(PrimTy::U8),
            blaze_data::TypeTag::U16 => TypeLayoutId::of_prim(PrimTy::U16),
            blaze_data::TypeTag::U32 => TypeLayoutId::of_prim(PrimTy::U32),
            blaze_data::TypeTag::U64 => TypeLayoutId::of_prim(PrimTy::U64),
            blaze_data::TypeTag::U128 => TypeLayoutId::of_prim(PrimTy::U128),
            blaze_data::TypeTag::Usize => TypeLayoutId::of_prim(PrimTy::Usize),
            blaze_data::TypeTag::I8 => TypeLayoutId::of_prim(PrimTy::I8),
            blaze_data::TypeTag::I16 => TypeLayoutId::of_prim(PrimTy::I16),
            blaze_data::TypeTag::I32 => TypeLayoutId::of_prim(PrimTy::I32),
            blaze_data::TypeTag::I64 => TypeLayoutId::of_prim(PrimTy::I64),
            blaze_data::TypeTag::I128 => TypeLayoutId::of_prim(PrimTy::I128),
            blaze_data::TypeTag::Isize => TypeLayoutId::of_prim(PrimTy::Isize),
            blaze_data::TypeTag::F32 => TypeLayoutId::of_prim(PrimTy::F32),
            blaze_data::TypeTag::F64 => TypeLayoutId::of_prim(PrimTy::F64),
            blaze_data::TypeTag::Str => TypeLayoutId::of_prim(PrimTy::Str),
            _ => TypeLayoutId::const_from_name(desc.ty_name),
        };
        Self {
            name: desc.name,
            index: desc.index,
            offset: desc.offset,
            size: desc.size,
            align: desc.align,
            type_id,
            ty_name: desc.ty_name,
            flags,
        }
    }
}

/// One field inside a [`RawStructLayout`], with exact in-memory byte offset, size, alignment,
/// deterministic [`TypeLayoutId`], and safety [`FieldFlags`].
pub struct LayoutFieldDesc<A: Allocator> {
    pub name: OwnString<A>,
    pub type_id: TypeLayoutId,
    pub offset: usize,
    pub size: usize,
    pub align: usize,
    pub flags: FieldFlags,
}

impl<A: Allocator + Clone> Clone for LayoutFieldDesc<A> {
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            type_id: self.type_id,
            offset: self.offset,
            size: self.size,
            align: self.align,
            flags: self.flags,
        }
    }
}

impl<A: Allocator> PartialEq for LayoutFieldDesc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.type_id == other.type_id
            && self.offset == other.offset
            && self.size == other.size
            && self.align == other.align
            && self.flags == other.flags
    }
}

impl<A: Allocator> Eq for LayoutFieldDesc<A> {}

impl<A: Allocator> fmt::Debug for LayoutFieldDesc<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LayoutFieldDesc")
            .field("name", &self.name)
            .field("type_id", &self.type_id)
            .field("offset", &self.offset)
            .field("size", &self.size)
            .field("align", &self.align)
            .field("flags", &self.flags)
            .finish()
    }
}

/// Verified in-memory layout descriptor of one `#[hot_state]` struct.
///
/// Construction validates alignment, bounds, duplicate field names, and non-overlapping spans
/// once up front (rule 74 `verify-once`), and computes a deterministic item-relative
/// [`TypeLayoutId`].
pub struct RawStructLayout<A: Allocator> {
    pub name: OwnString<A>,
    pub size: usize,
    pub align: usize,
    pub flags: LayoutFlags,
    pub fields: OwnVec<LayoutFieldDesc<A>, A>,
    pub layout_id: TypeLayoutId,
}

impl<A: Allocator + Clone> Clone for RawStructLayout<A> {
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            size: self.size,
            align: self.align,
            flags: self.flags,
            fields: self.fields.clone(),
            layout_id: self.layout_id,
        }
    }
}

impl<A: Allocator> PartialEq for RawStructLayout<A> {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.size == other.size
            && self.align == other.align
            && self.flags == other.flags
            && self.layout_id == other.layout_id
            && self.fields.as_slice() == other.fields.as_slice()
    }
}

impl<A: Allocator> Eq for RawStructLayout<A> {}

impl<A: Allocator> fmt::Debug for RawStructLayout<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RawStructLayout")
            .field("name", &self.name)
            .field("size", &self.size)
            .field("align", &self.align)
            .field("flags", &self.flags)
            .field("fields", &self.fields)
            .field("layout_id", &self.layout_id)
            .finish()
    }
}

impl<A: Allocator + Copy> RawStructLayout<A> {
    /// Validate and construct a [`RawStructLayout`], computing its deterministic [`TypeLayoutId`].
    pub fn try_new(
        name: OwnString<A>,
        size: usize,
        align: usize,
        flags: LayoutFlags,
        fields: OwnVec<LayoutFieldDesc<A>, A>,
    ) -> Result<Self, HotReloadRefused> {
        validate_struct_layout(name.as_str(), size, align, fields.as_slice())?;
        let layout_id = compute_raw_layout_id(name.as_str(), size, align, flags, fields.as_slice());
        Ok(Self { name, size, align, flags, fields, layout_id })
    }

    /// Build a verified [`RawStructLayout`] directly from comptime reflected fields
    /// (e.g., emitted by `inline for f in bstd::reflect::fields_of::<T>()`).
    pub fn from_reflected_fields(
        name: &str,
        size: usize,
        align: usize,
        flags: LayoutFlags,
        reflected: &[ReflectedFieldInfo],
        alloc: A,
    ) -> Result<Self, HotReloadRefused> {
        if reflected.len() > MAX_LAYOUT_FIELDS {
            return Err(HotReloadRefused::bound_exceeded("layout fields", MAX_LAYOUT_FIELDS));
        }
        let mut fields = OwnVec::try_with_capacity_in(reflected.len(), alloc)?;
        for rf in reflected {
            let fname = OwnString::try_from_str_in(rf.name, alloc)?;
            fields
                .try_push(LayoutFieldDesc {
                    name: fname,
                    type_id: rf.type_id,
                    offset: rf.offset,
                    size: rf.size,
                    align: rf.align,
                    flags: rf.flags,
                })
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        }
        Self::try_new(OwnString::try_from_str_in(name, alloc)?, size, align, flags, fields)
    }

    /// Derive a verified [`RawStructLayout`] directly from a single-home
    /// [`blaze_data::TypeReflect`] descriptor for zero-copy V1 -> V2 schema migration.
    pub fn from_type_reflect(
        reflect: &blaze_data::TypeReflect,
        flags: LayoutFlags,
        field_flags: FieldFlags,
        alloc: A,
    ) -> Result<Self, HotReloadRefused> {
        if reflect.fields.len() > MAX_LAYOUT_FIELDS {
            return Err(HotReloadRefused::bound_exceeded("layout fields", MAX_LAYOUT_FIELDS));
        }
        let mut fields = OwnVec::try_with_capacity_in(reflect.fields.len(), alloc)?;
        for &desc in reflect.fields {
            let rf = ReflectedFieldInfo::from_field_desc(desc, field_flags);
            let fname = OwnString::try_from_str_in(rf.name, alloc)?;
            fields
                .try_push(LayoutFieldDesc {
                    name: fname,
                    type_id: rf.type_id,
                    offset: rf.offset,
                    size: rf.size,
                    align: rf.align,
                    flags: rf.flags,
                })
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        }
        Self::try_new(
            OwnString::try_from_str_in(reflect.name, alloc)?,
            reflect.size,
            reflect.align,
            flags,
            fields,
        )
    }

    /// Return the first immovable field name if this struct or any of its fields is `IMMOVABLE`.
    pub fn immovable_reason(&self) -> Option<&str> {
        if self.flags.is_immovable() {
            return Some("");
        }
        for f in self.fields.as_slice() {
            if f.flags.is_immovable() {
                return Some(f.name.as_str());
            }
        }
        None
    }
}

/// Input descriptor for one variant passed to [`RawEnumLayout::try_new`]. Zero stored allocator.
#[derive(Clone, Copy)]
pub struct RawVariantSpec<'a> {
    pub name: &'a str,
    pub discriminant: i64,
    pub payload_offset: usize,
    pub fields: &'a [ReflectedFieldInfo],
}

/// One variant descriptor inside a [`RawEnumLayout`]. Zero stored allocator bytes:
/// `name_start..name_end` indexes into `RawEnumLayout::variant_names` and
/// `fields_start..fields_end` indexes into `RawEnumLayout::variant_fields`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RawVariantLayout {
    pub name_start: usize,
    pub name_end: usize,
    pub discriminant: i64,
    pub payload_offset: usize,
    pub fields_start: usize,
    pub fields_end: usize,
}

/// Verified in-memory layout descriptor of an enum used in hot-reloaded state.
/// Zero stored allocator bytes: allocated via `using alloc: Alloc<'_>` and torn down via
/// [`RawEnumLayout::free`], [`RawEnumLayout::drop_in_bump`], or [`DropWith`].
#[blaze::linear]
pub struct RawEnumLayout {
    pub name: CapString,
    pub size: usize,
    pub align: usize,
    pub discriminant_offset: usize,
    pub discriminant_size: usize,
    pub variants: CapVec<RawVariantLayout>,
    variant_names: CapString,
    variant_fields: CapVec<ReflectedFieldInfo>,
    pub layout_id: TypeLayoutId,
}

impl RawEnumLayout {
    /// Validate and construct a [`RawEnumLayout`] with a deterministic [`TypeLayoutId`] using
    /// `using alloc: Alloc<'_>`.
    pub fn try_new(
        name: &str,
        size: usize,
        align: usize,
        discriminant_offset: usize,
        discriminant_size: usize,
        specs: &[RawVariantSpec<'_>],
    ) -> Result<Self, HotReloadRefused> using alloc: Alloc<'_> {
        if !align.is_power_of_two() {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(name),
                align,
            });
        }
        if specs.len() > MAX_LAYOUT_VARIANTS {
            return Err(HotReloadRefused::bound_exceeded("enum variants", MAX_LAYOUT_VARIANTS));
        }
        let Some(disc_end) = discriminant_offset.checked_add(discriminant_size) else {
            return Err(HotReloadRefused::LayoutSizeOverflow {
                type_name: TextHead::of(name),
            });
        };
        if disc_end > size {
            return Err(HotReloadRefused::FieldOutOfBounds {
                type_name: TextHead::of(name),
                field_name: TextHead::of("<discriminant>"),
                end: disc_end,
                struct_size: size,
            });
        }
        for v in specs {
            validate_reflected_fields(v.name, size, align, v.fields)?;
        }
        let mut h = Hasher::new(TYPE_LAYOUT_DOMAIN);
        h.part(b"raw_enum")
            .part(name.as_bytes())
            .part(&usize_to_u64(size).to_le_bytes())
            .part(&usize_to_u64(align).to_le_bytes())
            .part(&usize_to_u64(discriminant_offset).to_le_bytes())
            .part(&usize_to_u64(discriminant_size).to_le_bytes());

        let mut own_name = CapString::new();
        let mut variants = CapVec::new();
        let mut variant_names = CapString::new();
        let mut variant_fields = CapVec::new();

        let build_res = Self::populate(
            name,
            specs,
            &mut h,
            &mut own_name,
            &mut variants,
            &mut variant_names,
            &mut variant_fields,
        );
        if let Err(err) = build_res {
            own_name.free();
            variants.free();
            variant_names.free();
            variant_fields.free();
            return Err(err);
        }

        let layout_id = TypeLayoutId::from_content_id(h.finish());
        Ok(Self {
            name: own_name,
            size,
            align,
            discriminant_offset,
            discriminant_size,
            variants,
            variant_names,
            variant_fields,
            layout_id,
        })
    }

    fn populate(
        name: &str,
        specs: &[RawVariantSpec<'_>],
        h: &mut Hasher,
        own_name: &mut CapString,
        variants: &mut CapVec<RawVariantLayout>,
        variant_names: &mut CapString,
        variant_fields: &mut CapVec<ReflectedFieldInfo>,
    ) -> Result<(), HotReloadRefused> using alloc: Alloc<'_> {
        own_name.try_push_str(name)?;
        variants.try_reserve(specs.len())?;
        for v in specs {
            h.part(b"variant")
                .part(v.name.as_bytes())
                .part(&v.discriminant.to_le_bytes())
                .part(&usize_to_u64(v.payload_offset).to_le_bytes());
            let name_start = variant_names.len();
            variant_names.try_push_str(v.name)?;
            let name_end = variant_names.len();
            let fields_start = variant_fields.len();
            for f in v.fields {
                h.part(b"field")
                    .part(f.name.as_bytes())
                    .part(&f.type_id.0.to_le_bytes())
                    .part(&usize_to_u64(f.offset).to_le_bytes())
                    .part(&usize_to_u64(f.size).to_le_bytes())
                    .part(&usize_to_u64(f.align).to_le_bytes())
                    .part(&f.flags.bits().to_le_bytes());
                variant_fields.try_push(*f).map_err(|r| HotReloadRefused::Alloc(r.why))?;
            }
            let fields_end = variant_fields.len();
            variants
                .try_push(RawVariantLayout {
                    name_start,
                    name_end,
                    discriminant: v.discriminant,
                    payload_offset: v.payload_offset,
                    fields_start,
                    fields_end,
                })
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        }
        Ok(())
    }

    /// Borrow the name of `variant`.
    #[inline]
    pub fn variant_name(&self, variant: &RawVariantLayout) -> &str {
        self.variant_names.as_str().get(variant.name_start..variant.name_end).unwrap_or("")
    }

    /// Borrow the payload fields of `variant`.
    #[inline]
    pub fn variant_fields(&self, variant: &RawVariantLayout) -> &[ReflectedFieldInfo] {
        self.variant_fields.as_slice().get(variant.fields_start..variant.fields_end).unwrap_or(&[])
    }

    /// Free all backing buffers via the active `using alloc: Alloc<'_>` capability.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.free();
        variants.free();
        variant_names.free();
        variant_fields.free();
    }

    /// Consume without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_in_bump();
        variants.drop_in_bump();
        variant_names.drop_in_bump();
        variant_fields.drop_in_bump();
    }
}

impl<'a> DropWith<Alloc<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}

fn validate_reflected_fields(
    type_name: &str,
    size: usize,
    align: usize,
    fields: &[ReflectedFieldInfo],
) -> Result<(), HotReloadRefused> {
    if !align.is_power_of_two() {
        return Err(HotReloadRefused::AlignmentUnsupported {
            type_name: TextHead::of(type_name),
            align,
        });
    }
    if fields.len() > MAX_LAYOUT_FIELDS {
        return Err(HotReloadRefused::bound_exceeded("layout fields", MAX_LAYOUT_FIELDS));
    }
    for (i, f) in fields.iter().enumerate() {
        if !f.align.is_power_of_two() || f.align > align {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(type_name),
                align: f.align,
            });
        }
        if f.offset % f.align != 0 {
            return Err(HotReloadRefused::BufferAlignmentMismatch {
                type_name: TextHead::of(type_name),
                align: f.align,
                addr: f.offset,
            });
        }
        let Some(end) = f.offset.checked_add(f.size) else {
            return Err(HotReloadRefused::LayoutSizeOverflow {
                type_name: TextHead::of(type_name),
            });
        };
        if end > size {
            return Err(HotReloadRefused::FieldOutOfBounds {
                type_name: TextHead::of(type_name),
                field_name: TextHead::of(f.name),
                end,
                struct_size: size,
            });
        }
        for other in fields.get(i + 1..).unwrap_or(&[]) {
            if f.name == other.name {
                return Err(HotReloadRefused::DuplicateFieldName {
                    type_name: TextHead::of(type_name),
                    field_name: TextHead::of(f.name),
                });
            }
            if f.size > 0 && other.size > 0 {
                let other_end = other.offset.saturating_add(other.size);
                if f.offset < other_end && other.offset < end {
                    return Err(HotReloadRefused::OverlappingFields {
                        type_name: TextHead::of(type_name),
                        field_a: TextHead::of(f.name),
                        field_b: TextHead::of(other.name),
                    });
                }
            }
        }
    }
    Ok(())
}

fn validate_struct_layout<A: Allocator>(
    type_name: &str,
    size: usize,
    align: usize,
    fields: &[LayoutFieldDesc<A>],
) -> Result<(), HotReloadRefused> {
    if !align.is_power_of_two() {
        return Err(HotReloadRefused::AlignmentUnsupported {
            type_name: TextHead::of(type_name),
            align,
        });
    }
    if fields.len() > MAX_LAYOUT_FIELDS {
        return Err(HotReloadRefused::bound_exceeded("layout fields", MAX_LAYOUT_FIELDS));
    }

    for (i, f) in fields.iter().enumerate() {
        if !f.align.is_power_of_two() {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(type_name),
                align: f.align,
            });
        }
        if f.align > align {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(type_name),
                align: f.align,
            });
        }
        if f.offset % f.align != 0 {
            return Err(HotReloadRefused::BufferAlignmentMismatch {
                type_name: TextHead::of(type_name),
                align: f.align,
                addr: f.offset,
            });
        }
        let Some(end) = f.offset.checked_add(f.size) else {
            return Err(HotReloadRefused::LayoutSizeOverflow {
                type_name: TextHead::of(type_name),
            });
        };
        if end > size {
            return Err(HotReloadRefused::FieldOutOfBounds {
                type_name: TextHead::of(type_name),
                field_name: TextHead::of(f.name.as_str()),
                end,
                struct_size: size,
            });
        }

        // Pairwise check for duplicate field names and overlapping non-ZST spans.
        for prev in &fields[..i] {
            if prev.name.as_str() == f.name.as_str() {
                return Err(HotReloadRefused::DuplicateFieldName {
                    type_name: TextHead::of(type_name),
                    field_name: TextHead::of(f.name.as_str()),
                });
            }
            if prev.size > 0 && f.size > 0 {
                let prev_end = prev.offset + prev.size;
                if prev.offset < end && f.offset < prev_end {
                    return Err(HotReloadRefused::OverlappingFields {
                        type_name: TextHead::of(type_name),
                        field_a: TextHead::of(prev.name.as_str()),
                        field_b: TextHead::of(f.name.as_str()),
                    });
                }
            }
        }
    }
    Ok(())
}

/// Deterministic item-relative [`TypeLayoutId`] computation over a [`RawStructLayout`].
pub fn compute_raw_layout_id<A: Allocator>(
    name: &str,
    size: usize,
    align: usize,
    flags: LayoutFlags,
    fields: &[LayoutFieldDesc<A>],
) -> TypeLayoutId {
    let mut h = Hasher::new(TYPE_LAYOUT_DOMAIN);
    h.part(b"raw_struct")
        .part(name.as_bytes())
        .part(&usize_to_u64(size).to_le_bytes())
        .part(&usize_to_u64(align).to_le_bytes())
        .part(&[flags.bits()]);
    for f in fields {
        hash_layout_field(&mut h, f);
    }
    TypeLayoutId::from_content_id(h.finish())
}

fn hash_layout_field<A: Allocator>(h: &mut Hasher, f: &LayoutFieldDesc<A>) {
    h.part(f.name.as_bytes())
        .part(&f.type_id.0.to_le_bytes())
        .part(&usize_to_u64(f.offset).to_le_bytes())
        .part(&usize_to_u64(f.size).to_le_bytes())
        .part(&usize_to_u64(f.align).to_le_bytes())
        .part(&[f.flags.bits()]);
}

#[inline]
const fn usize_to_u64(v: usize) -> u64 {
    #[expect(blaze::as_cast, reason = "lossless usize -> u64 on 32/64-bit targets")]
    {
        v as u64
    }
}

/// Ergonomic trait for `#[hot_state]` types bridged directly from `for const f in fields_of::<T>()`.
///
/// Implementing [`HotState`] exposes a type's compile-time reflected fields and builds a verified
/// [`RawStructLayout`] with zero `unsafe` and zero manual offset arithmetic.
pub trait HotState: Sized + 'static {
    /// Item-relative type identifier (e.g. `"GameState"`).
    const TYPE_NAME: &'static str;
    /// Struct-level safety flags (`LayoutFlags::IMMOVABLE` refuses relocation).
    const LAYOUT_FLAGS: LayoutFlags = LayoutFlags::NONE;
    /// Static slice of reflected fields (populated by `for const f in fields_of::<T>()`).
    const REFLECTED_FIELDS: &'static [ReflectedFieldInfo];

    /// Build the verified [`RawStructLayout`] for `Self` in `alloc`.
    fn raw_layout<A: Allocator + Copy>(alloc: A) -> Result<RawStructLayout<A>, HotReloadRefused> {
        RawStructLayout::from_reflected_fields(
            Self::TYPE_NAME,
            size_of::<Self>(),
            align_of::<Self>(),
            Self::LAYOUT_FLAGS,
            Self::REFLECTED_FIELDS,
            alloc,
        )
    }

    /// Optional domain invariant check run after migrating into `Self`.
    fn check_hot_invariants(&self) -> Result<(), HotReloadRefused> {
        Ok(())
    }
}

/// Ergonomic hot-reloadable state holder tracking active borrow count and generation epoch.
///
/// Refuses migration with [`HotReloadRefused::ActiveBorrowConflict`] whenever an active borrow
/// lease is held.
#[derive(Debug)]
pub struct HotStateSlot<T: HotState> {
    value: T,
    epoch: GenEpoch,
    active_borrows: u32,
}

impl<T: HotState> HotStateSlot<T> {
    /// Wrap an initial hot-reloadable state value at `epoch`.
    #[inline]
    pub const fn new(value: T, epoch: GenEpoch) -> Self {
        Self { value, epoch, active_borrows: 0 }
    }

    #[inline]
    pub const fn epoch(&self) -> GenEpoch {
        self.epoch
    }

    #[inline]
    pub const fn active_borrows(&self) -> u32 {
        self.active_borrows
    }

    /// Borrow the underlying value immutably.
    #[inline]
    pub const fn get(&self) -> &T {
        &self.value
    }

    /// Borrow the underlying value mutably.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        &mut self.value
    }

    /// Record an external borrow lease (e.g. an active turn reading this state).
    #[inline]
    pub fn acquire_borrow(&mut self) {
        self.active_borrows = self.active_borrows.saturating_add(1);
    }

    /// Release an external borrow lease.
    #[inline]
    pub fn release_borrow(&mut self) {
        self.active_borrows = self.active_borrows.saturating_sub(1);
    }

    /// Verify no active borrow conflicts before migrating this slot.
    #[inline]
    pub fn check_migratable(&self) -> Result<(), HotReloadRefused> {
        if self.active_borrows > 0 {
            return Err(HotReloadRefused::ActiveBorrowConflict {
                type_name: TextHead::of(T::TYPE_NAME),
                active_borrows: self.active_borrows,
            });
        }
        Ok(())
    }

    /// Replace the inner value at a new generation epoch after checking invariants and borrow state.
    pub fn replace_at_epoch(
        &mut self,
        next: T,
        next_epoch: GenEpoch,
    ) -> Result<T, HotReloadRefused> {
        self.check_migratable()?;
        next.check_hot_invariants()?;
        self.epoch = next_epoch;
        Ok(core::mem::replace(&mut self.value, next))
    }

    /// Consume the wrapper and return the inner value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value
    }
}

/// Optional registry of explicit `(old_type, new_type) -> converter_idx` hooks allowing typed
/// field conversions during raw-layout migration.
pub trait ConverterRegistry {
    /// Return `Some(converter_idx)` if an explicit converter is registered for `old_type -> new_type`.
    fn lookup(&self, field_name: &str, old_type: TypeLayoutId, new_type: TypeLayoutId)
        -> Option<u32>;
}

/// Default strict converter registry: refuses EVERY type change loudly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NoConverters;

impl ConverterRegistry for NoConverters {
    #[inline]
    fn lookup(
        &self,
        _field_name: &str,
        _old_type: TypeLayoutId,
        _new_type: TypeLayoutId,
    ) -> Option<u32> {
        None
    }
}

/// One registered explicit field converter entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ConverterEntry {
    pub old_type: TypeLayoutId,
    pub new_type: TypeLayoutId,
    pub converter_idx: u32,
}

/// Slice-backed converter table for explicit field-type conversions.
#[derive(Clone, Copy, Debug)]
pub struct ConverterSlice<'a> {
    pub entries: &'a [ConverterEntry],
}

impl ConverterRegistry for ConverterSlice<'_> {
    fn lookup(
        &self,
        _field_name: &str,
        old_type: TypeLayoutId,
        new_type: TypeLayoutId,
    ) -> Option<u32> {
        for e in self.entries {
            if e.old_type == old_type && e.new_type == new_type {
                return Some(e.converter_idx);
            }
        }
        None
    }
}

/// One deterministic field-level raw-byte migration operation produced by [`diff_raw_layout`].
/// Zero stored allocator bytes: `name_start..name_end` indexes into [`RawMigrationPlan::op_names`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RawFieldOp {
    /// Surviving field with identical `(name, type_id, size, align)`: byte-copy across offsets.
    Copy {
        name_start: usize,
        name_end: usize,
        src_offset: usize,
        dst_offset: usize,
        size: usize,
        align: usize,
    },
    /// Surviving field whose type changed, handled by an explicitly registered converter hook.
    Convert {
        name_start: usize,
        name_end: usize,
        src_offset: usize,
        src_size: usize,
        dst_offset: usize,
        dst_size: usize,
        old_type: TypeLayoutId,
        new_type: TypeLayoutId,
        converter_idx: u32,
        dst_needs_drop: bool,
    },
    /// Added field with `HAS_DEFAULT`: initialized via [`RawMigrationHooks::default_init`].
    DefaultInit {
        name_start: usize,
        name_end: usize,
        dst_offset: usize,
        dst_size: usize,
        init_idx: u32,
        needs_drop: bool,
    },
    /// Added `POD` or `ZEROABLE` field without custom default: zero-filled deterministically.
    ZeroInit {
        name_start: usize,
        name_end: usize,
        dst_offset: usize,
        dst_size: usize,
    },
    /// Removed `NEEDS_DROP` field: dropped ONLY after all copies, conversions, and inits commit.
    DropRemoved {
        name_start: usize,
        name_end: usize,
        src_offset: usize,
        src_size: usize,
        drop_idx: u32,
    },
}

impl RawFieldOp {
    /// Byte range of this op's field name inside [`RawMigrationPlan::op_names`].
    #[inline]
    pub const fn name_range(&self) -> (usize, usize) {
        match *self {
            RawFieldOp::Copy { name_start, name_end, .. }
            | RawFieldOp::Convert { name_start, name_end, .. }
            | RawFieldOp::DefaultInit { name_start, name_end, .. }
            | RawFieldOp::ZeroInit { name_start, name_end, .. }
            | RawFieldOp::DropRemoved { name_start, name_end, .. } => (name_start, name_end),
        }
    }
}

/// Verified, deterministic raw-byte migration plan from one [`RawStructLayout`] to another.
///
/// Only constructible via [`diff_raw_layout`], proving both layouts were validated up front
/// (rule 74 `verify-once`) and every operation is sound.
pub struct RawMigrationPlan<A: Allocator> {
    pub type_name: OwnString<A>,
    pub old_layout_id: TypeLayoutId,
    pub new_layout_id: TypeLayoutId,
    pub old_size: usize,
    pub old_align: usize,
    pub new_size: usize,
    pub new_align: usize,
    /// True when `old` and `new` have byte-identical layouts (zero relocation needed).
    pub is_noop: bool,
    pub ops: OwnVec<RawFieldOp, A>,
    op_names: OwnString<A>,
    pub discarded_pod_fields: usize,
    pub plan_digest: ContentId,
}

impl<A: Allocator> RawMigrationPlan<A> {
    /// Borrow the field name referenced by `op`.
    #[inline]
    pub fn op_field_name(&self, op: &RawFieldOp) -> &str {
        let (start, end) = op.name_range();
        self.op_names.as_str().get(start..end).unwrap_or("")
    }
}

impl<A: Allocator + Clone> Clone for RawMigrationPlan<A> {
    fn clone(&self) -> Self {
        Self {
            type_name: self.type_name.clone(),
            old_layout_id: self.old_layout_id,
            new_layout_id: self.new_layout_id,
            old_size: self.old_size,
            old_align: self.old_align,
            new_size: self.new_size,
            new_align: self.new_align,
            is_noop: self.is_noop,
            ops: self.ops.clone(),
            op_names: self.op_names.clone(),
            discarded_pod_fields: self.discarded_pod_fields,
            plan_digest: self.plan_digest,
        }
    }
}

impl<A: Allocator> PartialEq for RawMigrationPlan<A> {
    fn eq(&self, other: &Self) -> bool {
        self.type_name.as_str() == other.type_name.as_str()
            && self.old_layout_id == other.old_layout_id
            && self.new_layout_id == other.new_layout_id
            && self.old_size == other.old_size
            && self.old_align == other.old_align
            && self.new_size == other.new_size
            && self.new_align == other.new_align
            && self.is_noop == other.is_noop
            && self.discarded_pod_fields == other.discarded_pod_fields
            && self.plan_digest == other.plan_digest
            && self.ops.as_slice() == other.ops.as_slice()
            && self.op_names.as_str() == other.op_names.as_str()
    }
}

impl<A: Allocator> Eq for RawMigrationPlan<A> {}

impl<A: Allocator> fmt::Debug for RawMigrationPlan<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RawMigrationPlan")
            .field("type_name", &self.type_name)
            .field("old_layout_id", &self.old_layout_id)
            .field("new_layout_id", &self.new_layout_id)
            .field("old_size", &self.old_size)
            .field("new_size", &self.new_size)
            .field("is_noop", &self.is_noop)
            .field("ops_len", &self.ops.len())
            .field("discarded_pod_fields", &self.discarded_pod_fields)
            .finish()
    }
}

/// Diff two verified [`RawStructLayout`]s strictly (zero converters registered).
pub fn diff_raw_layout_strict<A: Allocator + Copy>(
    old: &RawStructLayout<A>,
    new: &RawStructLayout<A>,
    alloc: A,
) -> Result<RawMigrationPlan<A>, HotReloadRefused> {
    diff_raw_layout_planted(old, new, &NoConverters, alloc, NoPlant)
}

/// Diff two verified [`RawStructLayout`]s into a deterministic [`RawMigrationPlan`].
pub fn diff_raw_layout<A: Allocator + Copy>(
    old: &RawStructLayout<A>,
    new: &RawStructLayout<A>,
    converters: &impl ConverterRegistry,
    alloc: A,
) -> Result<RawMigrationPlan<A>, HotReloadRefused> {
    diff_raw_layout_planted(old, new, converters, alloc, NoPlant)
}

/// [`diff_raw_layout`] with a planted-bug control seam (rule 43 `dst-not-review`).
pub fn diff_raw_layout_planted<A: Allocator + Copy>(
    old: &RawStructLayout<A>,
    new: &RawStructLayout<A>,
    converters: &impl ConverterRegistry,
    alloc: A,
    plant: impl Planted<HotPatchPlant>,
) -> Result<RawMigrationPlan<A>, HotReloadRefused> {
    // Re-validate layouts if a caller manually mutated public fields.
    validate_struct_layout(old.name.as_str(), old.size, old.align, old.fields.as_slice())?;
    validate_struct_layout(new.name.as_str(), new.size, new.align, new.fields.as_slice())?;

    let type_name = new.name.as_str();
    let identical = old.layout_id == new.layout_id
        && old.size == new.size
        && old.align == new.align
        && old.fields.as_slice() == new.fields.as_slice();

    if identical {
        let mut h = Hasher::new(RAW_PLAN_DOMAIN);
        h.part(b"noop")
            .part(type_name.as_bytes())
            .part(&old.layout_id.0.to_le_bytes());
        return Ok(RawMigrationPlan {
            type_name: OwnString::try_from_str_in(type_name, alloc)?,
            old_layout_id: old.layout_id,
            new_layout_id: new.layout_id,
            old_size: old.size,
            old_align: old.align,
            new_size: new.size,
            new_align: new.align,
            is_noop: true,
            ops: OwnVec::new_in(alloc),
            op_names: OwnString::new_in(alloc),
            discarded_pod_fields: 0,
            plan_digest: h.finish(),
        });
    }

    // Refuse any relocation/mutation of an `IMMOVABLE` struct or field!
    if !plant.has(HotPatchPlant::AllowImmovableMigration) {
        if let Some(immov_field) = old.immovable_reason() {
            return Err(HotReloadRefused::immovable_type_changed(old.name.as_str(), immov_field));
        }
        if let Some(immov_field) = new.immovable_reason() {
            return Err(HotReloadRefused::immovable_type_changed(type_name, immov_field));
        }
    }

    let mut ops: OwnVec<RawFieldOp, A> = OwnVec::new_in(alloc);
    let mut op_names = OwnString::new_in(alloc);
    let mut next_init_idx = 0u32;
    let mut next_drop_idx = 0u32;
    let mut discarded_pod_fields = 0usize;

    // 1. Classify every field in `new`: surviving Copy, explicit Convert, DefaultInit, or ZeroInit.
    for nf in new.fields.as_slice() {
        let matched = old.fields.as_slice().iter().find(|of| of.name.as_str() == nf.name.as_str());
        match matched {
            Some(of) => {
                if of.type_id == nf.type_id && of.size == nf.size && of.align == nf.align {
                    let name_start = op_names.len();
                    op_names.try_push_str(nf.name.as_str())?;
                    let name_end = op_names.len();
                    ops.try_push(RawFieldOp::Copy {
                        name_start,
                        name_end,
                        src_offset: of.offset,
                        dst_offset: nf.offset,
                        size: nf.size,
                        align: nf.align,
                    })
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
                } else if let Some(converter_idx) =
                    converters.lookup(nf.name.as_str(), of.type_id, nf.type_id)
                {
                    let name_start = op_names.len();
                    op_names.try_push_str(nf.name.as_str())?;
                    let name_end = op_names.len();
                    ops.try_push(RawFieldOp::Convert {
                        name_start,
                        name_end,
                        src_offset: of.offset,
                        src_size: of.size,
                        dst_offset: nf.offset,
                        dst_size: nf.size,
                        old_type: of.type_id,
                        new_type: nf.type_id,
                        converter_idx,
                        dst_needs_drop: nf.flags.needs_drop(),
                    })
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
                } else {
                    return Err(HotReloadRefused::field_type_changed(
                        type_name,
                        nf.name.as_str(),
                        of.type_id,
                        nf.type_id,
                    ));
                }
            }
            None => {
                if nf.flags.has_default() {
                    let init_idx = next_init_idx;
                    next_init_idx = next_init_idx.saturating_add(1);
                    let name_start = op_names.len();
                    op_names.try_push_str(nf.name.as_str())?;
                    let name_end = op_names.len();
                    ops.try_push(RawFieldOp::DefaultInit {
                        name_start,
                        name_end,
                        dst_offset: nf.offset,
                        dst_size: nf.size,
                        init_idx,
                        needs_drop: nf.flags.needs_drop(),
                    })
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
                } else if nf.flags.is_zeroable() || plant.has(HotPatchPlant::ZeroInitNonZeroable) {
                    let name_start = op_names.len();
                    op_names.try_push_str(nf.name.as_str())?;
                    let name_end = op_names.len();
                    ops.try_push(RawFieldOp::ZeroInit {
                        name_start,
                        name_end,
                        dst_offset: nf.offset,
                        dst_size: nf.size,
                    })
                    .map_err(|r| HotReloadRefused::Alloc(r.why))?;
                } else {
                    return Err(HotReloadRefused::added_field_needs_default(
                        type_name,
                        nf.name.as_str(),
                    ));
                }
            }
        }
    }

    // 2. Classify every removed field from `old`: DropRemoved if NEEDS_DROP, else clean discard.
    for of in old.fields.as_slice() {
        let survives = new.fields.as_slice().iter().any(|nf| nf.name.as_str() == of.name.as_str());
        if !survives {
            if of.flags.needs_drop() {
                let drop_idx = next_drop_idx;
                next_drop_idx = next_drop_idx.saturating_add(1);
                let name_start = op_names.len();
                op_names.try_push_str(of.name.as_str())?;
                let name_end = op_names.len();
                ops.try_push(RawFieldOp::DropRemoved {
                    name_start,
                    name_end,
                    src_offset: of.offset,
                    src_size: of.size,
                    drop_idx,
                })
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
            } else {
                discarded_pod_fields += 1;
            }
        }
    }

    // 3. Content-address the migration plan deterministically.
    let mut h = Hasher::new(RAW_PLAN_DOMAIN);
    h.part(b"plan")
        .part(type_name.as_bytes())
        .part(&old.layout_id.0.to_le_bytes())
        .part(&new.layout_id.0.to_le_bytes())
        .part(&usize_to_u64(old.size).to_le_bytes())
        .part(&usize_to_u64(new.size).to_le_bytes());
    for op in ops.as_slice() {
        let (ns, ne) = op.name_range();
        let field_name = op_names.as_str().get(ns..ne).unwrap_or("");
        match op {
            RawFieldOp::Copy { src_offset, dst_offset, size, align, .. } => {
                h.part(b"copy")
                    .part(field_name.as_bytes())
                    .part(&usize_to_u64(*src_offset).to_le_bytes())
                    .part(&usize_to_u64(*dst_offset).to_le_bytes())
                    .part(&usize_to_u64(*size).to_le_bytes())
                    .part(&usize_to_u64(*align).to_le_bytes());
            }
            RawFieldOp::Convert {
                src_offset,
                src_size,
                dst_offset,
                dst_size,
                old_type,
                new_type,
                converter_idx,
                dst_needs_drop,
                ..
            } => {
                h.part(b"convert")
                    .part(field_name.as_bytes())
                    .part(&usize_to_u64(*src_offset).to_le_bytes())
                    .part(&usize_to_u64(*src_size).to_le_bytes())
                    .part(&usize_to_u64(*dst_offset).to_le_bytes())
                    .part(&usize_to_u64(*dst_size).to_le_bytes())
                    .part(&old_type.0.to_le_bytes())
                    .part(&new_type.0.to_le_bytes())
                    .part(&converter_idx.to_le_bytes())
                    .part(&[u8::from(*dst_needs_drop)]);
            }
            RawFieldOp::DefaultInit { dst_offset, dst_size, init_idx, needs_drop, .. } => {
                h.part(b"default_init")
                    .part(field_name.as_bytes())
                    .part(&usize_to_u64(*dst_offset).to_le_bytes())
                    .part(&usize_to_u64(*dst_size).to_le_bytes())
                    .part(&init_idx.to_le_bytes())
                    .part(&[u8::from(*needs_drop)]);
            }
            RawFieldOp::ZeroInit { dst_offset, dst_size, .. } => {
                h.part(b"zero_init")
                    .part(field_name.as_bytes())
                    .part(&usize_to_u64(*dst_offset).to_le_bytes())
                    .part(&usize_to_u64(*dst_size).to_le_bytes());
            }
            RawFieldOp::DropRemoved { src_offset, src_size, drop_idx, .. } => {
                h.part(b"drop_removed")
                    .part(field_name.as_bytes())
                    .part(&usize_to_u64(*src_offset).to_le_bytes())
                    .part(&usize_to_u64(*src_size).to_le_bytes())
                    .part(&drop_idx.to_le_bytes());
            }
        }
    }

    Ok(RawMigrationPlan {
        type_name: OwnString::try_from_str_in(type_name, alloc)?,
        old_layout_id: old.layout_id,
        new_layout_id: new.layout_id,
        old_size: old.size,
        old_align: old.align,
        new_size: new.size,
        new_align: new.align,
        is_noop: false,
        ops,
        op_names,
        discarded_pod_fields,
        plan_digest: h.finish(),
    })
}

/// Whether raw-byte migration enforces pointer alignment on source and destination byte buffers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AlignmentPolicy {
    /// Require `buf.as_ptr().addr() % align == 0` for both old and new buffers.
    Strict,
    /// Allow arbitrary byte-slice alignment (e.g. serialized/unaligned byte buffers); still
    /// enforces exact buffer size and every internal field offset/alignment invariant.
    UnalignedSlice,
}

/// Proof that a read-only source buffer matches its layout's exact size and alignment
/// (rule 74 `verify-once`).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedRawBuf<'a> {
    bytes: &'a [u8],
    size: usize,
    align: usize,
}

impl<'a> VerifiedRawBuf<'a> {
    /// Verify `bytes` once against `expected_size` and `required_align`.
    pub fn verify(
        type_name: &str,
        bytes: &'a [u8],
        expected_size: usize,
        required_align: usize,
        policy: AlignmentPolicy,
    ) -> Result<Self, HotReloadRefused> {
        if !required_align.is_power_of_two() {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(type_name),
                align: required_align,
            });
        }
        if bytes.len() != expected_size {
            return Err(HotReloadRefused::BufferSizeMismatch {
                type_name: TextHead::of(type_name),
                expected: expected_size,
                actual: bytes.len(),
            });
        }
        if matches!(policy, AlignmentPolicy::Strict) {
            let addr = bytes.as_ptr().addr();
            if addr % required_align != 0 {
                return Err(HotReloadRefused::BufferAlignmentMismatch {
                    type_name: TextHead::of(type_name),
                    align: required_align,
                    addr,
                });
            }
        }
        Ok(Self { bytes, size: expected_size, align: required_align })
    }

    #[inline]
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    #[inline]
    pub const fn size(&self) -> usize {
        self.size
    }

    #[inline]
    pub const fn align(&self) -> usize {
        self.align
    }
}

/// Proof that a mutable destination buffer matches its layout's exact size and alignment
/// (rule 74 `verify-once`).
#[derive(Debug)]
pub struct VerifiedRawBufMut<'a> {
    bytes: &'a mut [u8],
    size: usize,
    align: usize,
}

impl<'a> VerifiedRawBufMut<'a> {
    /// Verify `bytes` once against `expected_size` and `required_align`.
    pub fn verify(
        type_name: &str,
        bytes: &'a mut [u8],
        expected_size: usize,
        required_align: usize,
        policy: AlignmentPolicy,
    ) -> Result<Self, HotReloadRefused> {
        if !required_align.is_power_of_two() {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(type_name),
                align: required_align,
            });
        }
        if bytes.len() != expected_size {
            return Err(HotReloadRefused::BufferSizeMismatch {
                type_name: TextHead::of(type_name),
                expected: expected_size,
                actual: bytes.len(),
            });
        }
        if matches!(policy, AlignmentPolicy::Strict) {
            let addr = bytes.as_ptr().addr();
            if addr % required_align != 0 {
                return Err(HotReloadRefused::BufferAlignmentMismatch {
                    type_name: TextHead::of(type_name),
                    align: required_align,
                    addr,
                });
            }
        }
        Ok(Self { bytes, size: expected_size, align: required_align })
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes
    }

    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        self.bytes
    }

    #[inline]
    pub const fn size(&self) -> usize {
        self.size
    }

    #[inline]
    pub const fn align(&self) -> usize {
        self.align
    }
}

/// Callback hooks supplied by the caller/runtime for non-trivial field construction, conversion,
/// rollback teardown, and post-commit `Drop`/`DropWith` of removed fields.
pub trait RawMigrationHooks {
    /// Initialize an added `HAS_DEFAULT` field into `dst` (`dst.len() == dst_size`).
    fn default_init(
        &mut self,
        init_idx: u32,
        field_name: &str,
        dst: &mut [u8],
    ) -> Result<(), HotReloadRefused>;

    /// Convert a surviving field whose type changed from `src` into `dst`.
    fn convert_field(
        &mut self,
        converter_idx: u32,
        field_name: &str,
        src: &[u8],
        dst: &mut [u8],
    ) -> Result<(), HotReloadRefused> {
        let _ = (converter_idx, src, dst);
        Err(HotReloadRefused::convert_hook_failed(
            "<unknown>",
            field_name,
            "converter hook not implemented",
        ))
    }

    /// Tear down a newly constructed `NEEDS_DROP` field in `dst` during atomic rollback after a
    /// later init or convert hook failed.
    fn rollback_new_field(&mut self, field_name: &str, dst: &mut [u8]) {
        let _ = (field_name, dst);
    }

    /// Invoke `Drop` / `DropWith` on a removed `NEEDS_DROP` field in `old_buf`.
    ///
    /// Guaranteed to run **ONLY AFTER** every copy, conversion, and default-init has committed!
    fn drop_removed(&mut self, drop_idx: u32, field_name: &str, src: &[u8]);
}

/// No-op hooks suitable for pure-POD/zeroable migrations with no defaults, converters, or drops.
#[derive(Clone, Copy, Debug, Default)]
pub struct PodOnlyHooks;

impl RawMigrationHooks for PodOnlyHooks {
    fn default_init(
        &mut self,
        _init_idx: u32,
        field_name: &str,
        _dst: &mut [u8],
    ) -> Result<(), HotReloadRefused> {
        Err(HotReloadRefused::init_hook_failed(
            "<pod-only>",
            field_name,
            "PodOnlyHooks cannot initialize HAS_DEFAULT field",
        ))
    }

    fn drop_removed(&mut self, _drop_idx: u32, _field_name: &str, _src: &[u8]) {}
}

/// Telemetry report returned by a committed [`migrate_raw_layout`] execution.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RawMigrationReport {
    pub copied_fields: usize,
    pub copied_bytes: usize,
    pub zero_inited_fields: usize,
    pub default_inited_fields: usize,
    pub converted_fields: usize,
    pub dropped_fields: usize,
    pub discarded_pod_fields: usize,
}

#[derive(Clone, Copy)]
struct ConstructedField {
    op_index: usize,
    dst_offset: usize,
    dst_size: usize,
}

/// Execute a verified [`RawMigrationPlan`] from `old_buf` into fresh `new_buf` (`&out New`),
/// strictly enforcing buffer bounds and alignment, atomic rollback on init/convert failure, and
/// post-commit invocation of `DropRemoved` hooks.
pub fn migrate_raw_layout<A: Allocator + Copy>(
    old_buf: &[u8],
    new_buf: &mut [u8],
    plan: &RawMigrationPlan<A>,
    policy: AlignmentPolicy,
    hooks: &mut impl RawMigrationHooks,
    alloc: A,
) -> Result<RawMigrationReport, HotReloadRefused> {
    migrate_raw_layout_planted(old_buf, new_buf, plan, policy, hooks, alloc, NoPlant)
}

/// [`migrate_raw_layout`] with a planted-bug control seam (rule 43 `dst-not-review`).
pub fn migrate_raw_layout_planted<A: Allocator + Copy>(
    old_buf: &[u8],
    new_buf: &mut [u8],
    plan: &RawMigrationPlan<A>,
    policy: AlignmentPolicy,
    hooks: &mut impl RawMigrationHooks,
    alloc: A,
    plant: impl Planted<HotPatchPlant>,
) -> Result<RawMigrationReport, HotReloadRefused> {
    let old_v = VerifiedRawBuf::verify(
        plan.type_name.as_str(),
        old_buf,
        plan.old_size,
        plan.old_align,
        policy,
    )?;
    let new_v = VerifiedRawBufMut::verify(
        plan.type_name.as_str(),
        new_buf,
        plan.new_size,
        plan.new_align,
        policy,
    )?;
    migrate_raw_layout_verified_planted(old_v, new_v, plan, hooks, alloc, plant)
}

/// Execute a [`RawMigrationPlan`] over already-verified buffers (rule 74 `verify-once`).
pub fn migrate_raw_layout_verified<A: Allocator + Copy>(
    old_buf: VerifiedRawBuf<'_>,
    new_buf: VerifiedRawBufMut<'_>,
    plan: &RawMigrationPlan<A>,
    hooks: &mut impl RawMigrationHooks,
    alloc: A,
) -> Result<RawMigrationReport, HotReloadRefused> {
    migrate_raw_layout_verified_planted(old_buf, new_buf, plan, hooks, alloc, NoPlant)
}

/// [`migrate_raw_layout_verified`] with a planted-bug control seam (rule 43 `dst-not-review`).
pub fn migrate_raw_layout_verified_planted<A: Allocator + Copy>(
    old_buf: VerifiedRawBuf<'_>,
    mut new_buf: VerifiedRawBufMut<'_>,
    plan: &RawMigrationPlan<A>,
    hooks: &mut impl RawMigrationHooks,
    alloc: A,
    plant: impl Planted<HotPatchPlant>,
) -> Result<RawMigrationReport, HotReloadRefused> {
    // Re-check buffer sizes match `plan` in case proofs came from a different layout.
    if old_buf.size() != plan.old_size {
        return Err(HotReloadRefused::BufferSizeMismatch {
            type_name: TextHead::of(plan.type_name.as_str()),
            expected: plan.old_size,
            actual: old_buf.size(),
        });
    }
    if new_buf.size() != plan.new_size {
        return Err(HotReloadRefused::BufferSizeMismatch {
            type_name: TextHead::of(plan.type_name.as_str()),
            expected: plan.new_size,
            actual: new_buf.size(),
        });
    }

    let old_bytes = old_buf.as_bytes();
    let new_bytes = new_buf.as_bytes_mut();

    if plan.is_noop {
        new_bytes.copy_from_slice(old_bytes);
        return Ok(RawMigrationReport {
            copied_fields: 0,
            copied_bytes: old_bytes.len(),
            zero_inited_fields: 0,
            default_inited_fields: 0,
            converted_fields: 0,
            dropped_fields: 0,
            discarded_pod_fields: 0,
        });
    }

    // Zero all destination bytes up front so padding is 100% deterministic.
    new_bytes.fill(0);

    let mut report = RawMigrationReport {
        discarded_pod_fields: plan.discarded_pod_fields,
        ..RawMigrationReport::default()
    };

    // Planted bug: drop removed fields BEFORE init/convert hooks succeed (breaks atomic rollback!).
    if plant.has(HotPatchPlant::DropRemovedBeforeInit) {
        for op in plan.ops.as_slice() {
            if let RawFieldOp::DropRemoved { src_offset, src_size, drop_idx, .. } = op {
                let field_name = plan.op_field_name(op);
                let Some(src_slice) = old_bytes.get(*src_offset..(*src_offset + *src_size)) else {
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: *src_offset + *src_size,
                        struct_size: old_bytes.len(),
                    });
                };
                hooks.drop_removed(*drop_idx, field_name, src_slice);
                report.dropped_fields += 1;
            }
        }
    }

    // Phase 1: Copy, ZeroInit, Convert, and DefaultInit into `new_bytes` (`&out New`).
    // Track newly constructed `NEEDS_DROP` fields so a later failure rolls them back cleanly.
    let mut constructed_needs_drop: OwnVec<ConstructedField, A> = OwnVec::new_in(alloc);

    for (op_index, op) in plan.ops.as_slice().iter().enumerate() {
        let field_name = plan.op_field_name(op);
        match op {
            RawFieldOp::Copy { src_offset, dst_offset, size, .. } => {
                let Some(src_end) = src_offset.checked_add(*size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(dst_end) = dst_offset.checked_add(*size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(src_slice) = old_bytes.get(*src_offset..src_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: src_end,
                        struct_size: old_bytes.len(),
                    });
                };
                let Some(dst_slice) = new_bytes.get_mut(*dst_offset..dst_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: dst_end,
                        struct_size: new_bytes.len(),
                    });
                };
                dst_slice.copy_from_slice(src_slice);
                report.copied_fields += 1;
                report.copied_bytes += *size;
            }
            RawFieldOp::ZeroInit { dst_offset, dst_size, .. } => {
                let Some(dst_end) = dst_offset.checked_add(*dst_size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(dst_slice) = new_bytes.get_mut(*dst_offset..dst_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: dst_end,
                        struct_size: new_bytes.len(),
                    });
                };
                dst_slice.fill(0);
                report.zero_inited_fields += 1;
            }
            RawFieldOp::DefaultInit { dst_offset, dst_size, init_idx, needs_drop, .. } => {
                let Some(dst_end) = dst_offset.checked_add(*dst_size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(dst_slice) = new_bytes.get_mut(*dst_offset..dst_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: dst_end,
                        struct_size: new_bytes.len(),
                    });
                };
                if let Err(err) = hooks.default_init(*init_idx, field_name, dst_slice) {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(err);
                }
                if *needs_drop
                    && let Err(refused) = constructed_needs_drop.try_push(ConstructedField {
                        op_index,
                        dst_offset: *dst_offset,
                        dst_size: *dst_size,
                    })
                {
                    hooks.rollback_new_field(
                        field_name,
                        &mut new_bytes[*dst_offset..dst_end],
                    );
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::Alloc(refused.why));
                }
                report.default_inited_fields += 1;
            }
            RawFieldOp::Convert {
                src_offset,
                src_size,
                dst_offset,
                dst_size,
                converter_idx,
                dst_needs_drop,
                ..
            } => {
                let Some(src_end) = src_offset.checked_add(*src_size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(dst_end) = dst_offset.checked_add(*dst_size) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(src_slice) = old_bytes.get(*src_offset..src_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: src_end,
                        struct_size: old_bytes.len(),
                    });
                };
                let Some(dst_slice) = new_bytes.get_mut(*dst_offset..dst_end) else {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: dst_end,
                        struct_size: new_bytes.len(),
                    });
                };
                if let Err(err) =
                    hooks.convert_field(*converter_idx, field_name, src_slice, dst_slice)
                {
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(err);
                }
                if *dst_needs_drop
                    && let Err(refused) = constructed_needs_drop.try_push(ConstructedField {
                        op_index,
                        dst_offset: *dst_offset,
                        dst_size: *dst_size,
                    })
                {
                    hooks.rollback_new_field(
                        field_name,
                        &mut new_bytes[*dst_offset..dst_end],
                    );
                    rollback_constructed(&constructed_needs_drop, plan, new_bytes, hooks);
                    return Err(HotReloadRefused::Alloc(refused.why));
                }
                report.converted_fields += 1;
            }
            RawFieldOp::DropRemoved { .. } => {
                // Deferred strictly to Phase 2 (after every copy, convert, and init succeeds!).
            }
        }
    }

    // Phase 2 (COMMIT): Invoke `DropRemoved` on old buffer ONLY after Phase 1 succeeded!
    if !plant.has(HotPatchPlant::DropRemovedBeforeInit) && !plant.has(HotPatchPlant::SkipDropRemoved)
    {
        for op in plan.ops.as_slice() {
            if let RawFieldOp::DropRemoved { src_offset, src_size, drop_idx, .. } = op {
                let field_name = plan.op_field_name(op);
                let Some(src_end) = src_offset.checked_add(*src_size) else {
                    return Err(HotReloadRefused::LayoutSizeOverflow {
                        type_name: TextHead::of(plan.type_name.as_str()),
                    });
                };
                let Some(src_slice) = old_bytes.get(*src_offset..src_end) else {
                    return Err(HotReloadRefused::FieldOutOfBounds {
                        type_name: TextHead::of(plan.type_name.as_str()),
                        field_name: TextHead::of(field_name),
                        end: src_end,
                        struct_size: old_bytes.len(),
                    });
                };
                hooks.drop_removed(*drop_idx, field_name, src_slice);
                report.dropped_fields += 1;
            }
        }
    }

    Ok(report)
}

fn rollback_constructed<A: Allocator>(
    constructed: &OwnVec<ConstructedField, A>,
    plan: &RawMigrationPlan<A>,
    new_bytes: &mut [u8],
    hooks: &mut impl RawMigrationHooks,
) {
    // Roll back newly constructed NEEDS_DROP fields in reverse construction order.
    let mut idx = constructed.len();
    while idx > 0 {
        idx -= 1;
        if let Some(entry) = constructed.get(idx) {
            let name = match plan.ops.get(entry.op_index) {
                Some(op) => plan.op_field_name(op),
                None => "<unknown>",
            };
            if let Some(end) = entry.dst_offset.checked_add(entry.dst_size)
                && let Some(slice) = new_bytes.get_mut(entry.dst_offset..end)
            {
                hooks.rollback_new_field(name, slice);
            }
        }
    }
    // Zero out aborted destination buffer so partial bytes are never observed.
    new_bytes.fill(0);
}
