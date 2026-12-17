//! Deterministic `#[blaze::hot_state]` schema records (`HotTypeSchema`, `HotFieldSchema`) and
//! structural migration diffs, sharing [`crate::schema_hash::hash_type_schema`] as the single home
//! for structural type digests (Rule 30).
//!
//! # Comptime Reflection & `blaze-state` Synergy
//!
//! - `HotTypeSchema::schema_digest` is computed by [`hash_type_schema`] (the exact same function
//!   that backs the `blaze_type_schema_hash::<T>()` intrinsic and `bstd::reflect::type_schema_hash`
//!   / `type_schema_hash_u128`), so user-written `#[comptime]` migration helpers and Blaze's
//!   runtime hot-reload migrator agree **bit-for-bit**.
//! - Each [`HotFieldSchema::field_type_hash`] is derived from [`hash_type_schema`] on the field's
//!   own ground type (independent of its parent struct offset), so reordering fields preserves
//!   every field's `(name, field_type_hash, field_id)` while updating `offset` and struct
//!   `schema_hash`; changing a field's type changes `field_type_hash` deterministically.
//! - [`HotFieldSchema::field_id`] uses the exact same BLAKE3 formula as
//!   `blaze_state::schema::FieldId::const_from_name` (`SCHEMA_DOMAIN = "blaze v2 schema 1"` with
//!   length-framed parts `["blaze state field 1", name]`).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::Hasher;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::{String, Vec as CapVec}, replace_linear};
use blaze_typeck::{AdtKind, ItemKey, PNode, PTy, PTys};

use crate::guarded::{Guarded, guard};
use crate::schema_hash::{SchemaFacts, SchemaHashError, hash_type_schema};

/// BLAKE3 derive-key domain for canonical module-qualified type path hashes.
pub const HOT_TYPE_PATH_DOMAIN: &str = "blaze hot type path 1";

/// Exact `blaze-format-core` / `blaze-state` schema domain (single source of truth from
/// `blaze_format_core::SCHEMA_DOMAIN` for bit-identical `FieldId` and state struct hashing).
pub use blaze_format_core::SCHEMA_DOMAIN as STATE_SCHEMA_DOMAIN;

/// Exact `blaze-format-core` / `blaze-state` field-id domain (single source of truth from
/// `blaze_format_core::FIELD_ID_DOMAIN`).
pub use blaze_format_core::FIELD_ID_DOMAIN as STATE_FIELD_ID_DOMAIN;

/// Maximum number of fields allowed on a single `#[blaze::hot_state]` struct (Rule 18).
pub const MAX_HOT_FIELDS: usize = 1024;

/// Extract the canonical 128-bit digest from the low 16 bytes of a 32-byte BLAKE3 hash.
#[inline]
pub const fn digest_to_u128(digest: [u8; 32]) -> u128 {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, ..] = digest;
    u128::from_le_bytes([a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p])
}

/// Computes the deterministic `u128` hash of a canonical module-qualified item path
/// (e.g. `"my_game::state::World"`). Never takes host file paths or source spans (Rule 25).
pub fn hash_type_path(canonical_path: &str) -> u128 {
    let mut h = Hasher::new(HOT_TYPE_PATH_DOMAIN);
    h.part(canonical_path.as_bytes());
    digest_to_u128(h.finish().0)
}

/// Computes the deterministic 32-bit `blaze-state` [`FieldId`] from a field's declared name,
/// bit-for-bit identical to `blaze_state::schema::FieldId::const_from_name(name)`.
pub fn state_field_id(name: &str) -> u32 {
    let mut h = Hasher::new(STATE_SCHEMA_DOMAIN);
    h.part(STATE_FIELD_ID_DOMAIN.as_bytes());
    h.part(name.as_bytes());
    let [a, b, c, d, ..] = h.finish().0;
    u32::from_le_bytes([a, b, c, d])
}

/// Per-field semantic flags recorded in [`HotFieldSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct HotFieldFlags {
    pub is_pod: bool,
    pub has_default: bool,
    pub needs_drop: bool,
    pub is_immovable: bool,
}

/// One field of a [`HotTypeSchema`], stored in declaration order.
#[derive(Debug)]
pub struct HotFieldSchema {
    /// Declared identifier of the field (`"0"`, `"1"`, ... for tuple structs).
    name: String,
    /// Stable `blaze-state` field identity derived from `name` via [`state_field_id`].
    pub field_id: u32,
    /// Deterministic 128-bit structural type hash of this field's ground type (offset-independent).
    pub field_type_hash: u128,
    /// Full 32-byte structural type digest from [`hash_type_schema`] for this field's type.
    pub field_type_digest: [u8; 32],
    /// Byte offset of this field from the start of the enclosing struct.
    pub offset: u32,
    /// Size of this field's type in bytes.
    pub size: u32,
    /// Alignment of this field's type in bytes.
    pub align: u32,
    /// Whether this field's type is Plain Old Data (`Pod`: zero padding / any bit pattern valid).
    pub is_pod: bool,
    /// Whether this field has a default value (`field: T = expr` or `Default`).
    pub has_default: bool,
    /// Whether dropping this field requires running drop glue (`needs_drop::<F>()`).
    pub needs_drop: bool,
    /// Whether this field is pinned/immovable (must never be moved by memcpy migration).
    pub is_immovable: bool,
}

impl HotFieldSchema {
    pub fn name(&self) -> &str {
        self.name.as_str()
    }
}

impl PartialEq for HotFieldSchema {
    fn eq(&self, other: &Self) -> bool {
        self.name.as_str() == other.name.as_str()
            && self.field_id == other.field_id
            && self.field_type_hash == other.field_type_hash
            && self.field_type_digest == other.field_type_digest
            && self.offset == other.offset
            && self.size == other.size
            && self.align == other.align
            && self.is_pod == other.is_pod
            && self.has_default == other.has_default
            && self.needs_drop == other.needs_drop
            && self.is_immovable == other.is_immovable
    }
}

impl Eq for HotFieldSchema {}

/// Complete deterministic hot-reload schema record lowered for a `#[blaze::hot_state]` struct
/// (or a reflected GPU uniform/storage buffer struct).
#[derive(Debug)]
pub struct HotTypeSchema<'a> {
    alloc: Alloc<'a>,
    /// Canonical module-qualified item path (machine-free, span-free).
    type_path: String,
    /// Deterministic 128-bit hash of `type_path` ([`hash_type_path`]).
    pub type_path_hash: u128,
    /// Deterministic 128-bit structural schema hash (`digest_to_u128(schema_digest)`), matching
    /// `bstd::reflect::type_schema_hash_u128::<T>()` bit-for-bit.
    pub schema_hash: u128,
    /// Full 32-byte structural schema digest from [`hash_type_schema`], matching
    /// `bstd::reflect::type_schema_hash::<T>()` bit-for-bit.
    pub schema_digest: [u8; 32],
    /// State-schema digest under [`STATE_SCHEMA_DOMAIN`] (`"blaze v2 schema 1"`) compatible with
    /// `blaze_state::schema::SchemaDesc`.
    pub state_schema_hash: [u8; 32],
    /// Struct size in bytes.
    pub size: u32,
    /// Struct alignment in bytes.
    pub align: u32,
    /// Fields in declaration order.
    fields: CapVec<HotFieldSchema>,
}

impl HotTypeSchema<'_> {
    pub fn type_path(&self) -> &str {
        self.type_path.as_str()
    }

    pub fn fields(&self) -> &[HotFieldSchema] {
        self.fields.as_slice()
    }
}

impl Drop for HotTypeSchema<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.type_path, String::new()).drop_with(self.alloc);
        while let Some(field) = self.fields.pop() {
            field.name.drop_with(self.alloc);
        }
        with alloc = self.alloc { self.fields.clear_and_free(); }
    }
}

impl PartialEq for HotTypeSchema<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.type_path.as_str() == other.type_path.as_str()
            && self.type_path_hash == other.type_path_hash
            && self.schema_hash == other.schema_hash
            && self.schema_digest == other.schema_digest
            && self.state_schema_hash == other.state_schema_hash
            && self.size == other.size
            && self.align == other.align
            && self.fields.as_slice() == other.fields.as_slice()
    }
}

impl Eq for HotTypeSchema<'_> {}

/// Typed error returned while building or diffing a [`HotTypeSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotSchemaError {
    /// Target type is not a named ADT struct (e.g. primitive, enum, union, reference).
    NotAStruct { what: &'static str },
    /// Struct is missing the `#[blaze::hot_state]` attribute when required.
    MissingHotStateAttr { adt: ItemKey },
    /// Struct field count exceeds [`MAX_HOT_FIELDS`] (Rule 18).
    TooManyFields { count: u32, limit: usize },
    /// Field byte offset is missing or exceeds `u32::MAX`.
    InvalidOffset { field: u32 },
    /// Size or alignment computation failed or overflowed `u32`.
    LayoutFailed { what: &'static str },
    /// Underlying structural schema hash failed.
    Schema(SchemaHashError),
    /// Allocator refused a buffer.
    Alloc(AllocFailure),
}

impl fmt::Display for HotSchemaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HotSchemaError::NotAStruct { what } => {
                write!(f, "hot_state schema: expected a struct type, got {what}")
            }
            HotSchemaError::MissingHotStateAttr { adt } => {
                write!(f, "hot_state schema: struct {:#x} is missing `#[blaze::hot_state]`", adt.0)
            }
            HotSchemaError::TooManyFields { count, limit } => {
                write!(f, "hot_state schema: struct has {count} fields, exceeding limit of {limit}")
            }
            HotSchemaError::InvalidOffset { field } => {
                write!(f, "hot_state schema: field #{field} has missing or out-of-range byte offset")
            }
            HotSchemaError::LayoutFailed { what } => {
                write!(f, "hot_state schema: layout failed ({what})")
            }
            HotSchemaError::Schema(err) => write!(f, "hot_state schema: {err}"),
            HotSchemaError::Alloc(error) => write!(f, "hot_state schema: {error}"),
        }
    }
}

impl core::error::Error for HotSchemaError {}

impl From<SchemaHashError> for HotSchemaError {
    #[inline]
    fn from(err: SchemaHashError) -> Self {
        HotSchemaError::Schema(err)
    }
}

/// Sans-IO compiler facts needed to lower a `#[blaze::hot_state]` struct into a [`HotTypeSchema`].
pub trait HotSchemaFacts: SchemaFacts {
    /// Returns `true` iff ADT `adt` carries `#[blaze::hot_state]` (or `#[hot_state]`).
    fn is_hot_state(&self, adt: ItemKey) -> bool;

    /// Returns `(size, align)` in bytes for ground type `ty`.
    fn type_layout(&self, ty: PTy, tys: PTys<'_>) -> Result<(u32, u32), HotSchemaError>;

    /// Streams the declared field name of field `field` (0-based declaration index) of struct `adt`.
    fn field_name_str(
        &self,
        adt: ItemKey,
        field: u32,
        out: &mut dyn FnMut(&str),
    ) -> Result<(), HotSchemaError>;

    /// Returns semantic hot-reload flags for field `field` of `adt` instantiated at `args`.
    fn field_flags(
        &self,
        adt: ItemKey,
        args: &[PTy],
        field: u32,
        field_ty: PTy,
        tys: PTys<'_>,
    ) -> Result<HotFieldFlags, HotSchemaError>;
}

/// Lowers a `#[blaze::hot_state]` ground struct `root` into a deterministic [`HotTypeSchema`].
///
/// Refuses non-struct types and structs without `#[blaze::hot_state]` loudly (Rule 3).
pub fn build_hot_type_schema<'a, F: HotSchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
    alloc: Alloc<'a>,
) -> Result<HotTypeSchema<'a>, HotSchemaError> {
    build_struct_schema_inner(facts, tys, root, true, alloc)
}

/// Lowers any ground struct `root` (e.g. a GPU uniform buffer or comptime-reflected state struct)
/// into a deterministic [`HotTypeSchema`] without requiring `#[blaze::hot_state]`.
pub fn build_reflected_struct_schema<'a, F: HotSchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
    alloc: Alloc<'a>,
) -> Result<HotTypeSchema<'a>, HotSchemaError> {
    build_struct_schema_inner(facts, tys, root, false, alloc)
}

fn build_struct_schema_inner<'a, F: HotSchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
    require_hot_state_attr: bool,
    alloc: Alloc<'a>,
) -> Result<HotTypeSchema<'a>, HotSchemaError> {
    let node = tys.get(root).copied().ok_or(SchemaHashError::FactsFailed {
        what: "root type handle past type table",
    })?;
    let PNode::Adt(adt, args_list) = node else {
        return Err(HotSchemaError::NotAStruct { what: "non-ADT type" });
    };
    let arg_slice = tys.list(args_list).map_err(|cause| SchemaHashError::TypeList {
        cause,
        what: "ADT generic argument list past type table",
    })?;
    let adt_info = facts.adt_info(adt, arg_slice)?;
    if adt_info.kind != AdtKind::Struct {
        return Err(HotSchemaError::NotAStruct {
            what: match adt_info.kind {
                AdtKind::Enum => "enum",
                AdtKind::Union => "union",
                AdtKind::Struct => "struct",
            },
        });
    }
    if require_hot_state_attr && !facts.is_hot_state(adt) {
        return Err(HotSchemaError::MissingHotStateAttr { adt });
    }

    let vinfo = facts.variant_info(adt, arg_slice, 0)?;
    let field_count_usize = usize::try_from(vinfo.field_count).unwrap_or(usize::MAX);
    if field_count_usize > MAX_HOT_FIELDS {
        return Err(HotSchemaError::TooManyFields {
            count: vinfo.field_count,
            limit: MAX_HOT_FIELDS,
        });
    }

    let mut type_path = guard(String::new(), alloc);
    let mut path_status = Ok(());
    facts.item_path(adt, &mut |piece| {
        if path_status.is_ok() {
            path_status = with alloc = alloc { type_path.0.try_push_str(piece) };
        }
    })?;
    path_status.map_err(HotSchemaError::Alloc)?;
    let type_path_hash = hash_type_path(type_path.0.as_str());

    // Canonical structural digest via `schema_hash::hash_type_schema` (identical to
    // `bstd::reflect::type_schema_hash::<T>()` and `type_schema_hash_u128::<T>()`!).
    let schema_digest = hash_type_schema(facts, tys, root, alloc)?;
    let schema_hash = digest_to_u128(schema_digest);

    let (size, align) = facts.type_layout(root, tys)?;
    if !align.is_power_of_two() {
        return Err(HotSchemaError::LayoutFailed { what: "invalid struct byte alignment" });
    }

    let fields = with alloc = alloc {
        CapVec::try_with_capacity(field_count_usize).map_err(HotSchemaError::Alloc)?
    };
    let mut schema = HotTypeSchema {
        alloc,
        type_path: LinearGuard::dismiss(type_path).0,
        type_path_hash,
        schema_hash,
        schema_digest,
        state_schema_hash: [0; 32],
        size,
        align,
        fields,
    };

    let mut state_hasher = Hasher::new(STATE_SCHEMA_DOMAIN);
    state_hasher.part(b"state_struct");
    state_hasher.part(schema.type_path.as_str().as_bytes());
    state_hasher.part(&1u64.to_le_bytes());

    for f_idx in 0..vinfo.field_count {
        let finfo = facts.field_info(adt, arg_slice, 0, f_idx)?;
        let offset_u64 = finfo.offset.ok_or(HotSchemaError::InvalidOffset { field: f_idx })?;
        let offset = u32::try_from(offset_u64)
            .map_err(|_| HotSchemaError::InvalidOffset { field: f_idx })?;

        let mut fname = guard(String::new(), alloc);
        let mut name_status = Ok(());
        facts.field_name_str(adt, f_idx, &mut |piece| {
            if name_status.is_ok() {
                name_status = with alloc = alloc { fname.0.try_push_str(piece) };
            }
        })?;
        name_status.map_err(HotSchemaError::Alloc)?;
        let field_id = state_field_id(fname.0.as_str());
        let field_type_digest = hash_type_schema(facts, tys, finfo.ty, alloc)?;
        let field_type_hash = digest_to_u128(field_type_digest);
        let (fsize, falign) = facts.type_layout(finfo.ty, tys)?;
        if !falign.is_power_of_two() {
            return Err(HotSchemaError::LayoutFailed { what: "invalid field byte alignment" });
        }
        // Packed fields may be unaligned, but the entire byte range must fit.
        if offset > size || fsize > size - offset {
            return Err(HotSchemaError::InvalidOffset { field: f_idx });
        }
        if fsize % falign != 0 {
            return Err(HotSchemaError::LayoutFailed { what: "field size is not a multiple of its alignment" });
        }
        let flags = facts.field_flags(adt, arg_slice, f_idx, finfo.ty, tys)?;

        state_hasher.part(fname.0.as_str().as_bytes());
        state_hasher.part(&u64::from(field_id).to_le_bytes());
        state_hasher.part(&field_type_digest);

        with alloc = alloc {
            schema.fields.push(HotFieldSchema {
                name: LinearGuard::dismiss(fname).0,
                field_id,
                field_type_hash,
                field_type_digest,
                offset,
                size: fsize,
                align: falign,
                is_pod: flags.is_pod,
                has_default: flags.has_default,
                needs_drop: flags.needs_drop,
                is_immovable: flags.is_immovable,
            });
        }
    }
    if size % align != 0 {
        return Err(HotSchemaError::LayoutFailed { what: "struct size is not a multiple of its alignment" });
    }
    schema.state_schema_hash = state_hasher.finish().0;
    Ok(schema)
}

/// Classification of one field's delta between an old and new [`HotTypeSchema`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotFieldDeltaKind {
    /// Identical name, type hash, offset, size, align, and flags.
    Unchanged,
    /// Same name and type hash, but moved to a different byte offset (e.g. reordered fields).
    Moved { old_offset: u32, new_offset: u32 },
    /// Field newly added in `new` schema.
    Added { has_default: bool, new_offset: u32 },
    /// Field removed from `old` schema.
    Removed { old_offset: u32, needs_drop: bool },
    /// Field kept its name, but its structural digest or byte layout changed.
    TypeChanged { old_type_hash: u128, new_type_hash: u128 },
    /// Field kept its name, type, and offset, but semantic flags changed.
    FlagsChanged,
}

/// One per-field entry in a [`HotSchemaDiff`].
#[derive(Debug)]
pub struct HotFieldDelta<'s> {
    pub name: &'s str,
    pub field_id: u32,
    pub kind: HotFieldDeltaKind,
}

/// High-level migration verdict computed from a [`HotSchemaDiff`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotMigrationVerdict {
    /// Bit-identical schema: zero migration needed.
    Identical,
    /// Safe automatic field-by-field migration (reordered fields, removed non-blocking fields,
    /// added fields with defaults, no immovable field relocated, no type changes).
    AutoMigratable,
    /// Automatic migration refused loudly: incompatible type change, moved immovable field, or
    /// added field lacking a default.
    RequiresManualMigration { reason: &'static str },
}

/// Complete structural diff between two versions of a [`HotTypeSchema`].
#[derive(Debug)]
pub struct HotSchemaDiff<'a, 's> {
    alloc: Alloc<'a>,
    pub old_schema_hash: u128,
    pub new_schema_hash: u128,
    pub old_size: u32,
    pub new_size: u32,
    pub old_align: u32,
    pub new_align: u32,
    pub verdict: HotMigrationVerdict,
    deltas: CapVec<HotFieldDelta<'s>>,
}

impl<'s> HotSchemaDiff<'_, 's> {
    pub fn deltas(&self) -> &[HotFieldDelta<'s>] {
        self.deltas.as_slice()
    }
}

impl Drop for HotSchemaDiff<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.deltas.clear_and_free(); }
    }
}

// Index full names because field IDs can collide. Keep declaration indices
// for output ordering and validate both sides, including newly added fields.
fn field_index<'a, 's>(
    schema: &'s HotTypeSchema<'_>,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, CapVec<(&'s str, usize)>>, HotSchemaError> {
    let mut names = guard(CapVec::new(), alloc);
    with alloc = alloc {
        names.0.try_reserve(schema.fields.len()).map_err(HotSchemaError::Alloc)?;
        for (index, field) in schema.fields.as_slice().iter().enumerate() {
            names.0.push((field.name(), index));
        }
    }
    names.0.as_mut_slice().sort_unstable_by_key(|entry| entry.0);
    if names.0.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a.0 == b.0)) {
        return Err(HotSchemaError::LayoutFailed { what: "duplicate field name" });
    }
    Ok(names)
}

/// Diffs `old` and `new` [`HotTypeSchema`]s field-by-field by field name (declaration order of
/// `new`, followed by removed fields from `old`), returning a deterministic [`HotSchemaDiff`].
pub fn diff_hot_schemas<'a, 's>(
    old: &'s HotTypeSchema<'_>,
    new: &'s HotTypeSchema<'_>,
    alloc: Alloc<'a>,
) -> Result<HotSchemaDiff<'a, 's>, HotSchemaError> {
    for count in [old.fields.len(), new.fields.len()] {
        if count > MAX_HOT_FIELDS {
            return Err(HotSchemaError::TooManyFields {
                count: u32::try_from(count).map_err(|_| HotSchemaError::LayoutFailed {
                    what: "field count exceeds u32",
                })?,
                limit: MAX_HOT_FIELDS,
            });
        }
    }
    // At most one delta for each new field and one per removed field.
    let capacity = old.fields.len() + new.fields.len();
    let mut deltas = with alloc = alloc {
        guard(CapVec::try_with_capacity(capacity).map_err(HotSchemaError::Alloc)?, alloc)
    };

    let mut manual_reason: Option<&'static str> = None;
    let mut any_change = old.type_path() != new.type_path()
        || old.type_path_hash != new.type_path_hash
        || old.state_schema_hash != new.state_schema_hash
        || old.schema_digest != new.schema_digest
        || old.schema_hash != new.schema_hash
        || old.size != new.size
        || old.align != new.align;

    let old_names = field_index(old, alloc)?;
    let new_names = field_index(new, alloc)?;
    for (index, nf) in new.fields.as_slice().iter().enumerate() {

        if let Ok(pos) = old_names.0.as_slice().binary_search_by(|entry| entry.0.cmp(nf.name.as_str())) {
            let &(_, old_index) = old_names.0.as_slice().get(pos)
                .ok_or(HotSchemaError::LayoutFailed { what: "invalid name index" })?;
            let of = old.fields.as_slice().get(old_index)
                .ok_or(HotSchemaError::LayoutFailed { what: "invalid field index" })?;
            any_change |= old_index != index;
            if of.field_id != nf.field_id {
                any_change = true;
                manual_reason.get_or_insert("field identity changed");
            }
            let kind = if of.field_type_hash != nf.field_type_hash
                || of.field_type_digest != nf.field_type_digest
                || of.size != nf.size
                || of.align != nf.align
            {
                any_change = true;
                manual_reason.get_or_insert("field type changed");
                HotFieldDeltaKind::TypeChanged {
                    old_type_hash: of.field_type_hash,
                    new_type_hash: nf.field_type_hash,
                }
            } else if of.offset != nf.offset {
                any_change = true;
                if of.is_immovable || nf.is_immovable {
                    manual_reason.get_or_insert("immovable field changed offset");
                }
                HotFieldDeltaKind::Moved { old_offset: of.offset, new_offset: nf.offset }
            } else if of.is_pod != nf.is_pod
                || of.has_default != nf.has_default
                || of.needs_drop != nf.needs_drop
                || of.is_immovable != nf.is_immovable
            {
                any_change = true;
                HotFieldDeltaKind::FlagsChanged
            } else {
                HotFieldDeltaKind::Unchanged
            };
            with alloc = alloc {
                deltas.0.push(HotFieldDelta { name: nf.name(), field_id: nf.field_id, kind });
            }
        } else {
            any_change = true;
            if !nf.has_default {
                manual_reason.get_or_insert("added field has no default");
            }
            with alloc = alloc {
                deltas.0.push(HotFieldDelta {
                    name: nf.name(),
                    field_id: nf.field_id,
                    kind: HotFieldDeltaKind::Added {
                        has_default: nf.has_default,
                        new_offset: nf.offset,
                    },
                });
            }
        }
    }

    for of in old.fields.as_slice() {
        if new_names.0.as_slice().binary_search_by(|entry| entry.0.cmp(of.name.as_str())).is_err() {
            any_change = true;
            with alloc = alloc {
                deltas.0.push(HotFieldDelta {
                    name: of.name(),
                    field_id: of.field_id,
                    kind: HotFieldDeltaKind::Removed {
                        old_offset: of.offset,
                        needs_drop: of.needs_drop,
                    },
                });
            }
        }
    }

    let verdict = if !any_change {
        HotMigrationVerdict::Identical
    } else if let Some(reason) = manual_reason {
        HotMigrationVerdict::RequiresManualMigration { reason }
    } else {
        HotMigrationVerdict::AutoMigratable
    };

    Ok(HotSchemaDiff {
        old_schema_hash: old.schema_hash,
        new_schema_hash: new.schema_hash,
        old_size: old.size,
        new_size: new.size,
        old_align: old.align,
        new_align: new.align,
        verdict,
        alloc,
        deltas: LinearGuard::dismiss(deltas).0,
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_typeck::{AdtKind, CtorKind, FloatTy, ItemKey, List, Name, PNode, PTy, PTys, PortableTys, UintTy};

    use super::{
        HotFieldDeltaKind, HotFieldFlags, HotMigrationVerdict, HotSchemaError, HotSchemaFacts,
        build_hot_type_schema, diff_hot_schemas, digest_to_u128, state_field_id,
    };
    use crate::layout::ReprAttrs;
    use crate::schema_hash::{
        AdtSchemaInfo, FieldSchemaInfo, SchemaFacts, SchemaHashError, VariantSchemaInfo,
        hash_type_schema,
    };

    const STATE_KEY: ItemKey = ItemKey(0x9001);
    const ENUM_KEY: ItemKey = ItemKey(0x9002);

    struct TestField {
        name: &'static str,
        name_id: Name,
        offset: u64,
        ty: PTy,
        flags: HotFieldFlags,
    }

    struct TestStructFacts<'a> {
        adt: ItemKey,
        kind: AdtKind,
        path: &'static str,
        is_hot_state: bool,
        repr: ReprAttrs,
        struct_size: u32,
        struct_align: u32,
        fields: &'a [TestField],
        u32_ty: PTy,
        u64_ty: PTy,
        f32_ty: PTy,
    }

    impl SchemaFacts for TestStructFacts<'_> {
        fn adt_info(&self, adt: ItemKey, _args: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError> {
            assert_eq!(adt, self.adt);
            Ok(AdtSchemaInfo { kind: self.kind, repr: self.repr, variant_count: 1 })
        }

        fn item_path(&self, adt: ItemKey, out: &mut dyn FnMut(&str)) -> Result<(), SchemaHashError> {
            assert_eq!(adt, self.adt);
            out(self.path);
            Ok(())
        }

        fn variant_info(
            &self,
            _adt: ItemKey,
            _args: &[PTy],
            _variant: u32,
        ) -> Result<VariantSchemaInfo, SchemaHashError> {
            Ok(VariantSchemaInfo {
                name: Name(1),
                ctor: CtorKind::Braces,
                discriminant: None,
                field_count: u32::try_from(self.fields.len())
                    .map_err(|_| SchemaHashError::FactsFailed { what: "too many test fields" })?,
            })
        }

        fn field_info(
            &self,
            _adt: ItemKey,
            _args: &[PTy],
            _variant: u32,
            field: u32,
        ) -> Result<FieldSchemaInfo, SchemaHashError> {
            let f = &self.fields[crate::u32_to_usize(field)];
            Ok(FieldSchemaInfo { name: f.name_id, offset: Some(f.offset), ty: f.ty })
        }
    }

    impl HotSchemaFacts for TestStructFacts<'_> {
        fn is_hot_state(&self, adt: ItemKey) -> bool {
            adt == self.adt && self.is_hot_state
        }

        fn type_layout(&self, ty: PTy, _tys: PTys<'_>) -> Result<(u32, u32), HotSchemaError> {
            if ty == self.u32_ty || ty == self.f32_ty {
                Ok((4, 4))
            } else if ty == self.u64_ty {
                Ok((8, 8))
            } else {
                Ok((self.struct_size, self.struct_align))
            }
        }

        fn field_name_str(
            &self,
            _adt: ItemKey,
            field: u32,
            out: &mut dyn FnMut(&str),
        ) -> Result<(), HotSchemaError> {
            out(self.fields[crate::u32_to_usize(field)].name);
            Ok(())
        }

        fn field_flags(
            &self,
            _adt: ItemKey,
            _args: &[PTy],
            field: u32,
            _field_ty: PTy,
            _tys: PTys<'_>,
        ) -> Result<HotFieldFlags, HotSchemaError> {
            Ok(self.fields[crate::u32_to_usize(field)].flags)
        }
    }

    fn schema_types(g: &mut PortableTys<'_>) -> [PTy; 4] {
        [
            PNode::Uint(UintTy::U32),
            PNode::Uint(UintTy::U64),
            PNode::Float(FloatTy::F32),
            PNode::Adt(STATE_KEY, List::EMPTY),
        ].map(|node| match g.intern(node) {
            Ok(ty) => ty,
            Err(err) => panic!("intern schema fixture type: {err:?}"),
        })
    }

    fn repr_c() -> ReprAttrs {
        ReprAttrs { c: true, ..ReprAttrs::RUST }
    }

    #[test]
    fn hot_state_emits_deterministic_schema_and_matches_type_schema_hash() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let [u32_ty, u64_ty, f32_ty, state_ty] = schema_types(&mut g);

        let fields = [
            TestField {
                name: "tick",
                name_id: Name(10),
                offset: 0,
                ty: u64_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
            TestField {
                name: "score",
                name_id: Name(11),
                offset: 8,
                ty: u32_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
        ];
        let facts = TestStructFacts {
            adt: STATE_KEY,
            kind: AdtKind::Struct,
            path: "game::AppState",
            is_hot_state: true,
            repr: repr_c(),
            struct_size: 16,
            struct_align: 8,
            fields: &fields,
            u32_ty,
            u64_ty,
            f32_ty,
        };

        let s1 = match build_hot_type_schema(&facts, g.view(), state_ty, a) {
            Ok(value) => value,
            Err(err) => panic!("schema 1: {err:?}"),
        };
        let mut s2 = match build_hot_type_schema(&facts, g.view(), state_ty, a) {
            Ok(value) => value,
            Err(err) => panic!("schema 2: {err:?}"),
        };
        assert_eq!(s1, s2, "HotTypeSchema must be strictly deterministic");

        // Must agree bit-for-bit with `hash_type_schema` (what `bstd::reflect::type_schema_hash` returns).
        let direct_digest = match hash_type_schema(&facts, g.view(), state_ty, a) {
            Ok(value) => value,
            Err(err) => panic!("direct digest: {err:?}"),
        };
        assert_eq!(s1.schema_digest, direct_digest);
        assert_eq!(s1.schema_hash, digest_to_u128(direct_digest));

        assert_eq!(s1.size, 16);
        assert_eq!(s1.align, 8);
        assert_eq!(s1.fields().len(), 2);
        assert_eq!(s1.fields()[0].name(), "tick");
        assert_eq!(s1.fields[0].offset, 0);
        assert_eq!(s1.fields[0].size, 8);
        assert_eq!(s1.fields[0].align, 8);
        assert_eq!(s1.fields[0].field_id, state_field_id("tick"));
        assert!(s1.fields[0].is_pod && s1.fields[0].has_default && !s1.fields[0].needs_drop && !s1.fields[0].is_immovable);
        assert_eq!(s1.fields[1].name.as_str(), "score");
        assert_eq!(s1.fields[1].offset, 8);
        assert_eq!(s1.fields[1].size, 4);
        assert_eq!(s1.fields[1].align, 4);

        let verdict = |other: &super::HotTypeSchema<'_>| {
            match diff_hot_schemas(&s1, other, a) {
                Ok(diff) => diff.verdict,
                Err(err) => panic!("schema diff failed: {err:?}"),
            }
        };
        assert_eq!(verdict(&s2), HotMigrationVerdict::Identical);
        s2.fields.as_mut_slice().swap(0, 1);
        assert_ne!(verdict(&s2), HotMigrationVerdict::Identical);
        s2.fields.as_mut_slice().swap(0, 1);
        s2.fields[0].field_id ^= 1;
        assert!(matches!(verdict(&s2), HotMigrationVerdict::RequiresManualMigration { .. }));
        s2.fields[0].field_id ^= 1;
        s2.state_schema_hash[31] ^= 1;
        assert_ne!(verdict(&s2), HotMigrationVerdict::Identical);
        s2.state_schema_hash[31] ^= 1;
        s2.type_path_hash ^= 1;
        assert_ne!(verdict(&s2), HotMigrationVerdict::Identical);
        s2.type_path_hash ^= 1;
        with alloc = a {
            if let Err(err) = s2.type_path.try_push_str("2") {
                panic!("extend type path: {err:?}");
            }
        }
        assert_ne!(verdict(&s2), HotMigrationVerdict::Identical);

        // Neither field layout nor the high digest bytes are in the short hash.
        for (size, align, high_bit) in [(4, 8, 0), (8, 4, 0), (8, 8, 1)] {
            s2.fields[0].size = size;
            s2.fields[0].align = align;
            s2.fields[0].field_type_digest[31] = s1.fields[0].field_type_digest[31] ^ high_bit;
            let diff = match diff_hot_schemas(&s1, &s2, a) {
                Ok(diff) => diff,
                Err(err) => panic!("schema diff failed: {err:?}"),
            };
            assert!(matches!(diff.verdict, HotMigrationVerdict::RequiresManualMigration { .. }));
            assert!(matches!(diff.deltas[0].kind, HotFieldDeltaKind::TypeChanged { .. }));
        }

        let short = TestStructFacts { struct_size: 11, ..facts };
        assert_eq!(
            build_hot_type_schema(&short, g.view(), state_ty, a),
            Err(HotSchemaError::InvalidOffset { field: 1 }),
        );
        // Both fields fit in 12 bytes, but the next element would be misaligned.
        let unpadded = TestStructFacts { struct_size: 12, ..facts };
        assert!(matches!(
            build_hot_type_schema(&unpadded, g.view(), state_ty, a),
            Err(HotSchemaError::LayoutFailed { .. })
        ));
        let empty = TestStructFacts { fields: &[], ..facts };
        let empty_schema = match build_hot_type_schema(&empty, g.view(), state_ty, a) {
            Ok(schema) => schema,
            Err(err) => panic!("build empty schema: {err:?}"),
        };
        let removed = match diff_hot_schemas(&s1, &empty_schema, a) {
            Ok(diff) => diff,
            Err(err) => panic!("diff against empty schema: {err:?}"),
        };
        assert_eq!(removed.deltas()[0].name, "tick");
        assert_eq!(removed.deltas()[1].name, "score");

        s2.fields[1].name.truncate(0);
        with alloc = a {
            if let Err(err) = s2.fields[1].name.try_push_str("tick") {
                panic!("rename field: {err:?}");
            }
        }
        for (old, new) in [(&empty_schema, &s2), (&s2, &empty_schema)] {
            let err = match diff_hot_schemas(old, new, a) {
                Err(err) => err,
                Ok(diff) => panic!("expected duplicate field name error, got {diff:?}"),
            };
            assert_eq!(err, HotSchemaError::LayoutFailed { what: "duplicate field name" });
        }
        for struct_align in [0, 3] {
            let invalid = TestStructFacts { struct_align, ..facts };
            assert!(matches!(
                build_hot_type_schema(&invalid, g.view(), state_ty, a),
                Err(HotSchemaError::LayoutFailed { .. })
            ));
        }
    }

    #[test]
    fn reordering_fields_preserves_field_type_hash_while_updating_offset_and_schema_hash() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let [u32_ty, u64_ty, f32_ty, state_ty] = schema_types(&mut g);

        let fields_v1 = [
            TestField {
                name: "score",
                name_id: Name(11),
                offset: 0,
                ty: u32_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
            TestField {
                name: "tick",
                name_id: Name(10),
                offset: 8,
                ty: u64_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
        ];
        let fields_v2_reordered = [
            TestField {
                name: "tick",
                name_id: Name(10),
                offset: 0,
                ty: u64_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
            TestField {
                name: "score",
                name_id: Name(11),
                offset: 8,
                ty: u32_ty,
                flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
            },
        ];

        let f1 = TestStructFacts {
            adt: STATE_KEY,
            kind: AdtKind::Struct,
            path: "game::AppState",
            is_hot_state: true,
            repr: repr_c(),
            struct_size: 16,
            struct_align: 8,
            fields: &fields_v1,
            u32_ty,
            u64_ty,
            f32_ty,
        };
        let f2 = TestStructFacts { fields: &fields_v2_reordered, ..f1 };

        let [s1, s2] = [&f1, &f2].map(|facts| match build_hot_type_schema(facts, g.view(), state_ty, a) {
            Ok(schema) => schema,
            Err(err) => panic!("schema construction failed: {err:?}"),
        });

        assert_eq!(s1.type_path_hash, s2.type_path_hash);
        assert_ne!(s1.schema_hash, s2.schema_hash, "reordering fields must update schema_hash");

        // Each field preserves `(name, field_type_hash, field_id)` while updating `offset`.
        assert_eq!(s1.fields[0].name.as_str(), s2.fields[1].name.as_str());
        assert_eq!(s1.fields[0].field_type_hash, s2.fields[1].field_type_hash);
        assert_eq!(s1.fields[0].offset, 0);
        assert_eq!(s2.fields[1].offset, 8);

        assert_eq!(s1.fields[1].name.as_str(), s2.fields[0].name.as_str());
        assert_eq!(s1.fields[1].field_type_hash, s2.fields[0].field_type_hash);
        assert_eq!(s1.fields[1].offset, 8);
        assert_eq!(s2.fields[0].offset, 0);

        let diff = match diff_hot_schemas(&s1, &s2, a) {
            Ok(diff) => diff,
            Err(err) => panic!("schema diff failed: {err:?}"),
        };
        assert_eq!(diff.verdict, HotMigrationVerdict::AutoMigratable);
        assert_eq!(
            diff.deltas[0].kind,
            HotFieldDeltaKind::Moved { old_offset: 8, new_offset: 0 }
        );
        assert_eq!(
            diff.deltas[1].kind,
            HotFieldDeltaKind::Moved { old_offset: 0, new_offset: 8 }
        );
    }

    #[test]
    fn changing_field_type_or_moving_immovable_field_is_detected() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let [u32_ty, u64_ty, f32_ty, state_ty] = schema_types(&mut g);

        let fields_v1 = [TestField {
            name: "health",
            name_id: Name(20),
            offset: 0,
            ty: u32_ty,
            flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
        }];
        let fields_v2_type_changed = [TestField {
            name: "health",
            name_id: Name(20),
            offset: 0,
            ty: f32_ty,
            flags: HotFieldFlags { is_pod: true, has_default: true, needs_drop: false, is_immovable: false },
        }];

        let f1 = TestStructFacts {
            adt: STATE_KEY,
            kind: AdtKind::Struct,
            path: "game::Player",
            is_hot_state: true,
            repr: repr_c(),
            struct_size: 4,
            struct_align: 4,
            fields: &fields_v1,
            u32_ty,
            u64_ty,
            f32_ty,
        };
        let f2 = TestStructFacts { fields: &fields_v2_type_changed, ..f1 };

        let [s1, s2] = [&f1, &f2].map(|facts| match build_hot_type_schema(facts, g.view(), state_ty, a) {
            Ok(schema) => schema,
            Err(err) => panic!("schema construction failed: {err:?}"),
        });

        assert_ne!(s1.fields[0].field_type_hash, s2.fields[0].field_type_hash);
        assert_ne!(s1.schema_hash, s2.schema_hash);
        let diff = match diff_hot_schemas(&s1, &s2, a) {
            Ok(diff) => diff,
            Err(err) => panic!("schema diff failed: {err:?}"),
        };
        assert!(matches!(
            diff.verdict,
            HotMigrationVerdict::RequiresManualMigration { reason: "field type changed" }
        ));
        assert!(matches!(diff.deltas[0].kind, HotFieldDeltaKind::TypeChanged { .. }));
    }

    #[test]
    fn refuses_missing_hot_state_attr_and_non_structs_loudly() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let [u32_ty, u64_ty, f32_ty, state_ty] = schema_types(&mut g);
        let enum_ty = match g.intern(PNode::Adt(ENUM_KEY, List::EMPTY)) {
            Ok(ty) => ty,
            Err(err) => panic!("intern enum type: {err:?}"),
        };

        let no_attr = TestStructFacts {
            adt: STATE_KEY,
            kind: AdtKind::Struct,
            path: "game::Plain",
            is_hot_state: false,
            repr: ReprAttrs::RUST,
            struct_size: 0,
            struct_align: 1,
            fields: &[],
            u32_ty,
            u64_ty,
            f32_ty,
        };
        assert_eq!(
            build_hot_type_schema(&no_attr, g.view(), state_ty, a),
            Err(HotSchemaError::MissingHotStateAttr { adt: STATE_KEY })
        );

        let enum_facts = TestStructFacts {
            adt: ENUM_KEY,
            kind: AdtKind::Enum,
            path: "game::Mode",
            is_hot_state: true,
            ..no_attr
        };
        assert_eq!(
            build_hot_type_schema(&enum_facts, g.view(), enum_ty, a),
            Err(HotSchemaError::NotAStruct { what: "enum" })
        );
    }
}
