//! The declaration record: a [`DeclsBuilder`] written in its one canonical form, so two front
//! ends that read one header the same way write equal bytes (rule 25), whatever order they made
//! rows in and however much they shared.
//!
//! What is sorted, and what keeps its order:
//! - SORTED (order carries no meaning): names (by bytes, each once); headers (by path digest);
//!   namespaces (by depth, parent and name); records and enums with a name (by namespace and
//!   name); typedefs, variables and constant macros (by namespace and name); functions (by
//!   namespace, name and linker symbol: an overload set's members are next to each other; a
//!   function's repeated declarations and its definition are one row, the definition's);
//!   unexpressed rows (by namespace, name, kind, cause and place); anonymous enums (by their
//!   first constant's name, which C's one ordinary namespace makes unique).
//! - KEPT (order is meaning): a record's fields, units and bases; an enum's constants; a
//!   function type's parameters and a function's parameter names; a string's bytes.
//! - NUMBERED BY FIRST REACH: types and anonymous records, in one walk over the sorted
//!   declarations (records' fields, then anonymous records as reached, enums, typedefs,
//!   functions, variables, macros). A type is written after every type it names, and once:
//!   structurally equal types are one row, so a front end that makes `int` once and one that
//!   makes it at each use write the same bytes. An anonymous record nothing reaches declares
//!   nothing (C's "declaration does not declare anything") and is not written.
//!
//! The record's schema is derived from its rows' layouts (D162); nothing is versioned by hand.

use blaze_format_core::declared::Reflected;
use blaze_format_core::{Part, Placed, Record, SchemaHash, Slice, Writer, WriterOpts, schema_of};
use blaze_hash::cap::Map;
use blaze_ids::{ContentId, Hasher};
use blaze_own::planted::{Planted, Plants};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;

use crate::model::{
    AbiRow, BaseRow, ConstRow, DeclKind, DeclsBuilder, EnumRow, FieldRow, FnRow, HeaderRow, MOST_DEPTH, MacroRow,
    ModelError, Name, NamespaceRow, RecordRow, TypeId, TypeRow, TypedefRow, UnexpressedRow, UnitRow, VarRow,
    count, tag,
};
use crate::{NONE, at};

/// The declaration record's root: every column (see [`crate::model`] for each row).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct DeclsRoot {
    pub name_bytes: Slice<u8>,
    pub name_ends: Slice<u32>,
    pub headers: Slice<HeaderRow>,
    pub namespaces: Slice<NamespaceRow>,
    pub types: Slice<TypeRow>,
    pub type_lists: Slice<u32>,
    pub records: Slice<RecordRow>,
    pub fields: Slice<FieldRow>,
    pub units: Slice<UnitRow>,
    pub bases: Slice<BaseRow>,
    pub enums: Slice<EnumRow>,
    pub consts: Slice<ConstRow>,
    pub fns: Slice<FnRow>,
    pub name_lists: Slice<u32>,
    pub vars: Slice<VarRow>,
    pub typedefs: Slice<TypedefRow>,
    pub macros: Slice<MacroRow>,
    pub strings: Slice<u8>,
    pub unexpressed: Slice<UnexpressedRow>,
    pub abi: AbiRow,
}

const _: () = ::core::assert!(
    ::core::mem::size_of::<DeclsRoot>()
        == 0
            + ::core::mem::size_of::<Slice<u8>>()
            + ::core::mem::size_of::<Slice<u32>>()
            + ::core::mem::size_of::<Slice<HeaderRow>>()
            + ::core::mem::size_of::<Slice<NamespaceRow>>()
            + ::core::mem::size_of::<Slice<TypeRow>>()
            + ::core::mem::size_of::<Slice<u32>>()
            + ::core::mem::size_of::<Slice<RecordRow>>()
            + ::core::mem::size_of::<Slice<FieldRow>>()
            + ::core::mem::size_of::<Slice<UnitRow>>()
            + ::core::mem::size_of::<Slice<BaseRow>>()
            + ::core::mem::size_of::<Slice<EnumRow>>()
            + ::core::mem::size_of::<Slice<ConstRow>>()
            + ::core::mem::size_of::<Slice<FnRow>>()
            + ::core::mem::size_of::<Slice<u32>>()
            + ::core::mem::size_of::<Slice<VarRow>>()
            + ::core::mem::size_of::<Slice<TypedefRow>>()
            + ::core::mem::size_of::<Slice<MacroRow>>()
            + ::core::mem::size_of::<Slice<u8>>()
            + ::core::mem::size_of::<Slice<UnexpressedRow>>()
            + ::core::mem::size_of::<AbiRow>(),
    "DeclsRoot has padding: order its fields by alignment",
);

impl blaze_format_core::declared::Declared for DeclsRoot {
    const SCHEMA: SchemaHash = schema_of(&[
        Part::Str("DeclsRoot"),
        Part::U64(1),
        Part::Str("name_bytes"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("name_bytes");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field name_bytes",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u8> as Record>::SCHEMA),
        Part::Str("name_ends"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("name_ends");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field name_ends",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u32> as Record>::SCHEMA),
        Part::Str("headers"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("headers");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field headers",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<HeaderRow> as Record>::SCHEMA),
        Part::Str("namespaces"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("namespaces");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field namespaces",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<NamespaceRow> as Record>::SCHEMA),
        Part::Str("types"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("types");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field types",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<TypeRow> as Record>::SCHEMA),
        Part::Str("type_lists"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("type_lists");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field type_lists",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u32> as Record>::SCHEMA),
        Part::Str("records"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("records");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field records",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<RecordRow> as Record>::SCHEMA),
        Part::Str("fields"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("fields");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field fields",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<FieldRow> as Record>::SCHEMA),
        Part::Str("units"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("units");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field units",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<UnitRow> as Record>::SCHEMA),
        Part::Str("bases"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("bases");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field bases",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<BaseRow> as Record>::SCHEMA),
        Part::Str("enums"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("enums");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field enums",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<EnumRow> as Record>::SCHEMA),
        Part::Str("consts"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("consts");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field consts",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<ConstRow> as Record>::SCHEMA),
        Part::Str("fns"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("fns");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field fns",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<FnRow> as Record>::SCHEMA),
        Part::Str("name_lists"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("name_lists");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field name_lists",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u32> as Record>::SCHEMA),
        Part::Str("vars"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("vars");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field vars",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<VarRow> as Record>::SCHEMA),
        Part::Str("typedefs"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("typedefs");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field typedefs",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<TypedefRow> as Record>::SCHEMA),
        Part::Str("macros"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("macros");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field macros",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<MacroRow> as Record>::SCHEMA),
        Part::Str("strings"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("strings");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field strings",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<u8> as Record>::SCHEMA),
        Part::Str("unexpressed"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("unexpressed");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field unexpressed",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<Slice<UnexpressedRow> as Record>::SCHEMA),
        Part::Str("abi"),
        Part::U64({
            let offset = Reflected::<DeclsRoot>::offset::<{ Reflected::<DeclsRoot>::COUNT }>("abi");
            ::core::assert!(
                offset != ::core::primitive::usize::MAX,
                "missing reflected field abi",
            );
            blaze_format_core::derive_record::usize_to_u64(offset)
        }),
        Part::Schema(<AbiRow as Record>::SCHEMA),
    ]);

    type Layout = blaze_format_core::declared::Fields<
        (Slice<u8>, (Slice<u32>, (Slice<HeaderRow>, (Slice<NamespaceRow>, (Slice<TypeRow>,
            (Slice<u32>, (Slice<RecordRow>, (Slice<FieldRow>, (Slice<UnitRow>, (Slice<BaseRow>,
                (Slice<EnumRow>, (Slice<ConstRow>, (Slice<FnRow>, (Slice<u32>, (Slice<VarRow>,
                    (Slice<TypedefRow>, (Slice<MacroRow>, (Slice<u8>, (Slice<UnexpressedRow>,
                        (AbiRow, ())))))))))))))))))))),
    >;
}

const _: () = blaze_format_core::declared::assert_declared::<DeclsRoot>();

/// The declaration record's schema (D162: derived from the rows).
pub fn decls_schema() -> SchemaHash {
    schema_of(&[Part::Str("blaze-c decls"), Part::Schema(<DeclsRoot as Record>::SCHEMA)])
}

/// The bugs a control can plant in [`encode`] (D165): each makes two equal models write unequal
/// bytes, which the determinism property must catch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CanonPlant {
    None,
    /// Functions in the order the front end made them, not sorted.
    FunctionsInBuilderOrder,
    /// Each use of a type a row of its own: equal types are not shared.
    TypesNotShared,
}

impl Plants for CanonPlant {}

/// A type row's identity while the record is written: the row with its references already
/// canonical, and for a function type its parameters' digest (the row's own list start is not
/// part of what it is).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct TypeKey {
    row: TypeRow,
    params: ContentId,
}

struct Canon<'m, 'd, P> {
    model: &'m DeclsBuilder<'d>,
    plant: P,
    name_map: Vec<u32>,
    header_map: Vec<u32>,
    ns_map: Vec<u32>,
    rec_map: Vec<u32>,
    enum_map: Vec<u32>,
    typedef_map: Vec<u32>,
    type_memo: Vec<u32>,
    type_ids: Map<TypeKey, u32>,
    /// Old record ids in their new order; the named ones first.
    rec_order: Vec<u32>,
    rec_walked: usize,
    types: Vec<TypeRow>,
    type_lists: Vec<u32>,
}

impl<'a, P> DropWith<Alloc<'a>> for Canon<'_, '_, P> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name_map.drop_with(alloc);
        self.header_map.drop_with(alloc);
        self.ns_map.drop_with(alloc);
        self.rec_map.drop_with(alloc);
        self.enum_map.drop_with(alloc);
        self.typedef_map.drop_with(alloc);
        self.type_memo.drop_with(alloc);
        self.type_ids.drop_with(alloc);
        self.rec_order.drop_with(alloc);
        self.types.drop_with(alloc);
        self.type_lists.drop_with(alloc);
    }
}

fn too_large(what: &'static str) -> ModelError {
    ModelError::TooLarge { what }
}

/// A field's relative offset must fit the format's signed 32-bit displacement.
pub(crate) fn column<T>(placed: Placed, root: u64, offset: usize) -> Option<Slice<T>> {
    let offset = blaze_format_core::derive_record::usize_to_u64(offset);
    match placed.slice_as(root.checked_add(offset)?) {
        Ok(slice) => Some(slice),
        Err(_) => None,
    }
}

fn rows<'b, T>(items: &'b [T], start: u32, len: u32, what: &'static str) -> Result<&'b [T], ModelError> {
    let end = at(start).checked_add(at(len)).ok_or(too_large(what))?;
    items.get(at(start)..end).ok_or(ModelError::Dangling { what, index: start })
}

fn lookup<T: Copy>(items: &[T], index: u32, what: &'static str) -> Result<T, ModelError> {
    items.get(at(index)).copied().ok_or(ModelError::Dangling { what, index })
}

fn assign(map: &mut [u32], index: u32, value: u32, what: &'static str) -> Result<(), ModelError> {
    *map.get_mut(at(index)).ok_or(ModelError::Dangling { what, index })? = value;
    Ok(())
}

/// Preserve absent references, but reject a present index outside its column.
fn opt(map: &[u32], old: u32, what: &'static str) -> Result<u32, ModelError> {
    match old {
        NONE => Ok(NONE),
        old => lookup(map, old, what),
    }
}

impl<'m, 'd, P: Planted<CanonPlant>> Canon<'m, 'd, P> {
    /// The new number of record `old`, numbering an anonymous one now (first reach).
    fn record(&mut self, old: u32) -> Result<u32, ModelError> using alloc: Alloc<'_> {
        let slot = self.rec_map.get_mut_at(at(old)).ok_or(ModelError::Dangling { what: "a record", index: old })?;
        if *slot == NONE {
            let new = count(self.rec_order.len(), "records")?;
            *slot = new;
            self.rec_order.push(old);
        }
        Ok(*slot)
    }

    fn ty(&mut self, old: u32, depth: u32) -> Result<u32, ModelError> using alloc: Alloc<'_> {
        if depth > MOST_DEPTH {
            return Err(ModelError::TooDeep { ty: TypeId(old) });
        }
        let missing = ModelError::Dangling { what: "a type", index: old };
        let memo = *self.type_memo.get(at(old)).ok_or(missing)?;
        if memo != NONE && !self.plant.has(CanonPlant::TypesNotShared) {
            return Ok(memo);
        }
        let mut row = *self.model.types.get(at(old)).ok_or(missing)?;
        let mut params = ContentId::default();
        let mut list = crate::scoped(Vec::<u32>::new());
        match row.kind {
            tag::POINTER | tag::REFERENCE | tag::ARRAY | tag::VA_LIST => row.a = self.ty(row.a, depth + 1)?,
            tag::FUNCTION => {
                row.a = self.ty(row.a, depth + 1)?;
                let model = self.model;
                for &ty in rows(&model.type_lists, row.b, row.c, "parameter lists")? {
                    let param = self.ty(ty, depth + 1)?;
                    list.push(param);
                }
                let mut h = Hasher::new("blaze-c parameter list");
                for param in list.iter() {
                    h.update(&param.to_le_bytes());
                }
                params = h.finish();
                row.b = 0;
            }
            tag::RECORD => row.a = self.record(row.a)?,
            tag::ENUM => {
                row.a = *self.enum_map.get(at(row.a)).ok_or(ModelError::Dangling { what: "an enum", index: row.a })?;
            }
            tag::TYPEDEF => {
                row.a = *self.typedef_map.get(at(row.a)).ok_or(ModelError::Dangling { what: "a typedef", index: row.a })?;
            }
            _ => {}
        }
        let key = TypeKey { row, params };
        let shared = match self.plant.has(CanonPlant::TypesNotShared) {
            true => None,
            false => self.type_ids.get(&key).copied(),
        };
        let new = match shared {
            Some(new) => new,
            None => {
                let new = count(self.types.len(), "types")?;
                if row.kind == tag::FUNCTION {
                    row.b = count(self.type_lists.len(), "parameter lists")?;
                    self.type_lists.extend_from_slice(list.as_slice());
                    count(self.type_lists.len(), "parameter lists")?;
                }
                self.types.push(row);
                self.type_ids.insert(key, new);
                new
            }
        };
        *self.type_memo.get_mut_at(at(old)).ok_or(missing)? = new;
        Ok(new)
    }

    /// Walks the fields and bases of every record numbered and not yet walked.
    fn drain(&mut self) -> Result<(), ModelError> using alloc: Alloc<'_> {
        while let Some(&old) = self.rec_order.get(self.rec_walked) {
            self.rec_walked += 1;
            let row = *self.model.records.get(at(old)).ok_or(ModelError::Dangling { what: "a record", index: old })?;
            let model = self.model;
            for field in rows(&model.fields, row.fields_start, row.fields_len, "fields")? {
                self.ty(field.ty, 0)?;
            }
            for base in rows(&model.bases, row.bases_start, row.bases_len, "bases")? {
                self.record(base.record)?;
            }
        }
        Ok(())
    }
}

/// Resolve references once before sorting. Anonymous records get numbered by first
/// reach, so only named records participate in this order.
fn sorted<T, K: Ord>(
    items: &[T],
    kind: DeclKind,
    name: impl Fn(&T) -> u32,
    key: impl Fn(&T) -> Result<K, ModelError>,
) -> Result<Vec<u32>, ModelError> using alloc: Alloc<'_> {
    let mut keys = crate::scoped(Vec::with_capacity(items.len()));
    for (k, row) in items.iter().enumerate() {
        if kind != DeclKind::Record || name(row) != NONE {
            keys.push((key(row)?, count(k, "declarations")?, Name(name(row))));
        }
    }
    keys.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let mut order = crate::scoped(Vec::with_capacity(keys.len()));
    let mut previous = None;
    for (key, old, name) in keys.iter() {
        if previous == Some(key) {
            return Err(ModelError::Duplicate { kind, name: *name });
        }
        order.push(*old);
        previous = Some(key);
    }
    Ok(LinearGuard::dismiss(order))
}

/// The record of `model`, in `alloc`. `plant` is [`blaze_own::planted::NoPlant`] but in a
/// control.
pub fn encode<'b>(model: &DeclsBuilder<'_>, plant: impl Planted<CanonPlant>) -> Result<crate::RecordBytes<'b>, ModelError> using alloc: Alloc<'b> {
    let names = model.name_ends.len();
    // Names: sorted by text, each once.
    let mut name_order = crate::scoped(Vec::<u32>::with_capacity(names));
    for k in 0..names {
        name_order.push(count(k, "names")?);
    }
    name_order.sort_unstable_by_key(|x| model.text(Name(*x)));
    let mut name_map = crate::scoped(Vec::<u32>::with_capacity(names));
    name_map.resize(names, NONE);
    let mut name_bytes = crate::scoped(Vec::<u8>::new());
    let mut name_ends = crate::scoped(Vec::<u32>::new());
    let mut last: Option<&str> = None;
    for old in name_order.iter() {
        let text = model.text(Name(*old)).ok_or(ModelError::BadName { name: Name(*old) })?;
        if last != Some(text) {
            name_bytes.extend_from_slice(text.as_bytes());
            name_ends.push(count(name_bytes.len(), "name bytes")?);
            last = Some(text);
        }
        assign(&mut name_map, *old, count(name_ends.len() - 1, "names")?, "names")?;
    }

    // Headers: sorted by digest and root, each once.
    let mut header_order = crate::scoped(Vec::<u32>::new());
    for k in 0..model.headers.len() {
        header_order.push(count(k, "headers")?);
    }
    header_order.sort_unstable_by_key(|h| model.headers.get(at(*h)));
    let mut header_map = crate::scoped(Vec::<u32>::with_capacity(model.headers.len()));
    header_map.resize(model.headers.len(), NONE);
    let mut headers = crate::scoped(Vec::<HeaderRow>::new());
    for old in header_order.iter() {
        let row = lookup(&model.headers, *old, "a header")?;
        if headers.last() != Some(&row) {
            headers.push(row);
        }
        assign(&mut header_map, *old, count(headers.len() - 1, "headers")?, "headers")?;
    }

    // Namespaces: by depth (a parent is made before its children), then by new parent and name.
    let ns_len = model.namespaces.len();
    let mut depth = crate::scoped(Vec::<u32>::with_capacity(ns_len));
    for row in model.namespaces.iter() {
        let d = match row.parent {
            NONE => 0,
            parent => *depth.get(at(parent)).ok_or(ModelError::Dangling { what: "a namespace", index: parent })? + 1,
        };
        if d > MOST_DEPTH {
            return Err(ModelError::TooDeep { ty: TypeId(NONE) });
        }
        depth.push(d);
    }
    let mut ns_map = crate::scoped(Vec::<u32>::with_capacity(ns_len));
    ns_map.resize(ns_len, NONE);
    let mut namespaces = crate::scoped(Vec::<NamespaceRow>::new());
    let mut by_depth = crate::scoped(Vec::with_capacity(ns_len));
    for (k, &d) in depth.iter().enumerate() {
        by_depth.push((d, count(k, "namespaces")?));
    }
    by_depth.sort_unstable_by_key(|entry| entry.0);
    let mut level_keys = crate::scoped(Vec::new());
    for level in by_depth.as_slice().chunk_by(|a, b| a.0 == b.0) {
        level_keys.clear();
        for &(_, k) in level {
            let row = lookup(&model.namespaces, k, "a namespace")?;
            // A parent is one level up, so numbered already.
            let parent = opt(&ns_map, row.parent, "a parent namespace")?;
            let name = lookup(&name_map, row.name, "a namespace name")?;
            level_keys.push((parent, name, k));
        }
        level_keys.sort_unstable();
        for &(parent, name, k) in level_keys.iter() {
            let new = match namespaces.last() {
                Some(last) if last.parent == parent && last.name == name => count(namespaces.len() - 1, "namespaces")?,
                Some(_) | None => {
                    namespaces.push(NamespaceRow { name, parent });
                    count(namespaces.len() - 1, "namespaces")?
                }
            };
            assign(&mut ns_map, k, new, "a namespace")?;
        }
    }
    let ns = |old: u32| opt(&ns_map, old, "a namespace");
    let nm = |old: u32| opt(&name_map, old, "a name");

    // Named records, enums (anonymous ones by their first constant), typedefs.
    let named_records = crate::scoped(sorted(
        &model.records, DeclKind::Record, |row| row.name, |row| Ok((ns(row.ns)?, nm(row.name)?)),
    )?);
    let enum_order = crate::scoped(sorted(&model.enums, DeclKind::Enum, |row| row.name, |row| {
        let first = if row.name == NONE && row.consts_len != 0 {
            nm(lookup(&model.consts, row.consts_start, "an enum constant")?.name)?
        } else {
            NONE
        };
        Ok((ns(row.ns)?, nm(row.name)?, first))
    })?);
    let typedef_order = crate::scoped(sorted(
        &model.typedefs, DeclKind::Typedef, |row| row.name, |row| Ok((ns(row.ns)?, nm(row.name)?)),
    )?);
    let mut enum_map = crate::scoped(Vec::<u32>::with_capacity(model.enums.len()));
    enum_map.resize(model.enums.len(), NONE);
    for (new, old) in enum_order.iter().enumerate() {
        assign(&mut enum_map, *old, count(new, "enums")?, "enums")?;
    }
    let mut typedef_map = crate::scoped(Vec::<u32>::with_capacity(model.typedefs.len()));
    typedef_map.resize(model.typedefs.len(), NONE);
    for (new, old) in typedef_order.iter().enumerate() {
        assign(&mut typedef_map, *old, count(new, "typedefs")?, "typedefs")?;
    }
    // Sort declarations with the definition first, then by place. Parameter
    // spelling breaks ties in the merge below.
    let mut fn_order = crate::scoped(Vec::with_capacity(model.fns.len()));
    for (k, row) in model.fns.iter().enumerate() {
        let key = (ns(row.ns)?, nm(row.name)?, nm(row.symbol)?);
        let place = (core::cmp::Reverse(row.body), opt(&header_map, row.header, "a header")?, row.at, row.len);
        fn_order.push((key, place, count(k, "functions")?));
    }
    if !plant.has(CanonPlant::FunctionsInBuilderOrder) {
        fn_order.sort_unstable();
    }
    let var_order = crate::scoped(sorted(
        &model.vars, DeclKind::Variable, |row| row.name, |row| Ok((ns(row.ns)?, nm(row.name)?)),
    )?);
    let macro_order = crate::scoped(sorted(&model.macros, DeclKind::Macro, |row| row.name, |row| nm(row.name))?);
    let mut unexpressed_order = crate::scoped(Vec::with_capacity(model.unexpressed.len()));
    for (k, row) in model.unexpressed.iter().enumerate() {
        let header = opt(&header_map, row.header, "a header")?;
        let key = (ns(row.ns)?, nm(row.name)?, row.kind, row.cause, header, row.at, row.len);
        unexpressed_order.push((key, count(k, "unexpressed declarations")?));
    }
    unexpressed_order.sort_unstable();
    crate::dedup(&mut unexpressed_order, |(key, _)| key);

    let mut rec_map = crate::scoped(Vec::<u32>::with_capacity(model.records.len()));
    rec_map.resize(model.records.len(), NONE);
    let mut rec_order = crate::scoped(Vec::<u32>::with_capacity(model.records.len()));
    for (new, old) in named_records.iter().enumerate() {
        assign(&mut rec_map, *old, count(new, "records")?, "records")?;
        rec_order.push(*old);
    }
    let mut type_memo = crate::scoped(Vec::<u32>::with_capacity(model.types.len()));
    type_memo.resize(model.types.len(), NONE);
    let mut c = crate::scoped(Canon {
        model,
        plant,
        type_ids: Map::with_capacity(model.types.len()),
        name_map: LinearGuard::dismiss(name_map),
        header_map: LinearGuard::dismiss(header_map),
        ns_map: LinearGuard::dismiss(ns_map),
        rec_map: LinearGuard::dismiss(rec_map),
        enum_map: LinearGuard::dismiss(enum_map),
        typedef_map: LinearGuard::dismiss(typedef_map),
        type_memo: LinearGuard::dismiss(type_memo),
        rec_order: LinearGuard::dismiss(rec_order),
        rec_walked: 0,
        types: Vec::new(),
        type_lists: Vec::new(),
    });
    // The walk that numbers types and anonymous records.
    c.drain()?;
    let mut enum_types = crate::scoped(Vec::<u32>::with_capacity(enum_order.len()));
    for old in enum_order.iter() {
        let row = lookup(&model.enums, *old, "enums")?;
        enum_types.push(match row.underlying {
            NONE => NONE,
            ty => c.ty(ty, 0)?,
        });
    }
    c.drain()?;
    let mut typedef_types = crate::scoped(Vec::<u32>::with_capacity(typedef_order.len()));
    for old in typedef_order.iter() {
        typedef_types.push(c.ty(lookup(&model.typedefs, *old, "typedefs")?.ty, 0)?);
        c.drain()?;
    }
    // One row a function: a declaration repeated (C allows any number of compatible ones) or
    // given before its definition (a `static inline` forward declaration whose body is in a
    // later header) is the one row, the definition's. Rows of one key are merged only when
    // their types, linkage, method, owner and safety attributes agree and at
    // most one has a body; anything else is two declarations, refused.
    let mut fn_kept = crate::scoped(Vec::<u32>::with_capacity(fn_order.len()));
    let mut fn_types = crate::scoped(Vec::<u32>::with_capacity(fn_order.len()));
    let mut previous = None;
    for &(key, place, old) in fn_order.iter() {
        let row = lookup(&model.fns, old, "a function")?;
        let ty = c.ty(row.ty, 0)?;
        if row.owner != NONE {
            c.record(row.owner)?;
        }
        c.drain()?;
        if let (Some(prev), Some(&prev_ty), Some((prev_key, prev_place))) = (fn_kept.last_mut(), fn_types.last(), previous) {
            if prev_key == key {
                let first = lookup(&model.fns, *prev, "a function")?;
                let agree = prev_ty == ty && first.linkage == row.linkage && first.method == row.method
                    && first.owner == row.owner && first.attrs == row.attrs;
                // Sorted definition first: a second body is a second row with `body` 1.
                if !agree || row.body == 1 {
                    return Err(ModelError::Redeclared { name: Name(row.name) });
                }
                if prev_place == place {
                    let params = |f: FnRow| rows(&model.name_lists, f.params_start, f.params_len, "parameter names");
                    let (current, prior) = (params(row)?, params(first)?);
                    let mut order = current.len().cmp(&prior.len());
                    for (&a, &b) in current.iter().zip(prior) {
                        let by_name = opt(&c.name_map, a, "a parameter")?.cmp(&opt(&c.name_map, b, "a parameter")?);
                        if !by_name.is_eq() {
                            order = by_name;
                            break;
                        }
                    }
                    if order.is_lt() {
                        *prev = old;
                    }
                }
                continue;
            }
        }
        previous = Some((key, place));
        fn_kept.push(old);
        fn_types.push(ty);
    }
    let fn_order = fn_kept;
    let mut var_types = crate::scoped(Vec::<u32>::with_capacity(var_order.len()));
    for old in var_order.iter() {
        var_types.push(c.ty(lookup(&model.vars, *old, "vars")?.ty, 0)?);
        c.drain()?;
    }
    let mut macro_types = crate::scoped(Vec::<u32>::with_capacity(macro_order.len()));
    for old in macro_order.iter() {
        macro_types.push(c.ty(lookup(&model.macros, *old, "macros")?.ty, 0)?);
        // A slot cast can be the first and only reference to an anonymous record.
        c.drain()?;
    }

    // The rows, in their new order, with every reference new.
    let hd = |old: u32| opt(&c.header_map, old, "a header");
    let mut records = crate::scoped(Vec::<RecordRow>::with_capacity(c.rec_order.len()));
    let mut fields = crate::scoped(Vec::<FieldRow>::new());
    let mut units = crate::scoped(Vec::<UnitRow>::new());
    let mut bases = crate::scoped(Vec::<BaseRow>::new());
    for old in c.rec_order.iter() {
        let mut row = lookup(&model.records, *old, "records")?;
        let fields_start = count(fields.len(), "fields")?;
        let units_start = count(units.len(), "units")?;
        let bases_start = count(bases.len(), "bases")?;
        for field in rows(&model.fields, row.fields_start, row.fields_len, "fields")? {
            let mut f = *field;
            f.name = opt(&c.name_map, f.name, "a name")?;
            f.ty = *c.type_memo.get(at(f.ty)).ok_or(ModelError::Dangling { what: "a type", index: f.ty })?;
            if f.unit != NONE {
                f.unit = f.unit.checked_sub(row.units_start)
                    .filter(|&unit| unit < row.units_len)
                    .and_then(|unit| units_start.checked_add(unit))
                    .ok_or(ModelError::Dangling { what: "a storage unit", index: f.unit })?;
            }
            fields.push(f);
        }
        units.extend_from_slice(rows(&model.units, row.units_start, row.units_len, "units")?);
        for base in rows(&model.bases, row.bases_start, row.bases_len, "bases")? {
            let record = *c.rec_map.get(at(base.record))
                .ok_or(ModelError::Dangling { what: "a base record", index: base.record })?;
            bases.push(BaseRow { record, ..*base });
        }
        row.name = opt(&c.name_map, row.name, "a name")?;
        row.ns = opt(&c.ns_map, row.ns, "a namespace")?;
        row.header = hd(row.header)?;
        row.fields_start = fields_start;
        row.units_start = units_start;
        row.bases_start = bases_start;
        records.push(row);
    }
    let mut enums = crate::scoped(Vec::<EnumRow>::with_capacity(enum_order.len()));
    let mut consts = crate::scoped(Vec::<ConstRow>::new());
    for (old, &ty) in enum_order.iter().zip(enum_types.iter()) {
        let mut row = lookup(&model.enums, *old, "enums")?;
        let start = count(consts.len(), "enum constants")?;
        for cst in rows(&model.consts, row.consts_start, row.consts_len, "enum constants")? {
            consts.push(ConstRow { name: opt(&c.name_map, cst.name, "a name")?, ..*cst });
        }
        row.name = opt(&c.name_map, row.name, "a name")?;
        row.ns = opt(&c.ns_map, row.ns, "a namespace")?;
        row.header = hd(row.header)?;
        row.underlying = ty;
        row.consts_start = start;
        enums.push(row);
    }
    let mut typedefs = crate::scoped(Vec::<TypedefRow>::with_capacity(typedef_order.len()));
    for (old, &ty) in typedef_order.iter().zip(typedef_types.iter()) {
        let row = lookup(&model.typedefs, *old, "typedefs")?;
        typedefs.push(TypedefRow {
            name: opt(&c.name_map, row.name, "a name")?,
            ns: opt(&c.ns_map, row.ns, "a namespace")?,
            ty,
            header: hd(row.header)?,
            ..row
        });
    }
    let mut fns = crate::scoped(Vec::<FnRow>::with_capacity(fn_order.len()));
    let mut name_lists = crate::scoped(Vec::<u32>::new());
    for (old, &ty) in fn_order.iter().zip(fn_types.iter()) {
        let row = lookup(&model.fns, *old, "fns")?;
        let start = count(name_lists.len(), "parameter names")?;
        for name in rows(&model.name_lists, row.params_start, row.params_len, "parameter names")? {
            name_lists.push(opt(&c.name_map, *name, "a name")?);
        }
        fns.push(FnRow {
            name: opt(&c.name_map, row.name, "a name")?,
            ns: opt(&c.ns_map, row.ns, "a namespace")?,
            symbol: opt(&c.name_map, row.symbol, "a name")?,
            ty,
            owner: opt(&c.rec_map, row.owner, "a record")?,
            params_start: start,
            header: hd(row.header)?,
            ..row
        });
    }
    let mut vars = crate::scoped(Vec::<VarRow>::with_capacity(var_order.len()));
    for (old, &ty) in var_order.iter().zip(var_types.iter()) {
        let row = lookup(&model.vars, *old, "vars")?;
        vars.push(VarRow {
            name: opt(&c.name_map, row.name, "a name")?,
            ns: opt(&c.ns_map, row.ns, "a namespace")?,
            symbol: opt(&c.name_map, row.symbol, "a name")?,
            ty,
            header: hd(row.header)?,
            ..row
        });
    }
    // A slot's table and an address's variable by their new rows.
    let mut var_map = crate::scoped(Vec::<u32>::with_capacity(model.vars.len()));
    var_map.resize(model.vars.len(), NONE);
    for (new, old) in var_order.iter().enumerate() {
        assign(&mut var_map, *old, count(new, "variables")?, "variables")?;
    }
    let mut macros = crate::scoped(Vec::<MacroRow>::with_capacity(macro_order.len()));
    let mut strings = crate::scoped(Vec::<u8>::new());
    for (old, &ty) in macro_order.iter().zip(macro_types.iter()) {
        let row = lookup(&model.macros, *old, "macros")?;
        let str_start = count(strings.len(), "string bytes")?;
        strings.extend_from_slice(rows(&model.strings, row.str_start, row.str_len, "string bytes")?);
        macros.push(MacroRow {
            name: opt(&c.name_map, row.name, "a name")?,
            ty,
            var: opt(&var_map, row.var, "a variable")?,
            str_start: if row.str_len == 0 { 0 } else { str_start },
            header: hd(row.header)?,
            ..row
        });
    }
    let mut unexpressed = crate::scoped(Vec::<UnexpressedRow>::with_capacity(unexpressed_order.len()));
    for (_, old) in unexpressed_order.iter() {
        let row = lookup(&model.unexpressed, *old, "unexpressed")?;
        unexpressed.push(UnexpressedRow {
            name: opt(&c.name_map, row.name, "a name")?,
            ns: opt(&c.ns_map, row.ns, "a namespace")?,
            header: hd(row.header)?,
            ..row
        });
    }

    let mut out = Writer::new(WriterOpts { schema: decls_schema(), alloc: crate::RecordIn(alloc), capacity: None });
    let p_name_bytes = Placed::push(&mut out, name_bytes.as_slice());
    let p_name_ends = Placed::push(&mut out, name_ends.as_slice());
    let p_headers = Placed::push(&mut out, headers.as_slice());
    let p_namespaces = Placed::push(&mut out, namespaces.as_slice());
    let p_types = Placed::push(&mut out, c.types.as_slice());
    let p_type_lists = Placed::push(&mut out, c.type_lists.as_slice());
    let p_records = Placed::push(&mut out, records.as_slice());
    let p_fields = Placed::push(&mut out, fields.as_slice());
    let p_units = Placed::push(&mut out, units.as_slice());
    let p_bases = Placed::push(&mut out, bases.as_slice());
    let p_enums = Placed::push(&mut out, enums.as_slice());
    let p_consts = Placed::push(&mut out, consts.as_slice());
    let p_fns = Placed::push(&mut out, fns.as_slice());
    let p_name_lists = Placed::push(&mut out, name_lists.as_slice());
    let p_vars = Placed::push(&mut out, vars.as_slice());
    let p_typedefs = Placed::push(&mut out, typedefs.as_slice());
    let p_macros = Placed::push(&mut out, macros.as_slice());
    let p_strings = Placed::push(&mut out, strings.as_slice());
    let p_unexpressed = Placed::push(&mut out, unexpressed.as_slice());
    let root_at = out.next::<DeclsRoot>();
    let oversized = too_large("declaration record");
    use core::mem::offset_of;
    let root = DeclsRoot {
        name_bytes: column(p_name_bytes, root_at, offset_of!(DeclsRoot, name_bytes)).ok_or(oversized)?,
        name_ends: column(p_name_ends, root_at, offset_of!(DeclsRoot, name_ends)).ok_or(oversized)?,
        headers: column(p_headers, root_at, offset_of!(DeclsRoot, headers)).ok_or(oversized)?,
        namespaces: column(p_namespaces, root_at, offset_of!(DeclsRoot, namespaces)).ok_or(oversized)?,
        types: column(p_types, root_at, offset_of!(DeclsRoot, types)).ok_or(oversized)?,
        type_lists: column(p_type_lists, root_at, offset_of!(DeclsRoot, type_lists)).ok_or(oversized)?,
        records: column(p_records, root_at, offset_of!(DeclsRoot, records)).ok_or(oversized)?,
        fields: column(p_fields, root_at, offset_of!(DeclsRoot, fields)).ok_or(oversized)?,
        units: column(p_units, root_at, offset_of!(DeclsRoot, units)).ok_or(oversized)?,
        bases: column(p_bases, root_at, offset_of!(DeclsRoot, bases)).ok_or(oversized)?,
        enums: column(p_enums, root_at, offset_of!(DeclsRoot, enums)).ok_or(oversized)?,
        consts: column(p_consts, root_at, offset_of!(DeclsRoot, consts)).ok_or(oversized)?,
        fns: column(p_fns, root_at, offset_of!(DeclsRoot, fns)).ok_or(oversized)?,
        name_lists: column(p_name_lists, root_at, offset_of!(DeclsRoot, name_lists)).ok_or(oversized)?,
        vars: column(p_vars, root_at, offset_of!(DeclsRoot, vars)).ok_or(oversized)?,
        typedefs: column(p_typedefs, root_at, offset_of!(DeclsRoot, typedefs)).ok_or(oversized)?,
        macros: column(p_macros, root_at, offset_of!(DeclsRoot, macros)).ok_or(oversized)?,
        strings: column(p_strings, root_at, offset_of!(DeclsRoot, strings)).ok_or(oversized)?,
        unexpressed: column(p_unexpressed, root_at, offset_of!(DeclsRoot, unexpressed)).ok_or(oversized)?,
        abi: model.abi,
    };
    let root = out.push(&root);
    Ok(out.finish(root))
}
