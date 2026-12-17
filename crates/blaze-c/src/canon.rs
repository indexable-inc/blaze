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

use blaze_format_core::{Part, Placed, Record, SchemaHash, Slice, Writer, WriterOpts, schema_of};
use blaze_hash::{FixedState, Map, MapOpts};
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

blaze_format_core::record! {
    /// The declaration record's root: every column (see [`crate::model`] for each row).
    #[derive(Clone, Copy, Debug)]
    pub struct DeclsRoot: 1 {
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
}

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

struct Canon<'m, 'd, 'a, P> {
    model: &'m DeclsBuilder<'d>,
    plant: P,
    name_map: Vec<u32>,
    header_map: Vec<u32>,
    ns_map: Vec<u32>,
    rec_map: Vec<u32>,
    enum_map: Vec<u32>,
    typedef_map: Vec<u32>,
    type_memo: Vec<u32>,
    type_ids: Map<TypeKey, u32, FixedState, Alloc<'a>>,
    /// Old record ids in their new order; the named ones first.
    rec_order: Vec<u32>,
    rec_walked: usize,
    types: Vec<TypeRow>,
    type_lists: Vec<u32>,
}

impl<'a, P> DropWith<Alloc<'a>> for Canon<'_, '_, '_, P> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name_map.drop_with(alloc);
        self.header_map.drop_with(alloc);
        self.ns_map.drop_with(alloc);
        self.rec_map.drop_with(alloc);
        self.enum_map.drop_with(alloc);
        self.typedef_map.drop_with(alloc);
        self.type_memo.drop_with(alloc);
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

/// `NONE` stays `NONE`. The builder validates each nonempty reference at insertion,
/// and each map is sized to its entire corresponding builder column.
fn opt(map: &[u32], old: u32) -> u32 {
    match old {
        NONE => NONE,
        old => map[at(old)],
    }
}

impl<'m, 'd, 'a, P: Planted<CanonPlant>> Canon<'m, 'd, 'a, P> {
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

/// `items` (old indices `0..len`) sorted by `key`, refused where two keys are equal: the
/// declarations a canonical order must tell apart.
fn sorted<K: Ord>(
    len: usize,
    key: impl Fn(usize) -> K,
    duplicate: impl Fn(usize) -> ModelError,
) -> Result<Vec<u32>, ModelError> using alloc: Alloc<'_> {
    let mut order = crate::scoped(Vec::<u32>::with_capacity(len));
    for k in 0..len {
        order.push(count(k, "declarations")?);
    }
    order.sort_unstable_by(|x, y| key(at(*x)).cmp(&key(at(*y))));
    for pair in order.windows(2) {
        if key(at(pair[0])) == key(at(pair[1])) {
            return Err(duplicate(at(pair[1])));
        }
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
        name_map[at(*old)] = count(name_ends.len() - 1, "names")?;
    }

    // Headers: sorted by digest and root, each once.
    let mut header_order = crate::scoped(Vec::<u32>::new());
    for k in 0..model.headers.len() {
        header_order.push(count(k, "headers")?);
    }
    header_order.sort_unstable_by_key(|h| model.headers[at(*h)]);
    let mut header_map = crate::scoped(Vec::<u32>::with_capacity(model.headers.len()));
    header_map.resize(model.headers.len(), NONE);
    let mut headers = crate::scoped(Vec::<HeaderRow>::new());
    for old in header_order.iter() {
        let row = model.headers[at(*old)];
        if headers.last() != Some(&row) {
            headers.push(row);
        }
        header_map[at(*old)] = count(headers.len() - 1, "headers")?;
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
    let mut by_depth = crate::scoped(Vec::<u32>::new());
    for k in 0..ns_len {
        by_depth.push(count(k, "namespaces")?);
    }
    by_depth.sort_unstable_by_key(|k| depth[at(*k)]);
    for level in by_depth.as_mut_slice().chunk_by_mut(|a, b| depth[at(*a)] == depth[at(*b)]) {
        {
            let (parents, names) = (&ns_map, &name_map);
            level.sort_unstable_by_key(|k| {
                let row = model.namespaces[at(*k)];
                (opt(parents, row.parent), names[at(row.name)])
            });
        }
        for k in level.iter() {
            // A parent is one level up, so numbered already.
            let row = model.namespaces[at(*k)];
            let (parent, name) = (opt(&ns_map, row.parent), name_map[at(row.name)]);
            let new = match namespaces.last() {
                Some(last) if last.parent == parent && last.name == name => count(namespaces.len() - 1, "namespaces")?,
                Some(_) | None => {
                    namespaces.push(NamespaceRow { name, parent });
                    count(namespaces.len() - 1, "namespaces")?
                }
            };
            ns_map[at(*k)] = new;
        }
    }
    let ns = |old: u32| opt(&ns_map, old);
    let nm = |old: u32| opt(&name_map, old);

    // Named records, enums (anonymous ones by their first constant), typedefs.
    let named_records = {
        let mut named = crate::scoped(Vec::<u32>::new());
        for (k, row) in model.records.iter().enumerate() {
            if row.name != NONE {
                named.push(count(k, "records")?);
            }
        }
        let key = |k: u32| {
            let row = model.records[at(k)];
            (ns(row.ns), nm(row.name))
        };
        named.sort_unstable_by_key(|k| key(*k));
        for pair in named.windows(2) {
            if key(pair[0]) == key(pair[1]) {
                return Err(ModelError::Duplicate { kind: DeclKind::Record, name: Name(model.records[at(pair[1])].name) });
            }
        }
        named
    };
    let enum_key = |k: usize| {
        let row = model.enums[k];
        let first = if row.name == NONE && row.consts_len != 0 {
            nm(model.consts[at(row.consts_start)].name)
        } else {
            NONE
        };
        (ns(row.ns), nm(row.name), first)
    };
    let enum_order = crate::scoped(sorted(model.enums.len(), enum_key, |k| ModelError::Duplicate {
        kind: DeclKind::Enum,
        name: Name(model.enums[k].name),
    })?);
    let typedef_key = |k: usize| {
        let row = model.typedefs[k];
        (ns(row.ns), nm(row.name))
    };
    let typedef_order = crate::scoped(sorted(model.typedefs.len(), typedef_key, |k| ModelError::Duplicate {
        kind: DeclKind::Typedef,
        name: Name(model.typedefs[k].name),
    })?);
    let mut enum_map = crate::scoped(Vec::<u32>::with_capacity(model.enums.len()));
    enum_map.resize(model.enums.len(), NONE);
    for (new, old) in enum_order.iter().enumerate() {
        enum_map[at(*old)] = count(new, "enums")?;
    }
    let mut typedef_map = crate::scoped(Vec::<u32>::with_capacity(model.typedefs.len()));
    typedef_map.resize(model.typedefs.len(), NONE);
    for (new, old) in typedef_order.iter().enumerate() {
        typedef_map[at(*old)] = count(new, "typedefs")?;
    }
    let fn_key = |k: usize| {
        let row = model.fns[k];
        (ns(row.ns), nm(row.name), nm(row.symbol))
    };
    // Rows of one function (one key) are its declarations and at most one definition: sorted
    // with the definition first, then by place. Break ties by parameter spelling, since
    // compatible declarations can name the same parameter differently.
    let fn_place = |headers: &[u32], row: FnRow| {
        (core::cmp::Reverse(row.body), opt(headers, row.header), row.at, row.len)
    };
    let fn_order = {
        let mut order = crate::scoped(Vec::<u32>::new());
        for k in 0..model.fns.len() {
            order.push(count(k, "functions")?);
        }
        if !plant.has(CanonPlant::FunctionsInBuilderOrder) {
            order.sort_unstable_by_key(|k| (fn_key(at(*k)), fn_place(&header_map, model.fns[at(*k)])));
        }
        order
    };
    // Each row's key, by its builder row, for the merge below (the name maps move into the walk).
    let mut fn_keys = crate::scoped(Vec::<(u32, u32, u32)>::with_capacity(model.fns.len()));
    for k in 0..model.fns.len() {
        fn_keys.push(fn_key(k));
    }
    let var_order = crate::scoped(sorted(
        model.vars.len(),
        |k| (ns(model.vars[k].ns), nm(model.vars[k].name)),
        |k| ModelError::Duplicate { kind: DeclKind::Variable, name: Name(model.vars[k].name) },
    )?);
    let macro_order = crate::scoped(sorted(
        model.macros.len(),
        |k| nm(model.macros[k].name),
        |k| ModelError::Duplicate { kind: DeclKind::Macro, name: Name(model.macros[k].name) },
    )?);
    let unexpressed_key = |k: usize| {
        let row = model.unexpressed[k];
        (ns(row.ns), nm(row.name), row.kind, row.cause, opt(&header_map, row.header), row.at, row.len)
    };
    let mut unexpressed_order = crate::scoped(Vec::<u32>::new());
    for k in 0..model.unexpressed.len() {
        unexpressed_order.push(count(k, "unexpressed declarations")?);
    }
    unexpressed_order.sort_unstable_by_key(|k| unexpressed_key(at(*k)));
    crate::dedup(&mut unexpressed_order, |k| unexpressed_key(at(k)));

    let mut rec_map = crate::scoped(Vec::<u32>::with_capacity(model.records.len()));
    rec_map.resize(model.records.len(), NONE);
    let mut rec_order = crate::scoped(Vec::<u32>::with_capacity(model.records.len()));
    for (new, old) in named_records.iter().enumerate() {
        rec_map[at(*old)] = count(new, "records")?;
        rec_order.push(*old);
    }
    let mut type_memo = crate::scoped(Vec::<u32>::with_capacity(model.types.len()));
    type_memo.resize(model.types.len(), NONE);
    let mut c = crate::scoped(Canon {
        model,
        plant,
        type_ids: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(model.types.len()) }),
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
        let row = model.enums[at(*old)];
        enum_types.push(match row.underlying {
            NONE => NONE,
            ty => c.ty(ty, 0)?,
        });
    }
    c.drain()?;
    let mut typedef_types = crate::scoped(Vec::<u32>::with_capacity(typedef_order.len()));
    for old in typedef_order.iter() {
        typedef_types.push(c.ty(model.typedefs[at(*old)].ty, 0)?);
        c.drain()?;
    }
    // One row a function: a declaration repeated (C allows any number of compatible ones) or
    // given before its definition (a `static inline` forward declaration whose body is in a
    // later header) is the one row, the definition's. Rows of one key are merged only when
    // their types, linkage, method, owner and safety attributes agree and at
    // most one has a body; anything else is two declarations, refused.
    let mut fn_kept = crate::scoped(Vec::<u32>::with_capacity(fn_order.len()));
    let mut fn_types = crate::scoped(Vec::<u32>::with_capacity(fn_order.len()));
    for old in fn_order.iter() {
        let row = model.fns[at(*old)];
        let ty = c.ty(row.ty, 0)?;
        if row.owner != NONE {
            c.record(row.owner)?;
        }
        c.drain()?;
        if let (Some(prev), Some(&prev_ty)) = (fn_kept.last_mut(), fn_types.last()) {
            if fn_keys[at(*prev)] == fn_keys[at(*old)] {
                let first = model.fns[at(*prev)];
                let agree = prev_ty == ty && first.linkage == row.linkage && first.method == row.method
                    && first.owner == row.owner && first.attrs == row.attrs;
                // Sorted definition first: a second body is a second row with `body` 1.
                if !agree || row.body == 1 {
                    return Err(ModelError::Redeclared { name: Name(row.name) });
                }
                if fn_place(&c.header_map, first) == fn_place(&c.header_map, row) {
                    let params = |f: FnRow| rows(&model.name_lists, f.params_start, f.params_len, "parameter names");
                    let name = |n: &u32| opt(&c.name_map, *n);
                    if params(row)?.iter().map(name).cmp(params(first)?.iter().map(name)).is_lt() {
                        *prev = *old;
                    }
                }
                continue;
            }
        }
        fn_kept.push(*old);
        fn_types.push(ty);
    }
    let fn_order = fn_kept;
    let mut var_types = crate::scoped(Vec::<u32>::with_capacity(var_order.len()));
    for old in var_order.iter() {
        var_types.push(c.ty(model.vars[at(*old)].ty, 0)?);
        c.drain()?;
    }
    let mut macro_types = crate::scoped(Vec::<u32>::with_capacity(macro_order.len()));
    for old in macro_order.iter() {
        macro_types.push(c.ty(model.macros[at(*old)].ty, 0)?);
        // A slot cast can be the first and only reference to an anonymous record.
        c.drain()?;
    }

    // The rows, in their new order, with every reference new.
    let hd = |old: u32| opt(&c.header_map, old);
    let mut records = crate::scoped(Vec::<RecordRow>::with_capacity(c.rec_order.len()));
    let mut fields = crate::scoped(Vec::<FieldRow>::new());
    let mut units = crate::scoped(Vec::<UnitRow>::new());
    let mut bases = crate::scoped(Vec::<BaseRow>::new());
    for old in c.rec_order.iter() {
        let mut row = model.records[at(*old)];
        let fields_start = count(fields.len(), "fields")?;
        let units_start = count(units.len(), "units")?;
        let bases_start = count(bases.len(), "bases")?;
        for field in rows(&model.fields, row.fields_start, row.fields_len, "fields")? {
            let mut f = *field;
            f.name = opt(&c.name_map, f.name);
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
        row.name = opt(&c.name_map, row.name);
        row.ns = opt(&c.ns_map, row.ns);
        row.header = hd(row.header);
        row.fields_start = fields_start;
        row.units_start = units_start;
        row.bases_start = bases_start;
        records.push(row);
    }
    let mut enums = crate::scoped(Vec::<EnumRow>::with_capacity(enum_order.len()));
    let mut consts = crate::scoped(Vec::<ConstRow>::new());
    for (k, old) in enum_order.iter().enumerate() {
        let mut row = model.enums[at(*old)];
        let start = count(consts.len(), "enum constants")?;
        for cst in rows(&model.consts, row.consts_start, row.consts_len, "enum constants")? {
            consts.push(ConstRow { name: opt(&c.name_map, cst.name), ..*cst });
        }
        row.name = opt(&c.name_map, row.name);
        row.ns = opt(&c.ns_map, row.ns);
        row.header = hd(row.header);
        row.underlying = enum_types[k];
        row.consts_start = start;
        enums.push(row);
    }
    let mut typedefs = crate::scoped(Vec::<TypedefRow>::with_capacity(typedef_order.len()));
    for (k, old) in typedef_order.iter().enumerate() {
        let row = model.typedefs[at(*old)];
        typedefs.push(TypedefRow {
            name: opt(&c.name_map, row.name),
            ns: opt(&c.ns_map, row.ns),
            ty: typedef_types[k],
            header: hd(row.header),
            ..row
        });
    }
    let mut fns = crate::scoped(Vec::<FnRow>::with_capacity(fn_order.len()));
    let mut name_lists = crate::scoped(Vec::<u32>::new());
    for (k, old) in fn_order.iter().enumerate() {
        let row = model.fns[at(*old)];
        let start = count(name_lists.len(), "parameter names")?;
        for name in rows(&model.name_lists, row.params_start, row.params_len, "parameter names")? {
            name_lists.push(opt(&c.name_map, *name));
        }
        fns.push(FnRow {
            name: opt(&c.name_map, row.name),
            ns: opt(&c.ns_map, row.ns),
            symbol: opt(&c.name_map, row.symbol),
            ty: fn_types[k],
            owner: opt(&c.rec_map, row.owner),
            params_start: start,
            header: hd(row.header),
            ..row
        });
    }
    let mut vars = crate::scoped(Vec::<VarRow>::with_capacity(var_order.len()));
    for (k, old) in var_order.iter().enumerate() {
        let row = model.vars[at(*old)];
        vars.push(VarRow {
            name: opt(&c.name_map, row.name),
            ns: opt(&c.ns_map, row.ns),
            symbol: opt(&c.name_map, row.symbol),
            ty: var_types[k],
            header: hd(row.header),
            ..row
        });
    }
    // A slot's table and an address's variable by their new rows.
    let mut var_map = crate::scoped(Vec::<u32>::with_capacity(model.vars.len()));
    var_map.resize(model.vars.len(), NONE);
    for (new, old) in var_order.iter().enumerate() {
        var_map[at(*old)] = count(new, "variables")?;
    }
    let mut macros = crate::scoped(Vec::<MacroRow>::with_capacity(macro_order.len()));
    let mut strings = crate::scoped(Vec::<u8>::new());
    for (k, old) in macro_order.iter().enumerate() {
        let row = model.macros[at(*old)];
        let str_start = count(strings.len(), "string bytes")?;
        strings.extend_from_slice(rows(&model.strings, row.str_start, row.str_len, "string bytes")?);
        macros.push(MacroRow {
            name: opt(&c.name_map, row.name),
            ty: macro_types[k],
            var: opt(&var_map, row.var),
            str_start: if row.str_len == 0 { 0 } else { str_start },
            header: hd(row.header),
            ..row
        });
    }
    let mut unexpressed = crate::scoped(Vec::<UnexpressedRow>::with_capacity(unexpressed_order.len()));
    for old in unexpressed_order.iter() {
        let row = model.unexpressed[at(*old)];
        unexpressed.push(UnexpressedRow {
            name: opt(&c.name_map, row.name),
            ns: opt(&c.ns_map, row.ns),
            header: hd(row.header),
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
