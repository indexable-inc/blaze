//! Nominal AIR definitions shared by checked-body lowering, layout and schema hashing.
//! A store borrows one portable type universe. Descriptors can be discarded after
//! registration. Use the same allocation grant for registration and teardown.

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};
use blaze_typeck::{
    Adt, AdtKind, BlazeEdition, CtorKind, Field, ItemKey, List, Name, PTy, PTys, UintTy, Variant,
    comptime_types::{ComptimeTypeError, ComptimeTypeResolver, ResolvedComptimeType, comptime_args_digest as args_digest},
    typed_body::comptime_type::{
        ComptimeTypeDef, ComptimeTypeKey, ComptimeTypeTable, SynthRepr, SynthTypeError,
        SynthTypeId, SynthVariantFields,
    },
};

use crate::layout::{IntRepr, ReprAttrs};

mod facts;
pub use facts::{ComptimeAdts, ComptimeLayoutFacts, ComptimeSchemaFacts};

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Synth(SynthTypeError),
    Resolver(ComptimeTypeError),
    MissingFieldType(ContentId),
    Collision(ItemKey),
    WrongArena,
    NotNominal,
    ColumnOverflow,
    Alloc(AllocFailure),
}

impl From<SynthTypeError> for Error {
    fn from(e: SynthTypeError) -> Self { Self::Synth(e) }
}

impl From<AllocFailure> for Error {
    fn from(e: AllocFailure) -> Self { Self::Alloc(e) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Registered {
    pub item: ItemKey,
    pub id: SynthTypeId,
    pub digest: ContentId,
    pub cache_hit: bool,
}

#[blaze::linear]
struct Entry {
    digest: ContentId,
    repr: ReprAttrs,
    kind: AdtKind,
    variants: Vec<Variant>,
    fields: Vec<Field>,
    discriminants: Vec<i128>,
}

impl DropWith<Alloc<'_>> for Entry {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.variants.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.discriminants.drop_with(alloc);
    }
}

impl Entry {
    fn keys(&self, item: ItemKey, alias: Option<ItemKey>, row: usize)
        -> impl Iterator<Item = (ItemKey, Option<usize>)> + '_
    {
        let variants = if self.kind == AdtKind::Enum { self.variants.as_slice() } else { &[] };
        core::iter::once(item).chain(alias).map(move |key| (key, Some(row)))
            .chain(variants.iter().map(|v| (v.key, None)))
    }

    fn variant(
        &mut self,
        key: ItemKey,
        name: Name,
        payload: SynthVariantFields<'_>,
        resolve: &mut impl FnMut(ContentId) -> Option<PTy>,
    ) -> Result<(), Error> using alloc: Alloc<'_> {
        let start = column(self.fields.len())?;
        let mut field = |name, id| -> Result<(), Error> {
            let ty = resolve(id).ok_or(Error::MissingFieldType(id))?;
            self.fields.try_push(Field { name, ty }).map_err(|r| Error::Alloc(r.why))
        };
        let (ctor, count) = match payload {
            SynthVariantFields::Unit => (CtorKind::Unit, 0),
            SynthVariantFields::Tuple(ts) => {
                for (i, &ty) in ts.iter().enumerate() {
                    field(Name::of_index(column(i)?), ty)?;
                }
                (CtorKind::Tuple, ts.len())
            }
            SynthVariantFields::Struct(fs) => {
                for f in fs {
                    field(Name::of(f.name), f.ty)?;
                }
                (CtorKind::Braces, fs.len())
            }
        };
        let fields = List { start, len: column(count)? };
        self.variants.try_push(Variant { key, name, ctor, is_cold: false, fields })
            .map_err(|r| Error::Alloc(r.why))
    }
}

fn column(n: usize) -> Result<u32, Error> {
    u32::try_from(n).map_err(|_| Error::ColumnOverflow)
}

// AIR validates the combination of kind and repr before this translation.
fn attrs(repr: SynthRepr) -> ReprAttrs {
    let mut a = ReprAttrs::RUST;
    match repr {
        SynthRepr::Rust => {}
        SynthRepr::C => a.c = true,
        SynthRepr::Packed => a.packed = Some(0),
        SynthRepr::Wire => a.wire_version = Some(1),
        SynthRepr::U8 => a.int = Some(IntRepr::Unsigned(UintTy::U8)),
        SynthRepr::U16 => a.int = Some(IntRepr::Unsigned(UintTy::U16)),
        SynthRepr::U32 => a.int = Some(IntRepr::Unsigned(UintTy::U32)),
    }
    a
}

/// The identity table memoizes validation independently of materialization.
/// A failed field lookup or allocation never publishes a partial ADT and
/// retrying it still reports a miss until all rows are available.
#[blaze::linear]
pub struct ComptimeTypes<'w> {
    types: PTys<'w>,
    occupied: &'w dyn Fn(ItemKey) -> bool,
    nominal: ComptimeTypeTable,
    // Variant keys reserve their names without identifying a standalone ADT.
    index: BTreeMap<ItemKey, Option<usize>>,
    entries: Vec<Entry>,
}

impl DropWith<Alloc<'_>> for ComptimeTypes<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nominal.drop_with(alloc);
        self.index.drop_with(alloc);
        self.entries.drop_with_alloc_elems(alloc);
    }
}

impl<'w> ComptimeTypes<'w> {
    /// `occupied` must cover the user world's item keys. No prefix of a
    /// truncated content hash is intrinsically reserved for synthetic items.
    pub fn new(types: PTys<'w>, occupied: &'w dyn Fn(ItemKey) -> bool) -> Self {
        Self {
            types, occupied, nominal: ComptimeTypeTable::new(),
            index: BTreeMap::new(), entries: Vec::new(),
        }
    }

    fn get(&self, key: ItemKey) -> Option<&Entry> {
        let row = self.index.get(&key).copied().flatten()?;
        self.entries.as_slice().get(row)
    }

    pub fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        let entry = self.get(key)?;
        Some(Adt {
            kind: entry.kind, generics: 0, types: self.types,
            variants: entry.variants.as_slice(), fields: entry.fields.as_slice(),
        })
    }

    fn claim(&mut self, key: ItemKey, row: Option<usize>) -> Result<(), Error> using alloc: Alloc<'_> {
        if crate::synthetic_item::is_synthetic_item_key(key)
            || (self.occupied)(key) || self.index.contains_key(&key)
        {
            return Err(Error::Collision(key));
        }
        self.index.try_insert(key, row).map(|_| ()).map_err(|r| Error::Alloc(r.why))
    }

    /// Publish an evaluator descriptor through type checking and build. The
    /// resolver owns its own dense ids, so never copy those between tables.
    pub fn intern_from_resolver(
        &mut self,
        resolver: &mut ComptimeTypeResolver,
        edition: Option<BlazeEdition>,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
        resolve: impl FnMut(ContentId) -> Option<PTy>,
    ) -> Result<Registered, Error> using alloc: Alloc<'_> {
        let edition = edition.ok_or(Error::Resolver(ComptimeTypeError::RequiresBlazeEdition))?;
        resolver.register_comptime_type(key, def, edition.rust(), edition.default_extensions())
            .map_err(Error::Resolver)?;
        self.intern(key, def, resolve)
    }

    /// Bind an already checked arena item to its AIR identity. Typeck retains
    /// only digests, so take the borrowed evaluator descriptor while it is
    /// still available. Its full digest must agree with typeck's arena walk.
    pub fn intern_resolved(
        &mut self,
        resolver: &mut ComptimeTypeResolver,
        edition: Option<BlazeEdition>,
        result: &ResolvedComptimeType,
        comptime_args_digest: [u8; 32],
        def: ComptimeTypeDef<'_>,
        resolve: impl FnMut(ContentId) -> Option<PTy>,
    ) -> Result<Registered, Error> using alloc: Alloc<'_> {
        let blaze = edition.ok_or(Error::Resolver(ComptimeTypeError::RequiresBlazeEdition))?;
        let (ty, item, function) = match result {
            ResolvedComptimeType::Struct(s) => {
                let entry = resolver.arena.get_synthesized_by_ty(s.ty)
                    .filter(|e| e.key == s.struct_key && ItemKey(e.key.type_id_u128()) == s.item_key)
                    .ok_or(Error::WrongArena)?;
                (s.ty, s.item_key, entry.comptime_fn_key)
            }
            ResolvedComptimeType::KeyOfEnum(e) => {
                let entry = resolver.arena.get_synthesized_enum_by_ty(e.ty)
                    .filter(|v| v.key == e.enum_key && ItemKey(v.key.type_id_u128()) == e.item_key)
                    .ok_or(Error::WrongArena)?;
                // Different source structs can produce identical KeyOf variants.
                let source = entry.source_struct.and_then(|ty| resolver.arena.key_of(ty))
                    .ok_or(Error::WrongArena)?;
                if args_digest(source, &[]) != comptime_args_digest {
                    return Err(Error::WrongArena);
                }
                (e.ty, e.item_key, entry.comptime_fn_key)
            }
            ResolvedComptimeType::FieldType(_) => return Err(Error::NotNominal),
        };
        let key = ComptimeTypeKey { def_id: ContentId(function.0), comptime_args_digest };
        // Typeck records the call before returning a resolved item. Lowering
        // an unknown key would publish this item under unrelated arguments.
        if resolver.nominal_types().lookup(key).is_none() {
            return Err(Error::WrongArena);
        }
        resolver.lower_comptime_type(ty, comptime_args_digest, blaze.rust(), blaze.default_extensions())
            .map_err(Error::Resolver)?;
        resolver.register_comptime_type(key, def, blaze.rust(), blaze.default_extensions())
            .map_err(Error::Resolver)?;
        self.materialize(key, def, Some(item), resolve)
    }

    /// Register an evaluator descriptor. The resolver must return
    /// indices into the portable table supplied to `new`.
    pub fn intern(
        &mut self,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
        resolve: impl FnMut(ContentId) -> Option<PTy>,
    ) -> Result<Registered, Error> using alloc: Alloc<'_> {
        self.materialize(key, def, None, resolve)
    }

    fn materialize(
        &mut self,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
        checked: Option<ItemKey>,
        mut resolve: impl FnMut(ContentId) -> Option<PTy>,
    ) -> Result<Registered, Error> using alloc: Alloc<'_> {
        let (id, _) = self.nominal.intern(key, def)?;
        let digest = self.nominal.digest(id).ok_or(SynthTypeError::MissingDigest { id })?;
        // AIR hashes the function, arguments and definition in its own domain.
        let item = ItemKey(digest.fingerprint().0);
        let alias = checked.filter(|&key| key != item);
        if let Some(&Some(row)) = self.index.get(&item) {
            if self.entries.as_slice().get(row).map(|e| e.digest) != Some(digest) {
                return Err(Error::Collision(item));
            }
            if let Some(key) = alias {
                if self.index.get(&key) != Some(&Some(row)) {
                    self.claim(key, Some(row))?;
                }
            }
            return Ok(Registered { item, id, digest, cache_hit: true });
        }
        let (kind, repr) = match def {
            ComptimeTypeDef::Struct(s) => (AdtKind::Struct, s.repr),
            ComptimeTypeDef::Enum(e) => (AdtKind::Enum, e.repr),
        };
        let mut entry = LinearGuard::new(Entry {
            kind, digest, repr: attrs(repr),
            variants: Vec::new(), fields: Vec::new(), discriminants: Vec::new(),
        }, |e| e.drop_with(alloc));
        let mut field_type = |id| resolve(id).filter(|&t| self.types.get(t).is_some());
        match def {
            ComptimeTypeDef::Struct(s) => {
                entry.variant(item, Name::of("Self"), SynthVariantFields::Struct(s.fields), &mut field_type)?;
            }
            ComptimeTypeDef::Enum(e) => {
                for v in e.variants {
                    let mut h = Hasher::new("blaze-build comptime variant v1");
                    h.id(&digest).part(v.name.as_bytes());
                    let key = ItemKey(h.finish().fingerprint().0);
                    entry.variant(key, Name::of(v.name), v.fields, &mut field_type)?;
                    entry.discriminants.try_push(v.discriminant).map_err(|r| r.why)?;
                }
            }
        }
        let row = self.entries.len();
        // Publish the complete set of keys or roll back just this insertion.
        for (n, (key, target)) in entry.keys(item, alias, row).enumerate() {
            if let Err(error) = self.claim(key, target) {
                for (prior, _) in entry.keys(item, alias, row).take(n) {
                    self.index.remove(&prior);
                }
                return Err(error);
            }
        }
        if let Err(refused) = self.entries.try_push(LinearGuard::dismiss(entry)) {
            for (prior, _) in refused.value.keys(item, alias, row) {
                self.index.remove(&prior);
            }
            refused.value.drop_with(alloc);
            return Err(Error::Alloc(refused.why));
        }
        Ok(Registered { item, id, digest, cache_hit: false })
    }
}
