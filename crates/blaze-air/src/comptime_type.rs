//! Nominal types produced by comptime functions. Descriptors borrow evaluator
//! storage. The table retains only stable identities, never evaluator handles.

use blaze_ids::{ContentId, Hasher};
use blaze_own::blaze_int::{idx, len32};
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith};

/// The defining function and its ordered, canonical argument encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ComptimeTypeKey {
    pub def_id: ContentId,
    pub comptime_args_digest: [u8; 32],
}

/// Dense, table-local handle. Use the content digest across sessions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SynthTypeId(pub u32);

impl SynthTypeId {
    pub const fn index(self) -> usize {
        idx(self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthVisibility {
    Private,
    Pub,
    PubCrate,
    PubSuper,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SynthRepr {
    Rust,
    C,
    Packed,
    Wire,
    U8,
    U16,
    U32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthField<'a> {
    pub name: &'a str,
    pub ty: ContentId,
    pub visibility: SynthVisibility,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SynthVariantFields<'a> {
    Unit,
    Tuple(&'a [ContentId]),
    Struct(&'a [SynthField<'a>]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthVariant<'a> {
    pub name: &'a str,
    /// The evaluator resolves implicit discriminants before lowering.
    pub discriminant: i128,
    pub fields: SynthVariantFields<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthStructDef<'a> {
    pub repr: SynthRepr,
    pub fields: &'a [SynthField<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SynthEnumDef<'a> {
    pub repr: SynthRepr,
    pub variants: &'a [SynthVariant<'a>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComptimeTypeDef<'a> {
    Struct(SynthStructDef<'a>),
    Enum(SynthEnumDef<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SynthTypeError {
    EmptyName { variant: Option<usize>, field: Option<usize> },
    DuplicateField { variant: Option<usize>, first: usize, second: usize },
    DuplicateVariant { first: usize, second: usize },
    DuplicateDiscriminant { first: usize, second: usize, discriminant: i128 },
    DiscriminantOutOfRange { variant: usize, discriminant: i128, max: i128 },
    InvalidRepr { is_enum: bool, repr: SynthRepr },
    LimitExceeded { what: &'static str, count: usize, max: usize },
    AllocFailed { what: &'static str, layout: core::alloc::Layout },
    CapacityOverflow { what: &'static str, len: usize, additional: usize },
    ConflictingDefinition { id: SynthTypeId, previous: ContentId, incoming: ContentId },
    MissingDigest { id: SynthTypeId },
}

impl From<AllocFailure> for SynthTypeError {
    fn from(error: AllocFailure) -> Self {
        match error {
            AllocFailure::Refused { what, layout } => Self::AllocFailed { what, layout },
            AllocFailure::CapacityOverflow { what, len, additional } => {
                Self::CapacityOverflow { what, len, additional }
            }
        }
    }
}

// Match the comptime arena's per-list bound. This bounds the allocation-free
// duplicate scans and allows a fixed-width count in every canonical list.
fn list(h: &mut Hasher, what: &'static str, count: usize) -> Result<(), SynthTypeError> {
    const MAX: usize = 1024;
    match u16::try_from(count) {
        Ok(n) if count <= MAX => {
            h.update(&n.to_le_bytes());
            Ok(())
        }
        Ok(_) | Err(_) => Err(SynthTypeError::LimitExceeded { what, count, max: MAX }),
    }
}

fn fields(
    h: &mut Hasher,
    rows: &[SynthField<'_>],
    variant: Option<usize>,
) -> Result<(), SynthTypeError> {
    list(h, "fields", rows.len())?;
    for (second, field) in rows.iter().enumerate() {
        if field.name.is_empty() {
            return Err(SynthTypeError::EmptyName { variant, field: Some(second) });
        }
        if let Some(first) = rows.iter().take(second).position(|f| f.name == field.name) {
            return Err(SynthTypeError::DuplicateField { variant, first, second });
        }
        let visibility = match field.visibility {
            SynthVisibility::Private => 0,
            SynthVisibility::Pub => 1,
            SynthVisibility::PubCrate => 2,
            SynthVisibility::PubSuper => 3,
        };
        h.part(field.name.as_bytes()).id(&field.ty).update(&[visibility]);
    }
    Ok(())
}

impl ComptimeTypeDef<'_> {
    /// Validate and hash in declaration order. Sorting by name would conflate
    /// different layouts. Names are length-prefixed and payload forms tagged.
    #[blaze::pure]
    pub fn canonicalize(self, key: ComptimeTypeKey) -> Result<ContentId, SynthTypeError> {
        use SynthRepr::{C, Packed, Rust, U8, U16, U32, Wire};
        let mut h = Hasher::new("blaze AIR comptime nominal type v1");
        h.id(&key.def_id).update(&key.comptime_args_digest);
        match self {
            Self::Struct(def) => {
                let repr = match def.repr {
                    Rust => 0,
                    C => 1,
                    Packed => 2,
                    Wire => 3,
                    U8 | U16 | U32 => {
                        return Err(SynthTypeError::InvalidRepr { is_enum: false, repr: def.repr });
                    }
                };
                h.update(&[0, repr]);
                fields(&mut h, def.fields, None)?;
            }
            Self::Enum(def) => {
                let (repr, maximum) = match def.repr {
                    Rust => (0, None),
                    C => (1, None),
                    U8 => (2, Some(i128::from(u8::MAX))),
                    U16 => (3, Some(i128::from(u16::MAX))),
                    U32 => (4, Some(i128::from(u32::MAX))),
                    Packed | Wire => {
                        return Err(SynthTypeError::InvalidRepr { is_enum: true, repr: def.repr });
                    }
                };
                h.update(&[1, repr]);
                list(&mut h, "variants", def.variants.len())?;
                for (second, variant) in def.variants.iter().enumerate() {
                    if variant.name.is_empty() {
                        return Err(SynthTypeError::EmptyName { variant: Some(second), field: None });
                    }
                    let discriminant = variant.discriminant;
                    if let Some(max) = maximum {
                        if !(0..=max).contains(&discriminant) {
                            return Err(SynthTypeError::DiscriminantOutOfRange {
                                variant: second, discriminant, max,
                            });
                        }
                    }
                    for (first, earlier) in def.variants.iter().take(second).enumerate() {
                        if earlier.name == variant.name {
                            return Err(SynthTypeError::DuplicateVariant { first, second });
                        }
                        if earlier.discriminant == discriminant {
                            return Err(SynthTypeError::DuplicateDiscriminant {
                                first, second, discriminant,
                            });
                        }
                    }
                    h.part(variant.name.as_bytes()).update(&discriminant.to_le_bytes());
                    match variant.fields {
                        SynthVariantFields::Unit => {
                            h.update(&[0]);
                        }
                        SynthVariantFields::Tuple(types) => {
                            h.update(&[1]);
                            list(&mut h, "tuple fields", types.len())?;
                            for ty in types {
                                h.id(ty);
                            }
                        }
                        SynthVariantFields::Struct(rows) => {
                            h.update(&[2]);
                            fields(&mut h, rows, Some(second))?;
                        }
                    }
                }
            }
        }
        Ok(h.finish())
    }
}

/// All growth and teardown must use the same allocation grant.
#[blaze::linear]
pub struct ComptimeTypeTable {
    index: BTreeMap<ComptimeTypeKey, SynthTypeId>,
    digests: Vec<ContentId>,
}

impl ComptimeTypeTable {
    pub const fn new() -> Self {
        Self { index: BTreeMap::new(), digests: Vec::new() }
    }

    pub fn lookup(&self, key: ComptimeTypeKey) -> Option<SynthTypeId> {
        self.index.get(&key).copied()
    }

    pub fn digest(&self, id: SynthTypeId) -> Option<ContentId> {
        self.digests.as_slice().get(id.index()).copied()
    }

    /// Returns the handle and whether this call reproduced a prior definition.
    /// Call lookup before evaluation to avoid rebuilding a known descriptor.
    pub fn intern(
        &mut self,
        key: ComptimeTypeKey,
        def: ComptimeTypeDef<'_>,
    ) -> Result<(SynthTypeId, bool), SynthTypeError> using alloc: Alloc<'_> {
        let incoming = def.canonicalize(key)?;
        if let Some(id) = self.lookup(key) {
            let previous = self.digest(id).ok_or(SynthTypeError::MissingDigest { id })?;
            if previous != incoming {
                return Err(SynthTypeError::ConflictingDefinition { id, previous, incoming });
            }
            return Ok((id, true));
        }
        let count = self.digests.len();
        let Ok(row) = len32(count) else {
            return Err(SynthTypeError::LimitExceeded {
                what: "type index", count, max: idx(u32::MAX),
            });
        };
        let id = SynthTypeId(row);
        self.digests.try_push(incoming).map_err(|e| e.why)?;
        if let Err(e) = self.index.try_insert(key, id) {
            self.digests.truncate(count);
            return Err(e.why.into());
        }
        Ok((id, false))
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeTable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        (self.index, self.digests).drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ComptimeTypeDef, ComptimeTypeKey, ComptimeTypeTable, ContentId, DropWith, SynthEnumDef,
        SynthField, SynthRepr, SynthStructDef, SynthTypeError, SynthTypeId, SynthVariant,
        SynthVariantFields, SynthVisibility,
    };
    use blaze_own::{LinearGuard, testing::heap};

    const KEY: ComptimeTypeKey = ComptimeTypeKey {
        def_id: ContentId([1; 32]),
        comptime_args_digest: [2; 32],
    };
    const X: SynthField<'static> = SynthField {
        name: "x",
        ty: ContentId([3; 32]),
        visibility: SynthVisibility::Pub,
    };
    const Y: SynthField<'static> = SynthField { name: "y", ..X };
    const UNIT: SynthVariant<'static> = SynthVariant {
        name: "None",
        discriminant: 0,
        fields: SynthVariantFields::Unit,
    };

    fn structure<'a>(fields: &'a [SynthField<'a>]) -> ComptimeTypeDef<'a> {
        ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields })
    }

    fn enumeration<'a>(variants: &'a [SynthVariant<'a>]) -> ComptimeTypeDef<'a> {
        ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants })
    }

    #[test]
    fn canonical_identity_includes_layout_and_visibility() {
        let original = structure(&[X, Y]).canonicalize(KEY);
        assert!(original.is_ok());
        assert_eq!(original, structure(&[X, Y]).canonicalize(KEY));
        assert_ne!(original, structure(&[Y, X]).canonicalize(KEY));
        let private = SynthField { visibility: SynthVisibility::Private, ..X };
        assert_ne!(original, structure(&[private, Y]).canonicalize(KEY));
        assert_ne!(structure(&[]).canonicalize(KEY), enumeration(&[]).canonicalize(KEY));
    }

    #[test]
    fn variant_payloads_are_tagged_and_fields_are_scoped() {
        let pair = SynthVariant {
            name: "Pair", discriminant: 1, fields: SynthVariantFields::Tuple(&[X.ty, Y.ty]),
        };
        let point = SynthVariant {
            name: "Point", discriminant: 2, fields: SynthVariantFields::Struct(&[X, Y]),
        };
        let tagged = enumeration(&[UNIT, pair, point]).canonicalize(KEY);
        assert!(tagged.is_ok());
        let empty = SynthVariant { fields: SynthVariantFields::Tuple(&[]), ..UNIT };
        assert_ne!(tagged, enumeration(&[empty, pair, point]).canonicalize(KEY));
        let duplicate = SynthVariant { fields: SynthVariantFields::Struct(&[X, X]), ..point };
        assert_eq!(
            enumeration(&[UNIT, duplicate]).canonicalize(KEY),
            Err(SynthTypeError::DuplicateField { variant: Some(1), first: 0, second: 1 }),
        );
    }

    #[test]
    fn malformed_names_and_discriminants_retain_positions() {
        assert_eq!(
            structure(&[X, Y, X]).canonicalize(KEY),
            Err(SynthTypeError::DuplicateField { variant: None, first: 0, second: 2 }),
        );
        assert_eq!(
            structure(&[SynthField { name: "", ..X }]).canonicalize(KEY),
            Err(SynthTypeError::EmptyName { variant: None, field: Some(0) }),
        );
        assert_eq!(
            enumeration(&[SynthVariant { name: "", ..UNIT }]).canonicalize(KEY),
            Err(SynthTypeError::EmptyName { variant: Some(0), field: None }),
        );
        assert_eq!(
            enumeration(&[UNIT, SynthVariant { discriminant: 1, ..UNIT }]).canonicalize(KEY),
            Err(SynthTypeError::DuplicateVariant { first: 0, second: 1 }),
        );
        assert_eq!(
            enumeration(&[UNIT, SynthVariant { name: "Other", ..UNIT }]).canonicalize(KEY),
            Err(SynthTypeError::DuplicateDiscriminant { first: 0, second: 1, discriminant: 0 }),
        );
        assert_eq!(
            enumeration(&[SynthVariant { discriminant: 256, ..UNIT }]).canonicalize(KEY),
            Err(SynthTypeError::DiscriminantOutOfRange { variant: 0, discriminant: 256, max: 255 }),
        );
    }

    #[test]
    fn allocation_failure_never_publishes_an_id_or_leaks_storage() {
        use blaze_own::testing::{TestHeap, every_failure};
        let events = every_failure(&TestHeap, |failing| {
            let erased = blaze_own::Erased::new(failing);
            let alloc = erased.handle();
            with alloc = alloc {
                let mut table = LinearGuard::new(ComptimeTypeTable::new(), |t: ComptimeTypeTable| {
                    t.drop_with(alloc);
                });
                let result = table.intern(KEY, structure(&[X]));
                if let Err(error) = result {
                    assert!(matches!(error, SynthTypeError::AllocFailed { .. }));
                    assert_eq!(table.lookup(KEY), None);
                    assert_eq!(table.digest(SynthTypeId(0)), None);
                }
                result
            }
        });
        assert!(matches!(events, Ok(n) if n >= 2), "{events:?}");
    }

    #[test]
    fn table_keys_include_both_nominal_inputs_and_reject_redefinition() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut table = LinearGuard::new(ComptimeTypeTable::new(), |t: ComptimeTypeTable| {
                t.drop_with(alloc);
            });
            let rows = [X, Y];
            let def = structure(&rows);
            let other_args = ComptimeTypeKey { comptime_args_digest: [4; 32], ..KEY };
            let other_fn = ComptimeTypeKey { def_id: ContentId([5; 32]), ..KEY };
            assert!(table.intern(KEY, structure(&[X, X])).is_err());
            assert_eq!(table.lookup(KEY), None);
            assert_eq!(table.intern(KEY, def), Ok((SynthTypeId(0), false)));
            assert_eq!(table.intern(KEY, def), Ok((SynthTypeId(0), true)));
            assert!(matches!(
                table.intern(KEY, enumeration(&[UNIT])),
                Err(SynthTypeError::ConflictingDefinition { id: SynthTypeId(0), .. })
            ));
            assert_eq!(table.intern(other_args, def), Ok((SynthTypeId(1), false)));
            assert_eq!(table.intern(other_fn, def), Ok((SynthTypeId(2), false)));
            let digest = table.digest(SynthTypeId(0));
            assert_eq!(digest.map(Ok), Some(def.canonicalize(KEY)));
            assert_ne!(digest, table.digest(SynthTypeId(1)));
            assert_ne!(digest, table.digest(SynthTypeId(2)));
        }
    }
}
