use blaze_ids::ContentId;
use blaze_own::testing::{TestHeap, every_failure, heap};
use blaze_own::{DropWith, Erased, LinearGuard};
use blaze_typeck::typed_body::comptime_type::{
    ComptimeTypeDef, ComptimeTypeKey, SynthEnumDef, SynthField, SynthRepr, SynthStructDef,
    SynthTypeError, SynthVariant, SynthVariantFields, SynthVisibility,
};
use blaze_typeck::{PNode, UintTy};

use super::{ComptimeLayoutFacts, ComptimeTypes, Error};
use crate::layout::tests::{G, World};
use crate::layout::{LayoutCx, LayoutId, Layouts, TagEncoding, Variants};

const KEY: ComptimeTypeKey = ComptimeTypeKey {
    def_id: ContentId([1; 32]),
    comptime_args_digest: [2; 32],
};
const BYTE: SynthField<'static> = SynthField {
    name: "byte", ty: ContentId([3; 32]), visibility: SynthVisibility::Pub,
};
const WORD: SynthField<'static> = SynthField {
    name: "word", ty: ContentId([4; 32]), visibility: SynthVisibility::Private,
};
const FLAG: ContentId = ContentId([5; 32]);

fn structure(repr: SynthRepr) -> ComptimeTypeDef<'static> {
    ComptimeTypeDef::Struct(SynthStructDef { repr, fields: &[BYTE, WORD] })
}

fn enumeration(repr: SynthRepr) -> ComptimeTypeDef<'static> {
    ComptimeTypeDef::Enum(SynthEnumDef {
        repr,
        variants: &[
            SynthVariant { name: "Empty", discriminant: 0, fields: SynthVariantFields::Unit },
            SynthVariant { name: "Tuple", discriminant: 3, fields: SynthVariantFields::Tuple(&[BYTE.ty]) },
            SynthVariant { name: "Named", discriminant: 7, fields: SynthVariantFields::Struct(&[WORD]) },
        ],
    })
}

fn layout(def: ComptimeTypeDef<'_>) -> (Layouts<TestHeap>, LayoutId) {
    let alloc = heap().alloc();
    let mut fields = G::new();
    let byte = fields.n(PNode::Uint(UintTy::U8));
    let word = fields.n(PNode::Uint(UintTy::U32));
    let flag = fields.n(PNode::Bool);
    let mut types = LinearGuard::new(
        ComptimeTypes::new(fields.t.view(), &|_| false),
        |t: ComptimeTypes<'_>| t.drop_with(alloc),
    );
    let reg = with alloc = alloc {
        match types.intern(KEY, def, |id| {
            [(BYTE.ty, byte), (WORD.ty, word), (FLAG, flag)].into_iter()
                .find_map(|(key, ty)| (key == id).then_some(ty))
        }) {
            Ok(reg) => reg,
            Err(err) => panic!("synthesized ADT: {err:?}"),
        }
    };
    let world = World::default();
    let facts = ComptimeLayoutFacts::new(&world, &types);
    let mut ground = G::new();
    let ty = ground.adt(reg.item, &[]);
    let mut layouts = Layouts::new_in(TestHeap);
    let mut cx = LayoutCx { ground: &mut ground.t, facts: &facts, scratch: alloc };
    let id = match layouts.of(ty, &mut cx) {
        Ok(value) => value,
        Err(err) => panic!("layout of synthesized ADT: {err:?}"),
    };
    (layouts, id)
}

#[test]
fn struct_representations_choose_order_and_padding() {
    for (repr, size, align, offsets) in [
        (SynthRepr::Rust, 8, 4, [4, 0]),
        (SynthRepr::C, 8, 4, [0, 4]),
        (SynthRepr::Packed, 5, 1, [0, 1]),
        (SynthRepr::Wire, 8, 4, [0, 4]),
    ] {
        let (ls, id) = layout(structure(repr));
        let row = ls.get(id);
        assert_eq!((row.size, row.align_bytes()), (size, align), "{repr:?}");
        assert_eq!([0, 1].map(|f| ls.field_offset(id, f)), offsets.map(Some), "{repr:?}");
        assert_eq!(row.niche, None);
    }
}

#[test]
fn explicit_discriminants_round_trip_through_each_tag_width() {
    for (repr, width) in [
        (SynthRepr::Rust, 1), (SynthRepr::U8, 1), (SynthRepr::U16, 2), (SynthRepr::U32, 4),
    ] {
        let (ls, id) = layout(enumeration(repr));
        let row = ls.get(id);
        assert_eq!((row.size, row.align_bytes()), (8, 4), "{repr:?}");
        let Variants::Multiple { tag, tag_offset: 0, encoding: TagEncoding::Direct, count: 3, .. } = row.variants else {
            panic!("expected a direct tag for {repr:?}");
        };
        assert_eq!(tag.prim.size(), width);
        let Some(niche) = row.niche else { panic!("unused tag values") };
        assert_eq!(niche.scalar, tag);
        for (variant, value) in [(0, 0u8), (1, 3), (2, 7)] {
            assert_eq!(ls.discriminant(id, variant), Some(i128::from(value)));
            let Some(write) = ls.tag_write(id, variant) else { panic!("direct tag") };
            assert_eq!(write.value, u128::from(value));
            assert_eq!(ls.variant_of_tag(id, u128::from(value)), Some(variant));
        }
        assert_eq!(ls.variant_of_tag(id, 1), None);
        let Some(tuple) = ls.variant(id, 1) else { panic!("tuple") };
        assert_eq!(ls.field_offset(tuple, 0), Some(width));
        let Some(named) = ls.variant(id, 2) else { panic!("named") };
        assert_eq!(ls.field_offset(named, 0), Some(4));
    }
}

#[test]
fn rust_enum_uses_bool_niche_for_the_unit_variant() {
    let (ls, id) = layout(ComptimeTypeDef::Enum(SynthEnumDef {
        repr: SynthRepr::Rust,
        variants: &[
            SynthVariant { name: "Empty", discriminant: 0, fields: SynthVariantFields::Unit },
            SynthVariant { name: "Set", discriminant: 1, fields: SynthVariantFields::Tuple(&[FLAG]) },
        ],
    }));
    let row = ls.get(id);
    assert_eq!((row.size, row.align_bytes()), (1, 1));
    let Some(write) = ls.tag_write(id, 0) else { panic!("empty niche") };
    assert_eq!(write.value, 2);
    assert!(ls.tag_write(id, 1).is_none());
    assert_eq!(ls.variant_of_tag(id, 2), Some(0));
    assert_eq!(ls.variant_of_tag(id, 1), Some(1));
}

#[test]
fn only_complete_definitions_can_be_replayed() {
    let alloc = heap().alloc();
    let mut fields = G::new();
    let byte = fields.n(PNode::Uint(UintTy::U8));
    let word = fields.n(PNode::Uint(UintTy::U32));
    let resolve = |id| Some(if id == BYTE.ty { byte } else { word });
    let mut types = LinearGuard::new(
        ComptimeTypes::new(fields.t.view(), &|_| false),
        |t: ComptimeTypes<'_>| t.drop_with(alloc),
    );
    with alloc = alloc {
        assert!(matches!(
            types.intern(KEY, structure(SynthRepr::U8), resolve),
            Err(Error::Synth(SynthTypeError::InvalidRepr { is_enum: false, .. }))
        ));
        let def = structure(SynthRepr::C);
        assert!(matches!(
            types.intern(KEY, def, |id| (id == BYTE.ty).then_some(byte)),
            Err(Error::MissingFieldType(id)) if id == WORD.ty
        ));
        let first = match types.intern(KEY, def, resolve) {
            Ok(value) => value,
            Err(err) => panic!("new: {err:?}"),
        };
        assert!(!first.cache_hit);
        assert!(matches!(
            types.intern(KEY, structure(SynthRepr::Packed), resolve),
            Err(Error::Synth(SynthTypeError::ConflictingDefinition { .. }))
        ));
        let replay = match types.intern(KEY, def, resolve) {
            Ok(value) => value,
            Err(err) => panic!("replay: {err:?}"),
        };
        assert!(replay.cache_hit);
        assert_eq!(first.item, replay.item);

        let occupied = |key| key == first.item;
        let mut other = LinearGuard::new(
            ComptimeTypes::new(fields.t.view(), &occupied),
            |t: ComptimeTypes<'_>| t.drop_with(alloc),
        );
        assert!(matches!(
            other.intern(KEY, def, resolve),
            Err(Error::Collision(key)) if key == first.item
        ));
    }
}

#[test]
fn every_allocation_failure_releases_partial_variant_storage() {
    let mut fields = G::new();
    let byte = fields.n(PNode::Uint(UintTy::U8));
    let word = fields.n(PNode::Uint(UintTy::U32));
    let events = every_failure(&TestHeap, |failing| {
        let erased = Erased::new(failing);
        let alloc = erased.handle();
        let mut types = LinearGuard::new(
            ComptimeTypes::new(fields.t.view(), &|_| false),
            |t: ComptimeTypes<'_>| t.drop_with(alloc),
        );
        let result = with alloc = alloc {
            types.intern(KEY, enumeration(SynthRepr::U16), |id| Some(if id == BYTE.ty { byte } else { word }))
        };
        if let Err(error) = &result {
            assert!(matches!(error, Error::Alloc(_) | Error::Synth(SynthTypeError::AllocFailed { .. })));
        }
        result
    });
    assert!(matches!(events, Ok(n) if n > 0), "{events:?}");
}

#[test]
fn checked_arena_key_and_air_key_name_the_same_definition() {
    use blaze_typeck::BlazeEdition;
    use blaze_typeck::comptime_types::{ComptimeTypeResolver, ResolvedComptimeType, comptime_args_digest};
    use crate::guarded::guard;

    let alloc = heap().alloc();
    let edition = BlazeEdition::LATEST;
    let fields = G::new();
    let mut types = guard(ComptimeTypes::new(fields.t.view(), &|_| false), alloc);
    with alloc = alloc {
        let Ok(resolver) = ComptimeTypeResolver::with_builtins() else { panic!("resolver") };
        let mut resolver = guard(resolver, alloc);
        let Ok(source) = resolver.0.arena.register_source_struct(
            "Empty", Default::default(), Default::default(), &[],
        ) else { panic!("reflected source") };
        let Some(source_key) = resolver.0.arena.key_of(source) else { panic!("source key") };
        let args = comptime_args_digest(source_key, &[]);
        let Ok(result) = resolver.0.eval_key_of("Empty", edition.default_extensions()) else { panic!("KeyOf") };
        let checked = guard(ResolvedComptimeType::KeyOfEnum(result), alloc);
        let def = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::Rust, variants: &[] });
        let mut stale = result;
        stale.variant_count = 1;
        let stale = guard(ResolvedComptimeType::KeyOfEnum(stale), alloc);
        assert_eq!(
            types.0.intern_resolved(&mut resolver.0, Some(edition), &stale.0, args, def, |_| None),
            Err(Error::WrongArena),
        );
        let wrong_args = args.map(|byte| !byte);
        let Some(entry) = resolver.0.arena.get_synthesized_enum_by_ty(result.ty) else { panic!("checked enum") };
        let function = entry.comptime_fn_key;
        let wrong_key = ComptimeTypeKey {
            def_id: ContentId(function.0), comptime_args_digest: wrong_args,
        };
        assert_eq!(
            types.0.intern_resolved(&mut resolver.0, Some(edition), &checked.0, wrong_args, def, |_| None),
            Err(Error::WrongArena),
        );
        assert!(resolver.0.nominal_types().lookup(wrong_key).is_none());
        // A recorded call with the same shape still has a different source.
        if let Err(err) = resolver.0.register_comptime_type(wrong_key, def, edition.rust(), edition.default_extensions()) {
            panic!("independent call: {err:?}");
        }
        assert_eq!(
            types.0.intern_resolved(&mut resolver.0, Some(edition), &checked.0, wrong_args, def, |_| None),
            Err(Error::WrongArena),
        );
        assert!(types.0.get(result.item_key).is_none());
        let key = ComptimeTypeKey { def_id: ContentId(function.0), comptime_args_digest: args };
        assert!(matches!(
            types.0.intern_resolved(
                &mut resolver.0, Some(edition), &checked.0, args, structure(SynthRepr::C), |_| None,
            ),
            Err(Error::Synth(SynthTypeError::ConflictingDefinition { .. }))
        ));
        assert_eq!(types.0.nominal.lookup(key), None);
        let Ok(reg) = types.0.intern_resolved(&mut resolver.0, Some(edition), &checked.0, args, def, |_| None)
        else { panic!("lower checked enum") };
        assert_ne!(reg.item, result.item_key);
        let Some(canonical) = types.0.get(reg.item) else { panic!("AIR identity") };
        let Some(imported) = types.0.get(result.item_key) else { panic!("checked identity") };
        assert!(core::ptr::eq(canonical, imported));
        let mut portable = G::new();
        let head = portable.adt(reg.item, &[]);
        let unrelated = portable.n(PNode::Bool);
        let view = portable.t.view();
        assert!(types.0.nominal_alias(result.item_key, edition, unrelated, view).is_none());
        let Some(alias) = types.0.nominal_alias(result.item_key, edition, head, view)
        else { panic!("checked identity names the AIR definition") };
        assert_eq!(alias.key, key);
        assert_eq!(alias.definition.ty, head);
        assert_eq!(alias.table.lookup(key), Some(reg.id));
        assert_eq!(alias.table.digest(reg.id), Some(reg.digest));
        // A distinct arena digest with the same low 128 bits must not replay.
        let mut collision = result.enum_key.0;
        collision[31] ^= 1;
        assert_eq!(
            types.0.materialize(key, def, Some(ContentId(collision)), |_| None),
            Err(Error::WrongArena),
        );
        let Ok(replay) = types.0.intern_resolved(&mut resolver.0, Some(edition), &checked.0, args, def, |_| None)
        else { panic!("original checked identity") };
        assert!(replay.cache_hit);
    }
}
