//! Checked callers of synthesized nominal types with no ordinary ADT at build time.

use super::{
    Arm, BinOp, BodyBuf, CapVec, Expr, Global, Guarded, I32, InferCtx, ItemKey, List, MAIN, Name, Needs, Outcome,
    PNode, PTy, PTys, Pat, PortableTys, Stmt, Struct, Subst, TestAdts, TestWorld, emits, fixture_ok, guard, one,
    p_lit, variant_pat,
};
use blaze_ids::ContentId;
use blaze_typeck::comptime_types::{ComptimeTypeError, ComptimeTypeResolver};
use blaze_typeck::typed_body::comptime_type::{
    ComptimeTypeDef, ComptimeTypeKey, SynthEnumDef, SynthField, SynthRepr, SynthStructDef,
    SynthTypeError, SynthVariant, SynthVariantFields, SynthVisibility,
};
use crate::comptime_type::{ComptimeAdts, ComptimeTypes, Error};

pub(super) struct NominalAlias {
    pub(super) name: Name,
    pub(super) item: ItemKey,
    pub(super) ty: PTy,
    pub(super) edition: blaze_typeck::BlazeEdition,
    pub(super) types: Guarded<'static, ComptimeTypes<'static>>,
}

/// `type Wrapped = Wrap<Empty>; fn main() -> Wrapped { Wrapped {} }`
#[test]
fn evaluated_alias_is_read_by_typeck_and_lowered_to_lir() {
    use blaze_typeck::comptime_types::{ComptimeStructTransform, ComptimeTypeArg, comptime_call_key};

    let alloc = blaze_own::testing::heap().alloc();
    let edition = blaze_typeck::BlazeEdition::LATEST;
    let mut types = guard(ComptimeTypes::new(PTys::EMPTY, &|item| item == MAIN), alloc);
    let registered = with alloc = alloc {
        let mut resolver = guard(fixture_ok(ComptimeTypeResolver::with_builtins(), "resolver"), alloc);
        let source = fixture_ok(resolver.0.arena.register_source_struct(
            "Empty", Default::default(), Default::default(), &[],
        ), "reflected source");
        let Some(mut function) = resolver.0.arena.key_of(source) else { panic!("source key") };
        function.0 = [1; 32];
        let mut ctor_key = function;
        ctor_key.0 = [2; 32];
        fixture_ok(resolver.0.register_fn("Wrap", ComptimeStructTransform::WrapGeneric {
            fn_key: function, repr: Default::default(), ctor_key, ctor_name: blaze_own::TextHead::of("Cell"),
        }), "register Wrap");
        let key = fixture_ok(comptime_call_key(&resolver.0.arena, function, &[ComptimeTypeArg::Type(source)]), "invocation key");
        // WrapGeneric dispatches through typeck's MappedFields evaluator hook.
        let result = guard(fixture_ok(resolver.0.eval_type_expr(
            "Wrapped", "Wrap<Empty>", edition.rust(), edition.default_extensions(),
        ), "evaluate Wrap"), alloc);
        let wrong = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields: &[] });
        assert!(matches!(
            types.0.intern_resolved(
                &mut resolver.0, Some(edition), &result.0, key.comptime_args_digest, wrong, |_| None,
            ),
            Err(Error::Synth(SynthTypeError::ConflictingDefinition { .. }))
        ));
        let def = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::Rust, fields: &[] });
        let published = fixture_ok(types.0.intern_resolved(
            &mut resolver.0, Some(edition), &result.0, key.comptime_args_digest, def, |_| None,
        ), "publish evaluated result");
        let table = resolver.0.nominal_types();
        let Some(call) = table.lookup(key) else { panic!("evaluated call") };
        assert_eq!(table.digest(call), Some(published.digest));
        published
    };

    let mut world = TestWorld::new();
    let item = registered.item;
    let output = PNode::Adt(item, List::EMPTY);
    let ty = world.ty(output);
    world.func(MAIN.0, "main", &[], output);
    world.nominal = Some(NominalAlias { name: Name::of("Wrapped"), item, ty, edition, types });
    let mut body = BodyBuf::new();
    body.blaze_edition = Some(edition);
    let path = body.path("Wrapped");
    let root = body.e(Expr::Struct { path, fields: List::EMPTY, base: blaze_typeck::StructBase::None });
    let view = body.view(MAIN, root);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
        "type check",
    ) else { panic!("missing alias facts") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    assert!(checked.reads.holds(&blaze_typeck::Question::TypeAlias(item)));
    assert_eq!(
        fixture_ok(blaze_typeck::replay(&world, &view, &checked.reads, alloc), "replay alias lookup"),
        blaze_typeck::Replay::Holds,
    );

    let inner = TestAdts { world: &world, body: &body };
    let Some(alias) = world.nominal.as_ref() else { panic!("published alias") };
    let adts = ComptimeAdts::new(&inner, &alias.types.0);
    let Some(sig) = world.sig(MAIN) else { panic!("main signature") };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let stage = fixture_ok(
        crate::build_checked_stage_b(&view, &checked, &sig, &mut subst, &adts, Global),
        "lower alias constructor",
    );
    fixture_ok(blaze_lir::verify(stage.lir.view()), "verified LIR");
}

/// let p = P { a: 40, b: 2 };
/// match Present(p.a + p.b) { Empty => 0, Present(n) => n }
#[test]
fn checked_synthesized_struct_and_enum_reach_verified_lir() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut source = PortableTys::new_in(alloc);
    let scalar = fixture_ok(source.intern(I32), "field type");
    let occupied = |key: ItemKey| key == MAIN;
    let mut types = guard(ComptimeTypes::new(source.view(), &occupied), alloc);
    let key = |id| ComptimeTypeKey { def_id: ContentId([id; 32]), comptime_args_digest: [0; 32] };
    let int = ContentId([3; 32]);
    let resolve = |id: ContentId| (id == int).then_some(scalar);
    let field = |name: &'static str| SynthField { name, ty: int, visibility: SynthVisibility::Pub };
    let mut world = TestWorld::new();
    assert_eq!(world.ty(I32), scalar, "fixture and source share the scalar index");
    world.func(MAIN.0, "main", &[], I32);
    let edition = Some(blaze_typeck::BlazeEdition::Blaze2026_11);
    with alloc = alloc {
        let mut resolver = guard(fixture_ok(ComptimeTypeResolver::with_builtins(), "resolver"), alloc);
        let fields = [field("a"), field("b")];
        let record = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields: &fields });
        assert!(matches!(
            types.0.intern_from_resolver(&mut resolver.0, None, key(1), record, resolve),
            Err(Error::Resolver(ComptimeTypeError::RequiresBlazeEdition))
        ));
        let p = fixture_ok(types.0.intern_from_resolver(&mut resolver.0, edition, key(1), record, resolve), "synthesize P").item;
        let payload = [int];
        let variants = [
            SynthVariant { name: "Empty", discriminant: 7, fields: SynthVariantFields::Unit },
            SynthVariant { name: "Present", discriminant: 23, fields: SynthVariantFields::Tuple(&payload) },
        ];
        let choice = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
        let e = fixture_ok(
            types.0.intern_from_resolver(&mut resolver.0, edition, key(2), choice, resolve),
            "synthesize choice",
        ).item;

        // The fixture resolves imported constructors by name. Populate it from
        // the published ADTs, binding the anonymous record to the local alias P.
        for key in [p, e] {
            let Some(adt) = types.0.adt(key) else { panic!("published type") };
            let mut variants = guard(CapVec::from_slice(adt.variants), alloc);
            if key == p {
                let Some(ctor) = variants.0.as_mut_slice().first_mut() else { panic!("struct constructor") };
                ctor.name = Name::of("P");
            } else {
                let Some(present) = variants.0.as_slice().get(1) else { panic!("Present") };
                let ctor = present.key;
                world.func(ctor.0, "(ctor)", &[I32], PNode::Adt(e, List::EMPTY));
            }
            world.structs.0.push(Struct {
                key,
                kind: adt.kind,
                generics: adt.generics,
                variants,
                fields: guard(CapVec::from_slice(adt.fields), alloc),
            });
        }
    }

    let mut body = BodyBuf::new();
    body.blaze_edition = edition;
    let p = body.bind("p");
    let forty = body.int(40, None);
    let two = body.int(2, None);
    let init = p_lit(&mut body, forty, two);
    let first = body.local(p);
    let a = body.field(first, "a");
    let second = body.local(p);
    let b = body.field(second, "b");
    let sum = body.bin(BinOp::Add, a, b);
    let scrutinee = body.call("Present", &[sum]);
    let empty = body.path("Empty");
    let empty = body.pat(Pat::Path(empty));
    let zero = body.int(0, None);
    let n = body.bind("n");
    let present = variant_pat(&mut body, "Present", &[n]);
    let result = body.local(n);
    with alloc = alloc {
        body.arms.0.push(Arm { pat: empty, guard: None, body: zero });
        body.arms.0.push(Arm { pat: present, guard: None, body: result });
    }
    let read = body.e(Expr::Match { scrutinee, arms: List { start: 0, len: 2 } });
    let root = body.block(&[Stmt::Let { pat: p, ty: None, init: Some(init), else_: None }], Some(read));
    let view = body.view(MAIN, root);
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) = fixture_ok(
        blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc),
        "type check",
    ) else { panic!("incomplete fixture") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);

    // Force both ADT and layout lookups through the production overlay.
    world.structs.0.clear();
    let inner = TestAdts { world: &world, body: &body };
    let adts = ComptimeAdts::new(&inner, &types.0);
    let Some(sig) = world.sig(MAIN) else { panic!("main signature") };
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let stage = fixture_ok(
        crate::build_checked_stage_b(&view, &checked, &sig, &mut subst, &adts, Global),
        "lower synthesized constructors, projections and match",
    );
    fixture_ok(blaze_lir::verify(stage.lir.view()), "verified LIR");
    let built = crate::finish_build(stage, Global);
    emits(&built, &[]);
    assert_eq!(one(&built, &[]), 42);
}
