//! A checked caller of two nominal types, with no ordinary ADT backing either at build time.

use super::*;
use blaze_ids::ContentId;
use blaze_typeck::comptime_types::{ComptimeTypeError, ComptimeTypeResolver};
use blaze_typeck::typed_body::comptime_type::{
    ComptimeTypeDef, ComptimeTypeKey, SynthEnumDef, SynthField, SynthRepr, SynthStructDef,
    SynthVariant, SynthVariantFields, SynthVisibility,
};
use crate::comptime_type::{ComptimeAdts, ComptimeTypes, Error};

/// let p = P { a: 40, b: 2 };
/// match Present(p.a + p.b) { Empty => 0, Present(n) => n }
#[test]
fn checked_synthesized_struct_and_enum_reach_verified_lir() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut source = PortableTys::new_in(alloc);
    let scalar = source.intern(I32).expect("field type");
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
        let mut resolver = guard(ComptimeTypeResolver::with_builtins().expect("resolver"), alloc);
        let fields = [field("a"), field("b")];
        let record = ComptimeTypeDef::Struct(SynthStructDef { repr: SynthRepr::C, fields: &fields });
        assert!(matches!(
            types.0.intern_from_resolver(&mut resolver.0, None, key(1), record, resolve),
            Err(Error::Resolver(ComptimeTypeError::RequiresBlazeEdition))
        ));
        let p = types.0.intern_from_resolver(&mut resolver.0, edition, key(1), record, resolve)
            .expect("synthesize P").item;
        let payload = [int];
        let variants = [
            SynthVariant { name: "Empty", discriminant: 7, fields: SynthVariantFields::Unit },
            SynthVariant { name: "Present", discriminant: 23, fields: SynthVariantFields::Tuple(&payload) },
        ];
        let choice = ComptimeTypeDef::Enum(SynthEnumDef { repr: SynthRepr::U8, variants: &variants });
        let e = types.0.intern_from_resolver(&mut resolver.0, edition, key(2), choice, resolve)
            .expect("synthesize choice").item;

        // The fixture resolves imported constructors by name. Populate it from
        // the published ADTs, binding the anonymous record to the local alias P.
        for key in [p, e] {
            let adt = types.0.adt(key).expect("published type");
            let mut variants = guard(CapVec::from_slice(adt.variants), alloc);
            if key == p {
                variants.0.as_mut_slice().first_mut().expect("struct constructor").name = Name::of("P");
            } else {
                let ctor = variants.0.as_slice().get(1).expect("Present").key;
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
    let Outcome::Done(checked) = blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc)
        .expect("type check") else { panic!("incomplete fixture") };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);

    // Force both ADT and layout lookups through the production overlay.
    world.structs.0.clear();
    let inner = TestAdts { world: &world, body: &body };
    let adts = ComptimeAdts::new(&inner, &types.0);
    let sig = world.sig(MAIN).expect("main signature");
    let mut ground = PortableTys::new_in(alloc);
    let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
    let stage = crate::build_checked_stage_b(&view, &checked, &sig, &mut subst, &adts, Global)
        .expect("lower synthesized constructors, projections and match");
    blaze_lir::verify(stage.lir.view()).expect("verified LIR");
    let built = crate::finish_build(stage, Global);
    emits(&built, &[]);
    assert_eq!(one(&built, &[]), 42);
}
