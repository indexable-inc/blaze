use super::super::{
    Arm, BinOp, BodyBuf, Expr, Global, I32, ItemKey, List, MAIN, Mutbl, Pat, Run, StaticItem, Stmt, TestWorld,
    U32, U8, Val, e_world, p_and_mk, p_lit, union_case, variant_pat,
};
use super::{compare};

fn assert_returns_42(stage: &crate::AirStageB<Global>) {
    let result = match blaze_lir::eval::run_in(stage.lir.view(), &[], 10_000, Global) {
        Ok(result) => result,
        Err(err) => panic!("run direct LIR: {err:?}"),
    };
    assert!(matches!(&result, Run::Returned(values) if values.as_slice() == &[Val::Int(42)]), "{result:?}");
}

#[test]
fn scalar_address_taken_after_struct_initialization() {
    let mut world = TestWorld::new();
    p_and_mk(&mut world);
    world.func(MAIN.0, "main", &[], I32);
    let mut body = BodyBuf::new();
    let n = body.bind("n");
    let p = body.bind("p");
    let forty = body.int(40, None);
    let initial = body.local(n);
    let byte = body.int(2, None);
    let pair = p_lit(&mut body, initial, byte);

    // n is read as a scalar before its address is needed for *(&mut n) = p.a + 2.
    let base = body.local(p);
    let field = body.field(base, "a");
    let two = body.int(2, None);
    let rhs = body.bin(BinOp::Add, field, two);
    let operand = body.local(n);
    let address = body.e(Expr::Ref { mutbl: Mutbl::Mut, operand });
    let lhs = body.e(Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: address });
    let write = body.e(Expr::Assign { lhs, rhs });
    let result = body.local(n);
    let root = body.block(
        &[
            Stmt::Let { pat: n, ty: None, init: Some(forty), else_: None },
            Stmt::Let { pat: p, ty: None, init: Some(pair), else_: None },
            Stmt::Expr { expr: write, semi: true },
        ],
        Some(result),
    );
    assert_returns_42(&compare(&world, &body, root));
}

#[test]
fn nested_calls_in_array_of_structs_remap_unsorted_refs() {
    let mut world = TestWorld::new();
    let pair = p_and_mk(&mut world);
    let array = world.array(pair, 2);
    world.func(MAIN.0, "main", &[], array);
    world.func(50, "combine", &[I32, I32], I32);
    world.func(40, "next", &[I32], I32);
    world.func(2, "byte", &[], U8);

    // Both the first array element and the first argument are pending during next(2).
    // The P type (9) and both callees precede the smallest fingerprint (2).
    let mut body = BodyBuf::new();
    let x = body.int(1, None);
    let y = body.int(3, None);
    let first = p_lit(&mut body, x, y);
    let a = body.int(39, None);
    let b = body.int(2, None);
    let nested = body.call("next", &[b]);
    let combined = body.call("combine", &[a, nested]);
    let byte = body.call("byte", &[]);
    let second = p_lit(&mut body, combined, byte);
    let root = body.array(&[first, second]);
    let stage = compare(&world, &body, root);
    assert_eq!(stage.refs.len(), 3);
    for key in [40, 50, 2] {
        assert!(stage.refs.iter().any(|instance| instance.item == ItemKey(key)));
    }
}

#[test]
fn copied_enum_discriminant_and_payload() {
    let mut world = TestWorld::new();
    e_world(&mut world);
    world.func(MAIN.0, "main", &[], I32);
    let mut body = BodyBuf::new();
    let original = body.bind("original");
    let copy = body.bind("copy");
    let value = body.int(42, None);
    let byte = body.int(3, None);
    let variant = body.call("B", &[value, byte]);
    let source = body.local(original);
    let scrutinee = body.local(copy);
    let payload = body.bind("payload");
    let ignored = body.pat(Pat::Wild);
    let selected = variant_pat(&mut body, "B", &[payload, ignored]);
    let other = body.pat(Pat::Wild);
    let result = body.local(payload);
    let zero = body.int(0, None);
    with alloc = blaze_own::testing::heap().alloc() {
        body.arms.0.push(Arm { pat: selected, guard: None, body: result });
        body.arms.0.push(Arm { pat: other, guard: None, body: zero });
    }
    let take = body.e(Expr::Match { scrutinee, arms: List { start: 0, len: 2 } });
    let root = body.block(
        &[
            Stmt::Let { pat: original, ty: None, init: Some(variant), else_: None },
            Stmt::Let { pat: copy, ty: None, init: Some(source), else_: None },
        ],
        Some(take),
    );
    assert_returns_42(&compare(&world, &body, root));
}

#[test]
fn union_widening_preserves_and_remaps_tags() {
    for reversed in [false, true] {
        let (world, body, root) = union_case(reversed);
        compare(&world, &body, root);
    }
}

#[test]
fn ordinary_and_thread_local_directories() {
    let mut world = TestWorld::new();
    world.func(MAIN.0, "main", &[], U32);
    world.func(20, "N", &[], U32);
    world.func(21, "T", &[], U32);
    with alloc = blaze_own::testing::heap().alloc() {
        world.statics.0.push((ItemKey(20), StaticItem { thread_local: false, mutable: true, extern_weak: false }));
        world.statics.0.push((ItemKey(21), StaticItem { thread_local: true, mutable: false, extern_weak: false }));
    }
    let mut body = BodyBuf::new();
    let tls = body.path("T");
    let left = body.e(Expr::Path(tls));
    let ordinary = body.path("N");
    let right = body.e(Expr::Path(ordinary));
    let root = body.bin(BinOp::Add, left, right);
    let stage = compare(&world, &body, root);
    assert_eq!(&*stage.statics, &[ItemKey(20)]);
    assert_eq!(stage.statics.thread_locals(), &[ItemKey(21)]);
}
