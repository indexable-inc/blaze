// Test code (under typeck_tests.rs), said here so the file alone reads as such.
#![cfg(test)]
//! End-to-end row polymorphism (`{ pos: f32, vel: f32, ..R }` + `Lacks` disjointness) from
//! source text through `parser` -> `blaze-lower` -> `to_typeck` -> `blaze-typeck`:
//!
//! - ECS-style open record functions (`fn move_sys<R>(e: &mut { pos: f32, vel: f32, ..R })`)
//!   accepting wider closed records (`{ pos: f32, vel: f32, hp: i32 }`) and other open records.
//! - Transitive row-variable unification (returning/forwarding `..R` and accessing residual fields).
//! - Missing-field rejection (`DiagCode::RowMissingField`) & `Lacks` duplicate-field / missing-bound
//!   rejection (`DiagCode::RowLacksViolated`, `DiagCode::RowMissingLacksBound`).
//! - Compatibility with partial-borrow field views (`&{ pos: f32, vel: f32, ..R }.{pos, mut vel}`).
//! - Signature lowering of `{ vel: f32, pos: f32, ..R }` and `where R: Lacks<"hp">`.

use blaze_typeck::fixture::Fx;
use blaze_typeck::{
    Checked, DiagCode, FloatTy, InferCtx, IntTy, ItemKey, LangItem, Mutbl, Name, Needs, Outcome,
    PNode, PortableTys, RecordSchema, check,
};

use super::{NoCfg, NoTypes};
use crate::form::{TypeId, TypeRef};
use crate::typeck::{LoweredLacks, Refused, Types, extract_lacks_bounds, lower_record_type_ref, to_typeck};
use crate::{Edition, lower_body_with_extensions, lower_signature_with_extensions};

fn check_row_poly(fx: &Fx, owner: ItemKey, text: &str) -> Checked<'static> {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let lowered = lower_body_with_extensions(
        text,
        Edition::E2024,
        parser::Extensions::RECORDS,
        &mut NoCfg,
        &mut crate::NoModule,
        alloc,
    )
    .unwrap_or_else(|need| panic!("{text}: needs {:?}", need.atoms));
    let view = lowered.view();
    assert!(view.unhandled.is_empty(), "{text}: unhandled forms");
    let mut tys = PortableTys::new_in(alloc);
    let body = to_typeck(&view, owner, &mut tys, &mut NoTypes, alloc)
        .unwrap_or_else(|e| panic!("to_typeck refused {e:?} in\n{text}"));
    let bv = body.view(tys.view());
    let mut cx = InferCtx::new_in(alloc);
    match check(&bv, fx, &mut cx, &Needs::new_in(alloc), alloc) {
        Ok(Outcome::Done(c)) => c,
        Ok(Outcome::Need(n)) => panic!("{text}: world missed {:?}", n.questions),
        Err(e) => panic!("{text}: check refused {e:?}"),
    }
}

struct EcsWorld {
    fx: Fx,
    caller_unit: ItemKey,
    caller_i32: ItemKey,
    move_sys: ItemKey,
    id_open: ItemKey,
    step_with_hp: ItemKey,
    add_hp: ItemKey,
    add_hp_unbounded: ItemKey,
    move_view: ItemKey,
}

fn ecs_world() -> EcsWorld {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, core::iter::empty().collect(), &[]);
    fx.lang(LangItem::Sized, sized);

    let unit = fx.unit();
    let f32_t = fx.ty(PNode::Float(FloatTy::F32));
    let i32_t = fx.ty(PNode::Int(IntTy::I32));
    let r_param = fx.param(0);

    // `{ pos: f32, vel: f32, ..R }`
    let open_pos_vel = fx.open_record(&[("pos", f32_t), ("vel", f32_t)], r_param);
    let mut_open_pos_vel = fx.r(Mutbl::Mut, open_pos_vel);

    // `{ pos: f32, vel: f32, hp: i32, ..R }`
    let open_pos_vel_hp = fx.open_record(&[("pos", f32_t), ("vel", f32_t), ("hp", i32_t)], r_param);

    // `{ pos: f32, ..R }` and `{ hp: i32, pos: f32, ..R }`
    let open_pos = fx.open_record(&[("pos", f32_t)], r_param);
    let open_pos_hp = fx.open_record(&[("hp", i32_t), ("pos", f32_t)], r_param);

    // `fn move_sys<R>(e: &mut { pos: f32, vel: f32, ..R })`
    let move_sys = fx.func("move_sys", 1, &[mut_open_pos_vel], unit, core::iter::empty().collect());

    // `fn id_open<R>(e: { pos: f32, vel: f32, ..R }) -> { pos: f32, vel: f32, ..R }`
    let id_open = fx.func("id_open", 1, &[open_pos_vel], open_pos_vel, core::iter::empty().collect());

    // `fn step_with_hp<R>(e: { pos: f32, vel: f32, hp: i32, ..R }) -> { pos: f32, vel: f32, hp: i32, ..R }`
    let step_with_hp = fx.func("step_with_hp", 1, &[open_pos_vel_hp], open_pos_vel_hp, core::iter::empty().collect());

    // `fn add_hp<R>(e: { pos: f32, ..R }) -> { hp: i32, pos: f32, ..R } where R: Lacks<"hp">`
    let lacks_hp = fx.row_lacks(r_param, "hp");
    let add_hp = fx.func("add_hp", 1, &[open_pos], open_pos_hp, core::iter::once(lacks_hp).collect());

    // `fn add_hp_unbounded<R>(e: { pos: f32, ..R }) -> { hp: i32, pos: f32, ..R }` (NO Lacks bound!)
    let add_hp_unbounded = fx.func("add_hp_unbounded", 1, &[open_pos], open_pos_hp, core::iter::empty().collect());

    // `fn move_view<R>(e: &{ pos: f32, vel: f32, ..R }.{pos, mut vel})`
    // Canonical sorted order of `{ pos, vel, ..R }` is `[0: pos, 1: vel]`.
    let move_view = fx.func("move_view", 1, &[mut_open_pos_vel], unit, core::iter::empty().collect());
    fx.set_param_field_view(move_view, 0, &[0, 1], &[1]);

    let caller_unit = fx.func("caller_unit", 0, &[], unit, core::iter::empty().collect());
    let caller_i32 = fx.func("caller_i32", 0, &[], i32_t, core::iter::empty().collect());
    fx.finish();

    EcsWorld {
        fx,
        caller_unit,
        caller_i32,
        move_sys,
        id_open,
        step_with_hp,
        add_hp,
        add_hp_unbounded,
        move_view,
    }
}

#[test]
fn ecs_move_sys_and_open_record_field_access_check_clean() {
    let w = ecs_world();

    // 1. Inside `move_sys<R>(e: &mut { pos: f32, vel: f32, ..R })`: read & mutate explicit fields.
    let c_body = check_row_poly(
        &w.fx,
        w.move_sys,
        "fn move_sys(e: _) {
            let p = e.pos;
            e.pos = e.vel;
            let _ = p;
        }",
    );
    assert!(c_body.diags.is_empty(), "move_sys body diags: {:?}", c_body.diags);

    // 2. Caller passes wider closed record `&mut { pos: f32, vel: f32, hp: i32 }` to `move_sys`.
    let c_call = check_row_poly(
        &w.fx,
        w.caller_unit,
        "fn caller_unit() {
            let mut entity = { pos: 1.0f32, vel: 2.0f32, hp: 100i32 };
            move_sys(&mut entity);
        }",
    );
    assert!(c_call.diags.is_empty(), "move_sys wider call diags: {:?}", c_call.diags);
}

#[test]
fn transitive_row_forwarding_preserves_residual_fields() {
    let w = ecs_world();

    // 1. Passing wider closed record `{ pos, vel, hp }` through `id_open` preserves `out.hp: i32`.
    let c_ret = check_row_poly(
        &w.fx,
        w.caller_i32,
        "fn caller_i32() -> i32 {
            let e = { pos: 1.0f32, vel: 2.0f32, hp: 42i32 };
            let out = id_open(e);
            out.hp
        }",
    );
    assert!(c_ret.diags.is_empty(), "id_open residual access diags: {:?}", c_ret.diags);

    // 2. Exact closed record `{ pos, vel }` binds `?R = {}`.
    let c_exact = check_row_poly(
        &w.fx,
        w.caller_unit,
        "fn caller_unit() {
            let out = id_open({ pos: 1.0f32, vel: 2.0f32 });
            let _p = out.pos;
        }",
    );
    assert!(c_exact.diags.is_empty(), "id_open exact record diags: {:?}", c_exact.diags);

    // 3. Transitive open-to-open forwarding:
    //    `step_with_hp<R>(e: { pos, vel, hp, ..R }) -> { pos, vel, hp, ..R } { id_open(e) }`
    let c_fwd = check_row_poly(
        &w.fx,
        w.step_with_hp,
        "fn step_with_hp(e: _) {
            id_open(e)
        }",
    );
    assert!(c_fwd.diags.is_empty(), "transitive open-to-open forwarding diags: {:?}", c_fwd.diags);
}

#[test]
fn missing_required_field_emits_row_missing_field() {
    let w = ecs_world();

    let c_bad = check_row_poly(
        &w.fx,
        w.caller_unit,
        "fn caller_unit() {
            let mut bad = { pos: 1.0f32, hp: 100i32 };
            move_sys(&mut bad);
        }",
    );
    assert!(
        c_bad.diags.iter().any(|d| d.code == DiagCode::RowMissingField && d.name == Some(Name::of("vel"))),
        "expected RowMissingField naming `vel`, got {:?}",
        c_bad.diags
    );
}

#[test]
fn lacks_disjointness_checks_extension_and_call_sites() {
    let w = ecs_world();

    // 1. Inside `add_hp<R: Lacks<"hp">>`: extending `{ hp: 100i32, ..e }` succeeds!
    let c_ok_body = check_row_poly(
        &w.fx,
        w.add_hp,
        "fn add_hp(e: _) {
            { hp: 100i32, ..e }
        }",
    );
    assert!(c_ok_body.diags.is_empty(), "add_hp body with Lacks bound diags: {:?}", c_ok_body.diags);

    // 2. Inside `add_hp_unbounded<R>` (no Lacks bound!): extending `{ hp: 100i32, ..e }` is rejected!
    let c_missing_bound = check_row_poly(
        &w.fx,
        w.add_hp_unbounded,
        "fn add_hp_unbounded(e: _) {
            { hp: 100i32, ..e }
        }",
    );
    assert!(
        c_missing_bound
            .diags
            .iter()
            .any(|d| d.code == DiagCode::RowMissingLacksBound && d.name == Some(Name::of("hp"))),
        "expected RowMissingLacksBound naming `hp`, got {:?}",
        c_missing_bound.diags
    );

    // 3. Calling `add_hp` with `{ pos: 1.0f32, vel: 2.0f32 }` (lacks `hp`) succeeds and returns
    //    `{ hp: i32, pos: f32, vel: f32 }`!
    let c_ok_call = check_row_poly(
        &w.fx,
        w.caller_i32,
        "fn caller_i32() -> i32 {
            let e = { pos: 1.0f32, vel: 2.0f32 };
            let q = add_hp(e);
            let _v = q.vel;
            q.hp
        }",
    );
    assert!(c_ok_call.diags.is_empty(), "add_hp valid call diags: {:?}", c_ok_call.diags);

    // 4. Calling `add_hp` with `{ pos: 1.0f32, hp: 50i32 }` (duplicate `hp`!) is rejected with RowLacksViolated!
    let c_dup_call = check_row_poly(
        &w.fx,
        w.caller_unit,
        "fn caller_unit() {
            let bad = { pos: 1.0f32, hp: 50i32 };
            let _ = add_hp(bad);
        }",
    );
    assert!(
        c_dup_call
            .diags
            .iter()
            .any(|d| d.code == DiagCode::RowLacksViolated && d.name == Some(Name::of("hp"))),
        "expected RowLacksViolated naming `hp`, got {:?}",
        c_dup_call.diags
    );
}

#[test]
fn open_record_is_compatible_with_field_views() {
    let w = ecs_world();

    // Reading shared `e.pos` and mutating `e.vel` under `&{ pos, vel, ..R }.{pos, mut vel}` passes!
    let c_ok = check_row_poly(
        &w.fx,
        w.move_view,
        "fn move_view(e: _) {
            e.vel = e.pos;
        }",
    );
    assert!(c_ok.diags.is_empty(), "valid view on open record diags: {:?}", c_ok.diags);

    // Mutating shared `e.pos` under `&{ pos, vel, ..R }.{pos, mut vel}` fails with ViewMutatingShared!
    let c_err = check_row_poly(
        &w.fx,
        w.move_view,
        "fn move_view(e: _) {
            e.pos = e.vel;
        }",
    );
    assert!(
        c_err
            .diags
            .iter()
            .any(|d| d.code == DiagCode::ViewMutatingShared && d.name == Some(Name::of("pos"))),
        "expected ViewMutatingShared naming `pos`, got {:?}",
        c_err.diags
    );
}

#[test]
fn signature_lowers_open_record_type_and_extracts_lacks_bounds() {
    let h = blaze_own::testing::heap();
    let alloc = h.alloc();
    let src = "fn add_hp<R>(e: { vel: f32, pos: f32, ..R }) -> { hp: i32, pos: f32, ..R } where R: Lacks<\"hp\">;";
    let lowered = lower_signature_with_extensions(
        src,
        Edition::E2024,
        parser::Extensions::RECORDS,
        &mut NoCfg,
        alloc,
    )
    .expect("signature lowers");
    let view = lowered.view();
    assert!(view.unhandled.is_empty(), "unhandled in signature");
    assert!(view.diags.is_empty(), "diags in signature");

    let lacks = extract_lacks_bounds(&view, alloc).expect("extract lacks");
    assert!(
        lacks.as_slice() == [LoweredLacks { row_name: "R", field: "hp" }],
        "unexpected lacks bounds count: {}",
        lacks.len()
    );

    struct SigTypes;
    impl Types for SigTypes {
        fn ty(&mut self, view: &crate::View<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            let br = view.type_range(t)?;
            let range = br.raw();
            let text = view.text_at(br)?.trim();
            match text {
                "f32" => Ok(tys.intern(PNode::Float(FloatTy::F32))?),
                "i32" => Ok(tys.intern(PNode::Int(IntTy::I32))?),
                "R" => Ok(tys.intern(PNode::Param(0))?),
                _ => match view.ty(t)? {
                    TypeRef::Record(fields) => lower_record_type_ref(view, fields, range, self, tys),
                    _ => Err(Refused::Form { what: "unknown type", range }),
                },
            }
        }
        fn repeat_len(&mut self, _: &crate::View<'_>, _: crate::form::ExprId) -> Result<u64, Refused> {
            unreachable!()
        }
        fn const_arg(&mut self, view: &crate::View<'_>, c: crate::ConstIdx, _: &mut PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
            Err(crate::typeck::no_const_arg(view, c))
        }
    }

    // Find the first `TypeRef::Record` (`{ vel: f32, pos: f32, ..R }`) and lower it via `lower_record_type_ref`.
    let rec_tid = (0..view.types.len() as u32)
        .find_map(|i| matches!(view.ty(TypeId(i)), Ok(TypeRef::Record(_))).then_some(TypeId(i)))
        .expect("expected TypeRef::Record");
    let TypeRef::Record(fields) = view.ty(rec_tid).unwrap() else { unreachable!() };
    let rec_range = view.type_range(rec_tid).unwrap().raw();
    let mut tys = PortableTys::new_in(alloc);
    let pty = lower_record_type_ref(&view, fields, rec_range, &mut SigTypes, &mut tys)
        .expect("lower open record");
    let tv = tys.view();
    let PNode::Record(schema, list) = tv.node(pty).expect("record node") else {
        panic!("expected PNode::Record");
    };
    let expected_names = [Name::of("pos"), Name::of("vel")];
    assert_eq!(schema, RecordSchema::of_open_sorted_names(&expected_names));
    assert_eq!(tv.record_names(schema), Some(&expected_names[..]));
    let elems = tv.list(list).expect("list");
    assert_eq!(elems.len(), 3, "open record has 2 explicit fields + 1 tail");
    assert_eq!(tv.node(elems[0]), Ok(PNode::Float(FloatTy::F32)));
    assert_eq!(tv.node(elems[1]), Ok(PNode::Float(FloatTy::F32)));
    assert_eq!(tv.node(elems[2]), Ok(PNode::Param(0)));
}
