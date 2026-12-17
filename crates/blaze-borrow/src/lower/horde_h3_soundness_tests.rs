//! Hold the erased body fixed and vary only the region facts being checked.
use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{Expr, ExprId, FnPtrHeader, ItemKey, LangItem, List, Mutbl, Name, PNode, PTy};
use super::tests::region_fixture as fixture;
use fixture::{Decls, FnHead, ImplHead, P0};
use super::{
    AdtFacts, CallBounds, CalleeFacts, Facts, FieldLead, FieldRegion, Form, LowerFacts, NoRegions,
    Plant, Region, RegionFacts, Requirement, Shape, Ties, UnreadWhy, Variance,
};

#[derive(Default)]
struct World {
    callable: Option<ItemKey>,
    holder: Option<ItemKey>,
    deref: Option<ItemKey>,
    callbacks: Option<ItemKey>,
}

impl LowerFacts for World {}

impl Facts for World {
    fn is_fn_trait(&self, k: ItemKey) -> bool { self.callable == Some(k) }
    fn regions(&self) -> &dyn RegionFacts { &NoRegions }
    fn region_tys(&self) -> Option<blaze_typeck::PTys<'_>> { None }
    fn constant_initializer(&self) -> bool { false }
    fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])> { None }
    fn fn_binders(&self) -> bool { true }
    fn closure_bodies_checked(&self) -> bool { false }
    fn closure_requirements(&self, _: ExprId) -> &[Requirement] { &[] }
    fn async_bodies_checked(&self) -> bool { false }
    fn is_future(&self, _: PTy) -> Option<bool> { None }
    fn shape(&self, _: ItemKey) -> Option<Shape<'_>> { None }
    fn object_trait_lifetimes(&self, _: ItemKey) -> Option<bool> { Some(false) }
    fn call_bounds(&self, _: ItemKey) -> Option<CallBounds<'_>> { None }
    fn trait_lifetimes(&self, _: ItemKey) -> Option<u32> { Some(0) }
    fn alias_lifetimes(&self, _: ItemKey, _: Name) -> Option<u32> { Some(0) }
    fn ties(&self, _: ItemKey) -> Option<Ties<'_>> { None }
    fn field_param(&self, _: ItemKey, _: u32, _: u32) -> Option<u32> { None }
    fn field_lead(&self, _: ItemKey, _: u32, _: u32) -> Option<FieldLead> { None }
    fn field_regions(&self, k: ItemKey, v: u32, f: u32) -> Option<&[FieldRegion]> {
        if v != 0 || f != 0 { return None; }
        if Some(k) == self.callbacks { return Some(&[FieldRegion::Bound(0)]); }
        if Some(k) == self.holder { return Some(&[FieldRegion::Lifetime(0)]); }
        None
    }
    fn field(&self, k: ItemKey, v: u32, n: Name) -> Option<u32> {
        (v == 0 && ((Some(k) == self.callbacks && n == Name::of("f"))
            || (Some(k) == self.holder && n == Name::of("x")))).then_some(0)
    }
    fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
        (v == 0).then_some(u32::from(Some(k) == self.callbacks || Some(k) == self.holder))
    }
    fn adt(&self, k: ItemKey) -> Option<AdtFacts> {
        Some(AdtFacts {
            copy: false, drop_impl: false, needs_drop: false, lifetimes: u32::from(Some(k) == self.holder),
            union: false, is_enum: false, is_box: false,
        })
    }
    fn adt_variances(&self, k: ItemKey) -> Option<&[Variance]> {
        if Some(k) == self.holder { Some(&[Variance::Co]) } else { Some(&[]) }
    }
    fn deref_impl(&self, k: ItemKey) -> Option<ItemKey> {
        if Some(k) == self.holder { self.deref } else { None }
    }
    fn callee(&self, _: ItemKey) -> Option<CalleeFacts> {
        Some(CalleeFacts { writes_lifetimes: false, self_ref: false, c_variadic: false })
    }
    fn copy_args(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn drop_args(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn drop_strict(&self, _: ItemKey) -> Option<&[bool]> { Some(&[]) }
    fn drop_lifetimes(&self, k: ItemKey) -> Option<&[bool]> {
        if Some(k) == self.holder { Some(&[false]) } else { Some(&[]) }
    }
    fn param_copy(&self, _: u32) -> bool { false }
}

// Bb::e is private to typeck. Use a one-child expression's allocated ID and range.
fn expression(b: &mut Bb, operand: ExprId, expr: Expr) -> ExprId {
    let id = b.deref_expr(operand);
    b.exprs[crate::index32(id.0)] = expr;
    id
}

fn expect_outlives(run: &fixture::Run, rejected: bool) {
    if rejected {
        assert!(run.lines.iter().any(|line| line.contains("UnprovenOutlives")), "{run:?}");
    } else {
        assert!(run.lines.is_empty(), "{run:?}");
    }
}

mod operators {
    use super::{Bb, Decls, Expr, FnHead, Fx, ImplHead, LangItem, Mutbl, P0, PNode, Plant, Region, World, expect_outlives, expression, fixture};
    use blaze_typeck::{BinOp, IntSuffix, UintTy, UnOp};

    #[derive(Clone, Copy, Debug)]
    enum Op {
        Neg,
        AddAssign,
        Eq,
        Deref,
        Index,
    }

    // No lifetime appears in the result or RHS. A finding must come from
    // the method's Self bound, the impl header, or the impl's own predicate.
    fn check_receiver(op: Op) {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let field = fx.r(Mutbl::Not, byte);
        let holder = fx.strukt("Holder", 0, &[("x", field)]);
        let h = fx.adt(holder, &[]);
        let (p, q) = (fx.param(0), fx.param(1));
        let mut world = World { holder: Some(holder), ..World::default() };
        let mut d = Decls::new();
        d.adt(holder, 1);
        d.field(holder, 0, 0, field, &[P0]);
        let mut b = Bb::new();
        let arg = b.param_mut("h");
        let lhs = b.local(arg);
        let (tail, output) = match op {
            Op::Neg => {
                let tr = fx.tr("Neg", 1, std::vec::Vec::new(), &["Output"]);
                fx.lang(LangItem::Neg, tr);
                d.trait_(tr, 0);
                let callee = fx.trait_fn(tr, "neg", true, &[p], byte);
                fx.imp("impl Neg for Holder", 0, h, Some((tr, &[])), &[("Output", byte)], std::vec::Vec::new());
                d.func(callee, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[p], output: byte, slots: &[] });
                d.clause(callee, 0, 0, p, &[]);
                d.type_outlives(callee, 0, Region::Static);
                (expression(&mut b, lhs, Expr::Unary { op: UnOp::Neg, operand: lhs }), byte)
            }
            Op::AddAssign => {
                let tr = fx.tr("AddAssign", 2, std::vec::Vec::new(), &[]);
                fx.lang(LangItem::AddAssign, tr);
                d.trait_(tr, 0);
                let (receiver, unit) = (fx.r(Mutbl::Mut, p), fx.unit());
                let callee = fx.trait_fn(tr, "add_assign", true, &[receiver, q], unit);
                fx.imp("impl AddAssign for Holder", 0, h, Some((tr, &[byte])), &[], std::vec::Vec::new());
                d.func(callee, FnHead {
                    lifetimes: 1, late: &[0], outlives: &[], inputs: &[receiver, q], output: unit, slots: &[P0],
                });
                d.clause(callee, 0, 0, p, &[]);
                d.type_outlives(callee, 0, Region::Static);
                let rhs = b.int(Some(IntSuffix::Uint(UintTy::U8)));
                (expression(&mut b, lhs, Expr::AssignOp { op: BinOp::Add, lhs, rhs }), unit)
            }
            Op::Eq => {
                let tr = fx.tr("PartialEq", 2, std::vec::Vec::new(), &[]);
                fx.lang(LangItem::PartialEq, tr);
                d.trait_(tr, 0);
                let boolean = fx.ty(PNode::Bool);
                let inputs = [fx.r(Mutbl::Not, p), fx.r(Mutbl::Not, q)];
                let callee = fx.trait_fn(tr, "eq", true, &inputs, boolean);
                fx.imp("impl PartialEq for Holder", 0, h, Some((tr, &[byte])), &[], std::vec::Vec::new());
                d.func(callee, FnHead {
                    lifetimes: 2, late: &[0, 1], outlives: &[], inputs: &inputs, output: boolean, slots: &[P0, fixture::P1],
                });
                d.clause(callee, 0, 0, p, &[]);
                d.type_outlives(callee, 0, Region::Static);
                let rhs = b.int(Some(IntSuffix::Uint(UintTy::U8)));
                (b.bin(BinOp::Eq, lhs, rhs), boolean)
            }
            Op::Deref => {
                let tr = fx.tr("Deref", 1, std::vec::Vec::new(), &["Target"]);
                fx.lang(LangItem::Deref, tr);
                let imp = fx.imp("impl Deref for Holder", 0, h, Some((tr, &[])), &[("Target", byte)], std::vec::Vec::new());
                world.deref = Some(imp);
                d.trait_(tr, 0);
                d.imp(imp, ImplHead {
                    lifetimes: 0, outlives: &[], self_ty: h, self_slots: &[Region::Static], trait_ref: Some((tr, &[], &[])),
                });
                d.impl_assoc(imp, "Target", byte, &[]);
                (b.deref_expr(lhs), byte)
            }
            Op::Index => {
                let tr = fx.tr("Index", 2, std::vec::Vec::new(), &["Output"]);
                fx.lang(LangItem::Index, tr);
                let idx = fx.usize();
                let imp = fx.imp("impl Index for Holder", 0, h, Some((tr, &[idx])), &[("Output", byte)], std::vec::Vec::new());
                d.trait_(tr, 0);
                d.imp(imp, ImplHead {
                    lifetimes: 1, outlives: &[(P0, Region::Static)], self_ty: h, self_slots: &[P0], trait_ref: Some((tr, &[idx], &[])),
                });
                d.impl_assoc(imp, "Output", byte, &[]);
                let index = b.int(Some(IntSuffix::Uint(UintTy::Usize)));
                (b.index(lhs, index), byte)
            }
        };
        let short = fx.func("short", 0, &[h], output, std::vec::Vec::new());
        let long = fx.func("long", 0, &[h], output, std::vec::Vec::new());
        fx.finish();
        let root = b.block(&[], Some(tail));
        for (owner, region) in [(short, P0), (long, Region::Static)] {
            d.func(owner, FnHead { lifetimes: u32::from(region == P0), late: &[], outlives: &[], inputs: &[h], output, slots: &[region] });
            let run = fixture::run(&fx, &b.view(owner, root), &world, &d, Plant::None)
                .unwrap_or_else(|why| panic!("{op:?} at {region:?}: {why:?}"));
            expect_outlives(&run, region == P0);
        }
    }

    #[test]
    fn unary_and_implicitly_borrowed_operators_prove_method_bounds() {
        for op in [Op::Neg, Op::AddAssign, Op::Eq] {
            check_receiver(op);
        }
    }

    #[test]
    fn deref_checks_static_receiver_even_for_scalar_target() {
        check_receiver(Op::Deref);
    }

    #[test]
    fn indexing_with_a_constant_proves_impl_where() {
        check_receiver(Op::Index);
    }

    #[test]
    fn indexing_a_regionless_table_checks_the_index_header() {
        let mut fx = Fx::new();
        let tr = fx.tr("Index", 2, std::vec::Vec::new(), &["Output"]);
        fx.lang(LangItem::Index, tr);
        let byte = fx.u8();
        let idx = fx.r(Mutbl::Not, byte);
        let table = fx.strukt("Table", 0, &[]);
        let t = fx.adt(table, &[]);
        let imp = fx.imp("impl Index for Table", 0, t, Some((tr, &[idx])), &[("Output", byte)], std::vec::Vec::new());
        let short = fx.func("short", 0, &[t, idx], byte, std::vec::Vec::new());
        let long = fx.func("long", 0, &[t, idx], byte, std::vec::Vec::new());
        fx.finish();
        let mut d = Decls::new();
        d.adt(table, 0);
        d.trait_(tr, 0);
        d.imp(imp, ImplHead {
            lifetimes: 0, outlives: &[], self_ty: t, self_slots: &[], trait_ref: Some((tr, &[idx], &[Region::Static])),
        });
        d.impl_assoc(imp, "Output", byte, &[]);
        let mut b = Bb::new();
        let (base, key) = (b.param("t"), b.param("k"));
        let (lhs, rhs) = (b.local(base), b.local(key));
        let tail = b.index(lhs, rhs);
        let root = b.block(&[], Some(tail));
        for (owner, region) in [(short, P0), (long, Region::Static)] {
            d.func(owner, FnHead {
                lifetimes: u32::from(region == P0), late: &[], outlives: &[], inputs: &[t, idx], output: byte, slots: &[region],
            });
            let run = crate::must_ok(fixture::run(&fx, &b.view(owner, root), &World::default(), &d, Plant::None), "selected Index impl");
            expect_outlives(&run, region == P0);
        }
    }
}

mod generic_regions {
    use super::{World, fixture::{Decls, FnHead, P0, P1, P2, WithRegions, alloc, checked}};
    use crate::lower::{At, Lower, Region, RegionFacts, TyD, Val, one_call::Production};
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{FnPtrHeader, Mutbl, Name, PNode};

    #[test]
    fn owner_projection_must_match_both_gat_and_argument_lifetimes() {
        let mut fx = Fx::new();
        let tr = fx.tr("Project", 1, Default::default(), &["Value"]);
        let t = fx.param(0);
        let u = fx.param(1);
        let subject = fx.r(Mutbl::Not, t);
        let args = fx.list(&[subject]);
        let name = Name::of("Value");
        let projection = fx.ty(PNode::ExProj { trait_: tr, name, args, term: u });
        let unit = fx.unit();
        let owner = fx.func("owner", 2, &[], unit, Default::default());
        fx.finish();
        let mut b = Bb::new();
        let root = b.block(&[], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let mut decls = Decls::new();
        decls.trait_(tr, 0);
        decls.alias(tr, "Value", 1);
        decls.func(owner, FnHead { lifetimes: 3, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });
        decls.clause(owner, 0, 0, projection, &[P0, P1]);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let facts = WithRegions { base: &World::default(), regions: &regions };
        let t = crate::must_ok(ck.types.intern(PNode::Param(0)), "intern fixture type");
        let subject = crate::must_ok(ck.types.intern(PNode::Ref(Mutbl::Not, t)), "intern fixture type");
        let args = crate::must_ok(ck.types.intern_list(&[subject]), "intern fixture type list");
        let alias = crate::must_ok(ck.types.intern(PNode::Alias { trait_: tr, name, args }), "intern fixture type");
        let reference = crate::must_ok(ck.types.intern(PNode::Ref(Mutbl::Not, alias)), "intern fixture type");
        for (gat, arg, matches) in [(P0, P1, true), (P2, P1, false), (P0, P2, false)] {
            // &'static <&'arg T as Project>::Value<'gat> implies U: 'static
            // only for the instance identified by the owner's equality.
            let mut lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
            let st = lower.universal(Region::Static);
            let ga = lower.universal(gat);
            let ar = lower.universal(arg);
            lower.origs.extend_from_slice(&[st, ga, ar]);
            crate::must_ok(lower.sig_param_bounds(TyD::of(reference), 0, root), "lower signature parameter bounds");
            let param = lower.param_origin(1);
            assert_eq!(lower.b.known_edges().contains(&(param, st)), matches, "{gat:?} {arg:?}");
        }
    }

    #[test]
    fn signature_alias_bounds_stop_at_fn_binders_and_keep_the_following_slot() {
        let mut fx = Fx::new();
        let tr = fx.tr("Project", 1, Default::default(), &["Value"]);
        let t = fx.param(0);
        let alias = fx.alias(tr, "Value", &[t]);
        let unit = fx.unit();
        let sig = fx.list(&[alias, unit]);
        let ptr = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
        let nested = fx.r(Mutbl::Not, ptr);
        let field = fx.r(Mutbl::Not, t);
        let holder = fx.strukt("Holder", 1, &[("x", field)]);
        let held = fx.adt(holder, &[alias]);
        let owner = fx.func("owner", 0, &[], unit, Default::default());
        let head = fx.func("signature", 1, &[nested, held], unit, Default::default());
        fx.finish();
        let mut b = Bb::new();
        let root = b.block(&[], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let mut decls = Decls::new();
        decls.trait_(tr, 0);
        decls.alias(tr, "Value", 1);
        decls.adt(holder, 1);
        decls.field(holder, 0, 0, field, &[P0]);
        decls.func(head, FnHead {
            lifetimes: 3, late: &[], outlives: &[], inputs: &[nested, held], output: unit,
            slots: &[P0, P1, P2, P1],
        });
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let world = World { holder: Some(holder), ..World::default() };
        let facts = WithRegions { base: &world, regions: &regions };
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        let sig = crate::must_ok(regions.sig(head), "signature regions");
        let bounds = crate::must_ok(
            lower.collect_sig_alias_outlives(ck.types.view(), sig.col, &[], root),
            "collect signature alias bounds",
        );
        // Holder<'2, Value<'1>> gives Value<'1>: '2. The earlier
        // &'0 fn(Value<'1>) cannot add Value<'1>: '0.
        assert_eq!(bounds.len(), 1);
        assert_eq!(bounds[0].0.as_slice(), &[P1]);
        assert_eq!(bounds[0].1, P2);
    }

    #[test]
    fn dyn_call_only_instantiates_the_outer_late_region() {
        let mut fx = Fx::new();
        let callable = fx.tr("Callable", 2, Default::default(), &[]);
        let unit = fx.unit();
        let owner = fx.func("owner", 0, &[], unit, Default::default());
        fx.finish();
        let mut b = Bb::new();
        let root = b.block(&[], None);
        let view = b.view(owner, root);
        let world = World { callable: Some(callable), ..World::default() };
        for nested in [false, true] {
            let mut ck = checked(&fx, &view);
            let unit = ck.expr_ty[crate::index32(root.0)];
            let byte = crate::must_ok(ck.types.intern(PNode::Uint(blaze_typeck::UintTy::U8)), "intern fixture type");
            let reference = crate::must_ok(ck.types.intern(PNode::Ref(Mutbl::Not, byte)), "intern fixture type");
            let arg = if nested {
                let sig = crate::must_ok(ck.types.intern_list(&[reference, unit]), "intern fixture type list");
                crate::must_ok(ck.types.intern(PNode::FnPtr(sig, FnPtrHeader::RUST)), "intern fixture type")
            } else {
                reference
            };
            let args = crate::must_ok(ck.types.intern_list(&[arg]), "intern fixture type list");
            let tuple = crate::must_ok(ck.types.intern(PNode::Tuple(args)), "intern fixture type");
            let params = crate::must_ok(ck.types.intern_list(&[tuple]), "intern fixture type list");
            let predicate = crate::must_ok(ck.types.intern(PNode::ExTrait(callable, params)), "intern fixture type");
            let predicates = crate::must_ok(ck.types.intern_list(&[predicate]), "intern fixture type list");
            let mut lower = Lower::<_, _, Production>::new(&view, &ck, &world, alloc());
            lower.fresh();
            let arg_ty = TyD::of(arg);
            let local = crate::must_ok(lower.temp(arg_ty, root), "allocate temporary");
            let place = lower.place_of(local);
            let actual = lower.origins(place)[0];
            let value = Val { at: At::Place(place), ty: arg_ty };
            let result = crate::must_ok(lower.temp(TyD::of(unit), root), "allocate temporary");
            let dest = lower.place_of(result);
            let slots = [Region::Static, Region::Late { binder: 3, var: 0 }];
            assert!(crate::must_ok(lower.call_through_dyn_fn(predicates, &slots, false, &[], &[value], dest, TyD::of(unit), root), "lower dynamic call"));
            let edges = lower.b.subset_edges();
            if nested {
                // A fn(&'static u8) would require a rigid placeholder to
                // outlive 'static, which cannot be discharged by inference.
                assert!(edges.iter().any(|&(_, from, to)| to == actual && lower.b.is_placeholder(from)));
            } else {
                assert!(edges.iter().any(|&(_, from, to)| from == actual && !lower.b.is_placeholder(to)));
            }
        }
    }
}

fn callback(fx: &mut Fx, input: PTy, unit: PTy) -> PTy {
    let sig = fx.list(&[input, unit]);
    fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST))
}

#[test]
fn unused_callback_still_requires_a_universally_callable_item() {
    use blaze_typeck::{ClosureParamRegion, WrittenRegion};

    let mut fx = Fx::new();
    let byte = fx.u8();
    let input = fx.r(Mutbl::Not, byte);
    let unit = fx.unit();
    let ptr = callback(&mut fx, input, unit);
    let callee = fx.func("f", 0, &[input], unit, Default::default());
    let owner = fx.func("owner", 0, &[], unit, Default::default());
    fx.finish();

    // No call can re-check the item. Reification itself must discharge the obligation.
    for cast in [false, true] {
        for placed in [false, true] {
            let mut b = Bb::new();
            let item = b.path(&["f"]);
            let mut stmts = std::vec::Vec::new();
            let operand = if placed {
                let local = b.bind("item");
                stmts.push(b.let_(local, None, item));
                b.local(local)
            } else {
                item
            };
            let rhs = if cast { expression(&mut b, operand, Expr::Cast { operand, ty: ptr }) } else { operand };
            let f = b.bind("callback");
            stmts.push(b.let_(f, Some(ptr), rhs));
            let root = b.block(&stmts, None);
            let named = [ClosureParamRegion {
                closure: rhs, param: ClosureParamRegion::WRITTEN_CALLABLE,
                path: crate::must_some(ClosureParamRegion::push_step(ClosureParamRegion::ROOT, 0), "closure parameter path"),
                own: 0, kind: WrittenRegion::Named,
            }];
            // A named target can specialize either a late-bound item or an
            // unconstrained early lifetime, including after storing the item.
            for (static_only, early, named_target) in [
                (false, false, false), (true, false, false),
                (false, false, true), (false, true, true), (true, false, true),
            ] {
                let mut view = b.view(owner, root);
                view.types = fx.t.view();
                if named_target {
                    view.closure_param_regions = &named;
                }
                let mut d = Decls::new();
                d.func(owner, FnHead { lifetimes: u32::from(named_target), late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });
                d.func(callee, FnHead {
                    lifetimes: u32::from(!static_only), late: if static_only || early { &[] } else { &[0] },
                    outlives: &[], inputs: &[input], output: unit,
                    slots: if static_only { &[Region::Static] } else { &[P0] },
                });
                let mut ck = fixture::checked(&fx, &view);
                if cast {
                    // Typeck may also file ReifyFnPointer on the operand. Exercise
                    // the cast itself with only its checked source and target.
                    assert!(ck.adjusts.column::<1>().iter().all(|k| *k == blaze_typeck::AdjustKind::ReifyFnPointer));
                    ck.adjusts = blaze_own::Soa::new_in(fixture::alloc());
                }
                let run = crate::must_ok(fixture::lower(&fx, &view, &mut ck, &World::default(), &d, Plant::None), "reify fn item");
                expect_outlives(&run, static_only);
            }
        }
    }
}

#[test]
fn reification_checks_type_outlives_even_when_the_pointer_has_no_slots() {
    // Neither the input nor the output mentions T. The only possible source
    // of the obligation on the caller's U is the item's where-clause.
    let mut fx = Fx::new();
    let unit = fx.unit();
    let param = fx.param(0);
    let byte = fx.u8();
    let sig = fx.list(&[unit]);
    let ptr = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
    let item = fx.func("require", 1, &[], unit, Default::default());
    let owner = fx.func("owner", 1, &[], unit, Default::default());
    fx.finish();
    let head = FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] };
    let mut d = Decls::new();
    d.func(owner, head);
    d.func(item, head);
    d.clause(item, 0, 0, param, &[]);
    d.type_outlives(item, 0, Region::Static);
    for arg in [byte, param] {
        let mut b = Bb::new();
        let f = b.bind("f");
        let rhs = b.path_args("require", &[arg]);
        let stmt = b.let_(f, Some(ptr), rhs);
        let root = b.block(&[stmt], None);
        let mut view = b.view(owner, root);
        view.types = fx.t.view();
        let run = crate::must_ok(fixture::run(&fx, &view, &World::default(), &d, Plant::None), "reify require::<T>");
        expect_outlives(&run, arg == param);
    }
}

#[test]
fn raw_address_preserves_the_pointees_reference() {
    for mutbl in [Mutbl::Not, Mutbl::Mut] {
        let mut fx = Fx::new();
        let byte = fx.u8();
        let input = fx.r(Mutbl::Not, byte);
        let ptr = fx.ty(PNode::Ptr(mutbl, input));
        let owner = fx.func("address", 0, &[input], ptr, Default::default());
        fx.finish();
        let mut b = Bb::new();
        let x = b.param_mut("x");
        let operand = b.local(x);
        let addr = expression(&mut b, operand, Expr::RawRef { mutbl, operand });
        let root = b.block(&[], Some(addr));
        // Shortening a &'static u8 pointee is valid only through *const.
        for (source, output, rejected) in [
            (P0, P0, false),
            (P0, Region::Static, true),
            (Region::Static, P0, mutbl == Mutbl::Mut),
        ] {
            let mut d = Decls::new();
            d.func(owner, FnHead {
                lifetimes: 1, late: if source == P0 { &[0] } else { &[] },
                outlives: &[], inputs: &[input], output: ptr, slots: &[source, output],
            });
            let run = crate::must_ok(fixture::run(&fx, &b.view(owner, root), &World::default(), &d, Plant::None), "raw address");
            expect_outlives(&run, rejected);
        }
    }
}

#[test]
fn callback_field_checks_writes_and_opens_the_binder_on_reads() {
    let mut fx = Fx::new();
    let byte = fx.u8();
    let arg = fx.r(Mutbl::Not, byte);
    let unit = fx.unit();
    let ptr = callback(&mut fx, arg, unit);
    let key = fx.strukt("Callbacks", 0, &[("f", ptr)]);
    let callbacks = fx.adt(key, &[]);
    let write = fx.func("write", 0, &[callbacks, ptr], unit, Default::default());
    let read = fx.func("read", 0, &[callbacks, arg], ptr, Default::default());
    fx.finish();
    let world = World { callbacks: Some(key), ..World::default() };
    let mut d = Decls::new();
    d.adt(key, 0);
    d.field(key, 0, 0, ptr, &[Region::Late { binder: 0, var: 0 }]);
    d.func(write, FnHead {
        lifetimes: 0, late: &[], outlives: &[], inputs: &[callbacks, ptr], output: unit, slots: &[Region::Static],
    });
    d.func(read, FnHead {
        lifetimes: 1, late: &[0], outlives: &[], inputs: &[callbacks, arg], output: ptr, slots: &[P0, P0],
    });

    // An already materialized pointer bypasses item reification.
    for indirect in [false, true] {
        let mut b = Bb::new();
        let s = b.param_mut("s");
        let f = b.param("static_only");
        let base = b.local(s);
        let field = b.field_expr(base, "f");
        let lhs = if indirect {
            let borrow = b.borrow(Mutbl::Mut, field);
            b.deref_expr(borrow)
        } else {
            field
        };
        let rhs = b.local(f);
        let store = b.assign_expr(lhs, rhs);
        let stmt = b.semi(store);
        let root = b.block(&[stmt], None);
        let bad = crate::must_ok(fixture::run(&fx, &b.view(write, root), &world, &d, Plant::None), "field assignment");
        expect_outlives(&bad, true);
    }

    // fn read<'a>(s: Callbacks, x: &'a u8) -> fn(&'a u8) { (s.f)(x); s.f }
    let mut b = Bb::new();
    let s = b.param("s");
    let x = b.param("x");
    let base = b.local(s);
    let f = b.field_expr(base, "f");
    let value = b.local(x);
    let call = b.call(f, &[value]);
    let stmt = b.semi(call);
    let base = b.local(s);
    let returned = b.field_expr(base, "f");
    let root = b.block(&[stmt], Some(returned));
    let good = crate::must_ok(fixture::run(&fx, &b.view(read, root), &world, &d, Plant::None), "field call and specialization");
    expect_outlives(&good, false);
}

#[test]
fn missing_head_cannot_hide_an_explicit_generic_argument() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let t = fx.param(0);
    let generic = fx.func("generic", 1, &[], unit, Default::default());
    let plain = fx.func("plain", 0, &[], unit, Default::default());
    let owner = fx.func("owner", 1, &[], unit, Default::default());
    fx.finish();
    let head = FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] };
    let mut d = Decls::new();
    d.func(owner, head);
    for item in [plain, generic] {
        let mut b = Bb::new();
        let path = if item == generic { b.path_args("generic", &[t]) } else { b.path(&["plain"]) };
        let call = b.call(path, &[]);
        let root = b.block(&[], Some(call));
        let mut view = b.view(owner, root);
        view.types = fx.t.view();
        let run = fixture::run(&fx, &view, &World::default(), &d, Plant::None);
        if item == generic {
            assert!(matches!(crate::must_err(run, "generic::<T>() needs a head").form,
                Form::RegionsUnread { item: missing, why: UnreadWhy::NoHead } if missing == generic));
            d.func(generic, head);
            let known = crate::must_ok(fixture::run(&fx, &view, &World::default(), &d, Plant::None), "declared generic");
            expect_outlives(&known, false);
        } else {
            expect_outlives(&crate::must_ok(run, "plain() is closed"), false);
        }
    }
}

#[test]
fn object_without_trait_arguments_still_checks_the_selected_impl_and_trait() {
    use blaze_typeck::{AdjustKind, Projected, Selected};

    #[derive(Clone, Copy, Debug)]
    enum Bound { Header, ImplWhere, Supertrait }

    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let unsize = fx.tr("Unsize", 2, Default::default(), &[]);
    fx.lang(LangItem::Unsize, unsize);
    let marker = fx.tr("Marker", 1, Default::default(), &[]);
    let byte = fx.u8();
    let field = fx.r(Mutbl::Not, byte);
    let holder = fx.strukt("Holder", 0, &[("x", field)]);
    let h = fx.adt(holder, &[]);
    let imp = fx.imp("impl Marker for Holder", 0, h, Some((marker, &[])), &[], Default::default());
    let input = fx.r(Mutbl::Not, h);
    let pred = fx.ty(PNode::ExTrait(marker, List::EMPTY));
    let preds = fx.list(&[pred]);
    let object = fx.ty(PNode::Dynamic(preds));
    let output = fx.r(Mutbl::Not, object);
    let owner = fx.func("erase", 0, &[input], output, Default::default());
    let subject = fx.param(0);
    let unit = fx.unit();
    fx.finish();
    let world = World { holder: Some(holder), ..World::default() };
    let mut b = Bb::new();
    let x = b.param("x");
    let value = b.local(x);
    let root = b.block(&[], Some(value));
    let view = b.view(owner, root);
    for bound in [Bound::Header, Bound::ImplWhere, Bound::Supertrait] {
        for inner in [P0, Region::Static] {
            let mut d = Decls::new();
            d.adt(holder, 1);
            d.field(holder, 0, 0, field, &[P0]);
            d.trait_(marker, 0);
            if matches!(bound, Bound::Supertrait) {
                // Give Marker its own Self: 'static clause.
                d.func(marker, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[], output: unit, slots: &[] });
                d.clause(marker, 0, 0, subject, &[]);
                d.type_outlives(marker, 0, Region::Static);
            }
            d.imp(imp, ImplHead {
                lifetimes: u32::from(!matches!(bound, Bound::Header)),
                outlives: if matches!(bound, Bound::ImplWhere) { &[(P0, Region::Static)] } else { &[] },
                self_ty: h, self_slots: if matches!(bound, Bound::Header) { &[Region::Static] } else { &[P0] },
                trait_ref: Some((marker, &[], &[])),
            });
            d.func(owner, FnHead {
                lifetimes: 1, late: &[0], outlives: &[], inputs: &[input], output, slots: &[P0, inner, P0, P0],
            });
            let mut ck = fixture::checked(&fx, &view);
            let pos = crate::must_some(ck.adjusts.column::<1>().iter().position(|k| *k == AdjustKind::Unsize), "object adjustment");
            let expr = ck.adjusts.column::<0>()[pos];
            // Typeck can omit the marker row on an adjustment. Supply its unique
            // witness here so a refusal for a missing row cannot pass this test.
            if !ck.call_selections(expr).iter().any(|r| r.trait_ == marker) {
                let ty = crate::must_ok(ck.types.intern(PNode::Adt(holder, List::EMPTY)), "holder");
                let args = crate::must_ok(ck.types.intern_list(&[ty]), "marker args");
                let at = crate::must_ok(u32::try_from(ck.call_selections(expr).len()), "fixture index fits u32");
                ck.selected.push(Projected {
                    expr, at, trait_: marker, name: None,
                    args, selected: Selected::Impl { imp, args: List::EMPTY }, global_env: true,
                });
                ck.selected.sort_unstable_by_key(|r| (r.expr, r.at));
            }
            let run = fixture::lower(&fx, &view, &mut ck, &world, &d, Plant::None)
                .unwrap_or_else(|why| panic!("{bound:?} at {inner:?}: {why:?}"));
            expect_outlives(&run, inner == P0);
        }
    }
}
