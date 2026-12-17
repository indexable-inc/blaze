//! Regression tests through type checking, region lowering and linear flow.

mod linear_cases {
    use std::vec::Vec;

    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{Expr, ExprId, ItemKey, LangItem, Lit, Mutbl, PNode, PTy};

    use super::super::adversarial_soundness_tests::AdvFacts;
    use super::super::region_fixture::{Decls, FnHead, P0, WithRegions, alloc, checked};
    use crate::lower::linear::{
        Callee, HOLDS_LINEAR, Holds, LinearAdt, LinearFacts, LinearKind, LinearOutcome, Mark, check_linear,
    };

    // Slot is an ordinary enum holding a linear token. S is itself linear,
    // though neither its non-Copy a field nor its Copy b field is linear.
    struct World {
        fx: Fx,
        decls: Decls,
        slot: ItemKey,
        token: ItemKey,
        shell: ItemKey,
        plain: ItemKey,
        is_some: ItemKey,
        is_none: ItemKey,
        branch: ItemKey,
        partial: ItemKey,
        mutate: ItemKey,
    }

    impl LinearFacts for World {
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            let is_enum = k == self.slot;
            let mark = if k == self.token || k == self.shell {
                Mark::Linear
            } else if is_enum || k == self.plain {
                Mark::None
            } else {
                return None;
            };
            Some(LinearAdt {
                mark,
                drop_boundary: false,
                holds: Holds { fixed: if is_enum { HOLDS_LINEAR } else { 0 }, ..Holds::default() },
                is_enum,
                variants: if is_enum { 2 } else { 1 },
                boxed: false,
                holder: false,
            })
        }

        fn field_count(&self, k: ItemKey, v: u32) -> Option<u32> {
            (v < self.adt(k)?.variants).then_some(if k == self.slot { v } else if k == self.shell { 2 } else { 0 })
        }

        fn field(&self, k: ItemKey, v: u32, f: u32) -> Option<Holds> {
            (f < self.field_count(k, v)?).then_some(self.adt(k)?.holds)
        }

        fn callee(&self, k: ItemKey) -> Callee {
            if k == self.is_some || k == self.is_none {
                let on_true = u32::from(k == self.is_some);
                Callee::Discriminates { adt: self.slot, on_true, on_false: 1 - on_true }
            } else {
                Callee::Plain
            }
        }

        fn owner_consumes(&self) -> bool {
            false
        }
    }

    impl World {
        fn new() -> Self {
            let mut fx = Fx::new();
            let mut decls = Decls::new();
            let copy = fx.tr("Copy", 1, Vec::new(), &[]);
            fx.lang(LangItem::Copy, copy);
            let boolean = fx.ty(PNode::Bool);
            fx.imp("impl Copy for bool", 0, boolean, Some((copy, &[])), &[], Vec::new());
            let unit = fx.unit();
            let token = fx.strukt("Tok", 0, &[]);
            let tok = fx.adt(token, &[]);
            let (slot, _) = fx.enum_("Slot", 0, &[("Empty", &[]), ("Full", &[tok])]);
            let opt = fx.adt(slot, &[]);
            let shared = fx.r(Mutbl::Not, opt);
            let unique = fx.r(Mutbl::Mut, opt);
            let plain = fx.strukt("Plain", 0, &[]);
            let a = fx.adt(plain, &[]);
            let shell = fx.strukt("S", 0, &[("a", a), ("b", boolean)]);
            let s = fx.adt(shell, &[]);
            for k in [token, slot, plain, shell] {
                decls.adt(k, 0);
            }
            decls.field(slot, 1, 0, tok, &[]);
            decls.field(shell, 0, 0, a, &[]);
            decls.field(shell, 0, 1, boolean, &[]);
            let mut declare = |name: &str, inputs: &[PTy], output: PTy, borrowed: bool| {
                let k = fx.func(name, 0, inputs, output, Vec::new());
                decls.func(k, FnHead {
                    lifetimes: u32::from(borrowed),
                    late: if borrowed { &[0] } else { &[] },
                    outlives: &[],
                    inputs,
                    output,
                    slots: if borrowed { &[P0] } else { &[] },
                });
                k
            };
            let is_some = declare("is_some", &[shared], boolean, true);
            let is_none = declare("is_none", &[shared], boolean, true);
            declare("fill", &[unique], unit, true);
            declare("observe", &[boolean], unit, false);
            declare("consume", &[opt], unit, false);
            declare("finish", &[s], unit, false);
            let branch = declare("branch", &[opt], unit, false);
            let partial = declare("partial", &[s, a], unit, false);
            let mutate = declare("mutate", &[], unit, false);
            fx.finish();
            Self { fx, decls, slot, token, shell, plain, is_some, is_none, branch, partial, mutate }
        }

        fn check(&self, owner: ItemKey, b: &Bb, root: ExprId, expected: Option<LinearKind>) {
            let view = b.view(owner, root);
            let mut ck = checked(&self.fx, &view);
            let regions = self.decls.lay(self.fx.t.view(), &mut ck.types);
            let mut facts = AdvFacts::default();
            facts.s_adt = Some(self.shell);
            let with = WithRegions { base: &facts, regions: &regions };
            let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, self, None, alloc()), "linear flow") else {
                panic!("skipped a body containing a linear type");
            };
            assert!(fs.iter().map(|f| f.kind).eq(expected), "expected {expected:?}, got {fs:?}");
        }
    }

    #[test]
    fn a_boolean_match_does_not_assign_true_to_its_first_arm() {
        let w = World::new();
        for (guarded, consume_full, wildcard, first) in [
            (false, false, false, false), (true, false, true, false), (false, true, false, false),
            (false, true, true, true), (false, true, true, false), (true, true, true, true),
        ] {
            let mut b = Bb::new();
            let slot = b.param("slot");
            let test = b.path(&["is_some"]);
            let x = b.local(slot);
            let r = b.borrow(Mutbl::Not, x);
            let condition = b.call(test, &[r]);
            let literal = b.lit_pat(Lit::Bool(first));
            let consume = b.path(&["consume"]);
            let x = b.local(slot);
            let taken = b.call(consume, &[x]);
            let untouched = b.block(&[], None);
            let rest = if wildcard { b.wild() } else { b.lit_pat(Lit::Bool(!first)) };
            let (a, z) = if consume_full == first { (taken, untouched) } else { (untouched, taken) };
            let guard = guarded.then(|| b.bool());
            let root = b.match_guarded(condition, &[(literal, guard, a), (rest, None, z)]);
            w.check(w.branch, &b, root, (guarded || !consume_full).then_some(LinearKind::Dropped));
        }

        // One wildcard arm proves neither polarity, even on is_none().
        let mut b = Bb::new();
        let slot = b.param("slot");
        let test = b.path(&["is_none"]);
        let x = b.local(slot);
        let r = b.borrow(Mutbl::Not, x);
        let condition = b.call(test, &[r]);
        let any = b.wild();
        let empty = b.block(&[], None);
        let root = b.match_(condition, &[(any, empty)]);
        w.check(w.branch, &b, root, Some(LinearKind::Dropped));
    }

    #[test]
    fn a_variant_test_expires_when_a_call_can_write_the_receiver() {
        let w = World::new();
        for mutate in [false, true] {
            let mut b = Bb::new();
            let slot = b.param_mut("slot");
            let test = b.path(&["is_some"]);
            let x = b.local(slot);
            let r = b.borrow(Mutbl::Not, x);
            let result = b.call(test, &[r]);
            let saved = b.bind("saved");
            let mut stmts = Vec::new();
            stmts.push(b.let_(saved, None, result));
            if mutate {
                let fill = b.path(&["fill"]);
                let x = b.local(slot);
                let r = b.borrow(Mutbl::Mut, x);
                let call = b.call(fill, &[r]);
                stmts.push(b.semi(call));
            }
            let condition = b.local(saved);
            let consume = b.path(&["consume"]);
            let x = b.local(slot);
            let taken = b.call(consume, &[x]);
            let then = b.block(&[], Some(taken));
            let branch = b.if_(condition, then, None);
            let root = b.block(&stmts, Some(branch));
            w.check(w.branch, &b, root, mutate.then_some(LinearKind::Dropped));
        }
    }

    #[test]
    fn moving_one_plain_field_does_not_discharge_a_linear_struct() {
        let w = World::new();
        for (replace, consume) in [(false, false), (true, false), (true, true)] {
            let mut b = Bb::new();
            let s = b.param_mut("s");
            let other = b.param("other");
            let x = b.local(s);
            let field = b.field_expr(x, "a");
            let a = b.bind("a");
            let mut stmts = Vec::new();
            stmts.push(b.let_(a, None, field));
            if replace {
                let x = b.local(s);
                let dst = b.field_expr(x, "a");
                let src = b.local(other);
                let write = b.assign_expr(dst, src);
                stmts.push(b.semi(write));
            }
            if consume {
                let finish = b.path(&["finish"]);
                let x = b.local(s);
                let call = b.call(finish, &[x]);
                stmts.push(b.semi(call));
            }
            let root = b.block(&stmts, None);
            w.check(w.partial, &b, root, (!consume).then_some(LinearKind::Dropped));
        }

        // Full destructuring consumes the shell. Rebuilding it restores the obligation.
        for (all, rebuild) in [(false, false), (true, false), (true, true)] {
            let mut b = Bb::new();
            let s = b.param_mut("s");
            let other = b.param("other");
            let a = b.bind("a");
            let pattern = if all {
                let flag = b.bind("b");
                b.struct_pat(&["S"], &[("a", a), ("b", flag)], false)
            } else {
                b.struct_pat(&["S"], &[("a", a)], true)
            };
            let x = b.local(s);
            let destructure = b.let_(pattern, None, x);
            let root = if rebuild {
                let x = b.local(s);
                let dst = b.field_expr(x, "a");
                let src = b.local(other);
                let write = b.assign_expr(dst, src);
                b.block(&[destructure], Some(write))
            } else {
                b.block(&[destructure], None)
            };
            w.check(w.partial, &b, root, (!all || rebuild).then_some(LinearKind::Dropped));
        }
    }

    #[test]
    fn a_mutable_call_can_create_a_token_without_receiving_one() {
        use Route::{Binding, Direct, Moved, Projected, Reborrow, Scalar};
        #[derive(Clone, Copy)]
        enum Route {
            Direct,
            Binding,
            Moved,
            Reborrow,
            Projected,
            Scalar,
        }

        let w = World::new();
        for route in [Direct, Binding, Moved, Reborrow, Projected, Scalar] {
            let mut b = Bb::new();
            let slot = b.bind_mut("slot");
            let empty = b.path(&["Slot", "Empty"]);
            let mut stmts = Vec::new();
            stmts.push(b.let_(slot, None, empty));
            let x = b.local(slot);
            let loan = b.borrow(Mutbl::Mut, x);
            let arg = match route {
                Direct => loan,
                Binding | Moved | Reborrow => {
                    let r = b.bind("r");
                    stmts.push(b.let_(r, None, loan));
                    let x = b.local(r);
                    if matches!(route, Moved) {
                        let second = b.bind("second");
                        stmts.push(b.let_(second, None, x));
                        b.local(second)
                    } else if matches!(route, Reborrow) {
                        let referent = b.deref_expr(x);
                        b.borrow(Mutbl::Mut, referent)
                    } else {
                        x
                    }
                }
                Projected | Scalar => {
                    let flag = b.bool();
                    let pair = b.tuple(&[loan, flag]);
                    let binding = b.bind_mut("pair");
                    stmts.push(b.let_(binding, None, pair));
                    let base = b.local(binding);
                    let index = if matches!(route, Scalar) { 1 } else { 0 };
                    let field = b.field_expr(base, if index == 0 { "0" } else { "1" });
                    b.exprs[field.ix()] = Expr::TupleField { base, index };
                    field
                }
            };
            let scalar = matches!(route, Scalar);
            let fill = b.path(&[if scalar { "observe" } else { "fill" }]);
            let call = b.call(fill, &[arg]);
            let root = b.block(&stmts, Some(call));
            w.check(w.mutate, &b, root, (!scalar).then_some(LinearKind::Dropped));
        }

        // An empty slot alone never incurs an obligation.
        let mut b = Bb::new();
        let slot = b.bind_mut("slot");
        let empty = b.path(&["Slot", "Empty"]);
        let init = b.let_(slot, None, empty);
        let root = b.block(&[init], None);
        w.check(w.mutate, &b, root, None);
    }

    #[test]
    fn writing_through_a_reference_changes_what_a_later_call_can_fill() {
        let w = World::new();
        for forwarded in [false, true] {
            let mut b = Bb::new();
            let mut stmts = Vec::new();
            let a = b.bind_mut("a");
            let other = b.bind_mut("other");
            for slot in [a, other] {
                let empty = b.path(&["Slot", "Empty"]);
                stmts.push(b.let_(slot, None, empty));
            }
            let x = b.local(a);
            let loan = b.borrow(Mutbl::Mut, x);
            let r = b.bind_mut("r");
            stmts.push(b.let_(r, None, loan));
            let x = b.local(r);
            let loan = b.borrow(Mutbl::Mut, x);
            let p = b.bind("p");
            stmts.push(b.let_(p, None, loan));
            let x = b.local(other);
            let mut rhs = b.borrow(Mutbl::Mut, x);
            if forwarded {
                let saved = b.bind("saved");
                stmts.push(b.let_(saved, None, rhs));
                rhs = b.local(saved);
            }
            let x = b.local(p);
            let dst = b.deref_expr(x);
            let write = b.assign_expr(dst, rhs);
            stmts.push(b.semi(write));
            // fill(r) can now create a token in other. Consuming a cannot discharge it.
            let fill = b.path(&["fill"]);
            let arg = b.local(r);
            let call = b.call(fill, &[arg]);
            stmts.push(b.semi(call));
            let consume = b.path(&["consume"]);
            let arg = b.local(a);
            let call = b.call(consume, &[arg]);
            let root = b.block(&stmts, Some(call));
            w.check(w.mutate, &b, root, Some(LinearKind::Dropped));
        }
    }
}

mod await_cases {
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{List, Mutbl, Name, PNode};

    use super::super::coroutine_tests::{await_value::ValueFacts, declare};
    use super::super::region_fixture::{Decls, P0, WithRegions, alloc, checked};
    use crate::lower::{AwaitUnrelated, Facts, Lower, Region, one_call::Production};

    #[derive(Clone, Copy)]
    enum Head {
        OpaqueOtherOutput,
        OtherProjection,
        Job,
        GenericJob,
        OrdinaryWrapper,
        PinnedBox,
        NestedBox,
    }

    // Keep the erased output type identical in all cases. The object's own lifetime
    // differs from the term's, so accepting the whole object column also fails the test.
    fn output(head: Head) -> Result<std::vec::Vec<Region>, AwaitUnrelated> {
        let mut fx = Fx::new();
        let future = fx.tr("Future", 1, Default::default(), &["Output"]);
        let self_ty = fx.param(0);
        let bound = fx.bound(future, &[self_ty]);
        let job = fx.tr("Job", if matches!(head, Head::GenericJob) { 2 } else { 1 }, std::vec![bound], &[]);
        let other = fx.tr("Other", 1, Default::default(), &["Output"]);
        let pin = fx.strukt("Pin", 1, &[]);
        let owned_box = fx.strukt("Box", 1, &[]);
        let wrapper = fx.strukt("MyWrap", 1, &[]);
        let byte = fx.u8();
        let term = fx.r(Mutbl::Not, byte);
        let name = Name::of("Output");
        let mut decls = Decls::new();
        decls.trait_(job, 0);
        for trait_ in [future, other] {
            decls.trait_(trait_, 0);
            decls.alias(trait_, "Output", 0);
        }
        let (ty, slots): (_, &[Region]) = match head {
            Head::OpaqueOtherOutput => {
                let key = fx.opaque_key("open::opaque");
                let opaque = fx.ty(PNode::Opaque(key, List::EMPTY));
                let args = fx.list(&[opaque]);
                let clause = fx.ty(PNode::ExProj { trait_: other, name, args, term });
                decls.opaque(key, 1);
                decls.opaque_clause(key, 1, 0, 0, clause, &[P0, Region::Static]);
                (opaque, &[P0])
            }
            Head::OtherProjection | Head::Job | Head::GenericJob | Head::OrdinaryWrapper | Head::PinnedBox | Head::NestedBox => {
                let principal = if matches!(head, Head::Job | Head::GenericJob) { job } else { future };
                let trait_ = if matches!(head, Head::OtherProjection) { other } else { future };
                // dyn Job<&'0 u8, Output = &'static u8> + '0
                let args = if matches!(head, Head::GenericJob) { fx.list(&[term]) } else { List::EMPTY };
                let tr = fx.ty(PNode::ExTrait(principal, args));
                let proj = fx.ty(PNode::ExProj { trait_, name, args: List::EMPTY, term });
                let preds = fx.list(&[tr, proj]);
                let object = fx.ty(PNode::Dynamic(preds));
                let ty = if matches!(head, Head::OrdinaryWrapper) {
                    fx.adt(wrapper, &[object])
                } else {
                    let boxed = fx.adt(owned_box, &[object]);
                    let pinned = fx.adt(pin, &[boxed]);
                    if matches!(head, Head::NestedBox) {
                        let outer = fx.adt(owned_box, &[pinned]);
                        fx.adt(pin, &[outer])
                    } else {
                        pinned
                    }
                };
                let slots: &[Region] = if matches!(head, Head::GenericJob) {
                    &[P0, P0, Region::Static]
                } else {
                    &[P0, Region::Static]
                };
                (ty, slots)
            }
        };
        let open = fx.func("open", 0, &[], ty, Default::default());
        declare(&mut decls, open, &[], ty, slots);
        let unit = fx.unit();
        let owner = fx.func("owner", 0, &[], unit, Default::default());
        fx.finish();
        let mut b = Bb::new();
        let root = b.block(&[], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let base = ValueFacts { future, pin: Some(pin), owned_box: Some(owned_box) };
        let facts = WithRegions { base: &base, regions: &regions };
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        let sig = crate::must_ok(facts.sig(open), "declared return type");
        crate::must_ok(lower.opaque_output(sig, root), "readable head").map(|(_, slots)| slots.to_vec())
    }

    #[test]
    fn opaque_output_requires_the_future_trait() {
        assert!(matches!(output(Head::OpaqueOtherOutput), Err(AwaitUnrelated::OpaqueOutputUnread { .. })));
    }

    #[test]
    fn dynamic_output_checks_the_projection_even_for_a_future_subtrait() {
        assert_eq!(output(Head::OtherProjection), Err(AwaitUnrelated::NoWrittenReturn));
        assert_eq!(output(Head::Job), Ok(std::vec![Region::Static]));
        assert_eq!(output(Head::GenericJob), Ok(std::vec![Region::Static]));
    }

    #[test]
    fn dynamic_output_peels_only_known_pointer_wrappers() {
        assert_eq!(output(Head::OrdinaryWrapper), Err(AwaitUnrelated::NoWrittenReturn));
        assert_eq!(output(Head::PinnedBox), Ok(std::vec![Region::Static]));
        assert_eq!(output(Head::NestedBox), Ok(std::vec![Region::Static]));
    }
}

mod closure_cases {
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{CaptureKind, ClosureKind, Mutbl};
    use crate::lower::{External, lower_closure_with_kind};
    use super::super::adversarial_soundness_tests::AdvFacts;
    use super::super::region_fixture::{Decls, FnHead, P0, WithRegions, alloc, checked};

    // fn f<'a>(p: (&'a u8,)) { [move] || { &p; }; }
    // Compare the actual checked tuple with several possible input columns. An associated
    // type can normalize to &u8 without promising that its argument lifetime is the result's.
    fn capture_ties(by_move: bool, kind: ClosureKind) {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let byte = fx.u8();
        let r = fx.r(Mutbl::Not, byte);
        let input = fx.tuple(&[r]);
        let tr = fx.tr("Project", 1, std::vec![], &["Item"]);
        let alias = fx.alias(tr, "Item", &[byte]);
        let projected = fx.tuple(&[alias]);
        let other = fx.u16();
        let different_ref = fx.r(Mutbl::Not, other);
        let mismatch = fx.tuple(&[different_ref]);
        let owner = fx.func("f", 0, &[input], unit, std::vec![]);
        fx.finish();

        let mut b = Bb::new();
        let p = b.param("p");
        let x = b.local(p);
        let borrowed = b.borrow(Mutbl::Not, x);
        let read = b.semi(borrowed);
        let inner = b.block(&[read], None);
        let closure = if by_move { b.move_closure(&[], inner) } else { b.closure(&[], inner) };
        let stmt = b.semi(closure);
        let root = b.block(&[stmt], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let field = crate::must_some(ck.env_fields_by::<blaze_typeck::Places>(closure).next(), "p is captured");
        assert!(field.is_whole());
        assert_eq!(field.how, if by_move { CaptureKind::ByValue } else { CaptureKind::ByRef });

        for (declared, matches) in [(input, true), (projected, false), (mismatch, false)] {
            let mut heads = Decls::new();
            heads.trait_(tr, 0);
            heads.alias(tr, "Item", 1);
            heads.func(owner, FnHead { lifetimes: 1, late: &[], outlives: &[], inputs: &[declared], output: unit, slots: &[P0] });
            let regions = heads.lay(fx.t.view(), &mut ck.types);
            let facts = WithRegions { base: &AdvFacts::default(), regions: &regions };
            let flow = crate::must_ok(lower_closure_with_kind(&view, &ck, closure, kind, &facts, alloc()), "lower closure");
            let origin = |what| flow.externals.iter().find_map(|&(o, w)| (w == what).then_some(o));
            let known = flow.lowered.flow.known.as_slice();
            let tied = |o| origin(External::OwnerParam(0)).is_some_and(|u| known.contains(&(o, u)) && known.contains(&(u, o)));
            let value = crate::must_some(origin(External::Capture(u32::from(!by_move))), "captured tuple lifetime");
            assert_eq!(tied(value), matches, "declared {declared:?}, kind {kind:?}");
            if !by_move {
                assert!(!tied(crate::must_some(origin(External::Capture(0)), "capture reference")));
                assert_eq!(origin(External::Env), None);
            } else if kind == ClosureKind::FnOnce {
                assert_eq!(origin(External::Env), None);
            } else {
                assert!(!tied(crate::must_some(origin(External::Env), "environment reference")));
            }
        }
    }

    #[test]
    fn shared_capture_skips_the_wrapper_when_tying_owner_regions() {
        capture_ties(false, ClosureKind::Fn);
        capture_ties(false, ClosureKind::FnOnce);
    }

    #[test]
    fn equal_slot_counts_do_not_tie_an_unnormalized_alias_to_a_capture() {
        capture_ties(true, ClosureKind::Fn);
        capture_ties(true, ClosureKind::FnMut);
        capture_ties(true, ClosureKind::FnOnce);
    }
}

mod context_cases {
    use super::super::adversarial_soundness_tests::AdvFacts;
    use super::super::region_fixture::{Decls, FnHead, WithRegions, checked};
    use crate::lower::linear::{
        Callee, DropWithCandidate, DropWithFlowEnv, Holds, LinearAdt, LinearFacts,
        LinearKind, LinearOutcome, Mark, check_linear,
    };
    use blaze_typeck::drop_with::BindingForm;
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{ItemKey, LangItem, PNode, PTy, PTys};

    #[test]
    fn incomplete_scope_intersection_is_not_a_drop_environment() {
        use blaze_flow::flow::{FlowBuilder, Operand, Place, Span};
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = FlowBuilder::new_in(1, 0, alloc);
        let bb = b.block();
        b.start(bb);
        let span = Span { lo: 0, hi: 1 };
        b.assign(Place(0), Operand::Const, span);
        b.ret(span);
        let flow = crate::must_ok(b.finish(), "single block");
        assert!(DropWithFlowEnv::build_with_limit(&flow, &[], alloc, 1).is_some());
        assert!(DropWithFlowEnv::build_with_limit(&flow, &[], alloc, 0).is_none());
    }

    struct Heads {
        token: ItemKey,
        context: ItemKey,
        by_value: bool,
        linear_context: bool,
    }

    impl LinearFacts for Heads {
        fn adt(&self, k: ItemKey) -> Option<LinearAdt> {
            Some(LinearAdt {
                mark: if k == self.token || (self.linear_context && k == self.context) {
                    Mark::Linear
                } else {
                    Mark::None
                },
                drop_boundary: false, holds: Holds::default(), is_enum: false,
                variants: 1, boxed: false, holder: false,
            })
        }
        fn field(&self, k: ItemKey, v: u32, field: u32) -> Option<Holds> {
            (field < self.field_count(k, v)?).then_some(Holds::default())
        }
        fn field_count(&self, k: ItemKey, _: u32) -> Option<u32> {
            Some(if k == self.context { 2 } else { 0 })
        }
        fn callee(&self, _: ItemKey) -> Callee {
            Callee::Plain
        }
        fn owner_consumes(&self) -> bool {
            false
        }
        fn may_have_drop_with(&self, tys: PTys<'_>, ty: PTy) -> bool {
            matches!(tys.node(ty), Ok(PNode::Adt(k, _)) if k == self.token)
        }
        fn resolve_drop_with_tracking(
            &self, tys: PTys<'_>, _: PTy, candidates: &[DropWithCandidate],
            used: &mut dyn FnMut(u32, bool) -> Result<(), LinearKind>,
        ) -> Option<Result<(), LinearKind>> {
            let binding = candidates.iter().find(|c| {
                c.form == BindingForm::Owned
                    && matches!(tys.node(c.base_ty), Ok(PNode::Adt(k, _)) if k == self.context)
            });
            Some(match binding {
                None => Err(LinearKind::DropWithMissing),
                Some(c) if !c.initialized => Err(LinearKind::DropWithUninitialized),
                Some(c) => used(c.local, self.by_value),
            })
        }
    }

    #[test]
    fn drop_with_requires_a_whole_context_and_moves_it_only_by_value() {
        let mut fx = Fx::new();
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        fx.lang(LangItem::Copy, copy);
        let unit = fx.unit();
        let flag = fx.ty(PNode::Bool);
        let part = fx.strukt("Part", 0, &[]);
        let part_ty = fx.adt(part, &[]);
        let context = fx.strukt("Context", 0, &[("a", part_ty), ("b", part_ty)]);
        let ctx_ty = fx.adt(context, &[]);
        let token = fx.strukt("Token", 0, &[]);
        let tok_ty = fx.adt(token, &[]);
        let owner = fx.func("owner", 0, &[ctx_ty, flag], unit, [].into());
        let make = fx.func("make", 0, &[], tok_ty, [].into());
        let take = fx.func("take", 0, &[ctx_ty], unit, [].into());
        let consume = fx.func("consume", 0, &[tok_ty], unit, [].into());
        let t = fx.param(0);
        let pair = fx.array(t, 2);
        let make_pair = fx.func("make_pair", 1, &[t], pair, [].into());
        fx.finish();

        let mut decls = Decls::new();
        for k in [token, context, part] {
            decls.adt(k, 0);
        }
        for i in 0..2 {
            decls.field(context, 0, i, part_ty, &[]);
        }
        for (k, inputs, output) in [
            (owner, &[ctx_ty, flag][..], unit), (make, &[][..], tok_ty), (take, &[ctx_ty][..], unit),
            (consume, &[tok_ty][..], unit), (make_pair, &[t][..], pair),
        ] {
            decls.func(k, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs, output, slots: &[] });
        }
        let mut facts = AdvFacts::default();
        facts.s_adt = Some(context);

        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        enum Case { Single, Partial, Twice, Joined, LaterUse, ConditionalDrop, OneClosure, TwoClosures }
        use Case::{ConditionalDrop, Joined, LaterUse, OneClosure, Partial, Single, Twice, TwoClosures};
        for (case, by_value, reject) in [
            (Single, true, false), (Partial, true, true), (Twice, true, true),
            (Joined, true, true), (LaterUse, true, true), (Twice, false, false),
            (LaterUse, false, false), (ConditionalDrop, true, true),
            (OneClosure, true, false), (TwoClosures, true, true), (TwoClosures, false, false),
        ] {
            let mut b = Bb::new();
            let ctx = b.param("ctx");
            let cond = b.param("cond");
            let make_token = |b: &mut Bb, name: &str| {
                let f = b.path(&["make"]);
                let init = b.call(f, &[]);
                let pat = b.bind(name);
                (b.let_(pat, None, init), pat)
            };
            let (first, first_pat) = make_token(&mut b, "first");
            let root = match case {
                Single => b.block(&[first], None),
                OneClosure | TwoClosures => {
                    let x = b.local(first_pat);
                    let borrow = b.borrow(blaze_typeck::Mutbl::Not, x);
                    let read = b.semi(borrow);
                    let body = b.block(&[read], None);
                    let closure = b.move_closure(&[], body);
                    // Two distinct closure expressions would have different types.
                    let array = if case == TwoClosures {
                        let make = b.path(&["make_pair"]);
                        b.call(make, &[closure])
                    } else {
                        b.array(&[closure])
                    };
                    let drop_array = b.semi(array);
                    b.block(&[first, drop_array], None)
                }
                ConditionalDrop => {
                    // On the true edge there is no destructor to consume ctx.
                    let condition = b.local(cond);
                    let f = b.path(&["consume"]);
                    let arg = b.local(first_pat);
                    let call = b.call(f, &[arg]);
                    let branch = b.block(&[], Some(call));
                    let test = b.if_(condition, branch, None);
                    let stmt = b.semi(test);
                    b.block(&[first, stmt], None)
                }
                Partial => {
                    let base = b.local(ctx);
                    let field = b.field_expr(base, "a");
                    let part = b.bind("taken");
                    let moved = b.let_(part, None, field);
                    b.block(&[moved, first], None)
                }
                Twice => {
                    let (second, _) = make_token(&mut b, "second");
                    b.block(&[first, second], None)
                }
                Joined => {
                    let condition = b.local(cond);
                    let branch = b.block(&[first], None);
                    let test = b.if_(condition, branch, None);
                    let stmt = b.semi(test);
                    let (second, _) = make_token(&mut b, "second");
                    b.block(&[stmt, second], None)
                }
                LaterUse => {
                    let inner = b.block(&[first], None);
                    let stmt = b.semi(inner);
                    let f = b.path(&["take"]);
                    let arg = b.local(ctx);
                    let call = b.call(f, &[arg]);
                    b.block(&[stmt], Some(call))
                }
            };
            let view = b.view(owner, root);
            let mut ck = checked(&fx, &view);
            let regions = decls.lay(fx.t.view(), &mut ck.types);
            let with = WithRegions { base: &facts, regions: &regions };
            let heads = Heads { token, context, by_value, linear_context: case == ConditionalDrop };
            let alloc = blaze_own::testing::heap().alloc();
            let LinearOutcome::Checked(fs) = crate::must_ok(check_linear(&view, &ck, &with, &heads, None, alloc), "context flow") else { panic!("unchecked context flow") };
            if case == ConditionalDrop {
                assert!(fs.iter().any(|f| f.kind == LinearKind::DropWithMissing), "{case:?}: {fs:?}");
                assert!(fs.iter().any(|f| f.kind == LinearKind::Dropped), "{case:?}: {fs:?}");
            } else if reject {
                assert!(fs.iter().any(|f| f.kind == LinearKind::DropWithUninitialized), "{case:?}: {fs:?}");
            } else {
                assert!(fs.is_empty(), "{case:?}: {fs:?}");
            }
        }
    }
}

mod payload_cases {
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{ItemKey, List, Name, PNode};
    use crate::lower::linear::{
        Callee, Holds, LinearAdt, LinearFacts, LinearKind, LinearOutcome, Mark, NotChecked, check_linear,
    };
    use super::super::adversarial_soundness_tests::AdvFacts;
    use super::super::region_fixture::{Decls, FnHead, WithRegions, alloc, checked};

    struct Token(Option<ItemKey>);

    impl LinearFacts for Token {
        fn adt(&self, key: ItemKey) -> Option<LinearAdt> {
            (self.0 == Some(key)).then_some(LinearAdt {
                mark: Mark::Linear, drop_boundary: false, holds: Holds::default(),
                is_enum: false, variants: 1, boxed: false, holder: false,
            })
        }
        fn field(&self, _: ItemKey, _: u32, _: u32) -> Option<Holds> {
            None
        }
        fn field_count(&self, _: ItemKey, _: u32) -> Option<u32> {
            Some(0)
        }
        fn callee(&self, _: ItemKey) -> Callee {
            Callee::Plain
        }
        fn owner_consumes(&self) -> bool {
            false
        }
    }

    #[test]
    fn linear_gate_walks_erased_arguments_predicates_and_future_storage() {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let tok = fx.strukt("Tok", 0, &[]);
        let key = fx.opaque_key("Hidden");
        let owner = fx.func("gate", 0, &[], unit, std::vec::Vec::new());
        fx.finish();
        let mut b = Bb::new();
        let root = b.block(&[], None);
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let plain = ck.expr_ty[root.ix()];
        let value = crate::must_ok(ck.types.intern(PNode::Adt(tok, List::EMPTY)), "intern fixture type");
        let args = crate::must_ok(ck.types.intern_list(&[value]), "intern fixture type list");
        let name = Name::of("Item");
        let principal = crate::must_ok(ck.types.intern(PNode::ExTrait(key, args)), "intern fixture type");
        let projection = crate::must_ok(ck.types.intern(PNode::ExProj { trait_: key, name, args: List::EMPTY, term: value }), "intern fixture type");
        let projection_args = crate::must_ok(ck.types.intern(PNode::ExProj { trait_: key, name, args, term: plain }), "intern fixture type");
        let facts = AdvFacts::default();
        // Withhold the token's summary. Reaching it must refuse at the gate,
        // before any lowering or dependence on a synthetic signature.
        for node in [
            PNode::Opaque(key, args),
            PNode::Alias { trait_: key, name, args },
            PNode::Dynamic(crate::must_ok(ck.types.intern_list(&[principal]), "intern fixture type list")),
            PNode::Dynamic(crate::must_ok(ck.types.intern_list(&[projection]), "intern fixture type list")),
            PNode::Dynamic(crate::must_ok(ck.types.intern_list(&[projection_args]), "intern fixture type list")),
            PNode::Future(root, plain, value),
            PNode::Coroutine { owner: key, ordinal: 0, args },
            PNode::Closure { owner: key, ordinal: 0, args },
        ] {
            ck.expr_ty[root.ix()] = crate::must_ok(ck.types.intern(node), "intern fixture type");
            assert!(matches!(check_linear(&view, &ck, &facts, &Token(None), None, alloc()),
                Err(NotChecked::Fact { adt, .. }) if adt == tok), "{node:?}");
        }
        ck.expr_ty[root.ix()] = crate::must_ok(ck.types.intern(PNode::Future(root, value, plain)), "intern fixture type");
        assert!(matches!(check_linear(&view, &ck, &facts, &Token(None), None, alloc()),
            Ok(LinearOutcome::NoLinear)), "an output is not a capture");

        let mut deep = value;
        for _ in 0..129 {
            let list = crate::must_ok(ck.types.intern_list(&[deep]), "intern fixture type list");
            deep = crate::must_ok(ck.types.intern(PNode::Opaque(key, list)), "intern fixture type");
        }
        ck.expr_ty[root.ix()] = deep;
        assert!(matches!(check_linear(&view, &ck, &facts, &Token(Some(tok)), None, alloc()),
            Err(NotChecked::Bound { limit: 128, .. })));
    }

    #[test]
    fn moving_a_tuple_into_an_erased_binding_keeps_its_unprojected_token() {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let tok = fx.strukt("Tok", 0, &[]);
        let value = fx.adt(tok, &[]);
        let tuple = fx.tuple(&[value]);
        let key = fx.opaque_key("Hidden");
        let owner = fx.func("erase", 0, &[tuple], unit, std::vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.adt(tok, 0);
        decls.opaque(key, 0);
        decls.alias(key, "Hidden", 0);
        decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[tuple], output: unit, slots: &[] });
        let mut b = Bb::new();
        let x = b.param("x");
        let source = b.local(x);
        let y = b.bind("y");
        let binding = b.let_(y, None, source);
        let root = b.block(&[binding], None);
        let view = b.view(owner, root);
        for node in [
            PNode::Opaque(key, List::EMPTY),
            PNode::Alias { trait_: key, name: Name::of("Hidden"), args: List::EMPTY },
        ] {
            let mut ck = checked(&fx, &view);
            // Keep the source concrete and the binding unnormalized, exactly
            // where same_up_to_alias permits the lowering to emit a move.
            let hidden = crate::must_ok(ck.types.intern(node), "intern fixture type");
            ck.local_ty[y.ix()] = hidden;
            ck.pat_ty[y.ix()] = hidden;
            let regions = decls.lay(fx.t.view(), &mut ck.types);
            let facts = AdvFacts::default();
            let with = WithRegions { base: &facts, regions: &regions };
            let result = crate::must_ok(check_linear(&view, &ck, &with, &Token(Some(tok)), None, alloc()), "erase");
            let LinearOutcome::Checked(fs) = result else { panic!("skipped {node:?}") };
            assert!(fs.iter().any(|f| f.kind == LinearKind::Dropped), "{node:?}: {fs:?}");
        }
    }

    #[test]
    fn destructuring_a_moved_tuple_discharges_the_covered_parent() {
        let mut fx = Fx::new();
        let tok = fx.strukt("Tok", 0, &[]);
        let value = fx.adt(tok, &[]);
        let pair = fx.tuple(&[value, value]);
        let owner = fx.func("roundtrip", 0, &[pair], pair, std::vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.adt(tok, 0);
        decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[pair], output: pair, slots: &[] });
        let mut b = Bb::new();
        let t = b.param("t");
        let source = b.local(t);
        let tmp = b.bind("tmp");
        let moved = b.let_(tmp, None, source);
        let x = b.bind("x");
        let y = b.bind("y");
        let pat = b.tuple_pat(&[x, y]);
        let input = b.local(tmp);
        let split = b.let_(pat, None, input);
        let left = b.local(x);
        let right = b.local(y);
        let output = b.tuple(&[left, right]);
        let root = b.block(&[moved, split], Some(output));
        let view = b.view(owner, root);
        let mut ck = checked(&fx, &view);
        let regions = decls.lay(fx.t.view(), &mut ck.types);
        let facts = AdvFacts::default();
        let with = WithRegions { base: &facts, regions: &regions };
        let result = crate::must_ok(check_linear(&view, &ck, &with, &Token(Some(tok)), None, alloc()), "tuple transfer");
        let LinearOutcome::Checked(fs) = result else { panic!("skipped linear tuple") };
        assert!(fs.is_empty(), "both fields were returned: {fs:?}");
    }

    #[test]
    fn deep_move_keeps_obligations_beyond_the_projection_buffer() {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let tok = fx.strukt("Tok", 0, &[]);
        let token = fx.adt(tok, &[]);
        let mut ty = token;
        for _ in 0..33 {
            ty = fx.tuple(&[ty]);
        }
        let owner = fx.func("deep", 0, &[token], unit, std::vec::Vec::new());
        fx.finish();
        let mut decls = Decls::new();
        decls.adt(tok, 0);
        decls.func(owner, FnHead { lifetimes: 0, late: &[], outlives: &[], inputs: &[ty], output: unit, slots: &[] });
        for project_source in [true, false] {
            let mut b = Bb::new();
            let x = b.param("x");
            let y = b.bind("y");
            let source = b.local(x);
            let binding = b.let_(y, None, source);
            // A wildcard leaf is skipped by tuple lowering. Borrow the leaf
            // instead so all 33 projections exist and the token remains owned.
            let leaf = b.bind_ref("leaf", blaze_typeck::Mutbl::Not);
            let place = b.local(if project_source { x } else { y });
            let mention = b.let_(leaf, None, place);
            let stmts = if project_source { [mention, binding] } else { [binding, mention] };
            let root = b.block(&stmts, None);
            // Typeck's independent immovable walk refuses moves at depth 32.
            // Check the leaf-level body, then wrap its pattern and checked
            // types together to exercise the borrow checker's own path limit.
            let mut ck = checked(&fx, &b.view(owner, root));
            let mut wrapped = ck.pat_ty[x.ix()];
            let mut pat = leaf;
            let non_binding = crate::must_ok(ck.types.intern(PNode::Error), "intern fixture type");
            for _ in 0..33 {
                pat = b.tuple_pat(&[pat]);
                let elems = crate::must_ok(ck.types.intern_list(&[wrapped]), "intern fixture type list");
                wrapped = crate::must_ok(ck.types.intern(PNode::Tuple(elems)), "intern fixture type");
                ck.pat_ty.push(wrapped);
                ck.local_ty.push(non_binding);
            }
            for p in [x, y] {
                ck.pat_ty[p.ix()] = wrapped;
                ck.local_ty[p.ix()] = wrapped;
            }
            ck.expr_ty[source.ix()] = wrapped;
            ck.expr_ty[place.ix()] = wrapped;
            let mut view = b.view(owner, root);
            let mut rows = view.stmts.to_vec();
            let blaze_typeck::Stmt::Let { pat: target, .. } = &mut rows[mention.ix()] else { panic!("leaf binding") };
            *target = pat;
            view.stmts = &rows;
            let regions = decls.lay(fx.t.view(), &mut ck.types);
            let facts = AdvFacts::default();
            let with = WithRegions { base: &facts, regions: &regions };
            let result = crate::must_ok(check_linear(&view, &ck, &with, &Token(Some(tok)), None, alloc()), "deep transfer");
            let LinearOutcome::Checked(fs) = result else { panic!("skipped deep projection") };
            assert!(fs.iter().any(|f| f.kind == LinearKind::Dropped), "project_source={project_source}: {fs:?}");
        }
    }
}
