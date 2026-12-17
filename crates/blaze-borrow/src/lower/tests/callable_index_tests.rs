//! Callable provenance must survive indexing, including ambiguous or malformed patterns.

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{Expr, FnPtrHeader, Mutbl, PNode, PatId};

use crate::lower::{Form, Lower, LowerCause, OneRuleWhy, Plant, Refusal, Region, one_call::Production};
use super::adversarial_soundness_tests::AdvFacts;
use super::region_fixture::{Decls, FnHead, P0, WithRegions, alloc, checked, run};

#[test]
fn straight_line_parameter_calls_leave_field_sources_lazy() {
    // A lifetime-bearing input forces signature tracing even though the result is unit.
    let mut fx = Fx::new();
    let byte = fx.u8();
    let arg = fx.r(Mutbl::Not, byte);
    let unit = fx.unit();
    let sig = fx.list(&[arg, unit]);
    let ptr = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
    let owner = fx.func("repeat", 0, &[ptr, arg], unit, Default::default());
    fx.finish();
    let mut decls = Decls::new();
    decls.func(owner, FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[ptr, arg], output: unit, slots: &[P0, P0] });
    let mut b = Bb::new();
    let f = b.param("f");
    let x = b.param("x");
    let mut stmts = std::vec::Vec::new();
    for _ in 0..128 {
        let y = b.bind("y");
        let value = b.local(x);
        stmts.push(b.let_(y, None, value));
        let callee = b.local(f);
        let input = b.local(y);
        let call = b.call(callee, &[input]);
        stmts.push(b.semi(call));
    }
    let root = b.block(&stmts, None);
    let view = b.view(owner, root);
    let mut ck = checked(&fx, &view);
    let regions = decls.lay(fx.t.view(), &mut ck.types);
    let facts = WithRegions { base: &AdvFacts::default(), regions: &regions };
    let mut lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
    crate::must_ok(lower.run(), "lower parameter calls");
    assert_eq!(lower.stats.calls_by_signature, 128);
    assert_eq!(lower.stats.calls_unified, 0);
    assert!(lower.pat_fields.get().is_none());
    let flow = crate::must_ok(lower.take_flow(crate::lower::range_of(&view, root)), "finish flow");
    // Taking the completed flow leaves a fresh builder without a block.
    let range = crate::lower::range_of(&view, root);
    assert_eq!(lower.take_flow(range).err(), Some(Refusal { form: Form::Builder, range }));
    let block = lower.b.block();
    let form = Form::OneRule {
        callee: owner,
        why: OneRuleWhy::FactRefused(LowerCause::Builder(blaze_flow::FlowError::UnfilledBlock(block))),
    };
    assert_eq!(lower.take_flow(range).err(), Some(Refusal { form, range }));
    crate::must_ok(lower.verify_copy_unknown(&flow), "copyable arguments");
    let record = crate::must_ok(blaze_flow::record::check(&flow, alloc()), "bounded flow");
    assert!(record.moves.is_empty() && record.borrows.is_empty());
}

#[test]
fn named_and_positional_fields_require_one_source() {
    let mut fx = Fx::new();
    let byte = fx.u8();
    let named = fx.strukt("Named", 0, &[("a", byte), ("b", byte)]);
    let pair = fx.tuple_strukt("Pair", 0, &[byte, byte]);
    fx.use_path("Pair", blaze_typeck::Def::Ctor { adt: pair, variant: 0, kind: blaze_typeck::CtorKind::Tuple });
    let s = fx.adt(named, &[]);
    let t = fx.adt(pair, &[]);
    let unit = fx.unit();
    let owner = fx.func("fields", 0, &[s, t], unit, Default::default());
    fx.finish();
    let mut facts = AdvFacts::default();
    facts.s_adt = Some(named);
    facts.pair_adt = Some(pair);
    let mut b = Bb::new();
    let n = b.param("n");
    let p = b.param("p");
    let a = b.bind("a");
    let named_pat = b.struct_pat(&["Named"], &[("a", a)], true);
    let n_value = b.local(n);
    let first = b.let_(named_pat, None, n_value);
    let skip = b.wild();
    let y = b.bind("y");
    let pair_pat = b.variant_pat(&["Pair"], &[skip, y]);
    let p_value = b.local(p);
    let second = b.let_(pair_pat, None, p_value);
    let root = b.block(&[first, second], None);
    let mut view = b.view(owner, root);
    let ck = checked(&fx, &view);
    {
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        assert_eq!(lower.pat_field_source(a), Ok(Some((named, 0, 0))));
        assert_eq!(lower.pat_field_source(y), Ok(Some((pair, 0, 1))));
    }
    // Plant a second source for the same binding without changing either parent definition.
    let shared = [a, y];
    view.pat_lists = &shared;
    let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
    assert_eq!(lower.pat_field_source(a), Ok(None));
    assert_eq!(lower.binding_tuple_init(a, true), Ok(None));
    assert_eq!(lower.pat_field_source(y), Ok(Some((pair, 0, 1))));
}

#[test]
fn binding_sources_distinguish_annotations_tuple_positions_and_invalid_patterns() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let owner = fx.func("bindings", 0, &[], unit, Default::default());
    fx.finish();
    let facts = AdvFacts::default();
    let mut b = Bb::new();
    let a = b.bind("a");
    let va = b.tuple(&[]);
    let plain = b.let_(a, None, va);
    let c = b.bind("c");
    let vc = b.tuple(&[]);
    let typed = b.let_(c, Some(unit), vc);
    let x = b.bind("x");
    let y = b.bind("y");
    let pair = b.tuple_pat(&[x, y]);
    let left = b.local(a);
    let right = b.local(c);
    let init = b.tuple(&[left, right]);
    let split = b.let_(pair, None, init);
    let root = b.block(&[plain, typed, split], None);
    let mut view = b.view(owner, root);
    view.types = fx.t.view();
    let ck = checked(&fx, &view);
    {
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        assert_eq!(lower.binding_tuple_init(a, false), Ok(Some((va, None))));
        assert_eq!(lower.binding_tuple_init(c, false), Ok(None));
        assert_eq!(lower.binding_tuple_init(c, true), Ok(Some((vc, None))));
        assert_eq!(lower.binding_tuple_init(x, false), Ok(Some((init, Some(0)))));
        assert_eq!(lower.binding_tuple_init(y, false), Ok(Some((init, Some(1)))));
    }
    for (bad, form) in [(PatId(u32::MAX), Form::Malformed), (pair, Form::Bound)] {
        let planted = [x, bad];
        let mut broken = b.view(owner, root);
        broken.pat_lists = &planted;
        let lower = Lower::<_, _, Production>::new(&broken, &ck, &facts, alloc());
        assert_eq!(crate::must_err(lower.binding_tuple_init(y, true), "invalid pattern").form, form);
        assert_eq!(lower.binding_tuple_init(c, false), Ok(None));
    }
}

#[test]
fn direct_assignments_check_even_an_overwritten_middle_leaf() {
    let mut fx = Fx::new();
    let byte = fx.u8();
    let arg = fx.r(Mutbl::Not, byte);
    let unit = fx.unit();
    let sig = fx.list(&[arg, unit]);
    let ptr = fx.ty(PNode::FnPtr(sig, FnPtrHeader::RUST));
    let short = fx.func("short", 0, &[arg], unit, Default::default());
    let long = fx.func("long", 0, &[arg], unit, Default::default());
    let owner = fx.func("caller", 0, &[arg], unit, Default::default());
    fx.finish();
    let mut decls = Decls::new();
    let head = FnHead { lifetimes: 1, late: &[0], outlives: &[], inputs: &[arg], output: unit, slots: &[P0] };
    decls.func(owner, head);
    decls.func(short, head);
    decls.func(long, FnHead { lifetimes: 0, late: &[], slots: &[Region::Static], ..head });
    for middle in ["short", "long"] {
        let mut b = Bb::new();
        let x = b.param("x");
        let f = b.bind_mut("f");
        let init = b.path(&["short"]);
        let mut stmts = std::vec![b.let_(f, Some(ptr), init)];
        for name in [middle, "short"] {
            let lhs = b.local(f);
            let rhs = b.path(&[name]);
            let assign = b.assign_expr(lhs, rhs);
            stmts.push(b.semi(assign));
        }
        let callee = b.local(f);
        let input = b.local(x);
        let call = b.call(callee, &[input]);
        let root = b.block(&stmts, Some(call));
        let mut view = b.view(owner, root);
        view.types = fx.t.view();
        let result = crate::must_ok(run(&fx, &view, &AdvFacts::default(), &decls, Plant::None), "lower all leaves");
        assert_eq!(result.stats.calls_by_signature, 3);
        if middle == "short" {
            assert!(result.lines.is_empty(), "{:?}", result.lines);
        } else {
            assert!(result.lines.iter().any(|line| line.contains("UnprovenOutlives")), "{:?}", result.lines);
        }
    }
}

#[test]
fn match_and_closure_queries_keep_distinct_uniqueness_rules() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let owner = fx.func("sites", 0, &[], unit, Default::default());
    fx.finish();
    let facts = AdvFacts::default();
    let mut b = Bb::new();
    let root = b.block(&[], None);
    let ck = checked(&fx, &b.view(owner, root));

    // Append synthetic sites sharing node IDs. These syntax queries only read captures from ck.
    let iter = b.bind_mut("iter");
    let local = b.local(iter);
    let borrow = b.borrow(Mutbl::Mut, local);
    let head = b.tuple(&[]);
    let into_iter = b.lang(blaze_typeck::LangItem::IntoIterIntoIter);
    let init = b.call(into_iter, &[head]);
    b.match_(init, &[(iter, root), (iter, root)]);

    let p = b.bind("p");
    let wild = b.wild();
    let pair = b.tuple_pat(&[wild, p]);
    let closure = b.closure(&[pair], root);
    let mut direct = closure;
    for _ in 0..40 {
        let outer = b.deref_expr(direct);
        b.exprs[crate::index32(outer.0)] = Expr::Paren(direct);
        direct = outer;
    }
    let wrapped = b.borrow(Mutbl::Not, direct);
    let receiver = b.tuple(&[]);
    let first = b.method(head, "wrapped", &[wrapped]);
    b.method(receiver, "direct", &[direct]);
    b.method(head, "later", &[closure]);
    {
        let view = b.view(owner, root);
        let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
        assert_eq!(lower.binding_tuple_init(iter, true), Ok(None));
        assert_eq!(lower.for_loop_iter_head(borrow), Ok(Some(head)));
        let site = crate::must_ok(lower.callable_index().closure(p), "valid callable index");
        let (_, site) = crate::must_some(site, "closure site for binding");
        assert_eq!(site.call, Some((first, 1)));
        assert_eq!(lower.closure_param_call_receiver_for_leaves(p), Ok(Some((receiver, Some(1)))));
    }
    b.match_(init, &[(iter, root)]);
    let view = b.view(owner, root);
    let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
    assert_eq!(lower.for_loop_iter_head(borrow), Ok(None));
}

#[test]
fn nested_wildcard_mentions_distinguish_deep_places_dereferences_and_cycles() {
    let mut fx = Fx::new();
    let unit = fx.unit();
    let owner = fx.func("outer", 0, &[], unit, Default::default());
    fx.finish();
    let mut b = Bb::new();
    let root = b.block(&[], None);
    let ck = checked(&fx, &b.view(owner, root));
    let outer = b.bind("outer");
    let mut place = b.local(outer);
    for _ in 0..40 {
        let next = b.deref_expr(place);
        b.exprs[crate::index32(next.0)] = Expr::Paren(place);
        place = next;
    }
    let deref = b.deref_expr(place);
    let cycle = b.deref_expr(place);
    b.exprs[crate::index32(cycle.0)] = Expr::Paren(cycle);
    let view = b.view(owner, root);
    let facts = AdvFacts::default();
    let lower = Lower::<_, _, Production>::new(&view, &ck, &facts, alloc());
    assert_eq!(lower.is_uncaptured_place_no_deref(place), Ok(true));
    assert_eq!(lower.is_uncaptured_place_no_deref(deref), Ok(false));
    assert_eq!(crate::must_err(lower.is_uncaptured_place_no_deref(cycle), "cyclic place").form, Form::Bound);
    assert_eq!(crate::must_err(lower.is_place_expr(cycle), "cyclic expression").form, Form::Bound);
}
