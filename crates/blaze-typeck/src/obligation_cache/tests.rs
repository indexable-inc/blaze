use blaze_own::testing::heap;

use super::SharedObligationCache;
use crate::fixture::Fx;
use crate::ids::{ItemKey, List};
use crate::infer::FactCache;
use crate::instance::select_owning;
use crate::portable::{PNode, PTy, PortableTys};
use crate::world::{Question, ReadList, Reads, Shape};
use crate::{CheckError, Goal, InferCtx, Malformed, ResolveError, TyView, TypeCtx};

fn marker() -> (Fx, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let tr = fx.tr("Marker", 1, Default::default(), &[]);
    let b = fx.ty(PNode::Bool);
    let tuple = fx.tuple(&[b]);
    let imp = fx.imp("for (bool,)", 0, tuple, Some((tr, &[])), &[], Default::default());
    fx.finish();
    (fx, tr, imp)
}

fn tuple(types: &mut PortableTys<'_>) -> PTy {
    let b = types.intern(PNode::Bool).expect("bool");
    let l = types.intern_list(&[b]).expect("elements");
    types.intern(PNode::Tuple(l)).expect("(bool,)")
}

/// Each lookup gets a fresh recorder, even in one inference context. Comparing
/// the final lists checks both question identity and answer digests.
fn select(
    fx: &Fx, cx: &mut InferCtx<'_>, tr: ItemKey, imp: ItemKey, types: &mut PortableTys<'_>, arg: PTy,
) -> ReadList<'static> {
    let alloc = heap().alloc();
    let mut reads = Reads::new_in(fx, alloc);
    assert_eq!(select_owning(cx, &mut reads, None, tr, &[arg], types), Ok(Some((imp, List::EMPTY))));
    let (kept, _) = reads.finish(alloc);
    kept
}

#[test]
fn selection_replays_the_same_reads_locally_and_across_pools() {
    let alloc = heap().alloc();
    let (mut fx, tr, imp) = marker();
    fx.impl_scope = Some(1);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    let mut first = InferCtx::post_analysis_in(alloc);
    let mut a = PortableTys::new_in(alloc);
    let x = tuple(&mut a);
    let cold = select(&fx, &mut first, tr, imp, &mut a, x);
    assert_eq!(first.obligations.hits, 0);
    let questions = cold.rows.column::<0>();
    assert_eq!(questions.len(), 5);
    for q in [
        Question::ImplsOf(tr, Shape::Tuple(1)), Question::ImplsOf(tr, Shape::Param),
        Question::ImplHeader(imp), Question::TraitDef(tr), Question::Predicates(imp),
    ] {
        assert!(questions.contains(&q));
    }
    assert_eq!(cold, select(&fx, &mut first, tr, imp, &mut a, x));
    assert_eq!(first.obligations.local_hits, 1);

    let mut second = InferCtx::post_analysis_in(alloc);
    let mut b = PortableTys::new_in(alloc);
    b.intern(PNode::Char).expect("offset portable numbering");
    let y = tuple(&mut b);
    assert_ne!(x, y);
    let ch = second.mk(TyView::Char).expect("char");
    let list = second.mk_list(&[ch]).expect("offset inference numbering");
    second.mk(TyView::Tuple(list)).expect("unrelated tuple");
    assert_eq!(cold, select(&fx, &mut second, tr, imp, &mut b, y));
    assert_eq!((second.obligations.hits, second.obligations.local_hits), (1, 0));

    fx.impl_scope = Some(2);
    assert_eq!(cold, select(&fx, &mut second, tr, imp, &mut b, y));
    assert_eq!(second.obligations.hits, 1, "changing scope invalidates both levels");
    let args = second.mk_list(&[ch]).expect("assumption");
    second.assume(Goal::Trait { trait_: tr, args }).expect("nonempty param env");
    let mut reads = Reads::new_in(&fx, alloc);
    assert_eq!(select_owning(&mut second, &mut reads, None, tr, &[y], &mut b), Ok(Some((imp, List::EMPTY))));
    assert_eq!(second.obligations.hits, 1, "assumptions bypass the empty-env proof");
}

#[test]
fn same_crate_stretch_requires_scope_even_without_an_attached_table() {
    let alloc = heap().alloc();
    let (mut fx, tr, imp) = marker();
    let mut types = PortableTys::new_in(alloc);
    let arg = tuple(&mut types);
    let mut facts = FactCache::new_in(alloc);
    facts.begin_body_reuse(ItemKey(100));
    let mut first = InferCtx::analysis_with_facts_in(alloc, facts);
    let cold = select(&fx, &mut first, tr, imp, &mut types, arg);
    let mut facts = first.into_facts();
    facts.end_body_reuse(true);
    for (body, scope, hits) in [(101, None, 0), (102, Some(0), 0), (103, Some(0), 1)] {
        fx.impl_scope = scope;
        facts.begin_body_reuse(ItemKey(body));
        let mut cx = InferCtx::analysis_with_facts_in(alloc, facts);
        assert_eq!(cold, select(&fx, &mut cx, tr, imp, &mut types, arg));
        assert_eq!((cx.obligations.hits, cx.obligations.local_hits), (hits, 0));
        facts = cx.into_facts();
        facts.end_body_reuse(true);
    }

    // No fingerprint here. The old singleton witness must fail when the
    // same trait is served in a world without the impl.
    let mut other = Fx::new();
    assert_eq!(other.tr("Marker", 1, Default::default(), &[]), tr);
    other.finish();
    facts.begin_body_reuse(ItemKey(104));
    let mut last = InferCtx::analysis_with_facts_in(alloc, facts);
    let mut reads = Reads::new_in(&other, alloc);
    assert_eq!(select_owning(&mut last, &mut reads, None, tr, &[arg], &mut types), Ok(None));
    assert_eq!(last.obligations.hits, 0);
    last.facts.end_body_reuse(true);
}

#[test]
fn cyclic_where_clause_and_unresolved_input_never_publish_a_selection() {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let tr = fx.tr("Recursive", 1, Default::default(), &[]);
    let b = fx.ty(PNode::Bool);
    let clause = fx.bound(tr, &[b]);
    fx.imp("recursive", 0, b, Some((tr, &[])), &[], [clause].into());
    fx.finish();
    fx.impl_scope = Some(1);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    let mut types = PortableTys::new_in(alloc);
    let arg = types.intern(PNode::Bool).expect("bool");
    let hole = types.intern(PNode::Infer).expect("inference hole");
    for _ in 0..2 {
        let mut cx = InferCtx::post_analysis_in(alloc);
        let mut reads = Reads::new_in(&fx, alloc);
        let result = select_owning(&mut cx, &mut reads, None, tr, &[arg], &mut types);
        assert!(!matches!(result, Ok(Some(_))));
        assert_eq!(
            select_owning(&mut cx, &mut reads, None, tr, &[hole], &mut types),
            Err(ResolveError::Check(CheckError::Malformed(Malformed::InstanceImportInfer { node: hole }))),
        );
        assert_eq!(cx.obligations.hits, 0);
        assert!(cx.obligations.slots.is_empty());
    }
}

#[test]
fn structural_fulfillment_replays_across_rollback_and_fresh_contexts() {
    use crate::{Cause, LangItem, Obligation};
    let alloc = heap().alloc();
    for lang in [LangItem::Sized, LangItem::Send, LangItem::Sync, LangItem::Copy] {
        let mut fx = Fx::new();
        let tr = fx.tr("Builtin", 1, Default::default(), &[]);
        fx.lang(lang, tr);
        if matches!(lang, LangItem::Send | LangItem::Sync) {
            fx.auto(tr);
        }
        let unit = fx.unit();
        fx.finish();
        fx.impl_scope = Some(19);
        fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
        let mut cold = None;
        for pass in 0..2 {
            let mut reads = Reads::new_in(&fx, alloc);
            let mut cx = InferCtx::analysis_in(alloc);
            let empty = cx.mk_list(&[]).expect("empty");
            let ty = cx.mk(TyView::Tuple(empty)).expect("unit");
            let args = cx.mk_list(&[ty]).expect("goal");
            let ob = Obligation { goal: Goal::Trait { trait_: tr, args }, cause: Cause::Body };
            for _ in 0..2 {
                let s = cx.snapshot();
                cx.register(ob).expect("register");
                cx.select_all(&mut reads).expect("select");
                assert_eq!(cx.next_error(), None);
                cx.rollback_to(s);
            }
            // Only the first (cold) context filled its own solver facts.
            assert_eq!(reads.structural_hit.is_some(), pass == 0);
            let (kept, _) = reads.finish(alloc);
            assert!(kept.holds(&Question::TraitDef(tr)));
            if let Some(first) = &cold {
                assert_eq!(first, &kept);
            } else {
                cold = Some(kept);
            }
        }
        // The instance entry uses post-analysis mode and its own witness.
        assert_eq!(crate::holds(&fx, tr, &[unit], &fx.t, alloc), Ok(true));
        let cache = fx.obligation_cache.as_ref().expect("table");
        let mut reads = Reads::new_in(&fx, alloc);
        let hit = cache.holds(&mut reads, tr, fx.t.view(), &[unit], alloc, |_| {
            panic!("a recorded structural proof must skip solving")
        });
        assert_eq!(hit, Ok(true));
        assert_eq!(Some(reads.finish(alloc).0), cold);
    }
}

#[test]
fn nested_misses_and_hits_both_feed_the_outer_witness() {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let outer = fx.tr("Outer", 1, Default::default(), &[]);
    let inner = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(crate::LangItem::Sized, inner);
    let unit = fx.unit();
    fx.impl_scope = Some(1);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    fx.finish();
    let cache = fx.obligation_cache.as_ref().expect("table");
    for warm in [false, true] {
        if warm {
            assert_eq!(crate::holds(&fx, inner, &[unit], &fx.t, alloc), Ok(true));
        }
        let mut reads = Reads::new_in(&fx, alloc);
        // The question was already heard before capture began.
        assert!(reads.trait_def(inner).expect("inner").is_some());
        reads.structural_reads = Some(blaze_own::Box::new_in(super::Witness::new(), alloc));
        assert!(reads.trait_def(outer).expect("outer").is_some());
        let answer = cache.holds(&mut reads, inner, fx.t.view(), &[unit], alloc, |r| {
            assert!(!warm, "the inner hit must replay its reads");
            Ok(r.trait_def(inner)?.is_some())
        });
        assert_eq!(answer, Ok(true));
        let witness = reads.structural_reads.take().expect("outer still active");
        assert!(witness.covers(outer) && witness.covers(inner));
        let mut replay = Reads::new_in(&fx, alloc);
        assert_eq!(witness.replay(&mut replay), Ok(true));
        assert_eq!(reads.finish(alloc).0, replay.finish(alloc).0);
    }
}

#[test]
fn a_nested_candidate_invalidates_the_entire_structural_witness() {
    let alloc = heap().alloc();
    let (mut fx, tr, imp) = marker();
    fx.impl_scope = Some(1);
    let cache = SharedObligationCache::new_in(heap().shared());
    let arg = tuple(&mut fx.t);
    let mut reads = Reads::new_in(&fx, alloc);
    reads.structural_reads = Some(blaze_own::Box::new_in(super::Witness::new(), alloc));
    assert!(reads.trait_def(tr).expect("trait").is_some());
    let answer = cache.holds(&mut reads, tr, fx.t.view(), &[arg], alloc, |r| {
        assert_eq!(r.impls_of(tr, Shape::Tuple(1))?, &[imp]);
        Ok(false)
    });
    assert_eq!(answer, Ok(false));
    assert!(reads.structural_reads.is_none());
}

#[test]
fn negative_auto_impl_in_a_new_scope_blocks_a_prior_structural_proof() {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let tr = fx.tr("Send", 1, Default::default(), &[]);
    fx.lang(crate::LangItem::Send, tr);
    fx.auto(tr);
    let unit = fx.unit();
    fx.impl_scope = Some(1);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    fx.finish();
    assert_eq!(crate::holds(&fx, tr, &[unit], &fx.t, alloc), Ok(true));
    let imp = fx.imp("negative", 0, unit, Some((tr, &[])), &[], Default::default());
    fx.set_polarity(imp, crate::ImplPolarity::Negative);
    fx.impl_scope = Some(2);
    fx.finish();
    for _ in 0..2 {
        assert_eq!(crate::holds(&fx, tr, &[unit], &fx.t, alloc), Ok(false));
    }
}

#[test]
fn drop_preserves_header_and_trait_reads_and_rejects_overlap() {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let tr = fx.tr("Drop", 1, Default::default(), &[]);
    let adt = fx.strukt("Guard", 0, &[]);
    let ty = fx.adt(adt, &[]);
    let imp = fx.imp("drop", 0, ty, Some((tr, &[])), &[], Default::default());
    fx.finish();
    let arity = Question::TraitDef(tr);
    fx.withhold(arity);
    assert_eq!(crate::adt_drop_impl(&fx, tr, adt, alloc), Err(ResolveError::Missing(arity)));
    fx.impl_scope = Some(3);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    assert_eq!(crate::adt_drop_impl(&fx, tr, adt, alloc), Err(ResolveError::Missing(arity)));
    fx.clear_withheld();
    assert_eq!(crate::adt_drop_impl(&fx, tr, adt, alloc), Ok(Some(imp)));
    let cache = fx.obligation_cache.as_ref().expect("table");
    let mut reads = Reads::new_in(&fx, alloc);
    assert_eq!(reads.impls_of(tr, Shape::Adt(adt)).expect("bucket"), &[imp]);
    assert_eq!(cache.drop_header(&mut reads, 3, tr, adt, imp), Ok(Some(imp)));
    let mut direct = Reads::new_in(&fx, alloc);
    direct.impls_of(tr, Shape::Adt(adt)).expect("bucket");
    assert!(direct.impl_header(imp).expect("header").is_some());
    assert_eq!(reads.finish(alloc).0, direct.finish(alloc).0);

    fx.withhold(arity);
    assert_eq!(crate::adt_drop_impl(&fx, tr, adt, alloc), Err(ResolveError::Missing(arity)));
    fx.clear_withheld();
    fx.impl_scope = Some(4);
    fx.imp("duplicate", 0, ty, Some((tr, &[])), &[], Default::default());
    fx.finish();
    assert!(matches!(crate::adt_drop_impl(&fx, tr, adt, alloc), Err(ResolveError::Overlap { .. })));
}

#[test]
fn busy_slots_and_colliding_keys_never_return_another_proof() {
    fn shared<T: Send + Sync>() {}
    shared::<SharedObligationCache<'static>>();
    let table = super::Table::new_in(heap().shared());
    table.put(0, ItemKey(1), ItemKey(10));
    let guard = table.slots[0].try_lock().expect("writer");
    assert_eq!(table.get(0, &ItemKey(1)), None);
    table.put(0, ItemKey(2), ItemKey(20));
    drop(guard);
    assert_eq!(table.get(0, &ItemKey(1)), Some(ItemKey(10)));
    assert_eq!(table.get(0, &ItemKey(2)), None);
    table.put(0, ItemKey(2), ItemKey(20));
    assert_eq!(table.get(0, &ItemKey(1)), None);
    assert_eq!(table.get(0, &ItemKey(2)), Some(ItemKey(20)));
}

#[test]
fn context_attachment_requires_scope_and_rechecks_holes() {
    let alloc = heap().alloc();
    let cache = SharedObligationCache::new_in(heap().shared());
    let (mut fx, tr, imp) = marker();
    let mut types = PortableTys::new_in(alloc);
    let arg = tuple(&mut types);
    let mut first = InferCtx::analysis_in(alloc).with_obligation_cache(&cache);
    let cold = select(&fx, &mut first, tr, imp, &mut types, arg);
    let mut other = InferCtx::analysis_in(alloc).with_obligation_cache(&cache);
    assert_eq!(cold, select(&fx, &mut other, tr, imp, &mut types, arg));
    assert_eq!(other.obligations.hits, 0);
    fx.impl_scope = Some(0);
    assert_eq!(cold, select(&fx, &mut first, tr, imp, &mut types, arg));
    assert_eq!(first.obligations.hits, 0, "zero is a real scope, distinct from None");
    assert_eq!(cold, select(&fx, &mut other, tr, imp, &mut types, arg));
    assert_eq!(other.obligations.hits, 1);
    fx.withhold(Question::Predicates(imp));
    let mut reads = Reads::new_in(&fx, alloc);
    let _answer = select_owning(&mut other, &mut reads, None, tr, &[arg], &mut types);
    assert_eq!(reads.first_hole(), Some(Question::Predicates(imp)));
    assert_eq!(other.obligations.hits, 1);
    drop(reads);
    fx.clear_withheld();
    fx.impl_scope = Some(1);
    let param = fx.param(0);
    fx.imp("blanket", 1, param, Some((tr, &[])), &[], Default::default());
    fx.finish();
    let mut reads = Reads::new_in(&fx, alloc);
    let mut fresh = InferCtx::analysis_in(alloc).with_obligation_cache(&cache);
    let result = select_owning(&mut fresh, &mut reads, None, tr, &[arg], &mut types);
    assert_eq!(fresh.obligations.hits, 0);
    assert_eq!(result, crate::select_impl(&fx, tr, &[arg], &mut types, alloc));
}

#[test]
fn empty_buckets_prove_only_absence_of_written_impls() {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let tr = fx.tr("Empty", 1, Default::default(), &[]);
    fx.impl_scope = Some(11);
    fx.obligation_cache = Some(SharedObligationCache::new_in(heap().shared()));
    fx.finish();
    let mut types = PortableTys::new_in(alloc);
    let arg = tuple(&mut types);
    assert_eq!(crate::select_impl(&fx, tr, &[arg], &mut types, alloc), Ok(None));
    let mut cx = InferCtx::post_analysis_in(alloc);
    let mut reads = Reads::new_in(&fx, alloc);
    assert_eq!(select_owning(&mut cx, &mut reads, None, tr, &[arg], &mut types), Ok(None));
    assert_eq!(cx.obligations.hits, 1);
    assert_eq!(reads.finish(alloc).0.questions().len(), 2);
    assert_eq!(crate::holds(&fx, tr, &[arg], &types, alloc), Ok(false));
}
