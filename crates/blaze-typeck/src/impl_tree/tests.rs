use blaze_own::{Vec, testing::heap};
use blaze_solve::prefilter::{self, Columns};

use crate::fixture::Fx;
use crate::infer::FactCache;
use crate::instance::select_owning;
use crate::{
    FnPtrHeader, ImplPolarity, InferCtx, ItemKey, List, Mutbl, PNode, PortableTys, Question, ReadList,
    Reads, ResolveError, Shape, TyView, TypeCtx, VarKind,
};

/// As in the worker, combine observations made by this body with the facts
/// replayed on its behalf. Compare digests as well as the sorted questions.
fn observations(direct: &ReadList<'_>, facts: &FactCache<'_>) -> Vec<(Question, u64), blaze_own::Alloc<'static>> {
    let mut rows = Vec::new_in(heap().alloc());
    rows.extend(direct.questions().iter().copied().zip(direct.rows.column::<1>().iter().copied()));
    facts.for_each_replayed_read(|q, digest| rows.push((q, digest)));
    rows.sort_unstable();
    rows.dedup();
    rows
}

#[test]
fn wide_bucket_keeps_blankets_order_and_header_dependencies() -> Result<(), ResolveError> {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    fx.impl_scope = Some(1);
    let tr = fx.tr("Marker", 1, Default::default(), &[]);
    let wrap = fx.strukt("Wrap", 1, &[]);
    let param = fx.param(0);
    // Give the blanket the lowest key. The world's exact rows still come first.
    let blanket = fx.imp("for T", 1, param, Some((tr, &[])), &[], Default::default());
    let mut exact = Vec::new_in(alloc);
    for _ in 0..256 {
        let leaf = fx.strukt("Leaf", 0, &[]);
        let t = fx.adt(leaf, &[]);
        let w = fx.adt(wrap, &[t]);
        let imp = fx.imp("for Wrap<Leaf>", 0, w, Some((tr, &[])), &[], Default::default());
        exact.push((leaf, imp));
    }
    let (leaf, chosen) = exact[183];
    let child = fx.adt(leaf, &[]);
    let target = fx.adt(wrap, &[child]);
    // Matching non-positive headers are dependencies but cannot win selection.
    for polarity in [ImplPolarity::Negative, ImplPolarity::Reservation] {
        let imp = fx.imp("non-positive", 0, target, Some((tr, &[])), &[], Default::default());
        fx.set_polarity(imp, polarity);
    }
    let b = fx.ty(PNode::Bool);
    let io = fx.list(&[b, b]);
    let principal = fx.ty(PNode::ExTrait(tr, List::EMPTY));
    let bounds = fx.list(&[principal]);
    let mut other = Vec::new_in(alloc);
    for ty in [
        b, fx.r(Mutbl::Not, b), fx.ty(PNode::Ptr(Mutbl::Mut, b)), fx.ty(PNode::Slice(b)),
        fx.array(b, 7), fx.tuple(&[b]), fx.ty(PNode::FnPtr(io, FnPtrHeader::RUST)),
        fx.ty(PNode::Dynamic(bounds)),
    ] {
        let imp = fx.imp("other head", 0, ty, Some((tr, &[])), &[], Default::default());
        other.push((ty, imp));
    }
    fx.finish();
    let shape = Shape::Adt(wrap);
    let mut ground = PortableTys::new_in(alloc);
    for &(ty, imp) in other.iter() {
        let arg = ground.copy_from(fx.t.view(), ty, None)?;
        assert_eq!(crate::select_impl(&fx, tr, &[arg], &mut ground, alloc), Ok(Some((imp, List::EMPTY))));
    }
    let inner = ground.intern(PNode::Adt(leaf, List::EMPTY))?;
    let args = ground.intern_list(&[inner])?;
    let arg = ground.intern(PNode::Adt(wrap, args))?;

    // Independent linear read oracle. All headers contribute to the columns,
    // but only matching positive headers reach predicates and specialization.
    let mut linear = Reads::new_in(&fx, alloc);
    let all = linear.impls_of(tr, shape)?;
    assert_eq!(all.len(), exact.len() + 3);
    assert_eq!(all.last(), Some(&blanket));
    for &imp in all {
        assert!(linear.impl_header(imp)?.is_some());
    }
    assert_eq!(linear.impls_of(tr, Shape::Param)?, &[blanket]);
    linear.predicates(chosen)?;
    linear.predicates(blanket)?;
    let mut facts = FactCache::new_in(alloc);
    let expected = observations(&linear.finish(alloc).0, &facts);
    // First discard, then commit, then require a replay in a fresh context.
    for (owner, commit, replayed) in [(1, false, false), (2, true, false), (3, true, true)] {
        facts.begin_body_reuse(ItemKey(owner));
        let mut cx = InferCtx::analysis_with_facts_in(alloc, facts);
        let mut reads = Reads::new_in(&fx, alloc);
        assert_eq!(select_owning(&mut cx, &mut reads, None, tr, &[arg], &mut ground), Ok(Some((chosen, List::EMPTY))));
        assert_eq!(cx.facts.has_replayed_reads(), replayed);
        let direct = reads.finish(alloc).0;
        assert!(direct.holds(&Question::ImplsOf(tr, shape)));
        assert!(direct.holds(&Question::ImplsOf(tr, Shape::Param)));
        assert_eq!(observations(&direct, &cx.facts), expected);
        facts = cx.into_facts();
        facts.end_body_reuse(commit);
    }

    // The header-only cache gets the same bucket. A single argument list
    // changes its head twice without changing its handle or the cached tree.
    let mut cx = InferCtx::post_analysis_in(alloc);
    let mut reads = Reads::new_in(&fx, alloc);
    let bucket = reads.impls_of(tr, shape)?;
    let hole = cx.fresh(VarKind::Ty)?;
    let goal = cx.mk_list(&[hole])?;
    for head in [
        cx.view(hole), TyView::Param(0), TyView::Error,
        TyView::Alias { trait_: tr, name: crate::Name::of("Output"), args: goal },
    ] {
        assert_eq!(super::shape_of(head, &cx), None);
    }
    let empty = cx.mk_list(&[])?;
    let inner = cx.mk(TyView::Adt(leaf, empty))?;
    let args = cx.mk_list(&[inner])?;
    let rigid = cx.mk(TyView::Adt(wrap, args))?;
    let mut out = crate::scratch_vec(alloc);
    let snap = cx.snapshot();
    assert!(cx.unify(hole, rigid)?);
    cx.prefilter_impls(tr, shape, bucket, goal, &mut reads, &mut out)?;
    assert_eq!(&out[..], &[chosen, blanket]);
    cx.rollback_to(snap);
    out.clear();
    cx.prefilter_impls(tr, shape, bucket, goal, &mut reads, &mut out)?;
    assert!(out.iter().copied().eq(exact.iter().map(|&(_, imp)| imp).chain(core::iter::once(blanket))));
    Ok(())
}

#[test]
fn identical_impl_keys_with_changed_headers_do_not_reuse_a_tree() -> Result<(), ResolveError> {
    let alloc = heap().alloc();
    let mut facts = FactCache::new_in(alloc);
    let mut original = None;
    for (scope, chosen) in [(Some(1), 17), (Some(2), 14), (None, 9), (None, 2)] {
        let mut fx = Fx::new();
        fx.impl_scope = scope;
        let tr = fx.tr("Marker", 1, Default::default(), &[]);
        let mut ids = Vec::new_in(alloc);
        for i in 0..64 {
            let def = if i == chosen { 1000 } else { 2000 + i };
            let element = fx.ty(PNode::Adt(ItemKey(def), List::EMPTY));
            let slice = fx.ty(PNode::Slice(element));
            ids.push(fx.imp("slice", 0, slice, Some((tr, &[])), &[], Default::default()));
        }
        fx.finish();
        facts.begin_body_reuse(ItemKey(chosen));
        let mut cx = crate::InferCtxIn::analysis_with_facts_in(alloc, facts);
        let mut reads = Reads::new_in(&fx, alloc);
        let bucket = reads.impls_of(tr, Shape::Slice)?;
        assert_eq!(bucket, &ids[..]);
        assert_eq!(original.get_or_insert_with(|| ids.clone()).as_slice(), bucket);
        let empty = cx.mk_list(&[])?;
        let elem = cx.mk(TyView::Adt(ItemKey(1000), empty))?;
        let ty = cx.mk(TyView::Slice(elem))?;
        let args = cx.mk_list(&[ty])?;
        let mut out = crate::scratch_vec(alloc);
        cx.prefilter_impls(tr, Shape::Slice, bucket, args, &mut reads, &mut out)?;
        assert_eq!(&out[..], &[ids[usize::try_from(chosen).expect("chosen fixture row")]]);
        let direct = reads.finish(alloc).0;
        assert!(direct.holds(&Question::ImplHeader(ids[0])));
        facts = cx.into_facts();
        facts.end_body_reuse(true);
    }
    Ok(())
}

#[test]
fn specialization_checks_the_prefix_and_rejects_equivalent_winners() -> Result<(), ResolveError> {
    let alloc = heap().alloc();
    let mut fx = Fx::new();
    let tr = fx.tr("Marker", 1, Default::default(), &[]);
    let param = fx.param(0);
    let slice = fx.ty(PNode::Slice(param));
    let elem = fx.ty(PNode::Bool);
    let concrete = fx.ty(PNode::Slice(elem));
    let any = fx.imp("T", 1, param, Some((tr, &[])), &[], Default::default());
    let generic = fx.imp("[T]", 1, slice, Some((tr, &[])), &[], Default::default());
    let first = fx.imp("[bool]", 0, concrete, Some((tr, &[])), &[], Default::default());
    let second = fx.imp("[bool] again", 0, concrete, Some((tr, &[])), &[], Default::default());
    fx.finish();
    let mut cx = InferCtx::post_analysis_in(alloc);
    let mut reads = Reads::new_in(&fx, alloc);
    for (rows, chosen) in [([first, generic, any], 0), ([generic, first, any], 1), ([any, generic, first], 2)] {
        assert_eq!(crate::specialize::most_specific(&mut cx, &mut reads, tr, &rows)?, chosen);
    }
    assert_eq!(
        crate::specialize::most_specific(&mut cx, &mut reads, tr, &[any, first, generic, second]),
        Err(ResolveError::Overlap { trait_: tr, first, second }),
    );
    Ok(())
}

#[test]
fn sparse_probes_visit_only_matching_rows_in_source_order() -> Result<(), crate::CheckError> {
    let alloc = heap().alloc();
    for deep in [true, false] {
        let mut fps = Vec::new_in(alloc);
        for i in 0..512u32 {
            let mut fp = [0; prefilter::WIDTH];
            if i != 7 && i != 450 {
                fp[0] = 9;
                if deep {
                    // The first deep byte collides on every row.
                    prefilter::write_deep_bytes(&mut fp, Some(u64::from(i % 251) << 16));
                } else {
                    fp[4] = 1 + u8::try_from(i % 251).expect("byte remainder");
                    // A sparse deep lane must not hide the selective shallow one.
                    if i < 16 {
                        prefilter::write_deep_bytes(&mut fp, Some(u64::from(i)));
                    }
                }
                // Same branch, different trait arguments.
                fp[8] = 1 + u8::try_from(i % 2).expect("byte remainder");
            }
            fps.push(fp);
        }
        let mut bytes = Vec::new_in(alloc);
        let stride = prefilter::columns_of(&fps, &mut bytes);
        let columns = Columns { bytes: &bytes, stride, len: crate::table_index(fps.len())? };
        let tree = super::ImplTree::compile(columns, alloc)?;
        for &goal in &fps[..16] {
            if goal[0] != 0 {
                // Two interleaved blanket rows and at most three exact rows.
                assert!(tree.candidates(&goal).is_some_and(|rows| rows.count() <= 5));
            }
        }
        let mut actual = Vec::new_in(alloc);
        let mut linear = Vec::new_in(alloc);
        for i in [0, 7, 33, 249, 501] {
            let mut goal = fps[i];
            goal[8] = 0;
            for query in [goal, fps[i]] {
                actual.clear();
                linear.clear();
                tree.filter(&query, columns, &mut actual)?;
                prefilter::filter_scalar(&query, columns, &mut linear);
                assert_eq!(actual, linear);
            }
        }
    }
    Ok(())
}
