//! One rule for an async block's ordinal, two loops (port27/tempo-run/ASYNC.md P3 step 3): the
//! checker's `blaze_typeck::coroutine_id::async_ordinal` (what writeback names a hidden
//! `PNode::Coroutine` by) and the builder's [`crate::coroutines_in`] (what names the state, the
//! poll instance and the drop) must give every async block of a body the same ordinal, or a
//! caller reading an `async fn`'s hidden type would lay out and poll ANOTHER block's state: a
//! silent wrong program.
//!
//! The rule (typeck.md, "A closure's identity", which the coroutine's copies): a block's
//! ordinal is its position among its owner body's `async` blocks in expression (`ExprId`)
//! order; nested blocks count in the same sequence.

use crate::tests::fixture_ok;
use alloc::vec::Vec;

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{BodyView, CheckedExecBody, ExprId, InferCtx, Needs, Outcome};

fn assert_agreement(exec: &CheckedExecBody<'_>) {
    use blaze_typeck::coroutine_id::{CLOSURE_BASE, coroutine_ordinal};

    let runtime = exec.body();
    let expected: Vec<_> = (0u32..).zip(runtime.exprs.iter())
        .filter_map(|(i, _)| {
            let e = ExprId(i);
            coroutine_ordinal(&runtime, e).map(|o| (o, e))
        })
        .collect();
    assert_eq!(crate::coroutines_in(exec).collect::<Vec<_>>(), expected);
    for &(ordinal, e) in &expected {
        assert_eq!(crate::coroutine::coroutine_expr(exec, ordinal), Some(e));
    }
    for ordinal in [0, 1, 2, CLOSURE_BASE - 1, CLOSURE_BASE, CLOSURE_BASE + 1, CLOSURE_BASE + 2, u32::MAX] {
        let found = expected.iter().find(|&&(o, _)| o == ordinal).map(|&(_, e)| e);
        assert_eq!(crate::coroutine::coroutine_expr(exec, ordinal), found);
    }
}

fn checked_ordinals<'a>(
    b: &'a Bb,
    root: ExprId,
    ghost_blocks: &'a [ExprId],
) -> (BodyView<'a>, Vec<(u32, ExprId)>) {
    let mut world = Fx::new();
    let unit = world.unit();
    let owner = world.func("async_owner", 0, &[], unit, Default::default());
    world.finish();
    let mut body = b.view(owner, root);
    body.ghost_blocks = ghost_blocks;
    let alloc = blaze_own::testing::heap().alloc();
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) =
        fixture_ok(blaze_typeck::check(&body, &world, &mut infer, &Needs::new_in(alloc), alloc), "check coroutine body")
    else {
        panic!("unexpected facts requested for coroutine fixture");
    };
    let exec = fixture_ok(crate::exec_body(&body, &checked, alloc), "prepare coroutine body");
    assert_agreement(&exec);
    let runtime = exec.body();
    let ordinals: Vec<(u32, ExprId)> = crate::coroutines_in(&exec)
        .map(|(ordinal, id)| (ordinal, runtime.source_expr(id)))
        .collect();
    (body, ordinals)
}

/// `{ let _ = async { async { 1u8 } }; async move { 2u8 } }` with an unrelated block between:
/// three async blocks (one nested in another), so the ordinals are 0, 1, 2 in `ExprId` order
/// and a block's ordinal is never its expression id. Each of the three gets the same ordinal
/// from both rules, and an expression that is not an async block has none from the checker's.
/// Should print: "test tests::coroutine_id_agree::both_ordinal_rules_agree_on_a_body_with_three_blocks ... ok".
#[test]
fn both_ordinal_rules_agree_on_a_body_with_three_blocks() {
    let mut b = Bb::new();
    let one = b.int(None);
    let inner_body = b.block(&[], Some(one));
    let inner = b.async_block(inner_body, blaze_typeck::Capture::Ref);
    let outer_body = b.block(&[], Some(inner));
    let outer = b.async_block(outer_body, blaze_typeck::Capture::Ref);
    let s = b.semi(outer);
    let two = b.int(None);
    let plain = b.block(&[], Some(two));
    let last_body = b.block(&[], Some(plain));
    let last = b.async_block(last_body, blaze_typeck::Capture::Move);
    let end = b.semi(last);
    let root = b.block(&[s, end], None);
    let (body, builder) = checked_ordinals(&b, root, &[]);
    assert_eq!(builder.len(), 3, "three async blocks: {builder:?}");
    assert_eq!(builder.iter().map(|&(_, e)| e).collect::<Vec<_>>(), alloc::vec![inner, outer, last]);
    for &(ordinal, e) in &builder {
        assert_eq!(blaze_typeck::coroutine_id::async_ordinal(&body, e), Some(ordinal), "block {e:?}");
        assert_eq!(blaze_typeck::coroutine_id::coroutine_ordinal(&body, e), Some(ordinal), "block {e:?}");
    }
    assert_eq!(blaze_typeck::coroutine_id::async_ordinal(&body, plain), None, "a plain block has no ordinal");
    assert_eq!(blaze_typeck::coroutine_id::coroutine_ordinal(&body, plain), None, "a plain block has no coroutine ordinal");
}

#[test]
fn both_ordinal_rules_agree_on_async_closures_and_blocks() {
    let mut b = Bb::new();
    let one = b.int(None);
    let sync_cl = b.closure(&[], one);
    let two = b.int(None);
    let blk = b.async_block(two, blaze_typeck::Capture::Move);
    let three = b.int(None);
    let async_cl = b.async_closure(&[], three);
    let s1 = b.semi(sync_cl);
    let s2 = b.semi(blk);
    let end = b.semi(async_cl);
    let root = b.block(&[s1, s2, end], None);
    let (body, builder) = checked_ordinals(&b, root, &[]);
    assert_eq!(builder, alloc::vec![(0, blk), (blaze_typeck::coroutine_id::CLOSURE_BASE + 1, async_cl)]);
    for &(ordinal, e) in &builder {
        assert_eq!(blaze_typeck::coroutine_id::coroutine_ordinal(&body, e), Some(ordinal), "expr {e:?}");
    }
    assert_eq!(blaze_typeck::coroutine_id::coroutine_ordinal(&body, sync_cl), None);
}

#[test]
fn erased_future_does_not_consume_a_runtime_ordinal() {
    let mut b = Bb::new();
    let one = b.int(None);
    let hidden = b.async_block(one, blaze_typeck::Capture::Ref);
    let ghost = b.block(&[], Some(hidden));
    let first = b.semi(ghost);
    let two = b.int(None);
    let runtime = b.async_block(two, blaze_typeck::Capture::Move);
    let second = b.semi(runtime);
    let root = b.block(&[first, second], None);
    let blocks = [ghost];
    let (_, ordinals) = checked_ordinals(&b, root, &blocks);
    assert_eq!(ordinals, alloc::vec![(0, runtime)]);
}

#[test]
fn many_synchronous_expressions_have_no_coroutines() {
    let mut b = Bb::new();
    let mut stmts = Vec::new();
    for _ in 0..1024 {
        let value = b.int(None);
        stmts.push(b.semi(value));
    }
    let root = b.block(&stmts, None);
    assert!(checked_ordinals(&b, root, &[]).1.is_empty());
}

#[test]
fn unreachable_futures_still_count_in_expression_order() {
    let mut b = Bb::new();
    let ret = b.ret(None);
    let value = b.int(None);
    let closure = b.async_closure(&[], value);
    let value = b.int(None);
    let block = b.async_block(value, blaze_typeck::Capture::Move);
    let stmts = [b.semi(ret), b.semi(closure), b.semi(block)];
    let root = b.block(&stmts, None);
    let (_, ids) = checked_ordinals(&b, root, &[]);
    assert_eq!(ids, alloc::vec![(blaze_typeck::coroutine_id::CLOSURE_BASE, closure), (0, block)]);
}

#[test]
fn malformed_rows_cannot_renumber_coroutines() {
    let mut b = Bb::new();
    let value = b.int(None);
    let first = b.async_block(value, blaze_typeck::Capture::Ref);
    let value = b.int(None);
    let sync = b.closure(&[], value);
    let value = b.int(None);
    let closure = b.async_closure(&[], value);
    let value = b.int(None);
    let last = b.async_block(value, blaze_typeck::Capture::Move);
    let stmts = [b.semi(first), b.semi(sync), b.semi(closure), b.semi(last)];
    let root = b.block(&stmts, None);
    let mut world = Fx::new();
    let unit = world.unit();
    let owner = world.func("malformed_rows", 0, &[], unit, Default::default());
    world.finish();
    let body = b.view(owner, root);
    let alloc = blaze_own::testing::heap().alloc();
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(mut checked) =
        fixture_ok(blaze_typeck::check(&body, &world, &mut infer, &Needs::new_in(alloc), alloc), "check coroutine body")
    else {
        panic!("unexpected facts requested for coroutine fixture");
    };
    let verify = |rows: &blaze_typeck::Checked<'_>| {
        let exec = fixture_ok(crate::exec_body(&body, rows, alloc), "prepare coroutine body");
        assert_agreement(&exec);
    };
    verify(&checked);
    // The closure column alone authorizes the async closure. The remaining
    // witness rows must still number the two blocks independently.
    checked.coroutine_witnesses.retain(|row| row.0 != closure);
    assert_eq!(checked.coroutine_witnesses.len(), 2);
    verify(&checked);
    // blaze-typeck populates coroutine_witnesses for every checked
    // Expr::AsyncBlock. Keep that coverage when restoring the valid column.
    assert_eq!(checked.coroutine_witnesses[0].0, first);
    assert_eq!(checked.coroutine_witnesses[1].0, last);
    let invalid = ExprId(u32::MAX);
    for ids in [[last, first], [last, last], [sync, last], [first, invalid]] {
        checked.coroutine_witnesses[0].0 = ids[0];
        checked.coroutine_witnesses[1].0 = ids[1];
        verify(&checked);
    }
    checked.coroutine_witnesses[0].0 = first;
    checked.coroutine_witnesses[1].0 = last;
    for ids in [[closure, sync], [closure, closure], [first, closure], [sync, invalid]] {
        checked.closures.column_mut::<0>().copy_from_slice(&ids);
        verify(&checked);
    }
}

#[test]
fn facts_and_build_lookup_skip_async_closure_witnesses() {
    use blaze_typeck::coroutine_id::CLOSURE_BASE;

    let mut b = Bb::new();
    let value = b.int(None);
    let sync = b.closure(&[], value);
    let value = b.int(None);
    let second_sync = b.closure(&[], value);
    let value = b.int(None);
    let closure = b.async_closure(&[], value);
    let value = b.int(None);
    let block = b.async_block(value, blaze_typeck::Capture::Move);
    let stmts = [b.semi(sync), b.semi(second_sync), b.semi(closure), b.semi(block)];
    let root = b.block(&stmts, None);
    let mut world = Fx::new();
    let unit = world.unit();
    let owner = world.func("lookup", 0, &[], unit, Default::default());
    world.finish();
    let body = b.view(owner, root);
    let alloc = blaze_own::testing::heap().alloc();
    let mut infer = InferCtx::new_in(alloc);
    let Outcome::Done(checked) =
        fixture_ok(blaze_typeck::check(&body, &world, &mut infer, &Needs::new_in(alloc), alloc), "check coroutine body")
    else {
        panic!("unexpected facts requested for coroutine fixture");
    };
    let exec = fixture_ok(crate::exec_body(&body, &checked, alloc), "prepare coroutine body");
    let mut ground = blaze_typeck::PortableTys::new_in(alloc);
    for ordinal in [0, CLOSURE_BASE + 2] {
        if let Err(err) = crate::coroutine_facts(&exec, ordinal, 0, &mut ground, alloc) {
            panic!("missing facts for coroutine {ordinal}: {err:?}");
        }
    }
    for ordinal in [1, CLOSURE_BASE, CLOSURE_BASE + 1, CLOSURE_BASE + 3] {
        assert!(matches!(
            crate::coroutine_facts(&exec, ordinal, 0, &mut ground, alloc),
            Err(crate::BuildError::Malformed { .. })
        ));
    }

    // This fixture provides no Poll/Pin items. The error names the exact
    // expression selected by build_coroutine before lowering starts.
    let world = super::TestWorld::new();
    let inputs = super::BodyBuf::new();
    let adts = super::test_adts(&world, &inputs);
    let mut subst = crate::Subst { args: &[], ground: &mut ground, scratch: alloc };
    assert!(matches!(
        crate::build_coroutine(&body, &checked, 0, &mut subst, &adts, None, alloc::alloc::Global),
        Err(crate::BuildError::NoLangFn { expr: Some(e), .. }) if e == block
    ));
    assert!(matches!(
        crate::build_coroutine(&body, &checked, CLOSURE_BASE + 2, &mut subst, &adts, None, alloc::alloc::Global),
        Err(crate::BuildError::Unsupported { expr, .. }) if expr == closure
    ));
}
