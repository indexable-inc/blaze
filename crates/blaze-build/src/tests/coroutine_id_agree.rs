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

use std::vec::Vec;

use blaze_typeck::fixture::{Bb, Fx};
use blaze_typeck::{BodyView, ExprId, InferCtx, Needs, Outcome};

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
        blaze_typeck::check(&body, &world, &mut infer, &Needs::new_in(alloc), alloc).unwrap()
    else {
        panic!("unexpected facts requested for coroutine fixture");
    };
    let exec = crate::exec_body(&body, &checked, alloc).unwrap();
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
    assert_eq!(builder.iter().map(|&(_, e)| e).collect::<Vec<_>>(), std::vec![inner, outer, last]);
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
    assert_eq!(builder, std::vec![(0, blk), (blaze_typeck::coroutine_id::CLOSURE_BASE + 1, async_cl)]);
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
    assert_eq!(ordinals, std::vec![(0, runtime)]);
}
