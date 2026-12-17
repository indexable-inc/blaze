//! Compare the move analysis and unwind edges on logical and physical statement orders.

use super::super::{
    BodyBuf, DROP_IN_PLACE, Expr, Global, MAIN, PNode, Run, Stmt, TestWorld, UNIT, Val, conditional_drop_case,
    g_lit, g_world,
};
use super::{assert_cold_cleanup, compare};
use blaze_lir::{Block, BlockKind, Op};

#[test]
fn only_the_initializing_branch_runs_drop_glue() {
    let (world, body, root) = conditional_drop_case();
    let stage = compare(&world, &body, root);
    let view = stage.lir.view();
    assert!(matches!(
        blaze_lir::eval::run_in(view, &[Val::Int(0)], 256, Global),
        Ok(Run::Returned(values)) if values.is_empty()
    ));
    // The only external call is drop glue, which the evaluator cannot execute.
    assert_eq!(stage.refs.len(), 1);
    assert_eq!(stage.refs[0].item, DROP_IN_PLACE);
    assert!(matches!(
        blaze_lir::eval::run_in(view, &[Val::Int(1)], 256, Global),
        Err(blaze_lir::eval::EvalError::Unsupported { op: Op::Call, .. })
    ));
}

#[test]
fn conditional_partial_move_flags_the_moved_field() {
    let mut world = TestWorld::new();
    let g = g_world(&mut world);
    let pair = world.tuple(&[g, g]);
    world.func(MAIN.0, "main", &[pair, PNode::Bool], UNIT);
    let mut body = BodyBuf::new();
    let pair = body.bind("pair");
    let cond = body.bind("cond");
    with alloc = blaze_own::testing::heap().alloc() {
        body.params.0.extend_from_slice(&[pair, cond]);
    }
    let pair = body.local(pair);
    let first = body.tfield(pair, 0);
    let consume = body.call("consume", &[first]);
    let then = body.block(&[Stmt::Expr { expr: consume, semi: true }], None);
    let cond = body.local(cond);
    let branch = body.e(Expr::If { cond, then, else_: None });
    let root = body.block(&[Stmt::Expr { expr: branch, semi: true }], None);

    let stage = compare(&world, &body, root);
    let view = stage.lir.view();
    assert!(view.slots.iter().any(|slot| slot.size == 1), "pair.0 needs a drop flag");
    let switches = (0..view.len()).filter(|&at| view.op(at) == Op::Switch);
    assert_eq!(switches.count(), 2, "one branch on cond and one on the drop flag");
    let drops = (0..view.len()).filter(|&at| {
        view.op(at) == Op::Call
            && stage.refs[crate::u32_to_usize(view.reference(view.operands(at).reference()).place)].item == DROP_IN_PLACE
    });
    assert_eq!(drops.count(), 2, "guarded drop of pair.0 and unconditional drop of pair.1");
}

#[test]
fn reverse_drops_and_cleanup_emitted_inside_an_open_block() {
    for panic in [crate::Panic::Abort, crate::Panic::Unwind] {
        let mut world = TestWorld::new();
        world.panic = panic;
        g_world(&mut world);
        world.func(MAIN.0, "main", &[], UNIT);
        world.func(33, "f", &[], UNIT);
        let mut body = BodyBuf::new();
        let a = body.bind("a");
        let b = body.bind("b");
        let first = g_lit(&mut body, 1);
        let second = g_lit(&mut body, 2);
        let call = body.call("f", &[]);
        let root = body.block(&[
            Stmt::Let { pat: a, ty: None, init: Some(first), else_: None },
            Stmt::Let { pat: b, ty: None, init: Some(second), else_: None },
            Stmt::Expr { expr: call, semi: true },
        ], None);

        let stage = compare(&world, &body, root);
        let view = stage.lir.view();
        let cleanup = (0..view.blocks()).any(|n| {
            let Ok(index) = u32::try_from(n) else { panic!("fixture fits u32") };
            view.block_kind(Block(index)) == BlockKind::Cleanup
        });
        assert_eq!(cleanup, panic == crate::Panic::Unwind);
        if cleanup {
            assert_cold_cleanup(&world, &body, root, view);
            // Building f's unwind edge emits cleanup rows before the call terminator.
            assert!((0..view.len()).any(|at| view.op(at) == Op::Invoke));
            assert!((0..view.len()).any(|at| view.op(at) == Op::Resume));
        } else {
            // Stage B assigns the two named slots in declaration order.
            let mut slots = (0..view.len()).filter_map(|at| {
                if view.op(at) != Op::Call {
                    return None;
                }
                let mut args = view.operands(at);
                if stage.refs[crate::u32_to_usize(view.reference(args.reference()).place)].item != DROP_IN_PLACE {
                    return None;
                }
                let _sig = args.sig();
                let addr = args.values().get(0).index();
                assert_eq!(view.op(addr), Op::SlotAddr);
                Some(view.operands(addr).slot().0)
            });
            let Some(b) = slots.next() else { panic!("drop b") };
            let Some(a) = slots.next() else { panic!("drop a") };
            assert!(b > a);
            assert_eq!(slots.next(), None);
        }
    }
}
