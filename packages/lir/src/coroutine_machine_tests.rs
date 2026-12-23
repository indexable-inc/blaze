//! Unit tests and planted-bug controls for [`crate::coroutine_machine`], the zero-`Pin` sans-IO
//! Machine ABI lowering and verification pass.

#![cfg(test)]

use crate::tests::{must_err_msg, must_ok_msg, must_some_msg};
use core::fmt::Write as _;

use blaze_own::{Alloc, FixedString, cap::Vec};

use crate::{
    Block, BlockKind, Builder, Flags, Full, Func, IntCond, Op, Ty, View,
    builder::{MemAttrs, Param, Variadic},
    coroutine::{FIRST_POINT, RETURNED, Saved},
    coroutine_machine::{
        MachineBudget, MachineEdge, MachineEdgeKind, MachineError, MachinePlant, MachineShape,
        split_machine, split_machine_bounded, split_machine_with_plant,
    },
    func::{Conv, RefKind, SlotId, SlotKind},
    verify,
};

const PREFIX: u32 = 16;
const STATE: u32 = 0;
const PENDING: u64 = 0;
const READY: u64 = 1;

/// `(state: ptr, cx: i64) -> (i64, i64)`: matches the standard coroutine poll/step signature.
fn set_machine_sig(b: &mut Builder<Alloc<'_>, Full>) {
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
    );
    b.set_signature(sig);
}

/// Builds a valid two-suspend `.do` body with an SSA value live across both suspends and zero
/// stack-slot addresses escaping across any suspend.
fn build_two_suspend_body<'a>(alloc: Alloc<'a>) -> (Func<Alloc<'a>>, MachineShape) {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let observe_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let observe = b.reference(RefKind::Func, 0);

    let [entry, resume0, resume1, cancel0, cancel1, unresumed] =
        [(); 6].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let upvar = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let live_across = b.binary(Op::Add, Flags::NONE, upvar, cx);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume0, cancel0, &[pending, pending]);

    b.begin(resume0);
    let step1 = b.binary(Op::Add, Flags::NONE, live_across, cx);
    let pending1 = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(1, resume1, cancel1, &[pending1, pending1]);

    b.begin(resume1);
    let total = b.binary(Op::Add, Flags::NONE, step1, live_across);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, total]);

    b.begin(cancel0);
    b.call(Flags::NONE, observe, observe_sig, &[live_across]);
    b.cancelled();

    b.begin(cancel1);
    b.call(Flags::NONE, observe, observe_sig, &[step1]);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = b.finish_checked().unwrap_or_else(|e| panic!("two-suspend body is valid LIR: {e}"));
    let shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(5),
        grace_max_steps: 2,
    };
    (func, shape)
}

/// Builds a body where a local stack slot's address IS live across `Op::Suspend` (violating
/// zero-`Pin`).
fn build_escaping_slot_body<'a>(alloc: Alloc<'a>) -> (Func<Alloc<'a>>, MachineShape, SlotId) {
    let mut b = Builder::<Alloc<'a>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    let slot = b.slot(8, 3, SlotKind::Named);

    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let upvar = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let addr = b.slot_addr(slot);
    b.store(Flags::NONE, upvar, addr, 0, MemAttrs::default());
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume, cancel, &[pending, pending]);

    b.begin(resume);
    let back = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::default());
    let out = b.binary(Op::Add, Flags::NONE, back, cx);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, out]);

    b.begin(cancel);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = b.finish_checked().unwrap_or_else(|e| panic!("escaping-slot body is valid LIR: {e}"));
    let shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(3),
        grace_max_steps: 1,
    };
    (func, shape, slot)
}

/// Collects every constant tag value stored to `tag_offset` in `view`.
fn tag_stores<'a>(view: View<'_>, tag_offset: u32, alloc: Alloc<'a>) -> crate::GuardedVec<'a, u32> {
    let mut stored = crate::guard_vec(Vec::new(), alloc);
    for inst in 0..view.len() {
        if view.op(inst) != Op::Store {
            continue;
        }
        let mut o = view.operands(inst);
        let value = o.value();
        let _ptr = o.value();
        let offset = o.offset();
        if i32::try_from(tag_offset).ok() == Some(offset) && view.op(value.index()) == Op::Iconst {
            let mut val_o = view.operands(value.index());
            stored.push(val_o.imm());
        }
    }
    stored
}

/// Extracts `(tag, target_block)` pairs from the entry `Op::Switch` of `step`.
fn entry_switch_cases<'a>(view: View<'_>, alloc: Alloc<'a>) -> crate::GuardedVec<'a, (u32, Block)> {
    let term = view.terminator(Block(0));
    assert_eq!(view.op(term), Op::Switch, "step entry must dispatch on state tag");
    let mut o = view.operands(term);
    let scrutinee = o.value();
    let _default = o.target();
    let mut cases = crate::guard_vec(Vec::new(), alloc);
    for (words, target) in o.cases(scrutinee) {
        if let Some(&tag) = words.first() {
            cases.push((tag, target.block));
        }
    }
    cases
}

#[test]
fn valid_multi_suspend_machine_lowers_with_zero_pin_and_exact_graph() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape) = build_two_suspend_body(alloc);
    let split = must_ok_msg(split_machine(func.view(), shape, alloc), "valid two-suspend machine lowers");

    assert!(split.graph().zero_pin_proven);
    assert_eq!(split.graph().points, 2);
    assert_eq!(split.graph().state_size, split.layout().size);
    assert_eq!(split.graph().state_align, split.layout().align);

    // Both lowered functions must pass full LIR verification.
    must_ok_msg(verify::verify_in(split.step().view(), alloc), "lowered step function is valid LIR");
    must_ok_msg(verify::verify_in(split.on_cancel().view(), alloc), "lowered on_cancel function is valid LIR");

    // Zero stack slots should be saved in state (only SSA values cross suspends).
    assert!(
        split.layout().fields.iter().all(|f| matches!(f.what, Saved::Value(_))),
        "zero-Pin machine must not pin stack slots in state: {:?}",
        split.layout().fields
    );

    // Graph must capture entry -> point 0 -> point 1 -> Return plus all Cancel edges.
    let expected = [
        MachineEdge { from_point: None, to_point: None, kind: MachineEdgeKind::Cancel },
        MachineEdge { from_point: None, to_point: Some(0), kind: MachineEdgeKind::Suspend },
        MachineEdge { from_point: Some(0), to_point: None, kind: MachineEdgeKind::Cancel },
        MachineEdge { from_point: Some(0), to_point: Some(1), kind: MachineEdgeKind::Suspend },
        MachineEdge { from_point: Some(1), to_point: None, kind: MachineEdgeKind::Return },
        MachineEdge { from_point: Some(1), to_point: None, kind: MachineEdgeKind::Cancel },
    ];
    assert_eq!(split.graph().edges.as_slice(), &expected[..]);
    assert!(split.graph().reaches_return());
    assert!(split.graph().has_cancel_edge(0));
    assert!(split.graph().has_cancel_edge(1));
    assert!(!split.graph().has_cancel_edge(2));
}

#[test]
fn slot_killed_before_suspend_is_allowed_and_zero_pin_proven() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut b = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    let tmp = b.slot(8, 3, SlotKind::Temp);

    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let upvar = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    b.slot_live(tmp);
    let addr = b.slot_addr(tmp);
    b.store(Flags::NONE, upvar, addr, 0, MemAttrs::default());
    let loaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::default());
    b.slot_dead(tmp);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume, cancel, &[pending, pending]);

    b.begin(resume);
    let out = b.binary(Op::Add, Flags::NONE, loaded, cx);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, out]);

    b.begin(cancel);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "temp-slot body is valid LIR");
    let shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(3),
        grace_max_steps: 0,
    };

    let split = must_ok_msg(
        split_machine(func.view(), shape, alloc),
        "slot killed with SlotDead before Suspend must be allowed",
    );
    assert!(split.graph().zero_pin_proven);
    assert_eq!(split.graph().points, 1);
    must_ok_msg(verify::verify_in(split.step().view(), alloc), "step is valid LIR");
    must_ok_msg(verify::verify_in(split.on_cancel().view(), alloc), "on_cancel is valid LIR");
    assert!(
        split.layout().fields.iter().all(|f| f.what != Saved::Slot(tmp)),
        "dead temp slot must not be kept in state layout"
    );
}

#[test]
fn live_slot_addr_across_suspend_is_rejected() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape, slot) = build_escaping_slot_body(alloc);
    let err = must_err_msg(split_machine(func.view(), shape, alloc), "live SlotAddr across Suspend must be rejected");
    let MachineError::LocalSlotAddrAcrossSuspend { slot: found, point, inst } = err else {
        panic!("expected LocalSlotAddrAcrossSuspend, got {err:?}");
    };
    assert_eq!(found, slot);
    assert_eq!(point, 0);
    let inst_idx = usize::try_from(inst).unwrap_or(usize::MAX);
    assert_eq!(func.view().op(inst_idx), Op::Suspend);
}

#[test]
fn partial_path_slot_addr_across_suspend_is_rejected() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut b = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let [entry, killed_branch, live_branch, merge, resume, cancel, unresumed] =
        [(); 7].map(|_| b.create_block(BlockKind::Normal));
    let slot = b.slot(8, 3, SlotKind::Named);

    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let zero = b.iconst(Ty::I64, 0);
    let cond = b.icmp(IntCond::Eq, cx, zero);
    b.slot_live(slot);
    let addr = b.slot_addr(slot);
    let upvar = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    b.store(Flags::NONE, upvar, addr, 0, MemAttrs::default());
    b.br(Flags::NONE, cond, (killed_branch, &[]), (live_branch, &[]));

    b.begin(killed_branch);
    b.slot_dead(slot);
    b.jump((merge, &[]));

    b.begin(live_branch);
    // Intentionally omits `slot_dead(slot)` on this branch.
    b.jump((merge, &[]));

    b.begin(merge);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume, cancel, &[pending, pending]);

    b.begin(resume);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, cx]);

    b.begin(cancel);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "diamond body is valid LIR");
    let shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(6),
        grace_max_steps: 0,
    };

    let err = must_err_msg(
        split_machine(func.view(), shape, alloc),
        "slot live on one path into Suspend must be rejected",
    );
    assert!(
        matches!(err, MachineError::LocalSlotAddrAcrossSuspend { slot: found, point: 0, .. } if found == slot),
        "unexpected error: {err:?}"
    );
}

#[test]
fn control_allow_escaped_slot_addr_plant_bypasses_zero_pin_check() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape, slot) = build_escaping_slot_body(alloc);
    let split = must_ok_msg(split_machine_with_plant(
        func.view(),
        shape,
        MachinePlant::AllowEscapedSlotAddr,
        alloc,
    ), "AllowEscapedSlotAddr plant must let escaping-slot body pass");

    assert!(!split.graph().zero_pin_proven, "planted bypass must report zero_pin_proven == false");
    assert!(
        split.layout().fields.iter().any(|f| f.what == Saved::Slot(slot)),
        "without the zero-Pin check, the escaping slot is pinned into StateLayout"
    );
}

#[test]
fn control_skip_tag_store_and_wrong_resume_target_diverge_in_emitted_lir() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape) = build_two_suspend_body(alloc);
    let clean = must_ok_msg(
        split_machine_with_plant(func.view(), shape, MachinePlant::None, alloc),
        "clean two-suspend machine lowers",
    );

    // Control 1: SkipTagStore omits the FIRST_POINT + k tag stores before returning on Suspend.
    let skip_tag = must_ok_msg(
        split_machine_with_plant(func.view(), shape, MachinePlant::SkipTagStore, alloc),
        "SkipTagStore plant lowers",
    );
    must_ok_msg(verify::verify_in(skip_tag.step().view(), alloc), "SkipTagStore step is still structurally valid LIR");

    let clean_tags = tag_stores(clean.step().view(), clean.layout().tag_offset, alloc);
    let skipped_tags = tag_stores(skip_tag.step().view(), skip_tag.layout().tag_offset, alloc);
    assert!(clean_tags.as_slice().contains(&FIRST_POINT));
    assert!(clean_tags.as_slice().contains(&(FIRST_POINT + 1)));
    assert!(clean_tags.as_slice().contains(&RETURNED));
    assert!(
        !skipped_tags.as_slice().contains(&FIRST_POINT) && !skipped_tags.as_slice().contains(&(FIRST_POINT + 1)),
        "SkipTagStore must omit suspend tag stores; got {:?}", skipped_tags.as_slice()
    );
    assert!(skipped_tags.as_slice().contains(&RETURNED));

    // Control 2: WrongResumeTarget swaps the entry Switch targets for tags FIRST_POINT and
    // FIRST_POINT + 1.
    let wrong_resume =
        must_ok_msg(
            split_machine_with_plant(func.view(), shape, MachinePlant::WrongResumeTarget, alloc),
            "WrongResumeTarget plant lowers",
        );
    must_ok_msg(
        verify::verify_in(wrong_resume.step().view(), alloc),
        "WrongResumeTarget step is still structurally valid LIR",
    );

    let clean_cases = entry_switch_cases(clean.step().view(), alloc);
    let wrong_cases = entry_switch_cases(wrong_resume.step().view(), alloc);
    let find_target = |cases: &[(u32, Block)], tag: u32| -> Block {
        must_some_msg(
            cases.iter().find_map(|&(t, blk)| (t == tag).then_some(blk)),
            "switch has case for suspend point tag",
        )
    };
    let clean_p0 = find_target(clean_cases.as_slice(), FIRST_POINT);
    let clean_p1 = find_target(clean_cases.as_slice(), FIRST_POINT + 1);
    let wrong_p0 = find_target(wrong_cases.as_slice(), FIRST_POINT);
    let wrong_p1 = find_target(wrong_cases.as_slice(), FIRST_POINT + 1);
    assert_ne!(clean_p0, clean_p1);
    assert_eq!(wrong_p0, clean_p1, "WrongResumeTarget must misroute point 0 to point 1's resume");
    assert_eq!(wrong_p1, clean_p0, "WrongResumeTarget must misroute point 1 to point 0's resume");
}

#[test]
fn unreachable_suspend_block_reports_unreachable_resume() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut b = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let [entry, dead_suspend, dead_resume, dead_cancel, unresumed] =
        [(); 5].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let (_state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, cx]);

    b.begin(dead_suspend);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(9, dead_resume, dead_cancel, &[pending, pending]);

    b.begin(dead_resume);
    let ready2 = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready2, ready2]);

    b.begin(dead_cancel);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "dead-suspend body is valid LIR");
    let shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(4),
        grace_max_steps: 0,
    };

    let err = must_err_msg(split_machine(func.view(), shape, alloc), "unreachable suspend must be rejected");
    assert_eq!(err, MachineError::UnreachableResume { point: 9 });
}

#[test]
fn edge_extraction_releases_partial_graph_on_each_allocation_failure() {
    use blaze_own::{DropWith, Erased, testing::every_failure};

    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape) = build_two_suspend_body(alloc);
    let view = func.view();
    let reachable = must_ok_msg(super::reach(&view, &[0], false, alloc), "poll reachability");
    let suspends = must_ok_msg(super::collect_suspends(&view, &reachable, alloc), "suspend list");
    let checked = every_failure(&alloc, |provider| {
        let arena = Erased::new(provider);
        let scratch = arena.handle();
        let edges = super::extract_edges(&view, shape, &suspends, scratch)?;
        edges.drop_with(scratch);
        Ok::<(), crate::coroutine::CoroutineError>(())
    });
    assert!(must_ok_msg(checked, "each refusal must propagate without leaks") > 0);
}

#[test]
fn state_size_budget_accepts_compact_machine_and_rejects_oversized_state() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape) = build_two_suspend_body(alloc);

    let counts = blaze_own::testing::Counting::new(alloc);
    let arena = blaze_own::Erased::new(&counts);
    let alloc = arena.handle();

    // Tight 8-byte cap must reject the two-suspend machine whose prefix + live SSA values exceed 8 bytes.
    let err = must_err_msg(split_machine_bounded(
        func.view(),
        shape,
        MachineBudget::max_bytes(8),
        MachinePlant::None,
        alloc,
    ), "oversized suspended state must be rejected by tight MachineBudget");

    must_ok_msg(counts.check(), "budget rejection releases the graph and layout");
    let MachineError::StateSizeExceeded { actual, max, largest_field_size } = err else {
        panic!("expected StateSizeExceeded, got {err:?}");
    };
    assert_eq!(max, 8);
    assert!(actual > 8, "expected state size > 8, got {actual}");
    assert!(
        largest_field_size >= PREFIX,
        "largest_field_size ({largest_field_size}) must account for prefix ({PREFIX})"
    );
    assert!(largest_field_size <= actual);

    let mut msg = FixedString::<256>::new();
    assert!(write!(&mut msg, "{err}").is_ok());
    let msg = must_ok_msg(msg.text(), "error display fits in 256 bytes");
    let mut actual_s = FixedString::<32>::new();
    assert!(write!(&mut actual_s, "{actual}").is_ok());
    let mut largest_s = FixedString::<32>::new();
    assert!(write!(&mut largest_s, "{largest_field_size}").is_ok());
    assert!(msg.contains(actual_s.text().unwrap_or("")), "display must name actual size: {msg}");
    assert!(msg.contains("8"), "display must name budget cap: {msg}");
    assert!(
        msg.contains(largest_s.text().unwrap_or("")),
        "display must name largest spilled field: {msg}"
    );

    // Exact budget of `actual` bytes (and UNBOUNDED) must accept the same machine.
    let split = must_ok_msg(split_machine_bounded(
        func.view(),
        shape,
        MachineBudget::max_bytes(actual),
        MachinePlant::None,
        alloc,
    ), "exact MachineBudget::max_bytes(actual) must succeed");

    assert_eq!(split.layout().size, actual);
    assert!(split.graph().zero_pin_proven);
    assert!(split.graph().reaches_return());
    assert!(split.graph().has_cancel_edge(0));
    assert!(split.graph().has_cancel_edge(1));
    assert!(!split.graph().has_cancel_edge(2));

    {
        let unbounded = must_ok_msg(split_machine_bounded(
            func.view(),
            shape,
            MachineBudget::UNBOUNDED,
            MachinePlant::None,
            alloc,
        ), "MachineBudget::UNBOUNDED must succeed");
        assert_eq!(unbounded.layout().size, actual);
    }
    {
        let (step, on_cancel, _) = split.into_parts();
        let _functions = (step, on_cancel);
    }
    must_ok_msg(counts.check(), "function extraction releases discarded metadata");
}

#[test]
fn control_skip_state_size_check_plant_bypasses_budget() {
    let alloc = blaze_own::testing::heap().alloc();
    let (func, shape) = build_two_suspend_body(alloc);

    // Planted-bug control: the same oversized body slips past the 8-byte budget when
    // SkipStateSizeCheck is selected.
    let split = must_ok_msg(split_machine_bounded(
        func.view(),
        shape,
        MachineBudget::max_bytes(8),
        MachinePlant::SkipStateSizeCheck,
        alloc,
    ), "SkipStateSizeCheck plant must bypass tight MachineBudget");

    assert!(split.layout().size > 8);
    assert!(split.graph().reaches_return());
    assert!(split.graph().has_cancel_edge(0));
    must_ok_msg(verify::verify_in(split.step().view(), alloc), "lowered step is valid LIR");
    must_ok_msg(verify::verify_in(split.on_cancel().view(), alloc), "lowered on_cancel is valid LIR");
}

#[test]
fn durable_suspend_point_ids_are_deterministic_and_frame_verifies() {
    use crate::coroutine::SuspendPointId;
    use crate::coroutine_machine::{
        DurableViolation, check_durable_frame, check_durable_frame_with_handles,
        split_machine_stamped,
    };

    let alloc = blaze_own::testing::heap().alloc();
    let (func_a, shape_a) = build_two_suspend_body(alloc);
    let (func_b, shape_b) = build_two_suspend_body(alloc);
    let fn_id = blaze_ids::ContentId::of("test fn id", b"tenant::order_workflow");

    let split_a = must_ok_msg(split_machine_stamped(
        func_a.view(),
        shape_a,
        MachineBudget::UNBOUNDED,
        fn_id,
        MachinePlant::None,
        alloc,
    ), "first split");
    let mut split_b = must_ok_msg(split_machine_stamped(
        func_b.view(),
        shape_b,
        MachineBudget::UNBOUNDED,
        fn_id,
        MachinePlant::None,
        alloc,
    ), "second split");

    // SuspendPointIds are deterministic across distinct allocations/builds and unique per ordinal.
    assert_eq!(split_a.layout().suspend_point_ids.len(), 2);
    assert_eq!(split_a.layout().suspend_point_ids, split_b.layout().suspend_point_ids);
    assert_ne!(split_a.layout().suspend_point_ids[0], split_a.layout().suspend_point_ids[1]);

    // Changing function identity changes the stamped SuspendPointIds.
    let other_id = blaze_ids::ContentId::of("test fn id", b"tenant::other_workflow");
    let mut split_other = must_ok_msg(split_machine_stamped(
        func_a.view(),
        shape_a,
        MachineBudget::UNBOUNDED,
        other_id,
        MachinePlant::None,
        alloc,
    ), "other split");
    assert_ne!(split_a.layout().suspend_point_ids, split_other.layout().suspend_point_ids);

    // Durable frame verifier accepts the pure-value two-suspend machine.
    let proof = must_ok_msg(check_durable_frame(split_a.layout(), alloc), "pure-value frame is durable");
    assert_eq!(proof.state_bytes(), split_a.layout().size);
    assert_eq!(proof.points(), 2);
    assert_eq!(proof.layout_digest(), split_a.layout().layout_digest());

    // Rejects ephemeral Handle<'io, K> crossing suspend.
    let err = must_err_msg(check_durable_frame_with_handles(split_a.layout(), 1, alloc), "ephemeral handles must be rejected");
    assert_eq!(err, DurableViolation::EphemeralHandleAcrossSuspend { count: 1 });

    // A valid prefix cannot justify an extra stamp.
    let extra_stamp = split_b.split.test_layout_mut();
    extra_stamp.points = 1;
    assert_eq!(
        check_durable_frame(extra_stamp, alloc),
        Err(DurableViolation::ExtraSuspendPointId { point: 1 })
    );
    extra_stamp.points = 2;

    // Rejects missing SuspendPointId stamp.
    let missing_stamp = split_b.split.test_layout_mut();
    missing_stamp.suspend_point_ids.pop();
    assert_eq!(
        check_durable_frame(missing_stamp, alloc),
        Err(DurableViolation::MissingSuspendPointId { point: 1 })
    );

    // Rejects duplicate SuspendPointId stamp.
    let dup_stamp = split_other.split.test_layout_mut();
    dup_stamp.suspend_point_ids[1] = SuspendPointId(dup_stamp.suspend_point_ids[0].0);
    assert_eq!(
        check_durable_frame(dup_stamp, alloc),
        Err(DurableViolation::DuplicateSuspendPointId {
            point: 1,
            id: dup_stamp.suspend_point_ids[0],
        })
    );
}

#[test]
fn check_durable_frame_rejects_pinned_slot_and_raw_pointer_across_suspend() {
    use crate::coroutine_machine::{DurableViolation, check_durable_frame};

    let alloc = blaze_own::testing::heap().alloc();

    // 1. Pinned slot (via AllowEscapedSlotAddr plant) is caught by check_durable_frame.
    let (escaping_fn, escaping_shape, slot) = build_escaping_slot_body(alloc);
    let planted = must_ok_msg(split_machine_with_plant(
        escaping_fn.view(),
        escaping_shape,
        MachinePlant::AllowEscapedSlotAddr,
        alloc,
    ), "plant bypasses zero-pin");
    let checked = check_durable_frame(planted.layout(), alloc);
    let Err(DurableViolation::PinnedSlotInState { slot: found, .. }) = checked else {
        panic!("expected PinnedSlotInState({slot}), got {checked:?}");
    };
    assert_eq!(found, slot);

    // 2. Raw pointer (`Ty::PTR`) loaded from state and kept live across `Op::Suspend` is caught.
    let mut b = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
    set_machine_sig(&mut b);
    let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, _cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let raw_ptr = b.load(Ty::PTR, Flags::NONE, state, 0, MemAttrs::default());
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume, cancel, &[pending, pending]);

    b.begin(resume);
    let val = b.load(Ty::I64, Flags::NONE, raw_ptr, 0, MemAttrs::default());
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, val]);

    b.begin(cancel);
    b.cancelled();
    b.begin(unresumed);
    b.cancelled();

    let ptr_fn = must_ok_msg(b.finish_checked(), "valid raw-ptr coroutine LIR");
    let ptr_shape = MachineShape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(3),
        grace_max_steps: 1,
    };
    let ptr_split = must_ok_msg(split_machine(ptr_fn.view(), ptr_shape, alloc), "splits with spilled ptr");
    let checked = check_durable_frame(ptr_split.layout(), alloc);
    let Err(DurableViolation::RawPointerAcrossSuspend { ty, .. }) = checked else {
        panic!("expected RawPointerAcrossSuspend(ptr), got {checked:?}");
    };
    assert_eq!(ty, Ty::PTR);
}
