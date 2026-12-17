//! The opt tier has no fallback (rule 3, rule 78): each failure is planted through [`Plant`]
//! (the one test seam) and the emit must answer it as an error naming the pass or selector. It
//! must never succeed some other way: by skipping the pass, by taking the function as it was
//! before the pass, by running the other selector, or by dropping to the Reference tier. Each
//! planted case is paired with a run on the same function that plants nothing, so each test
//! shows that removing the planted cause removes the error. The Reference record form makes a
//! function only by a route stated before any selector runs (`choose_a64_route`, and
//! `a64_covers` answering `Covers::No`), and the made record says which (`RecordTier`).

use crate::test_support::{must_err_msg, must_ok_msg, must_some_msg};
use blaze_lir::{
    Flags, Op, Ty, VerifiedFunc,
    builder::{AsmPiece, Builder, Full, Param, Variadic},
    func::{BlockKind, Conv},
};
use blaze_own::Alloc;
use blaze_tier::{Arch, Machine, Names, Os, Outside, RoutinePlaces, TierError, TierName};

use super::{
    MidendPass, NotCovered, Plant, RecordTier, ReferenceRoute, Selector, SelectorChoice, OptRecordAbiOpts,
    choose_a64_route, emit_opt_record_planted, optimize_opt_midend,
};
use crate::{EmitError, RecordEmitError};

const MAC_ARM64: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };

struct NoNames;
impl Names for NoNames {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

/// `fn(a: i64, b: i64) -> i64 { a + b }`: inside both selectors' subsets and every pass's form.
fn add(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let sum = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[sum]);
    must_ok_msg(b.finish_verified(), "add LIR verifies")
}

/// Two independent parameters keep the sign transfer live through the mid-end.
fn copysign(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64), Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::F64);
    let y = b.param(Ty::F64);
    let signed = b.binary(Op::Fcopysign, Flags::NONE, x, y);
    b.ret(&[signed]);
    must_ok_msg(b.finish_verified(), "copysign LIR verifies")
}

/// `fn(a0..a11: i64) -> i64 { a0 }`: twelve integer arguments, past the C ABI's eight
/// registers, so the ABI planner gives an internal one `InternalFast`.
fn wide(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let params: [Param; 12] = core::array::from_fn(|_| Param::of(Ty::I64));
    let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let first = b.param(Ty::I64);
    for _ in 1..12 {
        let _unused = b.param(Ty::I64);
    }
    b.ret(&[first]);
    must_ok_msg(b.finish_verified(), "wide LIR verifies")
}

/// `fn() { asm!("nop") }`: inline `asm`, which neither `misel` nor `isel` selects.
fn with_asm(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let asm_id = b.asm_block(&[AsmPiece::Text("nop")], &[], 0, "");
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.asm(asm_id, Ty::NONE, &[]);
    b.ret(&[]);
    must_ok_msg(b.finish_verified(), "asm LIR verifies")
}

fn emit(
    func: &VerifiedFunc<Alloc<'_>>,
    opts: OptRecordAbiOpts<'_>,
    plant: Plant,
    alloc: Alloc<'_>,
) -> Result<(), RecordEmitError> {
    emit_opt_record_planted(func.verified(), &NoNames, &RoutinePlaces::NONE, opts, opts.emit_profile(), &[], plant, alloc).map(|_| ())
}

/// Which tier made `func`'s record and why ([`RecordTier`]), with `names` naming its references.
fn made(
    func: &VerifiedFunc<Alloc<'_>>,
    names: &dyn Names,
    opts: OptRecordAbiOpts<'_>,
    plant: Plant,
    alloc: Alloc<'_>,
) -> Result<RecordTier, RecordEmitError> {
    emit_opt_record_planted(func.verified(), names, &RoutinePlaces::NONE, opts, opts.emit_profile(), &[], plant, alloc).map(|m| m.tier)
}

/// A mid-end pass that fails stops the emit with `EmitError::Pass` naming that pass. It does
/// not skip the pass and emit the function without it. Control: the same function with nothing
/// planted emits.
#[test]
fn planted_pass_failure_is_the_emit_error() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    let opts = OptRecordAbiOpts::for_machine(MAC_ARM64);
    must_ok_msg(emit(&func, opts, Plant::None, heap.alloc()), "control: nothing planted, the add emits");
    let err = must_err_msg(
        emit(&func, opts, Plant::PassFails(MidendPass::ScalarReplace), heap.alloc()),
        "a failing scalar_replace must fail the emit",
    );
    assert!(
        matches!(err, RecordEmitError::Emit(EmitError::Pass { pass: MidendPass::ScalarReplace, .. })),
        "expected EmitError::Pass naming scalar_replace, got {err:?}"
    );
}

/// A pass whose output does not verify is `EmitError::PassBrokeVerify` naming that pass. The
/// emit never goes on with the function from before the pass.
#[test]
fn planted_verify_break_is_pass_broke_verify() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    let opts = OptRecordAbiOpts::for_machine(MAC_ARM64);
    for pass in [MidendPass::ScalarReplace, MidendPass::OptOptimizeFixpoint] {
        let err = must_err_msg(
            emit(&func, opts, Plant::PassBreaksVerify(pass), heap.alloc()),
            "an output that does not verify must fail the emit",
        );
        assert!(
            matches!(err, RecordEmitError::Emit(EmitError::PassBrokeVerify { pass: p, .. }) if p == pass),
            "expected PassBrokeVerify naming {}, got {err:?}",
            pass.as_str()
        );
    }
}

/// The selector is chosen once, before either one runs. When the chosen one (`misel`, for a
/// plain add) fails, that failure is `EmitError::Selector` naming `misel`. `isel` does not run
/// in its place. Control: a failure planted on `isel` for the same function never fires and the
/// emit succeeds, which shows `isel` is not run at all once `misel` is chosen.
#[test]
fn planted_selector_failure_is_the_error_and_the_other_selector_never_runs() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    for opts in [OptRecordAbiOpts::for_machine(MAC_ARM64), OptRecordAbiOpts::for_machine_fast(MAC_ARM64)] {
        let err = must_err_msg(
            emit(&func, opts, Plant::SelectorFails(Selector::Misel), heap.alloc()),
            "a failing misel must fail the emit, not hand the function to isel",
        );
        assert!(
            matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Misel, .. })),
            "expected EmitError::Selector naming misel, got {err:?}"
        );
        must_ok_msg(
            emit(&func, opts, Plant::SelectorFails(Selector::Isel), heap.alloc()),
            "isel was not chosen, so its planted failure must never be reached",
        );
    }
}

/// A function holding inline `asm` goes to the Reference record form. That choice is made from
/// the function as it is handed in, before the mid-end, and is never a reaction to a selector
/// failing. Under `InternalFast` only `misel` can speak the convention, so the route is the opt
/// pipeline, and `misel`'s refusal of the `asm` is the error. The function is not handed to
/// `isel` or to Reference instead.
#[test]
fn asm_routes_up_front_and_internal_fast_refusal_is_an_error() {
    let heap = blaze_own::testing::heap();
    let func = with_asm(heap.alloc());
    let view = func.verified().view();
    assert!(
        matches!(choose_a64_route(view, false), Some(ReferenceRoute::Asm { .. })),
        "asm with the C ABI routes to Reference up front"
    );
    assert_eq!(choose_a64_route(view, true), None, "asm under InternalFast stays on the opt route");
    must_ok_msg(
        emit(&func, OptRecordAbiOpts::for_machine(MAC_ARM64), Plant::None, heap.alloc()),
        "C ABI: the Reference record form assembles the asm",
    );

    let internal_fast = OptRecordAbiOpts { internal_fast: true, ..OptRecordAbiOpts::for_machine_fast(MAC_ARM64) };
    let err = must_err_msg(
        emit(&func, internal_fast, Plant::None, heap.alloc()),
        "InternalFast asm must fail: misel cannot select it and nothing else may",
    );
    assert!(
        matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Misel, .. })),
        "expected EmitError::Selector naming misel, got {err:?}"
    );
}

/// The `Tier` path (`Optimizer::emit`) carries a pass failure out as
/// `TierError::Pass`, giving the pass by its blaze-lir name.
#[test]
fn planted_pass_failure_on_the_tier_path_is_tier_error_pass() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    let run = |plant| optimize_opt_midend(func.verified(), None, MAC_ARM64, 3, true, None, plant, heap.alloc()).map(|_| ());
    must_ok_msg(run(Plant::None), "control: nothing planted, the mid-end runs");
    let err = must_err_msg(
        run(Plant::PassFails(MidendPass::OptOptimizeFixpoint))
            .map_err(super::MidendError::into_tier),
        "a failing opt_optimize_fixpoint must fail the tier",
    );
    assert!(
        matches!(err, TierError::Pass { tier: TierName::Optimizer, pass: "opt_optimize_fixpoint", .. }),
        "expected TierError::Pass naming opt_optimize_fixpoint, got {err:?}"
    );
}

#[test]
fn copysign_routes_through_misel() {
    let heap = blaze_own::testing::heap();
    let func = copysign(heap.alloc());
    for opts in [OptRecordAbiOpts::for_machine_fast(MAC_ARM64), OptRecordAbiOpts::for_machine(MAC_ARM64)] {
        let tier = must_ok_msg(made(&func, &NoNames, opts, Plant::None, heap.alloc()), "fcopysign emits");
        assert_eq!(tier, RecordTier::Opt(SelectorChoice::Misel));
    }
}

/// Reference encodes `isb sy` in `pass/target.rs`. The coverage check must choose that
/// route before running the selector, so a failure planted on misel never fires.
#[test]
fn uncovered_barrier_routes_to_reference_naming_the_reason() {
    let heap = blaze_own::testing::heap();
    let opts = OptRecordAbiOpts::for_machine_fast(MAC_ARM64);
    let control = must_ok_msg(
        made(&add(heap.alloc()), &NoNames, opts, Plant::None, heap.alloc()),
        "control: the add emits",
    );
    assert_eq!(control, RecordTier::Opt(SelectorChoice::Misel), "control: misel covers the add");
    let mut b: Builder<_, Full> = Builder::new_in(64, heap.alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let barrier = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[]);
    let isb = b.intrinsic("llvm.aarch64.isb", barrier);
    let sy = b.iconst(Ty::I32, 15);
    b.target_intrinsic(isb, &[sy]);
    b.ret(&[]);
    let func = must_ok_msg(b.finish_verified(), "isb sy LIR verifies");
    for plant in [Plant::None, Plant::SelectorFails(Selector::Misel)] {
        let tier = must_ok_msg(
            made(&func, &NoNames, opts, plant, heap.alloc()),
            "isb sy goes to the Reference record form",
        );
        let RecordTier::Reference(route @ ReferenceRoute::NotCovered(NotCovered { inst, op, what, misel_refused })) = tier else {
            panic!("expected the NotCovered route ({plant:?}), got {tier:?}");
        };
        assert_eq!((inst, op), (Some(1), Some(Op::TargetIntrinsic)), "misel's refusal, op named ({plant:?})");
        assert_eq!(what, "unsupported target_intrinsic");
        assert!(matches!(misel_refused, TierError::Refused { tier: TierName::Optimizer, .. }), "misel refused: {misel_refused:?}");
        assert_eq!(route.reason(), what, "the reason a build counts per function");
    }
}

/// `fn(buf: ptr, fmt: ptr) -> i32 { snprintf(buf, 16, fmt, 7i32, buf) }`: a direct call of a
/// C-variadic callee with an integer and a pointer past the declared parameters.
fn calls_variadic(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
    use blaze_lir::func::RefKind;
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let own = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
    b.set_signature(own);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let buf = b.param(Ty::PTR);
    let fmt = b.param(Ty::PTR);
    let declared = [Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::PTR)];
    let snprintf_sig = b.sig(Conv::C, Variadic::Yes, &declared, &[Param::of(Ty::I32)]);
    let snprintf = b.reference(RefKind::Func, 0);
    let n = b.iconst(Ty::I64, 16);
    let int = b.iconst(Ty::I32, 7);
    let written = b.call(Flags::NONE, snprintf, snprintf_sig, &[buf, n, fmt, int, buf]);
    b.ret(&[written]);
    must_ok_msg(b.finish_verified(), "the variadic call verifies")
}

/// Every reference is the C function `snprintf`.
struct ByC;
impl Names for ByC {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        Some(blaze_tier::Named::C("snprintf"))
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

/// A C-variadic call is covered (`Covers::Yes`) directly by `misel`: `misel` places its `...`
/// values (`pass/variadic.rs::place_of`). Planted control: once covered, a failure of `misel`
/// is the error (`EmitError::Selector` naming `misel`), never the Reference record form.
#[test]
fn variadic_call_is_covered_by_misel_and_its_refusal_after_yes_is_an_error() {
    let heap = blaze_own::testing::heap();
    let func = calls_variadic(heap.alloc());
    for opts in [OptRecordAbiOpts::for_machine_fast(MAC_ARM64), OptRecordAbiOpts::for_machine(MAC_ARM64)] {
        let tier = must_ok_msg(
            made(&func, &ByC, opts, Plant::None, heap.alloc()),
            "misel covers a C-variadic call",
        );
        assert!(
            matches!(tier, RecordTier::Opt(SelectorChoice::Misel)),
            "expected misel chosen for variadic call, got {tier:?}"
        );
        let err = must_err_msg(
            made(&func, &ByC, opts, Plant::SelectorFails(Selector::Misel), heap.alloc()),
            "a failing misel after Covers::Yes must fail the emit",
        );
        assert!(
            matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Misel, .. })),
            "expected EmitError::Selector naming misel, got {err:?}"
        );
    }
}

/// A C-variadic DEFINITION stays outside every emitter (its `va_list` is not built): `isel`
/// refuses it by `pass::variadic::VARIADIC_DEFINITION`, so `a64_covers` answers `No` with that
/// reason. Control: the same body with a non-variadic signature is covered.
#[test]
fn variadic_definition_is_not_covered_and_says_why() {
    use super::{Covers, a64_covers, misel::MIseOpts};
    let heap = blaze_own::testing::heap();
    let body = |variadic: Variadic| {
        let mut b: Builder<_, Full> = Builder::new_in(64, heap.alloc());
        let sig = b.sig(Conv::C, variadic, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        b.ret(&[x]);
        must_ok_msg(b.finish_verified(), "the body verifies")
    };
    let opts = MIseOpts {
        machine: MAC_ARM64,
        call_mode: super::CallMode::GotSlot,
        scratch_gpr_order: None,
        preserve_all_cold: false,
        call_clobbers: &[],
        internal_fast: false,
        internal_fast_calls: &[],
        fast_mode: true,
        sfi: None,
    };
    let plain = body(Variadic::No);
    assert!(
        matches!(a64_covers(plain.verified().view(), &NoNames, opts, false), Ok(Covers::Yes(_))),
        "control: the non-variadic body is covered"
    );
    let defined = body(Variadic::Yes);
    let covers = a64_covers(defined.verified().view(), &NoNames, opts, false);
    assert!(
        matches!(covers, Ok(Covers::No(NotCovered { what, .. })) if what == crate::pass::variadic::VARIADIC_DEFINITION),
        "a variadic definition is not covered, by name: {covers:?}"
    );
}

/// A direct call whose callee has no summary is given `UNSUMMARISED_CALLEE_CLOBBERS` (the C
/// ABI's set), whatever the callee's convention: a callee in the caller's SCC never has a
/// summary, `InternalFast` or not. That is sound only while no convention the ABI planner
/// assigns lets a callee clobber a register outside that set. Each plan, with every allocatable
/// register (`x0..x28`, `x30`, `v0..v31`) touched, clobbers within it; the planner gives the
/// three functions `CAbi`, `InternalFast` and `ColdPreserveAll`. Planted control: a plan that
/// preserves one callee-saved register fewer (`x19`) escapes the bound, so the check can fail.
#[test]
fn every_planned_convention_clobbers_within_the_unsummarised_bound() {
    use blaze_tier::{CallClobbers, Reg, RegSet};

    use super::{
        UNSUMMARISED_CALLEE_CLOBBERS,
        abi::{AbiFnInput, CallConvKind, ZeroAbiOpts, plan_call_clobbers, plan_module_abi},
    };

    assert_eq!(UNSUMMARISED_CALLEE_CLOBBERS, CallClobbers::C_ABI_ARM64);
    let heap = blaze_own::testing::heap();
    let exported = add(heap.alloc());
    let internal = wide(heap.alloc());
    let cold = add(heap.alloc());
    let input = |view, is_exported, is_cold| AbiFnInput {
        view,
        is_exported,
        address_taken: false,
        is_cold,
        direct_callees: &[],
        caller_live_pressure_gprs: RegSet::EMPTY,
        caller_live_pressure_fps: RegSet::EMPTY,
    };
    let inputs = [
        input(exported.verified().view(), true, false),
        input(internal.verified().view(), false, false),
        input(cold.verified().view(), false, true),
    ];
    let plan = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), heap.alloc());
    let convs: [CallConvKind; 3] = core::array::from_fn(|i| plan.plans[i].conv);
    assert_eq!(convs, [CallConvKind::CAbi, CallConvKind::InternalFast, CallConvKind::ColdPreserveAll]);

    let allocatable = RegSet(0x5fff_ffff | (0xffff_ffffu64 << 32));
    let within = |clobbers: CallClobbers| clobbers.clobbered.minus(UNSUMMARISED_CALLEE_CLOBBERS.clobbered) == RegSet::EMPTY;
    for p in plan.plans.iter() {
        let clobbers = plan_call_clobbers(p, allocatable);
        assert!(within(clobbers), "{:?} clobbers {:?}, outside the unsummarised bound", p.conv, clobbers.clobbered);
    }
    let fewer = CallClobbers { clobbered: allocatable.minus(plan.plans[1].preserved_regs.without(Reg(19))) };
    assert!(!within(fewer), "planted control: a convention that does not preserve x19 must escape the bound");
}

/// Classic Knoop-Rüthing-Steffen partial-redundancy CFG:
/// `entry -> A (mul x, y) -> merge(m1)` and `entry -> B -> {C (ret 999), merge(0)}`, where
/// `merge(acc)` recomputes `m2 = mul x, y` and returns `add acc, m2`.
/// Dominator-tree GVN (`aegraph_optimize`) cannot eliminate `m2` because `A` does not
/// dominate `merge`; Stage 1 PRE must fire inside `optimize_opt_midend`, split `B -> merge`,
/// eliminate `Op::Mul` from `merge`, and preserve exact `blaze_lir::eval` semantics on all paths.
#[test]
fn pre_eliminates_partial_redundancy_in_opt_midend() {
    use blaze_lir::{
        Block,
        eval::{self, Val},
    };

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I1), Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let blk_a = b.create_block(BlockKind::Normal);
    let blk_b = b.create_block(BlockKind::Normal);
    let blk_c = b.create_block(BlockKind::Normal);
    let merge = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let cond1 = b.param(Ty::I1);
    let cond2 = b.param(Ty::I1);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    b.br(Flags::NONE, cond1, (blk_a, &[]), (blk_b, &[]));

    b.begin(blk_a);
    let m1 = b.binary(Op::Mul, Flags::NONE, x, y);
    b.jump((merge, &[m1]));

    b.begin(blk_b);
    b.br(Flags::NONE, cond2, (blk_c, &[]), (merge, &[zero]));

    b.begin(blk_c);
    let c999 = b.iconst(Ty::I64, 999);
    b.ret(&[c999]);

    b.begin(merge);
    let acc = b.param(Ty::I64);
    let m2 = b.binary(Op::Mul, Flags::NONE, x, y);
    let res = b.binary(Op::Add, Flags::NONE, acc, m2);
    b.ret(&[res]);

    let func = must_ok_msg(b.finish_verified(), "PRE fixture verifies");

    // Causal proof: planting a PRE failure must fail with `MidendPass::EliminatePartialRedundancies`.
    let err = must_some_msg(
        optimize_opt_midend(
            func.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            None,
            Plant::PassFails(MidendPass::EliminatePartialRedundancies),
            alloc,
        )
        .err(),
        "PRE must be invoked for 5-block CFG in optimize_opt_midend",
    );
    assert!(
        matches!(err, super::MidendError::Pass { pass: MidendPass::EliminatePartialRedundancies, .. }),
        "expected MidendError::Pass naming EliminatePartialRedundancies, got {err:?}"
    );

    let staged = must_ok_msg(
        optimize_opt_midend(func.verified(), None, MAC_ARM64, 3, true, None, Plant::None, alloc),
        "optimize_opt_midend succeeds on PRE fixture",
    );
    let opt_v = staged.view();

    // Locate the merge block (containing `Op::Add`): PRE must have eliminated `Op::Mul` from it.
    let mut add_block = None;
    for blk in 0..opt_v.blocks() {
        let range = opt_v.block(Block(must_ok_msg(u32::try_from(blk), "block fits u32")));
        if range.clone().any(|i| opt_v.op(i) == Op::Add) {
            add_block = Some(range);
            break;
        }
    }
    let merge_range = must_some_msg(add_block, "optimized IR retains merge block with Op::Add");
    let mul_in_merge = merge_range.filter(|&i| opt_v.op(i) == Op::Mul).count();
    assert_eq!(mul_in_merge, 0, "PRE must eliminate redundant Op::Mul from merge block");

    // Bit-exact `eval` equivalence across all 4 branch paths.
    for c1 in [0u128, 1] {
        for c2 in [0u128, 1] {
            let args = [Val::Int(c1), Val::Int(c2), Val::Int(17), Val::Int(23)];
            let before = must_ok_msg(eval::run_in(func.view(), &args, 10_000, alloc), "orig eval");
            let after = must_ok_msg(eval::run_in(opt_v, &args, 10_000, alloc), "opt eval");
            assert_eq!(after, before, "PRE changed semantics for c1={c1}, c2={c2}");
        }
    }
}

/// A `> 256`-block function must safely skip PRE in both `eliminate_partial_redundancies_with_opts`
/// and `optimize_opt_midend` (keeping compile time bounded). Causal proof: planting
/// `Plant::PassFails(MidendPass::EliminatePartialRedundancies)` must NEVER fire.
#[test]
fn pre_skips_functions_over_256_blocks() {
    use blaze_lir::{
        Block, Value,
        eval::{self, Val},
        pre::{PreOpts, PreStats, eliminate_partial_redundancies_with_opts},
    };
    use blaze_own::Vec as OwnVec;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    const NUM_ARMS: usize = 260;
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let default_blk = b.create_block(BlockKind::Normal);
    let mut arms: OwnVec<Block, _> = OwnVec::with_capacity_in(NUM_ARMS, alloc);
    for _ in 0..NUM_ARMS {
        arms.push(b.create_block(BlockKind::Normal));
    }

    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let mut cases: OwnVec<(u128, (Block, &[Value])), _> = OwnVec::with_capacity_in(NUM_ARMS, alloc);
    for (k, &arm) in arms.iter().enumerate() {
        cases.push((must_ok_msg(u128::try_from(k), "k fits u128"), (arm, &[])));
    }
    b.switch(x, (default_blk, &[]), cases.as_slice());

    for (k, &arm) in arms.iter().enumerate() {
        b.begin(arm);
        let ck = b.iconst(Ty::I64, must_ok_msg(u128::try_from(k + 1), "k+1 fits u128"));
        let sum = b.binary(Op::Add, Flags::NONE, y, ck);
        b.ret(&[sum]);
    }

    b.begin(default_blk);
    b.ret(&[y]);

    let func = must_ok_msg(b.finish_verified(), "262-block switch verifies");
    assert!(func.view().blocks() > 256, "fixture must exceed 256 blocks");

    // 1. Direct PRE call returns unchanged with default (zero) stats immediately.
    let (_unchanged, stats) =
        must_ok_msg(
            eliminate_partial_redundancies_with_opts(func.view(), PreOpts::default(), alloc),
            "direct PRE over >256 blocks returns Ok",
        );
    assert_eq!(stats, PreStats::default(), "PRE must immediately skip >256-block functions");

    // 2. Causal proof in `optimize_opt_midend`: planted PRE failure must never be reached.
    let staged = must_ok_msg(
        optimize_opt_midend(
            func.verified(),
            None,
            MAC_ARM64,
            2,
            false,
            None,
            Plant::PassFails(MidendPass::EliminatePartialRedundancies),
            alloc,
        ),
        "optimize_opt_midend must skip PRE for >256-block functions",
    );
    assert!(staged.view().blocks() > 256);

    for &(xv, yv) in &[(0u128, 10u128), (127, 42), (999, 55)] {
        let args = [Val::Int(xv), Val::Int(yv)];
        let before = must_ok_msg(eval::run_in(func.view(), &args, 10_000, alloc), "orig eval");
        let after = must_ok_msg(eval::run_in(staged.view(), &args, 10_000, alloc), "opt eval");
        assert_eq!(after, before);
    }
}

/// Hot `superopt` mode exercises `CoOptimizeRegions` cleanly on bounded loop-bearing functions,
/// while cold (`superopt = None`) and loop-free functions skip it completely.
#[test]
fn hot_superopt_exercises_co_optimize_regions() {
    use blaze_lir::{
        IntCond,
        eval::{self, Val},
        superopt::SuperoptOpts,
    };

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    // Filtered reduction loop: `for i in 0..n { if i > thresh { acc += i; } }` (6 blocks).
    let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let [entry, hdr, body, then_b, join, exit] =
        [(); 6].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let n = b.param(Ty::I64);
    let thresh = b.param(Ty::I64);
    let z = b.iconst(Ty::I64, 0);
    b.jump((hdr, &[z, z]));

    b.begin(hdr);
    let i = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let keep = b.icmp(IntCond::Ult, i, n);
    b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

    b.begin(body);
    let gt = b.icmp(IntCond::Ugt, i, thresh);
    b.br(Flags::NONE, gt, (then_b, &[]), (join, &[acc]));

    b.begin(then_b);
    let acc_t = b.binary(Op::Add, Flags::NONE, acc, i);
    b.jump((join, &[acc_t]));

    b.begin(join);
    let acc_next = b.param(Ty::I64);
    let c1 = b.iconst(Ty::I64, 1);
    let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
    b.jump((hdr, &[i2, acc_next]));

    b.begin(exit);
    b.ret(&[acc]);

    let loop_fn = must_ok_msg(b.finish_verified(), "filtered loop verifies");

    // 1. Cold mode (`superopt = None`) skips `CoOptimizeRegions` completely.
    must_ok_msg(
        optimize_opt_midend(
            loop_fn.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            None,
            Plant::PassFails(MidendPass::CoOptimizeRegions),
            alloc,
        ),
        "cold mode (superopt = None) must not invoke CoOptimizeRegions",
    );

    // 2. Loop-free function in hot `superopt` mode skips `CoOptimizeRegions` completely.
    let straight = add(alloc);
    must_ok_msg(
        optimize_opt_midend(
            straight.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            Some(SuperoptOpts::apple_silicon()),
            Plant::PassFails(MidendPass::CoOptimizeRegions),
            alloc,
        ),
        "loop-free function must not invoke CoOptimizeRegions even with superopt",
    );

    // 3. Hot `superopt` mode on loop-bearing function invokes `CoOptimizeRegions`.
    let fail_err = must_some_msg(
        optimize_opt_midend(
            loop_fn.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            Some(SuperoptOpts::apple_silicon()),
            Plant::PassFails(MidendPass::CoOptimizeRegions),
            alloc,
        )
        .err(),
        "hot superopt mode must invoke CoOptimizeRegions on bounded loop",
    );
    assert!(
        matches!(fail_err, super::MidendError::Pass { pass: MidendPass::CoOptimizeRegions, .. }),
        "expected MidendError::Pass naming CoOptimizeRegions, got {fail_err:?}"
    );

    let verify_err = must_some_msg(
        optimize_opt_midend(
            loop_fn.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            Some(SuperoptOpts::apple_silicon()),
            Plant::PassBreaksVerify(MidendPass::CoOptimizeRegions),
            alloc,
        )
        .err(),
        "broken CoOptimizeRegions output must fail verification",
    );
    assert!(
        matches!(verify_err, super::MidendError::BrokeVerify { pass: MidendPass::CoOptimizeRegions, .. }),
        "expected MidendError::BrokeVerify naming CoOptimizeRegions, got {verify_err:?}"
    );

    // 4. Unplanted hot `superopt` run succeeds and preserves bit-exact `eval` equivalence.
    let staged = must_ok_msg(
        optimize_opt_midend(
            loop_fn.verified(),
            None,
            MAC_ARM64,
            3,
            true,
            Some(SuperoptOpts::apple_silicon()),
            Plant::None,
            alloc,
        ),
        "hot superopt midend with CoOptimizeRegions succeeds",
    );

    for &(nv, tv) in &[(0u128, 0u128), (1, 0), (5, 2), (17, 7), (35, 10)] {
        let args = [Val::Int(nv), Val::Int(tv)];
        let before = must_ok_msg(eval::run_in(loop_fn.view(), &args, 50_000, alloc), "orig eval");
        let after = must_ok_msg(eval::run_in(staged.view(), &args, 50_000, alloc), "opt eval");
        assert_eq!(after, before, "CoOptimizeRegions changed semantics at n={nv}, thresh={tv}");
    }
}
