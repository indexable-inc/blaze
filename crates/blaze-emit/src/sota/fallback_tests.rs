//! The SOTA tier has no fallback (rule 3, rule 78): each failure is planted through [`Plant`]
//! (the one test seam) and the emit must answer it as an error naming the pass or selector. It
//! must never succeed some other way: by skipping the pass, by taking the function as it was
//! before the pass, by running the other selector, or by dropping to the Reference tier. Each
//! planted case is paired with a run on the same function that plants nothing, so each test
//! shows that removing the planted cause removes the error. The Reference record form makes a
//! function only by a route stated before any selector runs (`choose_a64_route`, and
//! `a64_covers` answering `Covers::No`), and the made record says which (`RecordTier`).

use blaze_lir::{
    Flags, Op, Ty, VerifiedFunc,
    builder::{AsmPiece, Builder, Full, Param, Variadic},
    func::{BlockKind, Conv},
};
use blaze_own::Alloc;
use blaze_tier::{Arch, Machine, Names, Os, Outside, RoutinePlaces, TierError, TierName};

use super::{
    MidendPass, NotCovered, Plant, RecordTier, ReferenceRoute, Selector, SelectorChoice, SotaRecordAbiOpts,
    choose_a64_route, emit_sota_record_planted, optimize_sota_midend,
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
    b.finish_verified().expect("add LIR verifies")
}

/// `fn(a: f64, b: f64) -> f64 { a.copysign(b) }`: a `fcopysign` (instruction 2), which neither
/// `misel`'s subset nor `isel`'s takes, in a function the record path does not route to
/// Reference (no `asm`, not naked).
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
    b.finish_verified().expect("copysign LIR verifies")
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
    b.finish_verified().expect("wide LIR verifies")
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
    b.finish_verified().expect("asm LIR verifies")
}

fn emit(
    func: &VerifiedFunc<Alloc<'_>>,
    opts: SotaRecordAbiOpts<'_>,
    plant: Plant,
    alloc: Alloc<'_>,
) -> Result<(), RecordEmitError> {
    emit_sota_record_planted(func.verified(), &NoNames, &RoutinePlaces::NONE, opts, &[], plant, alloc).map(|_| ())
}

/// Which tier made `func`'s record and why ([`RecordTier`]), with `names` naming its references.
fn made(
    func: &VerifiedFunc<Alloc<'_>>,
    names: &dyn Names,
    opts: SotaRecordAbiOpts<'_>,
    plant: Plant,
    alloc: Alloc<'_>,
) -> Result<RecordTier, RecordEmitError> {
    emit_sota_record_planted(func.verified(), names, &RoutinePlaces::NONE, opts, &[], plant, alloc).map(|m| m.tier)
}

/// A mid-end pass that fails stops the emit with `EmitError::Pass` naming that pass. It does
/// not skip the pass and emit the function without it. Control: the same function with nothing
/// planted emits.
#[test]
fn planted_pass_failure_is_the_emit_error() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    let opts = SotaRecordAbiOpts::for_machine(MAC_ARM64);
    emit(&func, opts, Plant::None, heap.alloc()).expect("control: nothing planted, the add emits");
    let err = emit(&func, opts, Plant::PassFails(MidendPass::ScalarReplace), heap.alloc())
        .expect_err("a failing scalar_replace must fail the emit");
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
    let opts = SotaRecordAbiOpts::for_machine(MAC_ARM64);
    for pass in [MidendPass::ScalarReplace, MidendPass::SotaOptimizeFixpoint] {
        let err = emit(&func, opts, Plant::PassBreaksVerify(pass), heap.alloc())
            .expect_err("an output that does not verify must fail the emit");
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
    for opts in [SotaRecordAbiOpts::for_machine(MAC_ARM64), SotaRecordAbiOpts::for_machine_fast(MAC_ARM64)] {
        let err = emit(&func, opts, Plant::SelectorFails(Selector::Misel), heap.alloc())
            .expect_err("a failing misel must fail the emit, not hand the function to isel");
        assert!(
            matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Misel, .. })),
            "expected EmitError::Selector naming misel, got {err:?}"
        );
        emit(&func, opts, Plant::SelectorFails(Selector::Isel), heap.alloc())
            .expect("isel was not chosen, so its planted failure must never be reached");
    }
}

/// A function holding inline `asm` goes to the Reference record form. That choice is made from
/// the function as it is handed in, before the mid-end, and is never a reaction to a selector
/// failing. Under `InternalFast` only `misel` can speak the convention, so the route is the SOTA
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
    assert_eq!(choose_a64_route(view, true), None, "asm under InternalFast stays on the SOTA route");
    emit(&func, SotaRecordAbiOpts::for_machine(MAC_ARM64), Plant::None, heap.alloc())
        .expect("C ABI: the Reference record form assembles the asm");

    let internal_fast = SotaRecordAbiOpts { internal_fast: true, ..SotaRecordAbiOpts::for_machine_fast(MAC_ARM64) };
    let err = emit(&func, internal_fast, Plant::None, heap.alloc())
        .expect_err("InternalFast asm must fail: misel cannot select it and nothing else may");
    assert!(
        matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Misel, .. })),
        "expected EmitError::Selector naming misel, got {err:?}"
    );
}

/// The `Tier` path (`Sota::emit`, `compile_module_a64`) carries a pass failure out as
/// `TierError::Pass`, giving the pass by its blaze-lir name.
#[test]
fn planted_pass_failure_on_the_tier_path_is_tier_error_pass() {
    let heap = blaze_own::testing::heap();
    let func = add(heap.alloc());
    let run = |plant| optimize_sota_midend(func.verified(), MAC_ARM64, 3, true, None, plant, heap.alloc()).map(|_| ());
    run(Plant::None).expect("control: nothing planted, the mid-end runs");
    let err = run(Plant::PassFails(MidendPass::SotaOptimizeFixpoint))
        .map_err(super::MidendError::into_tier)
        .expect_err("a failing sota_optimize_fixpoint must fail the tier");
    assert!(
        matches!(err, TierError::Pass { tier: TierName::Sota, pass: "sota_optimize_fixpoint", .. }),
        "expected TierError::Pass naming sota_optimize_fixpoint, got {err:?}"
    );
}

/// A function neither selector covers is `Covers::No` in `a64_covers`, asked BEFORE either
/// selector runs, and goes to the Reference record form as the stated route
/// `ReferenceRoute::NotCovered` naming `isel`'s refusal (`fcopysign`, instruction 2): a decision,
/// not a failure caught. A failure planted on the `isel` run is never reached (no selector ran),
/// so the route is not a reaction to a selector failing. Control: the plain add, with the same
/// options, is made by the SOTA pipeline through `misel`. Removing the `Covers::No` arm from
/// `try_emit_sota_a64_core` (or the `isel::check_subset` call from `a64_covers`) makes this fail.
#[test]
fn neither_selector_covers_routes_to_reference_naming_the_reason() {
    let heap = blaze_own::testing::heap();
    let opts = SotaRecordAbiOpts::for_machine_fast(MAC_ARM64);
    let control = made(&add(heap.alloc()), &NoNames, opts, Plant::None, heap.alloc()).expect("control: the add emits");
    assert_eq!(control, RecordTier::Sota(SelectorChoice::Misel), "control: misel covers the add");
    let func = copysign(heap.alloc());
    for plant in [Plant::None, Plant::SelectorFails(Selector::Isel)] {
        let tier = made(&func, &NoNames, opts, plant, heap.alloc()).expect("fcopysign goes to the Reference record form");
        let RecordTier::Reference(route @ ReferenceRoute::NotCovered(NotCovered { inst, op, what, misel_refused })) = tier else {
            panic!("expected the NotCovered route ({plant:?}), got {tier:?}");
        };
        assert_eq!((inst, op, what), (Some(2), Some(Op::Fcopysign), "fcopysign"), "isel's refusal, op named ({plant:?})");
        assert!(matches!(misel_refused, TierError::Refused { tier: TierName::Sota, .. }), "misel refused first: {misel_refused:?}");
        assert_eq!(route.reason(), "fcopysign", "the reason a build counts per function");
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
    b.finish_verified().expect("the variadic call verifies")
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

/// A C-variadic call is covered (`Covers::Yes`): `misel` refuses its signature, `isel` places
/// its `...` values (pass/variadic.rs `place_of`), and the SOTA pipeline makes it through
/// `isel`. Planted control: once covered, a failure of the chosen selector is the error
/// (`EmitError::Selector` naming `isel`), never the Reference record form.
#[test]
fn variadic_call_is_covered_by_isel_and_its_refusal_after_yes_is_an_error() {
    let heap = blaze_own::testing::heap();
    let func = calls_variadic(heap.alloc());
    for opts in [SotaRecordAbiOpts::for_machine_fast(MAC_ARM64), SotaRecordAbiOpts::for_machine(MAC_ARM64)] {
        let tier = made(&func, &ByC, opts, Plant::None, heap.alloc()).expect("isel covers a C-variadic call");
        assert!(
            matches!(tier, RecordTier::Sota(SelectorChoice::Isel { misel_refused: TierError::Refused { what: "variadic signature", .. } })),
            "expected isel chosen after misel refused the variadic signature, got {tier:?}"
        );
        let err = made(&func, &ByC, opts, Plant::SelectorFails(Selector::Isel), heap.alloc())
            .expect_err("a failing isel after Covers::Yes must fail the emit");
        assert!(
            matches!(err, RecordEmitError::Emit(EmitError::Selector { selector: Selector::Isel, .. })),
            "expected EmitError::Selector naming isel, got {err:?}"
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
        b.finish_verified().expect("the body verifies")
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
