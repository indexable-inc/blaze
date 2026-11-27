//! The SOTA tier has no fallback (rule 3, rule 78): each failure is planted through [`Plant`]
//! (the one test seam) and the emit must answer it as an error naming the pass or selector. It
//! must never succeed some other way: by skipping the pass, by taking the function as it was
//! before the pass, by running the other selector, or by dropping to the Reference tier. Each
//! planted case is paired with a run on the same function that plants nothing, so each test
//! shows that removing the planted cause removes the error.

use blaze_lir::{
    Flags, Op, Ty, VerifiedFunc,
    builder::{AsmPiece, Builder, Full, Param, Variadic},
    func::{BlockKind, Conv},
};
use blaze_own::Alloc;
use blaze_tier::{Arch, Machine, Names, Os, Outside, RoutinePlaces, TierError, TierName};

use super::{
    MidendPass, Plant, ReferenceRoute, Selector, SotaRecordAbiOpts, choose_a64_route, emit_sota_record_planted,
    optimize_sota_midend,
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
