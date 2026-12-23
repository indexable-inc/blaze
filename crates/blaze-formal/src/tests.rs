//! Unit tests, 256-seed `blaze-sim` deterministic simulation tests (DST), and typed planted-bug
//! controls for all 6 `blaze-formal` verification engines.
//!
//! Strict hygiene:
//! - Zero `core::fmt` (error reporting uses `blaze_text::Show` + `blaze_text::Shown`).
//! - Zero `as` casts.
//! - Zero memory leaks: every test runs under `Counting::new(TestHeap)` and ends with
//!   `counting.assert_empty()`.

#![blaze::sans_io]

use core::mem;

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, replace_linear};
use blaze_sim::{Broken, Config, Tape, check, controls};
use blaze_text::{Put, Show, Shown, Writes};

use crate::cegar::{CegarConfig, CegarOutcome, CegarSystem, CegarTransition, verify_cegar};
use crate::octagon::{
    BoundsProofError, OctAssign, OctConstraint, Octagon, VarId,
};
use crate::plant::FormalPlant;
use crate::rely_guarantee::{
    ConcurrentProgram, RelationConstraint, RgError, RgStep, ThreadSpec, verify_rely_guarantee,
    verify_rely_guarantee_planted,
};
use crate::sct::{
    CallArc, CallSpec, DEFAULT_MAX_CLOSURE_GRAPHS, FuncId, ParamEdge, ParamIdx, SctFailure,
    SctProgram, verify_termination, verify_termination_planted,
};
use crate::stutter::{
    Lts, ObsLabel, StateId, StutterOutcome, StutterRefusalReason, verify_stuttering_simulation,
};
use crate::tv::{
    BlockId, EvalOutcome, FuncIr, IrBlock, IrOp, Terminator, TvRejection, ValId, digest_ir,
    eval_ir, validate_transform, validate_transform_planted,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FormalBroken {
    /// Concrete state escaped `gamma(oct)` after abstract transfer, closure, or widening.
    OctagonSoundnessViolated,
    /// Closed non-bottom octagon failed tight strengthening `m[r,c] <= floor((m[r,r'] + m[c',c])/2)`.
    OctagonNotTightlyClosed,
    /// `BoundsCheckElidedProof` discharged when concrete state violated `0 <= idx && idx + w <= len`.
    BoundsProofUnsound,
    /// SCT accepted a program that failed to terminate (or missed an idempotent non-decreasing cycle).
    SctAcceptedNonTerminating,
    /// TV accepted a rewrite that introduced UB/Poison on defined concrete inputs.
    TvAcceptedUbIntroduction,
    /// Rely-Guarantee accepted a program whose thread `guarantee_i` violated peer `rely_j`.
    RgAcceptedBrokenInterference,
    /// Unexpected internal error during simulation.
    InternalError(crate::FormalError),
}

impl Show for FormalBroken {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            FormalBroken::OctagonSoundnessViolated => {
                out.str("concrete state escaped gamma(octagon)");
            }
            FormalBroken::OctagonNotTightlyClosed => {
                out.str("closed octagon violated tight strengthening invariant");
            }
            FormalBroken::BoundsProofUnsound => {
                out.str("BoundsCheckElidedProof discharged on out-of-bounds concrete state");
            }
            FormalBroken::SctAcceptedNonTerminating => {
                out.str("SCT accepted non-terminating call graph");
            }
            FormalBroken::TvAcceptedUbIntroduction => {
                out.str("TV accepted rewrite introducing UB on defined input");
            }
            FormalBroken::RgAcceptedBrokenInterference => {
                out.str("Rely-Guarantee accepted broken guarantee <= rely interference");
            }
            FormalBroken::InternalError(cause) => {
                out.str("unexpected octagon error: ");
                cause.show(out);
            }
        }
    }
}

blaze_sim::plants! {
    impl FormalPlant breaks Shown<FormalBroken> {
        None,
        SkipOctagonStrengthening => Shown(FormalBroken::OctagonNotTightlyClosed),
        SkipSctIdempotentCheck => Shown(FormalBroken::SctAcceptedNonTerminating),
        SkipTvUbRefinementCheck => Shown(FormalBroken::TvAcceptedUbIntroduction),
        SkipRelyGuaranteeInclusion => Shown(FormalBroken::RgAcceptedBrokenInterference),
    }
}

// ================================================================================================
// 1. Octagon Abstract Domain Unit Tests
// ================================================================================================

#[test]
fn octagon_rounds_signed_extremes_without_narrowing_the_sum() {
    use crate::Bound::{Finite, PosInf};
    let min = Finite(i64::MIN);
    let max = Finite(i64::MAX);
    assert_eq!(min.add(min), min);
    assert_eq!(max.add(max), PosInf);
    assert_eq!(min.half_sum_floor(min), min);
    assert_eq!(max.half_sum_floor(max), max);
    assert_eq!(min.half_sum_floor(max), Finite(-1));
    assert_eq!(min.floor_even(), min);
    assert_eq!(Finite(-3).floor_even(), Finite(-4));
    assert_eq!(VarId(u16::MAX).neg_idx(), 131071);
}

#[test]
fn octagon_extreme_bounds_transfers_and_witnesses() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        match Octagon::top(u16::MAX, alloc) {
            Ok(oct) => {
                oct.drop_with(alloc);
                panic!("oversized dense DBM accepted");
            }
            Err(err) => assert_eq!(err, crate::FormalError::LimitExceeded { limit: 1 << 20 }),
        }
        let Ok(bottom) = Octagon::bottom(u16::MAX, alloc) else { panic!("sparse bottom") };
        bottom.drop_with(alloc);
        let x = VarId(0);
        let y = VarId(1);
        let Ok(oct) = Octagon::top(2, alloc) else { panic!("top") };
        let mut oct = LinearGuard::new(oct, |o| o.drop_with(alloc));
        assert_eq!(oct.entry(usize::MAX, 1), crate::Bound::PosInf);
        assert_eq!(oct.entry(0, 5), crate::Bound::PosInf);
        assert_eq!(oct.entails(OctConstraint::Upper { var: x, bound: i64::MAX - 1 }), Ok(false));
        assert_eq!(oct.entails(OctConstraint::Lower { var: x, bound: i64::MIN + 1 }), Ok(false));
        let diff = OctConstraint::Diff { lhs: x, rhs: y, bound: i64::MIN };
        assert_eq!(diff.negate(), Some(OctConstraint::Diff { lhs: y, rhs: x, bound: i64::MAX }));
        let offset = OctConstraint::EqOffset { lhs: x, rhs: y, offset: i64::MIN };
        assert_eq!(oct.add_constraint(offset), Ok(()));
        oct.close();
        assert_eq!(oct.entails(offset), Ok(true));
        assert!(!oct.contains_point(&[i64::MIN, 1]));
        let Ok(Some(point)) = oct.sample_point(alloc) else {
            panic!("expected representable point");
        };
        assert!(offset.holds_on(point.as_slice()));
        point.drop_with(Erased::new(alloc.alloc()).handle());

        assert_eq!(oct.assign(OctAssign::Const { dst: x, value: i64::MIN }), Ok(()));
        let op = OctAssign::NegAddConst { dst: y, src: x, delta: i64::MIN };
        let mut vals = [i64::MIN, 1];
        assert!(op.eval_concrete(&mut vals));
        assert_eq!(vals, [i64::MIN, 0]);
        assert_eq!(oct.assign(op), Ok(()));
        assert!(oct.contains_point(&vals));
        assert_eq!(oct.interval(y), Ok((Some(0), Some(0))));
        assert!(oct.prove_bounds_check(x, 0, y).is_err());
        assert_eq!(oct.assign(OctAssign::NegAddConst { dst: x, src: x, delta: i64::MIN }), Ok(()));
        assert_eq!(oct.assign(OctAssign::AddConst { dst: x, src: x, delta: 7 }), Ok(()));
        assert!(oct.is_closed());
        assert!(oct.contains_point(&[7, 0]));
        assert_eq!(oct.entails(OctConstraint::EqOffset { lhs: x, rhs: y, offset: 7 }), Ok(true));
    });
    counting.assert_empty();
}

#[test]
fn octagon_wrapped_length_cannot_authorize_bounds_elision() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let idx = VarId(0);
        let len = VarId(1);
        for (value, op) in [
            (i64::MAX, OctAssign::AddConst { dst: len, src: len, delta: 1 }),
            (i64::MIN, OctAssign::NegAddConst { dst: len, src: len, delta: 0 }),
        ] {
            let Ok(oct) = Octagon::top(2, alloc) else { panic!("top") };
            let mut oct = LinearGuard::new(oct, |o| o.drop_with(alloc));
            assert_eq!(oct.assign(OctAssign::Const { dst: idx, value: 0 }), Ok(()));
            assert_eq!(oct.assign(OctAssign::Const { dst: len, value }), Ok(()));
            assert_eq!(oct.assign(op), Ok(()));
            // Both produce 2^63 over integers, but i64::MIN on a wrapping machine.
            assert_eq!(oct.entails(OctConstraint::Lower { var: len, bound: 1 }), Ok(true));
            let refused = Err(BoundsProofError::AssignmentMayWrap);
            assert_eq!(oct.prove_bounds_check(idx, 1, len), refused);
            assert_eq!(oct.add_constraint(OctConstraint::Upper { var: len, bound: 0 }), Ok(()));
            oct.close();
            assert!(oct.is_bottom());
            assert_eq!(oct.prove_bounds_check(idx, 1, len), refused);

            let Ok(safe) = Octagon::abstract_points(2, &[&[0, 1]], alloc) else { panic!("safe") };
            let safe = LinearGuard::new(safe, |o| o.drop_with(alloc));
            assert!(safe.prove_bounds_check(idx, 1, len).is_ok());
            let Ok(joined) = oct.join(&safe, alloc) else { panic!("join") };
            let joined = LinearGuard::new(joined, |o| o.drop_with(alloc));
            assert_eq!(joined.prove_bounds_check(idx, 1, len), refused);
            assert_eq!(joined.leq(&safe), Ok(false));
            assert_ne!(joined.state_digest(), safe.state_digest());
        }

        // A lower bound alone cannot exclude MAX + 1. A strict relational
        // upper bound is sufficient even if neither endpoint is constant.
        let Ok(oct) = Octagon::top(3, alloc) else { panic!("top") };
        let mut oct = LinearGuard::new(oct, |o| o.drop_with(alloc));
        assert_eq!(oct.add_constraint(OctConstraint::Lower { var: idx, bound: 0 }), Ok(()));
        let op = OctAssign::AddConst { dst: len, src: idx, delta: 1 };
        let Ok(possible) = oct.clone_in(alloc) else { panic!("clone") };
        let mut possible = LinearGuard::new(possible, |o| o.drop_with(alloc));
        assert_eq!(possible.assign(op), Ok(()));
        assert_eq!(possible.prove_bounds_check(idx, 1, len), Err(BoundsProofError::AssignmentMayWrap));
        assert_eq!(
            oct.add_constraint(OctConstraint::Diff { lhs: idx, rhs: VarId(2), bound: -1 }),
            Ok(())
        );
        assert_eq!(oct.assign(op), Ok(()));
        assert!(oct.prove_bounds_check(idx, 1, len).is_ok());
    });
    counting.assert_empty();
}

#[test]
fn octagon_negative_odd_closure_join_and_narrowing() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let x = VarId(0);
        let Ok(left) = Octagon::top(1, alloc) else { panic!("top") };
        let mut left = LinearGuard::new(left, |o| o.drop_with(alloc));
        assert_eq!(
            left.add_constraint(OctConstraint::SumUpper { lhs: x, rhs: x, bound: -3 }),
            Ok(())
        );
        assert!(!left.is_tightly_strengthened());
        left.close();
        assert_eq!(left.interval(x), Ok((None, Some(-2))));
        let Ok(right) = left.clone_in(alloc) else { panic!("clone") };
        let mut right = LinearGuard::new(right, |o| o.drop_with(alloc));
        assert_eq!(right.add_constraint(OctConstraint::Upper { var: x, bound: -4 }), Ok(()));
        right.close();
        let Ok(narrowed) = left.narrow(&right, alloc) else { panic!("narrow") };
        let narrowed = LinearGuard::new(narrowed, |o| o.drop_with(alloc));
        assert!(narrowed.contains_point(&[-2]));

        assert_eq!(
            left.add_constraint(OctConstraint::SumLower { lhs: x, rhs: x, bound: 3 }),
            Ok(())
        );
        let Ok(joined) = left.join(&right, alloc) else { panic!("join") };
        let joined = LinearGuard::new(joined, |o| o.drop_with(alloc));
        assert_eq!(joined.leq(&right), Ok(true));
        left.close();
        assert!(left.is_bottom());
    });
    counting.assert_empty();
}

#[test]
fn octagon_relational_bounds_check_elision_and_strengthening() {
    #[cfg(target_pointer_width = "64")]
    {
        // Zero stored allocator: only var_count + flags + CompactVec (16 bytes) = 24 bytes.
        assert!(mem::size_of::<Octagon<'_>>() <= 32);
    }

    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let idx = VarId(0);
        let len = VarId(1);

        // Relational invariant `0 <= i` and `i + 4 <= n` (`n` completely unbounded — impossible
        // for interval analysis to prove!).
        let Ok(oct) = Octagon::top(2, alloc) else { panic!("top") };
        let mut oct = LinearGuard::new(oct, |o| o.drop_with(alloc));
        assert_eq!(oct.add_constraint(OctConstraint::Lower { var: idx, bound: 0 }), Ok(()));
        assert_eq!(
            oct.add_constraint(OctConstraint::Diff { lhs: idx, rhs: len, bound: -4 }),
            Ok(())
        );
        oct.close();
        assert!(!oct.is_bottom());
        assert!(oct.is_tightly_strengthened());

        // Proves `0 <= i && i + 4 <= n`!
        let Ok(proof) = oct.prove_bounds_check(idx, 4, len) else {
            panic!("must prove i + 4 <= n");
        };
        assert_eq!(proof.idx(), idx);
        assert_eq!(proof.width(), 4);
        assert_eq!(proof.len(), len);
        assert!(!proof.is_vacuous());
        assert_ne!(proof.digest(), crate::ProofDigest::ZERO);

        // Refuses `i + 5 <= n` (off-by-one caught!).
        assert!(matches!(
            oct.prove_bounds_check(idx, 5, len),
            Err(BoundsProofError::UpperBoundNotProved { width: 5, .. })
        ));

        // Strengthening test: `0 <= idx <= 3` and `len >= 4` has no direct relational edge,
        // so ONLY tight strengthening deduces `idx - len <= -1` (proving `idx + 1 <= len`)!
        let Ok(strengthened) = Octagon::top(2, alloc) else { panic!("top") };
        let mut strengthened = LinearGuard::new(strengthened, |o| o.drop_with(alloc));
        assert_eq!(
            strengthened.add_constraint(OctConstraint::Lower { var: idx, bound: 0 }),
            Ok(())
        );
        assert_eq!(
            strengthened.add_constraint(OctConstraint::Upper { var: idx, bound: 3 }),
            Ok(())
        );
        assert_eq!(
            strengthened.add_constraint(OctConstraint::Lower { var: len, bound: 4 }),
            Ok(())
        );
        strengthened.close();
        assert!(strengthened.is_tightly_strengthened());
        let Ok(p2) = strengthened.prove_bounds_check(idx, 1, len) else {
            panic!("strengthening must prove idx + 1 <= len");
        };
        assert_eq!(p2.width(), 1);

        // Integer parity tightening: `v0 + v1 <= 1`, `v0 - v1 <= 0` => `2*v0 <= 1` => `v0 <= 0`!
        let Ok(parity) = Octagon::top(2, alloc) else { panic!("top") };
        let mut parity = LinearGuard::new(parity, |o| o.drop_with(alloc));
        assert_eq!(
            parity.add_constraint(OctConstraint::SumUpper { lhs: idx, rhs: len, bound: 1 }),
            Ok(())
        );
        assert_eq!(
            parity.add_constraint(OctConstraint::Diff { lhs: idx, rhs: len, bound: 0 }),
            Ok(())
        );
        parity.close();
        assert_eq!(parity.entails(OctConstraint::Upper { var: idx, bound: 0 }), Ok(true));
    });
    counting.assert_empty();
}

#[test]
fn octagon_transfers_widening_thresholds_and_narrowing_loop() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let i = VarId(0);
        let n = VarId(1);

        // Loop: `i = 0; assume(n >= 0); while i < n { i = i + 1; }`
        // Using threshold widening `nabla_T` with threshold 0 preserves `i - n <= 0` (`i <= n`)
        // in finitely many iterations, and narrowing recovers `0 <= i <= n`!
        let Ok(inv) = Octagon::top(2, alloc) else { panic!("top") };
        let mut inv = LinearGuard::new(inv, |o| o.drop_with(alloc));
        assert_eq!(inv.add_constraint(OctConstraint::EqConst { var: i, value: 0 }), Ok(()));
        assert_eq!(inv.add_constraint(OctConstraint::Lower { var: n, bound: 0 }), Ok(()));
        inv.close();

        let thresholds = [0i64, 1i64];
        let mut iter = 0u32;
        while iter < 16 {
            let Ok(body) = inv.clone_in(alloc) else { panic!("clone") };
            let mut body = LinearGuard::new(body, |o| o.drop_with(alloc));
            // Guard: `i < n`, i.e., `i - n <= -1`.
            assert_eq!(
                body.add_constraint(OctConstraint::Diff { lhs: i, rhs: n, bound: -1 }),
                Ok(())
            );
            body.close();
            // Inside loop body, bounds check `0 <= i && i + 1 <= n` is provably elided!
            assert!(body.prove_bounds_check(i, 1, n).is_ok());

            // Step: `i = i + 1`.
            assert_eq!(body.assign(OctAssign::AddConst { dst: i, src: i, delta: 1 }), Ok(()));

            let Ok(joined) = inv.join(&body, alloc) else { panic!("join") };
            let joined = LinearGuard::new(joined, |o| o.drop_with(alloc));
            let Ok(stable) = joined.leq(&inv) else { panic!("leq") };
            if stable {
                break;
            }
            let Ok(widened) = inv.widen_thresholds(&joined, &thresholds, alloc) else {
                panic!("widen");
            };
            let old = replace_linear(&mut *inv, widened);
            old.drop_with(alloc);
            iter += 1;
        }
        assert!(iter < 16, "widening must converge in finitely many steps");
        inv.close();

        // One narrowing step to recover any tightened constraints.
        let Ok(body_after) = inv.clone_in(alloc) else { panic!("clone") };
        let mut body_after = LinearGuard::new(body_after, |o| o.drop_with(alloc));
        assert_eq!(
            body_after.add_constraint(OctConstraint::Diff { lhs: i, rhs: n, bound: -1 }),
            Ok(())
        );
        body_after.close();
        assert_eq!(body_after.assign(OctAssign::AddConst { dst: i, src: i, delta: 1 }), Ok(()));
        let Ok(init_copy) = Octagon::top(2, alloc) else { panic!("top") };
        let mut init_copy = LinearGuard::new(init_copy, |o| o.drop_with(alloc));
        assert_eq!(init_copy.add_constraint(OctConstraint::EqConst { var: i, value: 0 }), Ok(()));
        assert_eq!(init_copy.add_constraint(OctConstraint::Lower { var: n, bound: 0 }), Ok(()));
        init_copy.close();
        let Ok(next_f) = init_copy.join(&body_after, alloc) else { panic!("join") };
        let next_f = LinearGuard::new(next_f, |o| o.drop_with(alloc));
        let Ok(narrowed) = inv.narrow(&next_f, alloc) else { panic!("narrow") };
        let narrowed = LinearGuard::new(narrowed, |o| o.drop_with(alloc));

        // Final loop invariant entails `0 <= i` and `i <= n`!
        assert_eq!(narrowed.entails(OctConstraint::Lower { var: i, bound: 0 }), Ok(true));
        assert_eq!(narrowed.entails(OctConstraint::Diff { lhs: i, rhs: n, bound: 0 }), Ok(true));

        // Negation transfer `v0 = -v0 + 10`: from `v0 == 3` yields `v0 == 7`.
        let Ok(neg_oct) = Octagon::top(1, alloc) else { panic!("top") };
        let mut neg_oct = LinearGuard::new(neg_oct, |o| o.drop_with(alloc));
        assert_eq!(neg_oct.assign(OctAssign::Const { dst: VarId(0), value: 3 }), Ok(()));
        assert_eq!(
            neg_oct.assign(OctAssign::NegAddConst { dst: VarId(0), src: VarId(0), delta: 10 }),
            Ok(())
        );
        assert!(neg_oct.contains_point(&[7]));
        assert!(!neg_oct.contains_point(&[6]));
    });
    counting.assert_empty();
}

// ================================================================================================
// 2. Size-Change Termination (SCT) Unit Tests
// ================================================================================================

#[test]
fn sct_closure_requires_full_frontier_and_dense_work_budget() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let weak = CallArc {
            src_param: ParamIdx(0),
            dst_param: ParamIdx(0),
            edge: ParamEdge::WeakDown,
        };
        let strict = CallArc { edge: ParamEdge::StrictDown, ..weak };
        let calls = [
            CallSpec { from: FuncId(1), to: FuncId(0), arcs: &[strict, weak] },
            CallSpec { from: FuncId(0), to: FuncId(1), arcs: &[weak] },
            CallSpec { from: FuncId(1), to: FuncId(0), arcs: &[strict] },
        ];
        let mut program = SctProgram { arities: &[1, 1], calls: &calls, max_closure_graphs: 0 };
        // Two direct graphs, two strict self-cycles and the strict version of 0 -> 1.
        for limit in [0, 1, 2, 3, 4] {
            program.max_closure_graphs = limit;
            assert_eq!(
                verify_termination(&program),
                Err(SctFailure::ClosureLimitExceeded { limit })
            );
        }
        program.max_closure_graphs = 5;
        let Ok(proof) = verify_termination(&program) else {
            panic!("mixed strict and weak closure");
        };
        assert_eq!(proof.closure_size(), 5);
        assert_eq!(proof.idempotent_cycles_checked(), 2);

        let empty_loop = [CallSpec { from: FuncId(0), to: FuncId(0), arcs: &[] }];
        let nullary = SctProgram { arities: &[0], calls: &empty_loop, max_closure_graphs: 1 };
        assert_eq!(
            verify_termination(&nullary),
            Err(SctFailure::NonTerminatingCycle { func: FuncId(0) })
        );
        let huge = SctProgram { arities: &[u16::MAX], ..nullary };
        assert_eq!(verify_termination(&huge), Err(SctFailure::SizeOverflow));
        let cubic = SctProgram { arities: &[512], ..nullary };
        assert_eq!(verify_termination(&cubic), Err(SctFailure::SizeOverflow));
    }
    counting.assert_empty();
}

#[test]
fn sct_ackermann_mutual_recursion_swap_and_non_terminating_refusals() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {

        // (a) Ackermann `ack(m, n)`:
        //   call 1: ack(m - 1, 1)         => m' < m
        //   call 2: ack(m, n - 1)         => m' <= m, n' < n
        //   call 3: ack(m - 1, ack(...))  => m' < m
        let ack_c1 = [CallArc {
            src_param: ParamIdx(0),
            dst_param: ParamIdx(0),
            edge: ParamEdge::StrictDown,
        }];
        let ack_c2 = [
            CallArc {
                src_param: ParamIdx(0),
                dst_param: ParamIdx(0),
                edge: ParamEdge::WeakDown,
            },
            CallArc {
                src_param: ParamIdx(1),
                dst_param: ParamIdx(1),
                edge: ParamEdge::StrictDown,
            },
        ];
        let ack_calls = [
            CallSpec { from: FuncId(0), to: FuncId(0), arcs: &ack_c1 },
            CallSpec { from: FuncId(0), to: FuncId(0), arcs: &ack_c2 },
        ];
        let ack_prog = SctProgram {
            arities: &[2],
            calls: &ack_calls,
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };
        let Ok(ack_proof) = verify_termination(&ack_prog) else {
            panic!("Ackermann terminates");
        };
        assert_eq!(ack_proof.func_count(), 1);
        assert!(ack_proof.idempotent_cycles_checked() >= 2);

        // (b) Mutual recursion `even(n) -> odd(n - 1)`, `odd(n) -> even(n - 1)` terminates.
        let dec0 = [CallArc {
            src_param: ParamIdx(0),
            dst_param: ParamIdx(0),
            edge: ParamEdge::StrictDown,
        }];
        let mutual_calls = [
            CallSpec { from: FuncId(0), to: FuncId(1), arcs: &dec0 },
            CallSpec { from: FuncId(1), to: FuncId(0), arcs: &dec0 },
        ];
        let mutual_prog = SctProgram {
            arities: &[1, 1],
            calls: &mutual_calls,
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };
        let Ok(mutual_proof) = verify_termination(&mutual_prog) else {
            panic!("mutual even/odd terminates");
        };
        assert_eq!(mutual_proof.func_count(), 2);

        // (c) Parameter-swapping terminating loop `f(x, y) -> f(y, x - 1)`:
        //   G has 0 -(<)-> 1 and 1 -(<=)-> 0; G^2 has 0 -(<)-> 0 and 1 -(<)-> 1!
        let swap_dec = [
            CallArc {
                src_param: ParamIdx(0),
                dst_param: ParamIdx(1),
                edge: ParamEdge::StrictDown,
            },
            CallArc {
                src_param: ParamIdx(1),
                dst_param: ParamIdx(0),
                edge: ParamEdge::WeakDown,
            },
        ];
        let swap_ok_calls = [CallSpec { from: FuncId(0), to: FuncId(0), arcs: &swap_dec }];
        let swap_ok = SctProgram {
            arities: &[2],
            calls: &swap_ok_calls,
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };
        assert!(verify_termination(&swap_ok).is_ok());

        // (d) Non-terminating swap loop `f(x, y) -> f(y, x)` MUST be refused!
        let swap_inf = [
            CallArc {
                src_param: ParamIdx(0),
                dst_param: ParamIdx(1),
                edge: ParamEdge::WeakDown,
            },
            CallArc {
                src_param: ParamIdx(1),
                dst_param: ParamIdx(0),
                edge: ParamEdge::WeakDown,
            },
        ];
        let swap_bad_calls = [CallSpec { from: FuncId(0), to: FuncId(0), arcs: &swap_inf }];
        let swap_bad = SctProgram {
            arities: &[2],
            calls: &swap_bad_calls,
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };
        assert_eq!(
            verify_termination(&swap_bad),
            Err(SctFailure::NonTerminatingCycle { func: FuncId(0) })
        );

        // (e) Non-terminating mutual loop `f(n) -> g(n)`, `g(n) -> f(n)` MUST be refused!
        let eq0 = [CallArc {
            src_param: ParamIdx(0),
            dst_param: ParamIdx(0),
            edge: ParamEdge::WeakDown,
        }];
        let bad_mut_calls = [
            CallSpec { from: FuncId(0), to: FuncId(1), arcs: &eq0 },
            CallSpec { from: FuncId(1), to: FuncId(0), arcs: &eq0 },
        ];
        let bad_mut = SctProgram {
            arities: &[1, 1],
            calls: &bad_mut_calls,
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };
        assert!(matches!(
            verify_termination(&bad_mut),
            Err(SctFailure::NonTerminatingCycle { .. })
        ));
    }
    counting.assert_empty();
}

// ================================================================================================
// 3. Translation Validation (TV) Unit Tests
// ================================================================================================

#[test]
fn tv_ub_requires_the_entire_path_and_preserves_guard_implication() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        // Both return zero. Only the target executes assume(0) on !a && b.
        let ops = [IrOp::Param(0), IrOp::Param(1), IrOp::Const(0), IrOp::AssumeNonZero(ValId(2))];
        let branch = |v: u16, t: u16| Terminator::Branch {
            cond: ValId(v), then_bb: BlockId(t), else_bb: BlockId(3),
        };
        let ret = Terminator::Return(ValId(2));
        let blocks = [
            IrBlock { inst_start: 0, inst_len: 3, term: branch(0, 1) },
            IrBlock { inst_start: 3, inst_len: 0, term: branch(1, 2) },
            IrBlock { inst_start: 3, inst_len: 1, term: ret },
            IrBlock { inst_start: 3, inst_len: 0, term: ret },
        ];
        let src = FuncIr { param_count: 2, insts: &ops, blocks: &blocks, entry: BlockId(0) };
        let mut hoisted = blocks;
        hoisted[0].term = branch(1, 2);
        let dst = FuncIr { blocks: &hoisted, ..src };
        assert_eq!(eval_ir(&src, &[0, 1]), EvalOutcome::Value(0));
        assert_eq!(eval_ir(&dst, &[0, 1]), EvalOutcome::Ub);
        assert_eq!(validate_transform(&src, &dst), Err(TvRejection::IntroducedUb));
        let Ok(narrowed) = validate_transform(&dst, &src) else {
            panic!("stronger guard removes UB");
        };
        let Ok(unchanged) = validate_transform(&dst, &dst) else {
            panic!("identity");
        };
        assert_ne!(narrowed.after_digest(), unchanged.after_digest());
        assert_ne!(narrowed.proof_digest(), unchanged.proof_digest());
    }
    counting.assert_empty();
}

#[test]
fn tv_rejects_redefinition_bad_dead_edges_and_exhausted_walks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let ops = [IrOp::Const(0)];
        let ret = IrBlock { inst_start: 0, inst_len: 1, term: Terminator::Return(ValId(0)) };
        let duplicate = [IrBlock { term: Terminator::Jump(BlockId(1)), ..ret }, ret];
        let ir = FuncIr { param_count: 0, insts: &ops, blocks: &duplicate, entry: BlockId(0) };
        assert_eq!(validate_transform(&ir, &ir), Err(TvRejection::InvalidIr));
        assert_eq!(eval_ir(&ir, &[]), EvalOutcome::Invalid);
        let dead_edge = [IrBlock {
            term: Terminator::Branch { cond: ValId(0), then_bb: BlockId(2), else_bb: BlockId(1) },
            ..ret
        }, IrBlock { inst_len: 0, ..ret }];
        let malformed = FuncIr { blocks: &dead_edge, ..ir };
        assert_eq!(validate_transform(&malformed, &malformed), Err(TvRejection::InvalidIr));
        assert_eq!(eval_ir(&malformed, &[]), EvalOutcome::Invalid);

        let cycle = [IrBlock { inst_start: 0, inst_len: 0, term: Terminator::Jump(BlockId(0)) }];
        let looping = FuncIr { blocks: &cycle, ..ir };
        assert_eq!(validate_transform(&looping, &looping), Err(TvRejection::DepthExceeded));
        assert_eq!(eval_ir(&looping, &[]), EvalOutcome::Invalid);

        // Twenty independent branches fit the depth bound but have 2^20 paths.
        // Each layer's two blocks both branch into the next pair.
        let mut params = [IrOp::Const(0); 20];
        let mut layers = [IrBlock { inst_len: 0, ..ret }; 41];
        for (i, op) in (0u16..20).zip(params.iter_mut()) {
            *op = IrOp::Param(i);
        }
        for (i, block) in (0u16..39).zip(layers.iter_mut()) {
            let layer = (i + 1) / 2;
            block.term = Terminator::Branch {
                cond: ValId(layer),
                then_bb: BlockId(2 * layer + 1),
                else_bb: BlockId(2 * layer + 2),
            };
        }
        layers[0].inst_len = 20;
        let wide = FuncIr { param_count: 20, insts: &params, blocks: &layers, entry: BlockId(0) };
        assert_eq!(validate_transform(&wide, &wide), Err(TvRejection::DepthExceeded));

        // One block can still exhaust the recursive linear normalizer.
        // Each distinct parameter adds a level to the canonical sum.
        let mut sum = [IrOp::Const(0); 67];
        for (i, op) in (0u16..67).zip(sum.iter_mut()) {
            *op = if i < 34 {
                IrOp::Param(i)
            } else {
                let prev = if i == 34 { 0 } else { i - 1 };
                IrOp::Add(ValId(prev), ValId(i - 33))
            };
        }
        let block = [IrBlock { inst_start: 0, inst_len: 67, term: Terminator::Return(ValId(66)) }];
        let deep = FuncIr { param_count: 34, insts: &sum, blocks: &block, entry: BlockId(0) };
        assert_eq!(validate_transform(&deep, &deep), Err(TvRejection::DepthExceeded));
    }
    counting.assert_empty();
}

#[test]
fn tv_validates_sound_optimizations_and_catches_buggy_rewrites() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {

        // (a) Strength reduction + algebraic identity + GVN + DCE:
        //   before: t0 = param(0); t1 = t0 + 1; t2 = t0 + 2; dead = t0 * 99; ret (t1 + t2)
        //   after:  t0 = param(0); ret ((t0 << 1) + 3)
        let before_insts = [
            IrOp::Param(0),
            IrOp::Const(1),
            IrOp::Add(ValId(0), ValId(1)),
            IrOp::Const(2),
            IrOp::Add(ValId(0), ValId(3)),
            IrOp::Const(99),
            IrOp::Mul(ValId(0), ValId(5)), // dead!
            IrOp::Add(ValId(2), ValId(4)),
        ];
        let before_blocks =
            [IrBlock { inst_start: 0, inst_len: 8, term: Terminator::Return(ValId(7)) }];
        let before = FuncIr {
            param_count: 1,
            insts: &before_insts,
            blocks: &before_blocks,
            entry: BlockId(0),
        };

        let after_insts = [
            IrOp::Param(0),
            IrOp::Const(1),
            IrOp::Shl(ValId(0), ValId(1)),
            IrOp::Const(3),
            IrOp::Add(ValId(2), ValId(3)),
        ];
        let after_blocks =
            [IrBlock { inst_start: 0, inst_len: 5, term: Terminator::Return(ValId(4)) }];
        let after = FuncIr {
            param_count: 1,
            insts: &after_insts,
            blocks: &after_blocks,
            entry: BlockId(0),
        };

        let Ok(proof) = validate_transform(&before, &after) else {
            panic!("valid strength reduction");
        };
        assert_eq!(proof.before_digest(), digest_ir(&before));
        assert_eq!(proof.after_digest(), digest_ir(&after));

        // (b) Dead-branch elimination (even with UB in dead branch!):
        //   before: if 0 { sdiv(x, 0) } else { x + 0 }
        //   after:  x
        let db_before_insts = [
            IrOp::Param(0),
            IrOp::Const(0),
            IrOp::SDiv(ValId(0), ValId(1)), // BB1 (dead)
            IrOp::Add(ValId(0), ValId(1)),  // BB2 (live)
        ];
        let db_before_blocks = [
            IrBlock {
                inst_start: 0,
                inst_len: 2,
                term: Terminator::Branch {
                    cond: ValId(1),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                },
            },
            IrBlock { inst_start: 2, inst_len: 1, term: Terminator::Return(ValId(2)) },
            IrBlock { inst_start: 3, inst_len: 1, term: Terminator::Return(ValId(3)) },
        ];
        let db_before = FuncIr {
            param_count: 1,
            insts: &db_before_insts,
            blocks: &db_before_blocks,
            entry: BlockId(0),
        };
        let db_after_insts = [IrOp::Param(0)];
        let db_after_blocks =
            [IrBlock { inst_start: 0, inst_len: 1, term: Terminator::Return(ValId(0)) }];
        let db_after = FuncIr {
            param_count: 1,
            insts: &db_after_insts,
            blocks: &db_after_blocks,
            entry: BlockId(0),
        };
        assert!(validate_transform(&db_before, &db_after).is_ok());

        // (c) UB refinement: `AddNsw(x, y)` -> `Add(x, y)` is VALID (removes UB),
        //     but `Add(x, y)` -> `AddNsw(x, y)` is INVALID (`IntroducedUb`)!
        let nsw_insts = [IrOp::Param(0), IrOp::Param(1), IrOp::AddNsw(ValId(0), ValId(1))];
        let wrap_insts = [IrOp::Param(0), IrOp::Param(1), IrOp::Add(ValId(0), ValId(1))];
        let one_blk = [IrBlock { inst_start: 0, inst_len: 3, term: Terminator::Return(ValId(2)) }];
        let nsw_fn = FuncIr { param_count: 2, insts: &nsw_insts, blocks: &one_blk, entry: BlockId(0) };
        let wrap_fn =
            FuncIr { param_count: 2, insts: &wrap_insts, blocks: &one_blk, entry: BlockId(0) };
        assert!(validate_transform(&nsw_fn, &wrap_fn).is_ok());
        assert_eq!(validate_transform(&wrap_fn, &nsw_fn), Err(TvRejection::IntroducedUb));

        // (d) Unsafe LICM hoisting of `SDiv(a, b)` out of `if b != 0` guard MUST be caught!
        let licm_src_insts = [
            IrOp::Param(0),
            IrOp::Param(1),
            IrOp::SDiv(ValId(0), ValId(1)), // BB1: guarded by b != 0
            IrOp::Const(0),                 // BB2: b == 0
        ];
        let licm_src_blocks = [
            IrBlock {
                inst_start: 0,
                inst_len: 2,
                term: Terminator::Branch {
                    cond: ValId(1),
                    then_bb: BlockId(1),
                    else_bb: BlockId(2),
                },
            },
            IrBlock { inst_start: 2, inst_len: 1, term: Terminator::Return(ValId(2)) },
            IrBlock { inst_start: 3, inst_len: 1, term: Terminator::Return(ValId(3)) },
        ];
        let licm_src = FuncIr {
            param_count: 2,
            insts: &licm_src_insts,
            blocks: &licm_src_blocks,
            entry: BlockId(0),
        };
        // Hoisted `SDiv` into entry block before checking `b != 0`!
        let licm_bad_insts = [
            IrOp::Param(0),
            IrOp::Param(1),
            IrOp::SDiv(ValId(0), ValId(1)), // UNGUARDED UB!
            IrOp::Const(0),
            IrOp::Select { cond: ValId(1), then_val: ValId(2), else_val: ValId(3) },
        ];
        let licm_bad_blocks =
            [IrBlock { inst_start: 0, inst_len: 5, term: Terminator::Return(ValId(4)) }];
        let licm_bad = FuncIr {
            param_count: 2,
            insts: &licm_bad_insts,
            blocks: &licm_bad_blocks,
            entry: BlockId(0),
        };
        assert_eq!(validate_transform(&licm_src, &licm_bad), Err(TvRejection::IntroducedUb));
        // Concrete confirmation on `(10, 0)`: source returns `Value(0)`, hoisted hits `Ub`!
        assert_eq!(eval_ir(&licm_src, &[10, 0]), EvalOutcome::Value(0));
        assert_eq!(eval_ir(&licm_bad, &[10, 0]), EvalOutcome::Ub);

        // Even an unused result must preserve signed division and shift safety.
        let zero = [IrOp::Const(0)];
        let total = FuncIr { param_count: 0, insts: &zero, ..db_after };
        let block = [IrBlock { inst_start: 0, inst_len: 4, term: Terminator::Return(ValId(0)) }];
        for (rhs, op) in [
            (-1, IrOp::SDiv(ValId(1), ValId(2))),
            (0, IrOp::SDiv(ValId(1), ValId(2))),
            (-1, IrOp::Shl(ValId(1), ValId(2))),
            (64, IrOp::AShr(ValId(1), ValId(2))),
        ] {
            let ops = [IrOp::Const(0), IrOp::Const(i64::MIN), IrOp::Const(rhs), op];
            let target = FuncIr { insts: &ops, blocks: &block, ..total };
            assert_eq!(eval_ir(&target, &[]), EvalOutcome::Ub);
            assert_eq!(validate_transform(&total, &target), Err(TvRejection::IntroducedUb));
        }

        // (e) Value mismatch rewrite (`x * 3` -> `x << 2`) MUST be caught!
        let mul3_insts = [IrOp::Param(0), IrOp::Const(3), IrOp::Mul(ValId(0), ValId(1))];
        let shl2_insts = [IrOp::Param(0), IrOp::Const(2), IrOp::Shl(ValId(0), ValId(1))];
        let mul3_fn =
            FuncIr { param_count: 1, insts: &mul3_insts, blocks: &one_blk, entry: BlockId(0) };
        let shl2_fn =
            FuncIr { param_count: 1, insts: &shl2_insts, blocks: &one_blk, entry: BlockId(0) };
        assert_eq!(validate_transform(&mul3_fn, &shl2_fn), Err(TvRejection::ValueMismatch));
    }
    counting.assert_empty();
}

// ================================================================================================
// 4. CEGAR Unit Tests
// ================================================================================================

#[test]
fn cegar_refines_spurious_trace_to_safety_and_finds_genuine_counterexample() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let x = VarId(0);
        let y = VarId(1);

        // (a) Safe relational loop:
        //   init: x == 0, y == 0
        //   step: if x <= 9 { x = x + 1; y = y + 1; }
        //   bad:  x - y >= 1  (impossible since `x == y` is an inductive relational invariant!)
        let init_safe = [
            OctConstraint::EqConst { var: x, value: 0 },
            OctConstraint::EqConst { var: y, value: 0 },
        ];
        let step_guard = [OctConstraint::Upper { var: x, bound: 9 }];
        let step_updates = [
            OctAssign::AddConst { dst: x, src: x, delta: 1 },
            OctAssign::AddConst { dst: y, src: y, delta: 1 },
        ];
        let transitions = [CegarTransition { guard: &step_guard, updates: &step_updates }];
        let bad_safe = [OctConstraint::Diff { lhs: y, rhs: x, bound: -1 }]; // y - x <= -1 <=> x - y >= 1

        let safe_sys = CegarSystem {
            var_count: 2,
            init: &init_safe,
            transitions: &transitions,
            bad: &bad_safe,
            config: CegarConfig::DEFAULT,
        };
        let Ok(outcome) = verify_cegar(&safe_sys) else {
            panic!("CEGAR must converge");
        };
        match outcome {
            CegarOutcome::Safe(proof) => {
                assert!(proof.refinement_iterations() >= 1, "must refine from empty predicates");
                assert!(proof.predicates_used() >= 1);
                assert_ne!(proof.digest(), crate::ProofDigest::ZERO);
            }
            CegarOutcome::Unsafe(cex) => {
                cex.drop_with(handle);
                panic!("safe system falsely reported unsafe");
            }
        }

        // (b) Unsafe system with genuine 3-step counterexample:
        //   init: x == 0
        //   step: if x <= 2 { x = x + 1 }
        //   bad:  x >= 3
        let init_unsafe = [OctConstraint::EqConst { var: x, value: 0 }];
        let u_guard = [OctConstraint::Upper { var: x, bound: 2 }];
        let u_updates = [OctAssign::AddConst { dst: x, src: x, delta: 1 }];
        let u_trans = [CegarTransition { guard: &u_guard, updates: &u_updates }];
        let bad_unsafe = [OctConstraint::Lower { var: x, bound: 3 }];
        let unsafe_sys = CegarSystem {
            var_count: 1,
            init: &init_unsafe,
            transitions: &u_trans,
            bad: &bad_unsafe,
            config: CegarConfig::DEFAULT,
        };
        let Ok(u_outcome) = verify_cegar(&unsafe_sys) else {
            panic!("CEGAR must find witness");
        };
        match u_outcome {
            CegarOutcome::Safe(_) => panic!("unsafe system falsely proved safe"),
            CegarOutcome::Unsafe(cex) => {
                let cex = LinearGuard::new(cex, |witness| witness.drop_with(handle));
                assert_eq!(cex.transition_trace.as_slice(), &[0, 0, 0]);
                assert_eq!(cex.final_state.as_slice(), &[3]);
            }
        }
        // Truncating the third edge must never turn the witness into a proof.
        for (config, expected) in [
            (
                CegarConfig { max_trace_len: 2, ..CegarConfig::DEFAULT },
                crate::CegarError::Domain(crate::FormalError::LimitExceeded { limit: 2 }),
            ),
            (
                CegarConfig { max_abstract_states: 0, ..CegarConfig::DEFAULT },
                crate::CegarError::StateLimitExceeded { limit: 0 },
            ),
            (
                CegarConfig { max_refinements: 0, ..CegarConfig::DEFAULT },
                crate::CegarError::RefinementLimitExceeded { iterations: 0 },
            ),
        ] {
            match verify_cegar(&CegarSystem { config, ..unsafe_sys }) {
                Err(err) => assert_eq!(err, expected),
                Ok(result) => {
                    result.drop_with(handle);
                    panic!("CEGAR ignored exhausted budget");
                }
            }
        }
    }
    counting.assert_empty();
}

#[test]
fn cegar_binds_transitions_and_validates_unreachable_operands() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let x = VarId(0);
        let init = [OctConstraint::EqConst { var: x, value: 0 }];
        let bad = [OctConstraint::Lower { var: x, bound: 2 }];
        let mut first = crate::ProofDigest::ZERO;
        for value in [0, 1] {
            let updates = [OctAssign::Const { dst: x, value }];
            let transitions = [CegarTransition { guard: &[], updates: &updates }];
            let system = CegarSystem {
                var_count: 1,
                init: &init,
                transitions: &transitions,
                bad: &bad,
                config: CegarConfig { max_trace_len: 0, ..CegarConfig::DEFAULT },
            };
            // Both loops close at the initial cube x <= 1 with no new node.
            let Ok(outcome) = verify_cegar(&system) else { panic!("inductive boundary") };
            match outcome {
                CegarOutcome::Safe(proof) => {
                    if value == 0 {
                        first = proof.digest();
                    } else {
                        assert_ne!(first, proof.digest());
                    }
                }
                CegarOutcome::Unsafe(cex) => {
                    cex.drop_with(handle);
                    panic!("unexpected counterexample");
                }
            }
        }

        // With only x <= 1 tracked, the increment reaches an unknown cube
        // and the assignment reaches x >= 2, exceeding the two-state cap.
        // The queued cube's spurious hit must not reset this limit.
        let y = VarId(1);
        let start = [init[0], OctConstraint::EqConst { var: y, value: 0 }];
        let disabled = [OctConstraint::Lower { var: y, bound: 1 }];
        let increment = [OctAssign::AddConst { dst: x, src: x, delta: 1 }];
        let assign = [OctAssign::Const { dst: x, value: 2 }];
        let choices = [
            CegarTransition { guard: &disabled, updates: &increment },
            CegarTransition { guard: &disabled, updates: &assign },
        ];
        let capped = CegarSystem {
            var_count: 2,
            init: &start,
            transitions: &choices,
            bad: &bad,
            config: CegarConfig { max_abstract_states: 2, ..CegarConfig::DEFAULT },
        };
        match verify_cegar(&capped) {
            Err(err) => assert_eq!(err, crate::CegarError::StateLimitExceeded { limit: 2 }),
            Ok(result) => {
                result.drop_with(handle);
                panic!("spurious witness masked a truncated frontier");
            }
        }

        let invalid = [OctAssign::Unknown { dst: VarId(1) }];
        let transitions = [CegarTransition { guard: &bad, updates: &invalid }];
        let system = CegarSystem {
            var_count: 1,
            init: &init,
            transitions: &transitions,
            bad: &bad,
            config: CegarConfig::DEFAULT,
        };
        match verify_cegar(&system) {
            Err(err) => assert_eq!(
                err,
                crate::CegarError::Domain(crate::FormalError::VarOutOfRange { var: 1, count: 1 })
            ),
            Ok(result) => {
                result.drop_with(handle);
                panic!("invalid dead update escaped validation");
            }
        }

        // x <= -1 + i64::MIN has an integer solution but no encodable witness.
        let too_small = [
            OctConstraint::Upper { var: VarId(1), bound: -1 },
            OctConstraint::Diff { lhs: x, rhs: VarId(1), bound: i64::MIN },
        ];
        let wide = CegarSystem {
            var_count: 2,
            init: &too_small,
            transitions: &[],
            bad: &[],
            config: CegarConfig::DEFAULT,
        };
        match verify_cegar(&wide) {
            Err(err) => assert_eq!(err, crate::CegarError::Domain(crate::FormalError::SizeOverflow)),
            Ok(result) => {
                result.drop_with(handle);
                panic!("unrepresentable counterexample misclassified");
            }
        }
    }
    counting.assert_empty();
}

// ================================================================================================
// 5. Rely-Guarantee Compositional Concurrency Unit Tests
// ================================================================================================

#[test]
fn rely_guarantee_preserves_extreme_bounds_and_validates_disabled_steps() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let x = VarId(0);
        let havoc = [RgStep { guard: &[], updates: &[OctAssign::Unknown { dst: x }] }];
        for obligation in [
            RelationConstraint::MonotonicInc { var: x, min_delta: i64::MIN },
            RelationConstraint::MonotonicDec { var: x, min_delta: i64::MIN },
            RelationConstraint::Post(OctConstraint::Upper { var: x, bound: i64::MAX }),
        ] {
            let threads = [ThreadSpec {
                pre: &[], post: &[], rely: &[], guarantee: &[obligation], steps: &havoc,
            }];
            let program = ConcurrentProgram { var_count: 1, init: &[], threads: &threads };
            assert_eq!(
                verify_rely_guarantee(&program, alloc),
                Err(RgError::StepViolatesGuarantee { thread: 0, step: 0 })
            );
        }

        let disabled = [RgStep {
            guard: &[OctConstraint::Diff { lhs: x, rhs: x, bound: -1 }],
            updates: &[OctAssign::Unknown { dst: VarId(1) }],
        }];
        let threads = [ThreadSpec {
            pre: &[], post: &[], rely: &[], guarantee: &[], steps: &disabled,
        }];
        let program = ConcurrentProgram { var_count: 1, init: &[], threads: &threads };
        assert_eq!(
            verify_rely_guarantee(&program, alloc),
            Err(RgError::Domain(crate::FormalError::VarOutOfRange { var: 1, count: 1 }))
        );
    });
    counting.assert_empty();
}

#[test]
fn rely_guarantee_seal_binds_initial_state_and_updates() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let seal = |initial: i64, value: i64| {
            let x = VarId(0);
            let init = [OctConstraint::EqConst { var: x, value: initial }];
            let steps = [RgStep { guard: &[], updates: &[OctAssign::Const { dst: x, value }] }];
            let threads = [ThreadSpec {
                pre: &[], post: &[], rely: &[], guarantee: &[], steps: &steps,
            }];
            let program = ConcurrentProgram { var_count: 1, init: &init, threads: &threads };
            let Ok(proof) = verify_rely_guarantee(&program, alloc) else {
                panic!("unconstrained thread");
            };
            proof.digest()
        };
        assert_ne!(seal(0, 1), seal(1, 1));
        assert_ne!(seal(0, 1), seal(0, 2));
    });
    counting.assert_empty();
}

#[test]
fn rely_guarantee_requires_stabilization_before_minting() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        // Each interference step erases one more upper bound, starting with x0.
        let guard: [OctConstraint; 33] = core::array::from_fn(|i| {
            let Ok(j) = u16::try_from(i) else { panic!("small index") };
            OctConstraint::Upper { var: VarId(j), bound: 0 }
        });
        let rely: [RelationConstraint; 32] = core::array::from_fn(|i| {
            let Ok(j) = u16::try_from(i) else { panic!("small index") };
            RelationConstraint::PostMinusPre {
                post_var: VarId(j + 1), pre_var: VarId(j), bound: 0,
            }
        });
        let steps = [RgStep { guard: &guard, updates: &[] }];
        let threads = [ThreadSpec {
            pre: &[], post: &[], rely: &rely, guarantee: &[], steps: &steps,
        }];
        let program = ConcurrentProgram { var_count: 33, init: &[], threads: &threads };
        assert_eq!(
            verify_rely_guarantee(&program, alloc),
            Err(RgError::Domain(crate::FormalError::LimitExceeded { limit: 32 }))
        );
    });
    counting.assert_empty();
}

#[test]
fn rely_guarantee_proves_disjoint_monotonic_threads_and_rejects_interference() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let c0 = VarId(0);
        let c1 = VarId(1);

        let init = [
            OctConstraint::EqConst { var: c0, value: 0 },
            OctConstraint::EqConst { var: c1, value: 0 },
        ];
        let p_nonneg = [
            OctConstraint::Lower { var: c0, bound: 0 },
            OctConstraint::Lower { var: c1, bound: 0 },
        ];
        let q0 = [
            OctConstraint::Lower { var: c0, bound: 1 },
            OctConstraint::Lower { var: c1, bound: 0 },
        ];
        let q1 = [
            OctConstraint::Lower { var: c0, bound: 0 },
            OctConstraint::Lower { var: c1, bound: 1 },
        ];

        // Thread 0 increments c0 (`c0' >= c0, c1' == c1`), relies on (`c0' == c0, c1' >= c1`).
        let g0 = [
            RelationConstraint::MonotonicInc { var: c0, min_delta: 0 },
            RelationConstraint::Unchanged(c1),
        ];
        let r0 = [
            RelationConstraint::Unchanged(c0),
            RelationConstraint::MonotonicInc { var: c1, min_delta: 0 },
        ];
        let inc_c0 = [OctAssign::AddConst { dst: c0, src: c0, delta: 1 }];
        let t0_steps = [RgStep { guard: &[], updates: &inc_c0 }];

        // Thread 1 increments c1 (`c1' >= c1, c0' == c0`), relies on (`c1' == c1, c0' >= c0`).
        let g1 = [
            RelationConstraint::Unchanged(c0),
            RelationConstraint::MonotonicInc { var: c1, min_delta: 0 },
        ];
        let r1 = [
            RelationConstraint::MonotonicInc { var: c0, min_delta: 0 },
            RelationConstraint::Unchanged(c1),
        ];
        let inc_c1 = [OctAssign::AddConst { dst: c1, src: c1, delta: 1 }];
        let t1_steps = [RgStep { guard: &[], updates: &inc_c1 }];

        let ok_threads = [
            ThreadSpec {
                pre: &p_nonneg,
                post: &q0,
                rely: &r0,
                guarantee: &g0,
                steps: &t0_steps,
            },
            ThreadSpec {
                pre: &p_nonneg,
                post: &q1,
                rely: &r1,
                guarantee: &g1,
                steps: &t1_steps,
            },
        ];
        let ok_prog = ConcurrentProgram { var_count: 2, init: &init, threads: &ok_threads };
        let Ok(proof) = verify_rely_guarantee(&ok_prog, alloc) else {
            panic!("valid compositional RG proof");
        };
        assert_eq!(proof.thread_count(), 2);
        assert_eq!(proof.steps_verified(), 2);
        assert_ne!(proof.digest(), crate::ProofDigest::ZERO);

        // Interference bug: Thread 1's guarantee allows mutating `c0` (`MonotonicDec`), breaking
        // `guarantee_1 <= rely_0`!
        let bad_g1 = [
            RelationConstraint::MonotonicDec { var: c0, min_delta: 1 },
            RelationConstraint::MonotonicInc { var: c1, min_delta: 0 },
        ];
        let dec_c0 = [OctAssign::AddConst { dst: c0, src: c0, delta: -1 }];
        let bad_t1_steps = [RgStep { guard: &[], updates: &dec_c0 }];
        let bad_threads = [
            ThreadSpec {
                pre: &p_nonneg,
                post: &q0,
                rely: &r0,
                guarantee: &g0,
                steps: &t0_steps,
            },
            ThreadSpec {
                pre: &p_nonneg,
                post: &p_nonneg,
                rely: &r1,
                guarantee: &bad_g1,
                steps: &bad_t1_steps,
            },
        ];
        let bad_prog = ConcurrentProgram { var_count: 2, init: &init, threads: &bad_threads };
        assert_eq!(
            verify_rely_guarantee(&bad_prog, alloc),
            Err(RgError::GuaranteeNotInRely { from_thread: 1, to_thread: 0 })
        );

        // Local guarantee violation: Thread 0 decrements `c0` while promising `c0' >= c0`.
        let viol_t0_steps = [RgStep { guard: &[], updates: &dec_c0 }];
        let viol_threads = [
            ThreadSpec {
                pre: &p_nonneg,
                post: &p_nonneg,
                rely: &r0,
                guarantee: &g0,
                steps: &viol_t0_steps,
            },
            ThreadSpec {
                pre: &p_nonneg,
                post: &q1,
                rely: &r1,
                guarantee: &g1,
                steps: &t1_steps,
            },
        ];
        let viol_prog = ConcurrentProgram { var_count: 2, init: &init, threads: &viol_threads };
        assert_eq!(
            verify_rely_guarantee(&viol_prog, alloc),
            Err(RgError::StepViolatesGuarantee { thread: 0, step: 0 })
        );
    });
    counting.assert_empty();
}

// ================================================================================================
// 6. Stuttering Simulation Unit Tests
// ================================================================================================

#[test]
fn stutter_catchup_must_preserve_choices_and_report_a_failing_edge() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let a = StateId(0);
        let b = StateId(1);
        let c = StateId(2);
        let initial = [a];
        let edges = [(a, b), (a, c)];
        let implementation = Lts {
            state_count: 3,
            initial: &initial,
            labels: &[ObsLabel(0), ObsLabel(1), ObsLabel(2)],
            edges: &edges,
        };
        // The silent step to state 3 commits to c, losing the choice of b.
        // The first edge to b is matched directly and cannot witness the refusal.
        let split = [(a, b), (a, StateId(3)), (StateId(3), c)];
        let spec = Lts {
            state_count: 4,
            initial: &initial,
            labels: &[ObsLabel(0), ObsLabel(1), ObsLabel(2), ObsLabel(0)],
            edges: &split,
        };
        let Ok(outcome) = verify_stuttering_simulation(&implementation, &spec) else {
            panic!("split");
        };
        match outcome {
            StutterOutcome::Refuted(cex) => assert_eq!(cex.witness_succ, Some(c)),
            StutterOutcome::Refines(_) => panic!("silent prefix lost a branch"),
        }
        let restored = [(a, b), (a, StateId(3)), (StateId(3), c), (StateId(3), b)];
        let complete = Lts { edges: &restored, ..spec };
        assert!(matches!(
            verify_stuttering_simulation(&implementation, &complete),
            Ok(StutterOutcome::Refines(_))
        ));
    }
    counting.assert_empty();
}

#[test]
fn stutter_rejects_unmatched_cycles_and_exhausted_products() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let cycle = Lts {
            state_count: 2,
            initial: &[StateId(0)],
            labels: &[ObsLabel(0), ObsLabel(0)],
            edges: &[(StateId(0), StateId(1)), (StateId(1), StateId(0))],
        };
        let finite = Lts { edges: &[(StateId(0), StateId(1))], ..cycle };
        assert!(matches!(
            verify_stuttering_simulation(&cycle, &finite),
            Ok(StutterOutcome::Refuted(_))
        ));
        assert!(matches!(
            verify_stuttering_simulation(&cycle, &cycle),
            Ok(StutterOutcome::Refines(_))
        ));
        let labels = [ObsLabel(0); 8193];
        let large = Lts { state_count: 8193, labels: &labels, ..cycle };
        assert!(matches!(
            verify_stuttering_simulation(&large, &large),
            Err(crate::StutterError::Domain(crate::FormalError::LimitExceeded { .. }))
        ));
    }
    counting.assert_empty();
}

#[test]
fn stutter_vectorized_refines_scalar_and_refuses_livelock_or_wrong_result() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let running = ObsLabel(0);
        let done_100 = ObsLabel(100);
        let done_99 = ObsLabel(99);

        // Scalar reference spec: 4 scalar steps `t0 -> t1 -> t2 -> t3 -> t4(100)`.
        let spec_labels = [running, running, running, running, done_100];
        let spec_edges = [
            (StateId(0), StateId(1)),
            (StateId(1), StateId(2)),
            (StateId(2), StateId(3)),
            (StateId(3), StateId(4)),
        ];
        let spec = Lts {
            state_count: 5,
            initial: &[StateId(0)],
            labels: &spec_labels,
            edges: &spec_edges,
        };

        // (a) 4-wide vectorized fast path: single batched jump `v0(running) -> v1(done_100)`.
        let vec_labels = [running, done_100];
        let vec_edges = [(StateId(0), StateId(1))];
        let vec_impl = Lts {
            state_count: 2,
            initial: &[StateId(0)],
            labels: &vec_labels,
            edges: &vec_edges,
        };
        let Ok(res) = verify_stuttering_simulation(&vec_impl, &spec) else {
            panic!("check");
        };
        match res {
            StutterOutcome::Refines(proof) => {
                assert!(proof.relation_size() >= 2);
                assert_ne!(proof.digest(), crate::ProofDigest::ZERO);
            }
            StutterOutcome::Refuted(_) => panic!("vectorized fast path must refine scalar spec"),
        }

        // (b) Multi-step internal prep stuttering (`s0 -> s1 -> s2 -> s3(done_100)`):
        //     refines `t0(running) -> t1(done_100)` with well-founded rank 2!
        let short_spec_labels = [running, done_100];
        let short_spec_edges = [(StateId(0), StateId(1))];
        let short_spec = Lts {
            state_count: 2,
            initial: &[StateId(0)],
            labels: &short_spec_labels,
            edges: &short_spec_edges,
        };
        let prep_labels = [running, running, running, done_100];
        let prep_edges = [
            (StateId(0), StateId(1)),
            (StateId(1), StateId(2)),
            (StateId(2), StateId(3)),
        ];
        let prep_impl = Lts {
            state_count: 4,
            initial: &[StateId(0)],
            labels: &prep_labels,
            edges: &prep_edges,
        };
        let Ok(outcome) = verify_stuttering_simulation(&prep_impl, &short_spec) else {
            panic!("prep");
        };
        match outcome {
            StutterOutcome::Refines(proof) => {
                assert_eq!(proof.max_stutter_rank(), 2);
            }
            StutterOutcome::Refuted(_) => panic!("finite internal stuttering must refine"),
        }

        // (c) Silent divergence / livelock (`s0 -> s0` self-loop) MUST be refused!
        let live_labels = [running, done_100];
        let live_edges = [(StateId(0), StateId(0)), (StateId(0), StateId(1))];
        let live_impl = Lts {
            state_count: 2,
            initial: &[StateId(0)],
            labels: &live_labels,
            edges: &live_edges,
        };
        let Ok(outcome) = verify_stuttering_simulation(&live_impl, &short_spec) else {
            panic!("livelock");
        };
        match outcome {
            StutterOutcome::Refines(_) => panic!("silent livelock must be refused"),
            StutterOutcome::Refuted(cex) => {
                assert_eq!(cex.impl_state, StateId(0));
                assert_eq!(cex.reason, StutterRefusalReason::UnmatchedTransitionOrDivergence);
            }
        }

        // (d) Wrong observable output (`done_99` vs `done_100`) MUST be refused!
        let bad_labels = [running, done_99];
        let bad_edges = [(StateId(0), StateId(1))];
        let bad_impl = Lts {
            state_count: 2,
            initial: &[StateId(0)],
            labels: &bad_labels,
            edges: &bad_edges,
        };
        assert!(matches!(
            verify_stuttering_simulation(&bad_impl, &spec),
            Ok(StutterOutcome::Refuted(_))
        ));
    }
    counting.assert_empty();
}

// ================================================================================================
// 7. 256-Seed Deterministic Simulation Tests (DST) + Planted-Bug Controls
// ================================================================================================

fn run_octagon_soundness_oracle(
    tape: &Tape,
    plant: impl Planted<FormalPlant>,
) -> Result<(), Broken<Shown<FormalBroken>>> {
    let counting = Counting::new(TestHeap);
    let verdict = BrandedAlloc::scope(&counting, |alloc| -> Result<(), Broken<Shown<FormalBroken>>> {
        let octagon_error = |cause| Broken::Oracle(Shown(FormalBroken::InternalError(cause)));
        let v0 = VarId(0);
        let v1 = VarId(1);
        let v2 = VarId(2);

        // Draw 3 initial concrete states and build `alpha(points)`.
        let p0 = [
            tape.int_in(-20i64..=20, "p0_v0"),
            tape.int_in(-20i64..=20, "p0_v1"),
            tape.int_in(0i64..=30, "p0_v2"),
        ];
        let p1 = [
            tape.int_in(-20i64..=20, "p1_v0"),
            tape.int_in(-20i64..=20, "p1_v1"),
            tape.int_in(0i64..=30, "p1_v2"),
        ];
        let mut concrete = p0;

        let mut oct = LinearGuard::new(
            Octagon::abstract_points(3, &[&p0[..], &p1[..]], alloc)
                .map_err(octagon_error)?,
            |o| o.drop_with(alloc),
        );
        // Also test unary-bound strengthening directly (so `SkipOctagonStrengthening` always trips!).
        let mut unary = LinearGuard::new(
            Octagon::top(2, alloc)
                .map_err(octagon_error)?,
            |o| o.drop_with(alloc),
        );
        let a_hi = tape.int_in(0i64..=10, "a_hi");
        let b_lo = a_hi + tape.int_in(1i64..=10, "b_gap");
        unary
            .add_constraint(OctConstraint::Upper { var: v0, bound: a_hi })
            .map_err(octagon_error)?;
        unary
            .add_constraint(OctConstraint::Lower { var: v1, bound: b_lo })
            .map_err(octagon_error)?;
        unary.close_planted(plant);
        if !unary.is_tightly_strengthened() {
            return Err(Broken::Oracle(Shown(FormalBroken::OctagonNotTightlyClosed)));
        }

        if !oct.contains_point(&concrete) || !oct.contains_point(&p1) {
            return Err(Broken::Oracle(Shown(FormalBroken::OctagonSoundnessViolated)));
        }

        // Execute random sequence of concrete + abstract assignments & guards.
        let steps = tape.int_in(1u8..=8, "steps");
        let mut step = 0u8;
        while step < steps {
            let kind = tape.int_in(0u8..=4, "op_kind");
            let dst = VarId(u16::from(tape.int_in(0u8..=2, "dst")));
            let src = VarId(u16::from(tape.int_in(0u8..=2, "src")));
            let delta = tape.int_in(-5i64..=5, "delta");
            let op = match kind {
                0 => OctAssign::Const { dst, value: delta },
                1 => OctAssign::AddConst { dst, src, delta },
                2 => OctAssign::AddConst { dst, src: dst, delta },
                3 => OctAssign::NegAddConst { dst, src, delta },
                _ => OctAssign::NegAddConst { dst, src: dst, delta },
            };

            if op.eval_concrete(&mut concrete) {
                oct.assign(op).map_err(octagon_error)?;
                oct.close_planted(plant);
                if !oct.is_tightly_strengthened() {
                    return Err(Broken::Oracle(Shown(FormalBroken::OctagonNotTightlyClosed)));
                }
                if !oct.contains_point(&concrete) {
                    return Err(Broken::Oracle(Shown(FormalBroken::OctagonSoundnessViolated)));
                }
            }

            // Whenever `prove_bounds_check` succeeds on `(v0, width, v2)`, verify concrete state!
            let width = tape.int_in(0i64..=4, "width");
            if oct.prove_bounds_check(v0, width, v2).is_ok() {
                let c0 = i128::from(concrete[0]);
                let c2 = i128::from(concrete[2]);
                if c0 < 0 || c0 + i128::from(width) > c2 {
                    return Err(Broken::Oracle(Shown(FormalBroken::BoundsProofUnsound)));
                }
            }
            step += 1;
        }

        // Widened fixpoint soundness over a concrete bounded loop `v0 = 0; while v0 < lim { v0 += 1 }`.
        let lim = tape.int_in(1i64..=12, "loop_lim");
        let mut loop_oct = LinearGuard::new(
            Octagon::top(2, alloc)
                .map_err(octagon_error)?,
            |o| o.drop_with(alloc),
        );
        loop_oct
            .add_constraint(OctConstraint::EqConst { var: v0, value: 0 })
            .map_err(octagon_error)?;
        loop_oct
            .add_constraint(OctConstraint::EqConst { var: v1, value: lim })
            .map_err(octagon_error)?;
        loop_oct.close_planted(plant);

        let mut w_iter = 0u8;
        while w_iter < 12 {
            let mut body = LinearGuard::new(
                loop_oct
                    .clone_in(alloc)
                    .map_err(octagon_error)?,
                |o| o.drop_with(alloc),
            );
            body.add_constraint(OctConstraint::Diff { lhs: v0, rhs: v1, bound: -1 })
                .map_err(octagon_error)?;
            body.close_planted(plant);
            body.assign(OctAssign::AddConst { dst: v0, src: v0, delta: 1 })
                .map_err(octagon_error)?;
            let joined = LinearGuard::new(
                loop_oct
                    .join(&body, alloc)
                    .map_err(octagon_error)?,
                |o| o.drop_with(alloc),
            );
            if joined.leq(&loop_oct).map_err(octagon_error)? {
                break;
            }
            let widened = loop_oct
                .widen_thresholds(&joined, &[0, 1], alloc)
                .map_err(octagon_error)?;
            let old = replace_linear(&mut *loop_oct, widened);
            old.drop_with(alloc);
            w_iter += 1;
        }
        loop_oct.close_planted(plant);
        if !loop_oct.is_tightly_strengthened() {
            return Err(Broken::Oracle(Shown(FormalBroken::OctagonNotTightlyClosed)));
        }
        let mut c_i = 0i64;
        while c_i <= lim {
            if !loop_oct.contains_point(&[c_i, lim]) {
                return Err(Broken::Oracle(Shown(FormalBroken::OctagonSoundnessViolated)));
            }
            c_i += 1;
        }
        Ok(())
    });
    counting.assert_empty();
    verdict
}

/// The invariant: for every random state and octagonal transfer sequence, concrete execution stays
/// inside `gamma(oct)`, every closed octagon satisfies tight strengthening, and every emitted
/// `BoundsCheckElidedProof` holds concretely.
#[test]
fn dst_256_octagon_galois_soundness_and_widening() {
    check(Config::cases(256), |tape| run_octagon_soundness_oracle(tape, NoPlant));
}

fn run_sct_soundness_oracle(
    tape: &Tape,
    plant: impl Planted<FormalPlant>,
) -> Result<(), Broken<Shown<FormalBroken>>> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let verdict = 'oracle: {
        // Draw a random 2-function, 2-parameter call graph (1..=3 call edges).
        let edge_count = usize::from(tape.int_in(1u8..=3, "sct_edges"));
        let mut arc_storage: [[CallArc; 2]; 3] = [[CallArc {
            src_param: ParamIdx(0),
            dst_param: ParamIdx(0),
            edge: ParamEdge::WeakDown,
        }; 2]; 3];
        let mut arc_lens = [0usize; 3];
        let mut froms = [FuncId(0); 3];
        let mut tos = [FuncId(0); 3];

        let mut e = 0usize;
        while e < edge_count {
            froms[e] = FuncId(u16::from(tape.int_in(0u8..=1, "from_fn")));
            tos[e] = FuncId(u16::from(tape.int_in(0u8..=1, "to_fn")));
            let n_arcs = usize::from(tape.int_in(1u8..=2, "n_arcs"));
            arc_lens[e] = n_arcs;
            let mut a = 0usize;
            while a < n_arcs {
                let sp = ParamIdx(u16::from(tape.int_in(0u8..=1, "src_p")));
                let dp = ParamIdx(u16::from(tape.int_in(0u8..=1, "dst_p")));
                let edge = if tape.coin("strict_edge") {
                    ParamEdge::StrictDown
                } else {
                    ParamEdge::WeakDown
                };
                arc_storage[e][a] = CallArc { src_param: sp, dst_param: dp, edge };
                a += 1;
            }
            e += 1;
        }

        let call_specs: [CallSpec<'_>; 3] = [
            CallSpec { from: froms[0], to: tos[0], arcs: &arc_storage[0][..arc_lens[0]] },
            CallSpec { from: froms[1], to: tos[1], arcs: &arc_storage[1][..arc_lens[1]] },
            CallSpec { from: froms[2], to: tos[2], arcs: &arc_storage[2][..arc_lens[2]] },
        ];
        let prog = SctProgram {
            arities: &[2, 2],
            calls: &call_specs[..edge_count],
            max_closure_graphs: DEFAULT_MAX_CLOSURE_GRAPHS,
        };

        let result = with alloc = erased.handle() { verify_termination_planted(&prog, plant) };
        if result.is_ok() {
            // Concrete termination oracle: simulate worst-case non-negative integer execution
            // starting from small non-negative inputs `(p0, p1)` taking matching outgoing calls!
            // If SCT accepted the graph, NO infinite concrete execution obeying the size-change
            // inequalities can exist.
            let mut cur_fn = froms[0];
            let mut vals = [
                tape.int_in(1u32..=6, "init_p0"),
                tape.int_in(1u32..=6, "init_p1"),
            ];
            let mut steps = 0u32;
            let max_steps = 512u32;
            while steps < max_steps {
                // Find an enabled outgoing call from `cur_fn` whose strict decreases are feasible
                // (every `src_param` feeding a `StrictDown` arc is `> 0`).
                let mut picked: Option<usize> = None;
                let mut cand = 0usize;
                while cand < edge_count {
                    if froms[cand] == cur_fn {
                        let mut feasible = true;
                        let mut ai = 0usize;
                        while ai < arc_lens[cand] {
                            let arc = arc_storage[cand][ai];
                            if arc.edge == ParamEdge::StrictDown
                                && vals[usize::from(arc.src_param.0)] == 0
                            {
                                feasible = false;
                                break;
                            }
                            ai += 1;
                        }
                        if feasible {
                            picked = Some(cand);
                            break;
                        }
                    }
                    cand += 1;
                }
                let Some(chosen) = picked else {
                    break; // Terminated cleanly!
                };
                // Compute maximal next parameter values allowed by the size-change edges:
                // - unconstrained params reset to 6 (adversarial!),
                // - `WeakDown` caps at `src_val`,
                // - `StrictDown` caps at `src_val - 1`.
                let mut next_vals = [6u32, 6u32];
                let mut ai = 0usize;
                while ai < arc_lens[chosen] {
                    let arc = arc_storage[chosen][ai];
                    let src_v = vals[usize::from(arc.src_param.0)];
                    let cap = match arc.edge {
                        ParamEdge::WeakDown => src_v,
                        ParamEdge::StrictDown => src_v.saturating_sub(1),
                    };
                    let d_idx = usize::from(arc.dst_param.0);
                    if cap < next_vals[d_idx] {
                        next_vals[d_idx] = cap;
                    }
                    ai += 1;
                }
                vals = next_vals;
                cur_fn = tos[chosen];
                steps += 1;
            }
            if steps == max_steps {
                break 'oracle Err(Broken::Oracle(Shown(FormalBroken::SctAcceptedNonTerminating)));
            }
        }
        Ok(())
    };
    counting.assert_empty();
    verdict
}

/// The invariant: every call graph accepted by `verify_termination` terminates on adversarial
/// concrete non-negative integer executions.
#[test]
fn dst_256_sct_termination_soundness() {
    check(Config::cases(256), |tape| run_sct_soundness_oracle(tape, NoPlant));
}

/// Unified planted-bug oracle exercising all 4 `FormalPlant` seams so `blaze_sim::controls`
/// verifies BOTH clean pass (256 seeds) AND exact invariant catch for every planted bug.
fn run_all_controls_oracle(
    tape: &Tape,
    plant: impl Planted<FormalPlant>,
) -> Result<(), Broken<Shown<FormalBroken>>> {
    // 1. Octagon tight-closure strengthening control.
    run_octagon_soundness_oracle(tape, plant)?;

    // 2. SCT transitive idempotent-cycle control.
    run_sct_soundness_oracle(tape, plant)?;

    let counting = Counting::new(TestHeap);
    let rest = BrandedAlloc::scope(&counting, |alloc| -> Result<(), Broken<Shown<FormalBroken>>> {

        // 3. Translation Validation UB-refinement control:
        //    `Add(a, b)` -> `AddNsw(a, b)` is UNSOUND on `(i64::MAX, k)` (`k >= 1`)!
        let wrap_insts = [IrOp::Param(0), IrOp::Param(1), IrOp::Add(ValId(0), ValId(1))];
        let nsw_insts = [IrOp::Param(0), IrOp::Param(1), IrOp::AddNsw(ValId(0), ValId(1))];
        let blk = [IrBlock { inst_start: 0, inst_len: 3, term: Terminator::Return(ValId(2)) }];
        let before = FuncIr { param_count: 2, insts: &wrap_insts, blocks: &blk, entry: BlockId(0) };
        let after = FuncIr { param_count: 2, insts: &nsw_insts, blocks: &blk, entry: BlockId(0) };
        let erased = Erased::new(&counting);
        let result = with alloc = erased.handle() { validate_transform_planted(&before, &after, plant) };
        if result.is_ok() {
            // Confirm concrete UB introduction witness!
            let k = tape.int_in(1i64..=10, "overflow_delta");
            let s_out = with alloc = erased.handle() { eval_ir(&before, &[i64::MAX, k]) };
            let t_out = with alloc = erased.handle() { eval_ir(&after, &[i64::MAX, k]) };
            if matches!(s_out, EvalOutcome::Value(_)) && t_out == EvalOutcome::Ub {
                return Err(Broken::Oracle(Shown(FormalBroken::TvAcceptedUbIntroduction)));
            }
        }

        // 4. Rely-Guarantee mutual interference control (`guarantee_1 <= rely_0` broken):
        //    Thread 0 relies on `v0' == v0`, Thread 1 guarantees `v0' <= v0 - 1`.
        let v0 = VarId(0);
        let init = [OctConstraint::EqConst { var: v0, value: 0 }];
        let p0 = [OctConstraint::Lower { var: v0, bound: 0 }];
        let r0 = [RelationConstraint::Unchanged(v0)];
        let g0 = [RelationConstraint::Unchanged(v0)];
        let r1 = [RelationConstraint::Unchanged(v0)];
        let g1 = [RelationConstraint::MonotonicDec { var: v0, min_delta: 1 }];
        let threads = [
            ThreadSpec { pre: &p0, post: &p0, rely: &r0, guarantee: &g0, steps: &[] },
            ThreadSpec { pre: &p0, post: &p0, rely: &r1, guarantee: &g1, steps: &[] },
        ];
        let prog = ConcurrentProgram { var_count: 1, init: &init, threads: &threads };
        if verify_rely_guarantee_planted(&prog, alloc, plant).is_ok() {
            return Err(Broken::Oracle(Shown(FormalBroken::RgAcceptedBrokenInterference)));
        }

        Ok(())
    });
    counting.assert_empty();
    rest
}

/// The invariant: every planted bug (skipped Octagon strengthening, skipped SCT idempotent check,
/// skipped TV UB check, skipped Rely-Guarantee inclusion) is caught by the verification oracle
/// while the clean `NoPlant` build passes all 256 seeds.
#[test]
fn the_oracle_catches_all_four_planted_formal_bugs() {
    controls(Config::cases(256), |tape, plant: FormalPlant| {
        run_all_controls_oracle(tape, plant)
    });
}
