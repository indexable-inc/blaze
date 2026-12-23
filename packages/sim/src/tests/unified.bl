//! The unified driver must satisfy both the search and the fault coverage policy.

use crate::{
    Broke, CaseFaultRecovery, Config, ErrorVariantSet, FaultSiteId, Origin, Passed, Tape,
    UnifiedCheckPlan, UnifiedCoverageError, UnionFaultCoverage, UnionFaultSpec, UnrecoveredCase,
    Verdict, evaluate_fault_coverage, run_unified_sim, run_unified_sim_with_recovery,
    run_variant_seed, run_variant_seed_with_recovery,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fault {
    Busy,
    Missing,
    Denied,
}

const ERRORS: [Fault; 3] = [Fault::Busy, Fault::Missing, Fault::Denied];
const SITE: ErrorVariantSet<3, Fault> = ErrorVariantSet::new(FaultSiteId(7), "open", ERRORS);
const PLAN: UnifiedCheckPlan = UnifiedCheckPlan::for_sim_dst(3).with_cases(1).with_seed(42);

#[test]
fn only_nonempty_unions_require_a_sweep() -> Result<(), UnifiedCoverageError> {
    let empty = UnifiedCheckPlan::for_sim_dst(0);
    assert!(!empty.sweep_union_errors());
    assert!(!empty.require_full_recovery());
    assert!(!empty.with_require_full_recovery(true).require_full_recovery());
    assert_eq!(empty.fault_spec(), UnionFaultSpec::Disabled);
    assert_eq!(empty.search_config()?, Config::DEFAULT);
    assert_eq!(evaluate_fault_coverage(empty, &UnionFaultCoverage::<0>::new()), Ok(()));

    let sweep = UnifiedCheckPlan::for_sim_dst(3);
    assert!(sweep.sweep_union_errors());
    assert!(sweep.require_full_recovery());
    assert_eq!(sweep.fault_spec(), UnionFaultSpec::Sweep);
    assert_eq!(sweep.cases(), Config::DEFAULT.cases);
    assert_eq!(sweep.seed(), Config::DEFAULT.first);
    assert_eq!(sweep.shrink_runs(), Config::DEFAULT.shrink_runs);
    let no_shrink = UnifiedCheckPlan::for_sim_dst(2).with_shrink_runs(0);
    assert_eq!(no_shrink.search_config()?.shrink_runs, 0);
    let config = PLAN.search_config()?;
    assert_eq!(config.cases, 3);
    assert_eq!(config.first, 42);
    Ok(())
}

#[cfg(target_pointer_width = "64")]
#[test]
fn unrepresentable_variant_count_is_rejected() {
    let count = 1_usize << 32;
    assert!(matches!(
        UnifiedCheckPlan::for_sim_dst(count).search_config(),
        Err(UnifiedCoverageError::VariantCountOverflow { count: actual, source })
            if actual == count && u32::try_from(count) == Err(source)
    ));
}

#[test]
fn empty_union_cannot_hide_a_vacuous_search() -> Result<(), UnifiedCoverageError> {
    let site = ErrorVariantSet::<0, Fault>::new(FaultSiteId(7), "open", []);
    let plan = UnifiedCheckPlan::for_sim_dst(0).with_cases(1);
    let report = run_unified_sim(plan, &site, |_, injected| assert_eq!(injected, None))?;
    assert_eq!(report.failed_variant, None);
    assert!(matches!(report.verdict, Verdict::DrewNothing { cases: 1 }));
    assert!(report.coverage_ok());
    assert!(!report.passed());
    Ok(())
}

#[test]
fn passing_cases_recover_every_slot_of_a_minimal_sweep() -> Result<(), UnifiedCoverageError> {
    let report = run_unified_sim(PLAN, &SITE, |tape, injected| {
        let Some((idx, error)) = injected else { panic!("missing injection") };
        assert_eq!(ERRORS.get(idx), Some(&error));
        let Some(&seed) = [42, 43, 44].get(idx) else { panic!("invalid slot") };
        assert_eq!(tape.next_u64("attempt"), Tape::seeded(seed).next_u64("attempt"));
    })?;
    assert!(report.passed());
    assert_eq!(report.first_unrecovered, None);
    assert_eq!(report.failed_variant, None);
    assert_eq!(report.coverage.site_id(), Some(SITE.site_id()));
    assert!(report.coverage.is_complete());
    assert!(report.coverage.all_recovered());
    assert_eq!(report.coverage_check, Ok(()));
    assert_eq!(report.missing_injection_count(), 0);
    assert_eq!(report.unrecovered_count(), 0);
    for idx in 0..3 {
        assert_eq!(report.coverage.hit_count(idx), 1);
    }
    Ok(())
}

#[test]
fn cases_are_grouped_by_slot_and_share_the_exact_budget() -> Result<(), UnifiedCoverageError> {
    for requested in [5, 6] {
        let plan = PLAN.with_cases(requested);
        assert_eq!(plan.search_config()?.cases, requested);
        let mut order = [(0, 42), (0, 43), (1, 43), (1, 44), (2, 44)]
            .into_iter()
            .chain((requested == 6).then_some((2, 45)));
        let report = run_unified_sim(plan, &SITE, |tape, injected| {
            let Some((idx, seed)) = order.next() else { panic!("extra case") };
            assert_eq!(injected.map(|(slot, _)| slot), Some(idx));
            assert_eq!(tape.next_u64("attempt"), Tape::seeded(seed).next_u64("attempt"));
        })?;
        assert!(report.passed());
        assert_eq!(order.next(), None);
        assert_eq!(
            report.verdict,
            Verdict::Passed(Passed { cases: requested, discarded: 0, choices: u64::from(requested) }),
        );
        for (idx, count) in [2, 2, u64::from(requested - 4)].into_iter().enumerate() {
            assert_eq!(report.coverage.hit_count(idx), count);
            assert_eq!(report.coverage.recovered_count(idx), count);
        }
    }
    Ok(())
}

#[test]
fn maximum_budget_splits_without_overflow() -> Result<(), UnifiedCoverageError> {
    let plan = UnifiedCheckPlan::for_sim_dst(2).with_cases(u32::MAX).with_shrink_runs(0);
    assert_eq!(plan.search_config()?.cases, u32::MAX);
    let site = ErrorVariantSet::new(FaultSiteId(7), "open", [Fault::Busy, Fault::Missing]);
    // Inspect the first slot's budget without executing billions of cases.
    let report = run_unified_sim(plan, &site, |_, _| Err::<(), _>(Broke::oracle("stop")))?;
    let Verdict::Failed(failure) = report.verdict else { panic!("expected immediate failure") };
    assert_eq!((failure.case, failure.cases), (1, 1 << 31));
    Ok(())
}

#[test]
fn a_failing_variant_replays_from_its_seed_alone() -> Result<(), UnifiedCoverageError> {
    let body = |tape: &Tape, injected: Option<(usize, Fault)>| {
        let attempt = tape.next_u64("attempt");
        if injected == Some((2, Fault::Denied)) && attempt != 0 {
            Err(Broke::oracle("recovery failed"))
        } else {
            Ok(())
        }
    };
    let report = run_unified_sim(PLAN, &SITE, body)?;
    assert!(!report.passed());
    let Verdict::Failed(failed) = &report.verdict else { panic!("failure did not replay") };
    let (Some(idx), Some(seed)) = (report.failed_variant, failed.seed) else {
        panic!("missing reproduction coordinates");
    };
    assert_eq!((idx, seed), (2, 44));
    assert_eq!(failed.case, 1);
    assert_eq!(failed.failure.origin, Origin::Oracle);
    assert_eq!(run_variant_seed(PLAN, &SITE, idx, seed, body)?, report.verdict);
    for slot in 0..3 {
        assert_eq!(report.coverage.hit_count(slot), 1);
    }
    assert_eq!(report.coverage.recovered_count(idx), 0);
    assert_eq!(report.unrecovered_count(), 1);
    assert_eq!(
        report.coverage_check,
        Err(UnifiedCoverageError::MissingFaultRecovery {
            first_unrecovered_variant: idx,
            unrecovered_variants: 1,
            total: 3,
        }),
    );
    Ok(())
}

#[test]
fn replay_uses_the_failing_case_seed_with_shrinking_disabled() -> Result<(), UnifiedCoverageError> {
    let plan = PLAN.with_cases(6).with_shrink_runs(0);
    let target = Tape::seeded(44).next_u64("attempt");
    let body = |tape: &Tape, injected: Option<(usize, Fault)>| {
        let attempt = tape.next_u64("attempt");
        if injected == Some((1, Fault::Missing)) && attempt == target {
            Err(Broke::oracle("second attempt failed"))
        } else {
            Ok(())
        }
    };
    let report = run_unified_sim(plan, &SITE, body)?;
    let Verdict::Failed(failed) = report.verdict else { panic!("expected failure") };
    assert_eq!(report.failed_variant, Some(1));
    assert_eq!((failed.case, failed.seed, failed.shrink_runs), (2, Some(44), 0));
    assert_eq!(report.coverage.hit_count(1), 2);
    assert_eq!(report.coverage.recovered_count(1), 1);
    let Verdict::Failed(replay) = run_variant_seed(plan, &SITE, 1, 44, body)? else {
        panic!("expected independent failure");
    };
    assert_eq!((replay.case, replay.cases), (1, 1));
    assert_eq!(replay.failure, failed.failure);
    assert_eq!(replay.least, failed.least);
    Ok(())
}

#[test]
fn every_hit_requires_its_own_recovery() -> Result<(), UnifiedCoverageError> {
    let first_attempt = Tape::seeded(43).next_u64("attempt");
    for (cases, hits, recoveries, missed_seed) in [(3, 1, 0, 43), (6, 2, 1, 44)] {
        let plan = PLAN.with_cases(cases);
        let body = |tape: &Tape, injected: Option<(usize, Fault)>, recovery: &mut CaseFaultRecovery| {
            assert!(!recovery.is_recovered());
            let Some((_, error)) = injected else { panic!("missing injection") };
            let attempt = tape.next_u64("attempt");
            if error != Fault::Missing || (recoveries == 1 && attempt == first_attempt) {
                recovery.mark_recovered();
            }
        };
        let report = run_unified_sim_with_recovery(plan, &SITE, body)?;
        assert!(matches!(report.verdict, Verdict::Passed(_)));
        let Some(UnrecoveredCase { variant, seed }) = report.first_unrecovered else {
            panic!("missing recovery coordinates");
        };
        assert_eq!((variant, seed), (1, missed_seed));
        let replay = run_variant_seed_with_recovery(plan, &SITE, variant, seed, body)?;
        assert_eq!(replay.verdict, Verdict::Passed(Passed { cases: 1, discarded: 0, choices: 1 }));
        assert!(!replay.recovered);
        if recoveries == 1 {
            let first = run_variant_seed_with_recovery(plan, &SITE, variant, 43, body)?;
            assert!(first.recovered);
        }
        assert!(report.coverage.is_complete());
        assert!(!report.coverage.all_recovered());
        assert!(!report.passed());
        assert!(!report.coverage_ok());
        assert_eq!(report.coverage.hit_count(1), hits);
        assert_eq!(report.coverage.recovered_count(1), recoveries);
        assert_eq!(report.unrecovered_count(), 1);
        assert_eq!(
            report.coverage_check,
            Err(UnifiedCoverageError::MissingFaultRecovery {
                first_unrecovered_variant: 1,
                unrecovered_variants: 1,
                total: 3,
            }),
        );
        assert_eq!(evaluate_fault_coverage(plan, &report.coverage), report.coverage_check);
        assert_eq!(
            evaluate_fault_coverage(plan.with_require_full_recovery(false), &report.coverage),
            Ok(()),
        );
    }
    Ok(())
}

#[test]
fn only_required_recovery_reports_the_first_miss_across_seed_wrap() -> Result<(), UnifiedCoverageError> {
    let plan = PLAN.with_seed(u64::MAX).with_cases(5);
    for required in [true, false] {
        let report = run_unified_sim_with_recovery(
            plan.with_require_full_recovery(required),
            &SITE,
            |tape, injected, recovery| {
                let attempt = tape.next_u64("attempt");
                if injected == Some((0, Fault::Busy))
                    && attempt == Tape::seeded(u64::MAX).next_u64("attempt")
                {
                    recovery.mark_recovered();
                }
            },
        )?;
        assert_eq!(report.passed(), !required);
        assert_eq!(report.first_unrecovered, required.then_some(UnrecoveredCase { variant: 0, seed: 0 }));
    }
    Ok(())
}

#[test]
fn mismatch_rejects_before_the_first_case() {
    let site = ErrorVariantSet::new(FaultSiteId(7), "open", [Fault::Busy, Fault::Missing]);
    for planned in [3, 0] {
        let plan = UnifiedCheckPlan::for_sim_dst(planned);
        let error = UnifiedCoverageError::VariantCountMismatch { planned, actual: 2 };
        let mut calls = 0;
        assert_eq!(evaluate_fault_coverage(plan, &UnionFaultCoverage::<2>::new()), Err(error));
        assert_eq!(run_unified_sim(plan, &site, |_, _| calls += 1), Err(error));
        assert_eq!(run_unified_sim_with_recovery(plan, &site, |_, _, _| calls += 1), Err(error));
        assert_eq!(run_variant_seed(plan, &site, 0, 42, |_, _| calls += 1), Err(error));
        assert_eq!(
            run_variant_seed_with_recovery(plan, &site, 0, 42, |_, _, _| calls += 1),
            Err(error),
        );
        assert_eq!(calls, 0);
    }
    let mut calls = 0;
    assert_eq!(
        run_variant_seed(PLAN, &SITE, 3, 42, |_, _| calls += 1),
        Err(UnifiedCoverageError::InvalidVariant { index: 3, total: 3 }),
    );
    assert_eq!(
        run_variant_seed_with_recovery(PLAN, &SITE, 3, 42, |_, _, _| calls += 1),
        Err(UnifiedCoverageError::InvalidVariant { index: 3, total: 3 }),
    );
    assert_eq!(calls, 0);
}

#[test]
fn replay_starts_fresh_and_cannot_credit_a_failed_case() -> Result<(), UnifiedCoverageError> {
    let mut calls = 0;
    let mut body = |tape: &Tape, injected: Option<(usize, Fault)>, recovery: &mut CaseFaultRecovery| {
        calls += 1;
        assert!(!recovery.is_recovered());
        recovery.mark_recovered();
        if injected == Some((0, Fault::Busy)) && tape.next_u64("attempt") != 0 {
            panic!("fault after recovery");
        }
    };
    let report = run_unified_sim_with_recovery(PLAN, &SITE, &mut body)?;
    let Verdict::Failed(failed) = &report.verdict else { panic!("panic did not replay") };
    assert!(matches!(failed.failure.origin, Origin::Panic { .. }));
    assert_eq!(failed.failure.text, "fault after recovery");
    assert!(failed.shrink_runs > 0);
    let replay = run_variant_seed_with_recovery(PLAN, &SITE, 0, PLAN.seed(), body)?;
    assert_eq!(replay.verdict, report.verdict);
    assert!(!replay.recovered);
    assert!(calls > 2);
    assert_eq!(report.failed_variant, Some(0));
    assert_eq!(report.coverage.hit_count(0), 1);
    assert_eq!(report.coverage.recovered_count(0), 0);
    assert_eq!(report.unrecovered_count(), 3);
    Ok(())
}

#[test]
fn discarded_cases_never_credit_injection_or_recovery() -> Result<(), UnifiedCoverageError> {
    let plan = PLAN.with_cases(6);
    let body = |tape: &Tape, injected: Option<(usize, Fault)>, recovery: &mut CaseFaultRecovery| {
        assert!(tape.index(2, "attempt") < 2);
        recovery.mark_recovered();
        tape.assume(injected != Some((1, Fault::Missing)));
    };
    let report = run_unified_sim_with_recovery(plan, &SITE, body)?;
    assert_eq!(report.verdict, Verdict::AllDiscarded { cases: 2 });
    assert_eq!(report.first_unrecovered, None);
    let replay = run_variant_seed_with_recovery(plan, &SITE, 1, 43, body)?;
    assert_eq!(replay.verdict, Verdict::AllDiscarded { cases: 1 });
    assert!(!replay.recovered);
    assert_eq!(report.failed_variant, Some(1));
    assert_eq!(report.coverage.hit_count(0), 2);
    assert_eq!(report.coverage.hit_count(1), 0);
    assert_eq!(report.coverage.recovered_count(1), 0);
    assert_eq!(report.coverage.hit_count(2), 0);
    assert!(!report.passed());

    let first_attempt = Tape::seeded(plan.seed()).next_u64("attempt");
    let mixed = run_unified_sim(plan, &SITE, |tape, _| {
        tape.assume(tape.next_u64("attempt") != first_attempt);
    })?;
    assert_eq!(mixed.verdict, Verdict::Passed(Passed { cases: 6, discarded: 1, choices: 6 }));
    assert!(mixed.passed());
    assert!(mixed.coverage.all_recovered());
    assert_eq!(mixed.coverage.hit_count(0), 1);
    assert_eq!(mixed.coverage.recovered_count(0), 1);
    Ok(())
}

#[test]
fn coverage_checks_shape_then_injection_before_recovery() {
    let mut coverage = UnionFaultCoverage::<3>::new();
    assert!(coverage.record_injected(0));
    assert_eq!(
        evaluate_fault_coverage(UnifiedCheckPlan::for_sim_dst(2), &coverage),
        Err(UnifiedCoverageError::VariantCountMismatch { planned: 2, actual: 3 }),
    );
    assert_eq!(
        evaluate_fault_coverage(PLAN, &coverage),
        Err(UnifiedCoverageError::MissingFaultInjection {
            first_missing_variant: 1,
            missing_variants: 2,
            covered: 1,
            total: 3,
        }),
    );
}
