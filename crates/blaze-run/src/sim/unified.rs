//! Signature facts through selection, shrinking and error-union coverage.

use blaze_own::{cap, testing::heap};
use blaze_sim::{
    ErrorVariantSet, FaultSiteId, UnifiedCoverageError, run_unified_sim,
    run_unified_sim_with_recovery,
};

use crate::guarded::{GuardedVec, guard};
use crate::plan::{
    Address, Asked, Basis, Config, Effect, Exit, FailFast, Failure, Filter, Ignored, Kept, Last, Missed,
    Outcome, Plan, Ran, ShouldPanic, UnifiedAsked, UnifiedKept,
};
use crate::postings::{Ask, FnName, Postings, encode};
use crate::property::{Property, PropertyConfig, sim_check_plan};
use crate::suite::{Tests, Verdict};
use crate::test_support::{must_ok, must_some};
use crate::{
    CodeId, FaultSweepPlan, Nanos, TestId, TestSignatureFacts, UnifiedDispatch,
    UnifiedSimRejection, UnifiedSimSummary, UnifiedTestKind, classify_test_entry,
};

const UNIT: TestSignatureFacts = TestSignatureFacts::UNIT;
const TYPED: TestSignatureFacts = UNIT.with_typed_inputs();
const SIM: TestSignatureFacts = UNIT.with_sim_cap();
const BENCH: TestSignatureFacts = UNIT.with_bench_cap();
const TEST: TestId = TestId([1; 32]);

#[test]
fn signature_precedence_and_plan_identity() {
    use UnifiedTestKind::{Bench, Property, SimDst, Unit};

    assert_eq!(TestSignatureFacts::default(), UNIT);
    for (facts, kind, label) in [
        (UNIT, Unit, "unit"),
        (TYPED, Property, "property"),
        (SIM, SimDst, "sim-dst"),
        (TYPED.with_sim_cap(), SimDst, "sim-dst"),
        (BENCH, Bench, "bench"),
        (TYPED.with_bench_cap(), Bench, "bench"),
        (SIM.with_bench_cap(), Bench, "bench"),
        (TYPED.with_sim_cap().with_bench_cap(), Bench, "bench"),
    ] {
        let facts = facts.with_error_union_variants(2);
        let dispatch = UnifiedDispatch::from_facts(TEST, facts);
        assert_eq!(classify_test_entry(facts), kind);
        assert_eq!(dispatch.kind(), kind);
        assert_eq!(dispatch.facts(), facts);
        assert_eq!(
            dispatch.with_require_full_recovery(true).require_full_fault_recovery(),
            kind == SimDst,
        );
        assert_eq!(kind.label(), label);
        assert_eq!(kind.is_sim_dst(), kind == SimDst);
        assert_eq!(kind.is_bench(), kind == Bench);
        assert_eq!(kind.uses_shrinker(), matches!(kind, Property | SimDst));
        let sweep = if kind == SimDst {
            FaultSweepPlan::SweepUnion { variant_count: 2 }
        } else {
            FaultSweepPlan::None
        };
        assert_eq!(dispatch.fault_sweep(), sweep);
        assert_eq!(dispatch.fault_sweep().is_enabled(), kind == SimDst);
        assert_eq!(dispatch.fault_sweep_variants(), if kind == SimDst { 2 } else { 0 });

        let asked = dispatch.to_asked("m::f", Some("slow"), ShouldPanic::WithText("overflow"));
        assert_eq!(asked, Asked {
            test: TEST, path: "m::f", ignore: Some("slow"),
            should_panic: ShouldPanic::WithText("overflow"), bench: kind == Bench,
        });
        assert!(dispatch.matches_asked(&asked));
        assert!(!dispatch.matches_asked(&Asked { bench: !asked.bench, ..asked }));
        assert!(!dispatch.matches_asked(&Asked { test: TestId([2; 32]), ..asked }));
    }
    let empty = UnifiedDispatch::from_facts(TEST, SIM);
    assert!(!empty.with_require_full_recovery(true).require_full_fault_recovery());
    assert_eq!(empty.fault_sweep(), FaultSweepPlan::None);
    assert!(!must_some(sim_check_plan(empty), "simulation without faults").sweep_union_errors());
}

#[test]
fn affected_dispatches_append_changed_and_unrecorded_entries_in_id_order() {
    let alloc = heap().alloc();
    with alloc = alloc {
        let mut tests = Tests::new();
        let new = UnifiedDispatch::from_facts(TEST, UNIT);
        let old = UnifiedDispatch::from_facts(TestId([2; 32]), TYPED);
        let changed = CodeId([3; 32]);
        let legacy = TestId([4; 32]);
        tests.declare(legacy);
        let unit = UnifiedDispatch::from_facts(legacy, UNIT);
        assert_eq!(tests.dispatch_of(legacy), Some(unit));
        assert_eq!(tests.kind_of(legacy), Some(UnifiedTestKind::Unit));
        tests.declare(old.test());
        tests.declare_unified(old);
        assert_eq!(tests.dispatch_of(old.test()), Some(old));
        assert!(tests.record_unified(old, Verdict::Passed, &[changed]));
        tests.declare_unified(old);
        assert_eq!(tests.verdict(old.test()), Some(Verdict::Passed));
        let mut out = guard(cap::Vec::new(), alloc);
        tests.affected_dispatches(&[], &mut out.0);
        assert_eq!(out.0.as_slice(), &[unit]);
        let updated = old.with_shrink_runs(17);
        tests.declare_unified(updated);
        tests.declare_unified(new);
        tests.declare(old.test());
        assert_eq!(tests.dispatch_of(old.test()), Some(updated));
        assert_eq!(tests.kind_of(old.test()), Some(UnifiedTestKind::Property));
        assert_eq!(tests.verdict(old.test()), None);
        let mut ids = guard(cap::Vec::new(), alloc);
        tests.affected(&[], &mut ids.0);
        assert_eq!(ids.0.as_slice(), &[new.test(), updated.test(), legacy]);
        tests.affected_dispatches(&[], &mut out.0);
        assert_eq!(out.0.as_slice(), &[unit, new, updated, unit]);
        assert!(tests.record_unified(updated, Verdict::Passed, &[]));
        let recorded = TestId([5; 32]);
        tests.record(recorded, Verdict::Passed, &[changed]);
        assert_eq!(tests.kind_of(recorded), Some(UnifiedTestKind::Unit));
        tests.affected_dispatches(&[changed, changed], &mut out.0);
        let affected = UnifiedDispatch::from_facts(recorded, UNIT);
        assert_eq!(out.0.as_slice(), &[unit, new, updated, unit, new, unit, affected]);
    }
}

#[test]
fn legacy_record_cannot_settle_a_redeclared_simulation() {
    let alloc = heap().alloc();
    with alloc = alloc {
        let mut suite = Tests::new();
        let code = CodeId([3; 32]);
        suite.declare(TEST);
        suite.declare_unified(STRICT);
        suite.record(TEST, Verdict::Passed, &[code]);
        assert_eq!(suite.verdict(TEST), None);
        let mut out = guard(cap::Vec::new(), alloc);
        suite.affected_dispatches(&[], &mut out.0);
        assert_eq!(out.0.as_slice(), &[STRICT]);
    }
}

#[test]
fn stale_unit_completion_cannot_settle_a_redeclared_simulation() {
    let alloc = heap().alloc();
    with alloc = alloc {
        let mut tests = Tests::new();
        let unit = UnifiedDispatch::from_facts(TEST, UNIT);
        let strict = UnifiedDispatch::from_facts(TEST, SIM.with_error_union_variants(2))
            .with_require_full_recovery(true);
        tests.declare_unified(unit);
        tests.declare_unified(strict);
        let entered = [CodeId([3; 32])];
        assert!(!tests.record_unified(unit, Verdict::Passed, &entered));
        assert_eq!(tests.verdict(TEST), None);
        let mut out = guard(cap::Vec::new(), alloc);
        tests.affected_dispatches(&[], &mut out.0);
        assert_eq!(out.0.as_slice(), &[strict]);
        assert!(tests.record_unified(strict, Verdict::Passed, &entered));
        assert_eq!(tests.verdict(TEST), Some(Verdict::Passed));
    }
}

#[test]
fn only_property_and_simulation_entries_get_a_shrinker() {
    assert_eq!(UnifiedDispatch::DEFAULT_SHRINK_RUNS, PropertyConfig::DEFAULT.most_shrink_runs);
    with alloc = heap().alloc() {
        let config = PropertyConfig { most_shrink_runs: 23 };
        let typed = UnifiedDispatch::from_facts(TEST, TYPED).with_shrink_runs(23);
        let direct = Property::new(TEST, config);
        let unified = must_some(Property::for_unified(typed), "typed property");
        assert_eq!(direct.dispatch(), typed);
        assert_eq!(unified.dispatch(), direct.dispatch());
        for facts in [UNIT, BENCH] {
            let dispatch = UnifiedDispatch::from_facts(TEST, facts);
            assert_eq!(dispatch.with_shrink_runs(23).shrink_runs(), 0);
            assert_eq!(PropertyConfig::for_unified(dispatch), None);
            assert!(Property::for_unified(dispatch).is_none());
            assert!(sim_check_plan(dispatch).is_none());
        }
        for facts in [TYPED, SIM] {
            let dispatch = UnifiedDispatch::from_facts(TEST, facts);
            assert_eq!(PropertyConfig::for_unified(dispatch), Some(PropertyConfig::DEFAULT));
            let limited = dispatch.with_shrink_runs(23);
            assert_eq!(PropertyConfig::for_unified(limited), Some(config));
            let property = must_some(Property::for_unified(limited), "shrinkable signature");
            assert_eq!(property.test(), TEST);
            assert_eq!(property.dispatch(), limited);
            assert_eq!(property.sim_check_plan(), sim_check_plan(limited));
            assert_eq!(property.sim_check_plan().is_some(), facts.uses_sim_cap);
        }
    }
}

#[test]
fn simulation_dispatch_requires_recovery_for_each_error_variant() {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Fault { Busy, Lost }

    let dispatch = UnifiedDispatch::from_facts(TEST, SIM.with_error_union_variants(2))
        .with_shrink_runs(17);
    let plan = with alloc = heap().alloc() {
        let property = must_some(Property::for_unified(dispatch), "simulation property");
        must_some(property.sim_check_plan(), "simulation plan").with_cases(1)
    };
    assert_eq!(plan.shrink_runs(), 17);
    assert_eq!(must_ok(plan.search_config(), "search config").shrink_runs, 17);
    let errors = ErrorVariantSet::new(FaultSiteId::new(1), "write", [Fault::Busy, Fault::Lost]);
    let result = run_unified_sim(plan, &errors, |tape, injected| {
        assert!(tape.index(2, "worker") < 2);
        assert!(matches!(injected, Some((0, Fault::Busy) | (1, Fault::Lost))));
    });
    let report = must_ok(result, "automatic recovery");
    assert!(report.passed());
    assert!(report.coverage.all_recovered());

    let partial = run_unified_sim_with_recovery(plan, &errors, |tape, injected, recovery| {
        assert!(tape.index(2, "worker") < 2);
        if let Some((0, Fault::Busy)) = injected {
            recovery.mark_recovered();
        }
    });
    let missed = must_ok(partial, "explicit recovery");
    assert!(missed.coverage.is_complete());
    assert!(!missed.passed());
    assert_eq!(missed.coverage_check, Err(UnifiedCoverageError::MissingFaultRecovery {
        first_unrecovered_variant: 1, unrecovered_variants: 1, total: 2,
    }));
    let relaxed = must_some(sim_check_plan(dispatch.with_require_full_recovery(false)), "relaxed plan");
    assert!(relaxed.sweep_union_errors());
    assert!(!relaxed.require_full_recovery());
}

#[test]
fn unified_pass_requires_the_same_test_and_recovery_policy() {
    const TEST_B: TestId = TestId([2; 32]);
    let alloc = heap().alloc();
    let config = Config {
        width: 1, deadline: Nanos(100), run_all: false, ignored: Ignored::Skip, benches: false,
        filter: Filter::All, skip: &[], fail_fast: FailFast::Off,
    };
    let relaxed = UnifiedDispatch::from_facts(TEST, SIM.with_error_union_variants(3))
        .with_require_full_recovery(false);
    let kept = [UnifiedKept {
        kept: Kept { test: TEST, last: Last::Passed { address: Address([2; 32]) }, micros: 1 },
        dispatch: relaxed,
    }];
    let asked = UnifiedAsked {
        dispatch: relaxed, path: "sim", ignore: None, should_panic: ShouldPanic::No,
    };
    let mut out = GuardedVec::new_in(alloc);
    let mut same = must_ok(Plan::new(config, alloc), "same policy");
    must_ok(
        same.decide_unified(&[asked], &kept, &[], &Postings::EMPTY, Nanos(0), &mut out),
        "unchanged recovery",
    );
    assert_eq!(out.as_slice(), &[
        Effect::Report { test: TEST, outcome: Outcome::Cached(Basis::Unchanged) },
    ]);
    assert_eq!(same.sim_run(TEST), None);

    let strict = UnifiedAsked { dispatch: relaxed.with_require_full_recovery(true), ..asked };
    let plan = must_some(sim_check_plan(strict.dispatch), "strict sweep").with_cases(3);
    let errors = ErrorVariantSet::new(FaultSiteId::new(1), "write", [0, 1, 2]);
    let sweep = |recovered: usize| {
        let result = run_unified_sim_with_recovery(plan, &errors, |tape, injected, recovery| {
            assert!(tape.index(2, "worker") < 2);
            if injected.is_some_and(|(slot, _)| slot < recovered) {
                recovery.mark_recovered();
            }
        });
        must_ok(result, "sweep report")
    };
    let other = UnifiedAsked {
        dispatch: UnifiedDispatch::from_facts(TEST_B, strict.dispatch.facts()),
        path: "other",
        ..strict
    };
    // Start TEST second so its passing evidence is stale for a single-entry plan.
    out.clear();
    let mut source = must_ok(Plan::new(Config { width: 2, ..config }, alloc), "two sweeps");
    must_ok(
        source.decide_unified(&[other, strict], &kept, &[], &Postings::EMPTY, Nanos(0), &mut out),
        "start both sweeps",
    );
    assert_eq!(out.as_slice(), &[Effect::Start { test: TEST_B, deadline: config.deadline }, START]);
    let source_run = must_some(source.sim_run(TEST), "second sweep");
    let full = source_run.complete_with_report(&sweep(3));
    assert_eq!(full.check_run(source_run), Ok(()));
    let summary = UnifiedSimSummary {
        error_union_variants: 3,
        shrink_runs: strict.dispatch.shrink_runs(),
        require_full_recovery: true,
        passed: true,
        all_variants_injected: true,
        all_variants_recovered: true,
    };
    assert_eq!(source_run.complete_with_summary(summary).check_run(source_run), Ok(()));
    let ran = Ran { exit: Exit::Returned, keep: Ok(()), micros: 1 };
    use UnifiedSimRejection::{
        IncompleteCoverage, IncompleteRecovery, MissingEvidence, StaleRun, SweepFailed, WrongDispatch,
        WrongTest,
    };
    for (entry, rejection) in [
        (strict, Some(MissingEvidence)),
        (other, Some(WrongTest)),
        (UnifiedAsked { dispatch: STRICT, ..strict }, Some(WrongDispatch)),
        (strict, Some(StaleRun)),
        (strict, Some(WrongDispatch)),
        (strict, Some(IncompleteCoverage)),
        (strict, Some(SweepFailed)),
        (strict, Some(IncompleteRecovery)),
        (strict, None),
    ] {
        let test = entry.dispatch.test();
        out.clear();
        let mut changed = must_ok(Plan::new(config, alloc), "changed policy");
        must_ok(
            changed.decide_unified(&[entry], &kept, &[], &Postings::EMPTY, Nanos(0), &mut out),
            "stricter recovery",
        );
        assert_eq!(out.as_slice(), &[Effect::Start { test, deadline: config.deadline }]);
        let run = must_some(changed.sim_run(test), "running sweep");
        assert_eq!(changed.sim_rejection(test), None);
        let evidence = match rejection {
            Some(MissingEvidence) => None,
            Some(WrongTest | StaleRun) => Some(full),
            Some(WrongDispatch) if entry.dispatch == STRICT => Some(full),
            Some(WrongDispatch) => Some(run.complete_with_summary(UnifiedSimSummary {
                require_full_recovery: false, ..summary
            })),
            Some(IncompleteCoverage) => Some(run.complete_with_summary(UnifiedSimSummary {
                all_variants_injected: false, ..summary
            })),
            Some(SweepFailed) => Some(run.complete_with_summary(UnifiedSimSummary {
                passed: false, ..summary
            })),
            Some(IncompleteRecovery) => Some(run.complete_with_report(&sweep(2))),
            None => Some(run.complete_with_report(&sweep(3))),
        };
        out.clear();
        must_ok(changed.ended_unified(test, ran, evidence, Nanos(1), &mut out), "finish strict run");
        assert_eq!(changed.sim_run(test), None);
        assert_eq!(changed.sim_rejection(test), rejection);
        if rejection.is_some() {
            assert_eq!(out.as_slice(), &[Effect::Report {
                test,
                outcome: Outcome::Failed { ran: Missed::NoRecord, why: Failure::NoReport { code: 0 } },
            }]);
        } else {
            assert_eq!(out.as_slice(), &[
                Effect::File { test },
                Effect::Report { test, outcome: Outcome::Passed { ran: Missed::NoRecord, kept: Ok(()) } },
            ]);
        }
    }
}

const STRICT: UnifiedDispatch = UnifiedDispatch::from_facts(TEST, SIM.with_error_union_variants(2))
    .with_require_full_recovery(true);
const START: Effect = Effect::Start { test: TEST, deadline: Nanos(100) };
const MOVED: Ask = Ask::Fn(FnName([3; 32]));

fn pending_unified_lookup<'a>(alloc: blaze_own::Alloc<'a>, out: &mut GuardedVec<'a, Effect>) -> Plan<'a, 'static> {
    let config = Config {
        width: 1, deadline: Nanos(100), run_all: false, ignored: Ignored::Skip, benches: false,
        filter: Filter::All, skip: &[], fail_fast: FailFast::Off,
    };
    let asked = [UnifiedAsked {
        dispatch: STRICT, path: "sim", ignore: None, should_panic: ShouldPanic::No,
    }];
    let kept = [UnifiedKept {
        kept: Kept { test: TEST, last: Last::Passed { address: Address([2; 32]) }, micros: 1 },
        dispatch: STRICT,
    }];
    let bytes = must_ok(encode(&[(MOVED, TEST)], alloc), "encode postings");
    let postings = must_ok(Postings::open(bytes.as_slice()), "open postings");
    let mut plan = must_ok(Plan::new(config, alloc), "strict plan");
    must_ok(
        plan.decide_unified(&asked, &kept, &[MOVED], &postings, Nanos(0), out),
        "moved ask",
    );
    assert_eq!(plan.dispatch_of(TEST), Some(STRICT));
    assert_eq!(plan.sim_run(TEST), None);
    assert_eq!(out.as_slice(), &[Effect::Look { test: TEST }]);
    out.clear();
    plan
}

#[test]
fn historical_pass_requires_the_requested_recovery_policy() {
    let alloc = heap().alloc();
    let cached = Effect::Report { test: TEST, outcome: Outcome::Cached(Basis::Answers) };
    for (filed, expected) in [
        (Some(STRICT.with_require_full_recovery(false)), START),
        (None, START),
        (Some(STRICT), cached),
    ] {
        let mut out = GuardedVec::new_in(alloc);
        let mut plan = pending_unified_lookup(alloc, &mut out);
        must_ok(plan.looked_unified(TEST, filed, Nanos(0), &mut out), "historical lookup");
        assert_eq!(out.as_slice(), &[expected]);
    }
}

#[test]
fn first_sweep_cannot_certify_the_same_test_in_another_plan() {
    let alloc = heap().alloc();
    let mut out = GuardedVec::new_in(alloc);
    let mut source = pending_unified_lookup(alloc, &mut out);
    let mut target = pending_unified_lookup(alloc, &mut out);
    // Both plans start their only test at run_seq 1 with the same dispatch.
    for plan in [&mut source, &mut target] {
        must_ok(plan.looked_unified(TEST, None, Nanos(0), &mut out), "first sweep");
        assert_eq!(out.as_slice(), &[START]);
        out.clear();
    }
    let run = must_some(source.sim_run(TEST), "source sweep");
    let evidence = run.complete_with_summary(UnifiedSimSummary {
        error_union_variants: STRICT.fault_sweep_variants(),
        shrink_runs: STRICT.shrink_runs(),
        require_full_recovery: true,
        passed: true,
        all_variants_injected: true,
        all_variants_recovered: true,
    });
    assert_eq!(evidence.check_run(run), Ok(()));
    let ran = Ran { exit: Exit::Returned, keep: Ok(()), micros: 1 };
    must_ok(target.ended_unified(TEST, ran, Some(evidence), Nanos(1), &mut out), "foreign sweep");
    assert_eq!(target.sim_rejection(TEST), Some(UnifiedSimRejection::StaleRun));
    assert_eq!(out.as_slice(), &[Effect::Report {
        test: TEST,
        outcome: Outcome::Failed { ran: Missed::Moved { ask: MOVED }, why: Failure::NoReport { code: 0 } },
    }]);
}

#[test]
fn legacy_hit_cannot_validate_a_unified_lookup() {
    let alloc = heap().alloc();
    let mut out = GuardedVec::new_in(alloc);
    let mut plan = pending_unified_lookup(alloc, &mut out);
    must_ok(plan.looked(TEST, true, Nanos(0), &mut out), "legacy lookup");
    assert_eq!(out.as_slice(), &[START]);
    out.clear();
    let ran = Ran { exit: Exit::Returned, keep: Ok(()), micros: 1 };
    must_ok(plan.ended(TEST, ran, Nanos(1), &mut out), "legacy end without evidence");
    assert_eq!(plan.sim_rejection(TEST), Some(UnifiedSimRejection::MissingEvidence));
    assert_eq!(out.as_slice(), &[Effect::Report {
        test: TEST,
        outcome: Outcome::Failed { ran: Missed::Moved { ask: MOVED }, why: Failure::NoReport { code: 0 } },
    }]);
}

#[test]
fn unified_decision_unsettles_disabled_benches_and_schedules_all_enabled_kinds() {
    let alloc = heap().alloc();
    let config = Config {
        width: 4, deadline: Nanos(100), run_all: false, ignored: Ignored::Skip, benches: false,
        filter: Filter::All, skip: &[], fail_fast: FailFast::Off,
    };
    let bench = UnifiedAsked {
        dispatch: UnifiedDispatch::from_facts(TEST, BENCH),
        path: "bench", ignore: None, should_panic: ShouldPanic::No,
    };
    let moved = Ask::Fn(FnName([3; 32]));
    let bytes = must_ok(encode(&[(moved, TEST)], alloc), "encode postings");
    let postings = must_ok(Postings::open(bytes.as_slice()), "open postings");
    let kept = [UnifiedKept {
        kept: Kept { test: TEST, last: Last::Passed { address: Address([2; 32]) }, micros: 1 },
        dispatch: bench.dispatch,
    }];
    let mut disabled = must_ok(Plan::new(config, alloc), "disabled benches");
    let mut out = GuardedVec::new_in(alloc);
    must_ok(
        disabled.decide_unified(&[bench], &kept, &[moved], &postings, Nanos(0), &mut out),
        "disabled bench decision",
    );
    assert_eq!(out.as_slice(), &[
        Effect::Unsettle { test: TEST },
        Effect::Report { test: TEST, outcome: Outcome::Bench },
    ]);
    assert!(disabled.done());

    out.clear();
    let mut enabled = must_ok(Plan::new(Config { benches: true, ..config }, alloc), "enabled benches");
    let asked = [
        bench,
        UnifiedAsked { dispatch: UnifiedDispatch::from_facts(TestId([2; 32]), UNIT), path: "unit", ..bench },
        UnifiedAsked { dispatch: UnifiedDispatch::from_facts(TestId([3; 32]), TYPED), path: "property", ..bench },
        UnifiedAsked { dispatch: UnifiedDispatch::from_facts(TestId([4; 32]), SIM), path: "sim", ..bench },
    ];
    must_ok(
        enabled.decide_unified(&asked, &[], &[], &Postings::EMPTY, Nanos(0), &mut out),
        "enabled bench decision",
    );
    assert_eq!(out.as_slice(), &asked.map(|entry| Effect::Start {
        test: entry.dispatch.test(), deadline: config.deadline,
    }));
    for entry in asked {
        assert_eq!(enabled.sim_run(entry.dispatch.test()), None);
    }
}

#[test]
fn unified_selection_preserves_path_and_ignore_filters_and_gates_benchmarks() {
    for benches in [false, true] {
        let config = Config {
            width: 1,
            deadline: Nanos(100),
            run_all: false,
            ignored: Ignored::Only,
            benches,
            filter: Filter::Exact("m::f"),
            skip: &[],
            fail_fast: FailFast::Off,
        };
        let plan = must_ok(Plan::new(config, heap().alloc()), "plan");
        for facts in [UNIT, TYPED, SIM, BENCH] {
            let dispatch = UnifiedDispatch::from_facts(TEST, facts);
            for (path, ignore, selected) in [
                ("m::f", Some("slow"), !facts.uses_bench_cap || benches),
                ("m::f", None, false),
                ("m::other", Some("slow"), false),
            ] {
                assert_eq!(config.matches_unified(&dispatch, path, ignore), selected);
                assert_eq!(
                    plan.lets_through_unified(&dispatch, path, ignore, ShouldPanic::No),
                    selected,
                );
            }
        }
    }
}
