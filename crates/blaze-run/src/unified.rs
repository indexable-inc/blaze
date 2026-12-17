//! Dispatch a `#[blaze::test]` from its resolved signature, before planning a run.

#![blaze::sans_io]

use crate::TestId;
use crate::plan::{Asked, ShouldPanic};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnifiedTestKind {
    Unit,
    Property,
    SimDst,
    Bench,
}

impl UnifiedTestKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Unit => "unit",
            Self::Property => "property",
            Self::SimDst => "sim-dst",
            Self::Bench => "bench",
        }
    }

    pub const fn uses_shrinker(self) -> bool {
        match self {
            Self::Property | Self::SimDst => true,
            Self::Unit | Self::Bench => false,
        }
    }

    pub const fn is_sim_dst(self) -> bool {
        match self {
            Self::SimDst => true,
            Self::Unit | Self::Property | Self::Bench => false,
        }
    }

    pub const fn is_bench(self) -> bool {
        match self {
            Self::Bench => true,
            Self::Unit | Self::Property | Self::SimDst => false,
        }
    }
}

/// Facts supplied by the signature resolver. The union size alone never selects a driver.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TestSignatureFacts {
    pub has_typed_inputs: bool,
    pub uses_sim_cap: bool,
    pub uses_bench_cap: bool,
    pub error_union_variants: usize,
}

impl TestSignatureFacts {
    pub const UNIT: Self = Self {
        has_typed_inputs: false,
        uses_sim_cap: false,
        uses_bench_cap: false,
        error_union_variants: 0,
    };

    pub const fn with_typed_inputs(self) -> Self {
        Self { has_typed_inputs: true, ..self }
    }

    pub const fn with_sim_cap(self) -> Self {
        Self { uses_sim_cap: true, ..self }
    }

    pub const fn with_bench_cap(self) -> Self {
        Self { uses_bench_cap: true, ..self }
    }

    pub const fn with_error_union_variants(self, error_union_variants: usize) -> Self {
        Self { error_union_variants, ..self }
    }
}

pub const fn classify_test_entry(facts: TestSignatureFacts) -> UnifiedTestKind {
    if facts.uses_bench_cap {
        UnifiedTestKind::Bench
    } else if facts.uses_sim_cap {
        UnifiedTestKind::SimDst
    } else if facts.has_typed_inputs {
        UnifiedTestKind::Property
    } else {
        UnifiedTestKind::Unit
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FaultSweepPlan {
    None,
    SweepUnion { variant_count: usize },
}

impl FaultSweepPlan {
    pub const fn for_entry(kind: UnifiedTestKind, error_union_variants: usize) -> Self {
        match kind {
            UnifiedTestKind::SimDst if error_union_variants > 0 => {
                Self::SweepUnion { variant_count: error_union_variants }
            }
            UnifiedTestKind::SimDst | UnifiedTestKind::Unit | UnifiedTestKind::Property
            | UnifiedTestKind::Bench => Self::None,
        }
    }

    pub const fn variant_count(self) -> usize {
        match self {
            Self::None => 0,
            Self::SweepUnion { variant_count } => variant_count,
        }
    }

    pub const fn is_enabled(self) -> bool {
        self.variant_count() > 0
    }
}

/// The runner's policy for one test, retained by unified plan rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnifiedDispatch {
    test: TestId,
    kind: UnifiedTestKind,
    facts: TestSignatureFacts,
    fault_sweep: FaultSweepPlan,
    shrink_runs: u32,
    require_full_fault_recovery: bool,
}

/// Sweep facts supplied by a driver, with coverage measured per variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnifiedSimSummary {
    pub error_union_variants: usize,
    pub shrink_runs: u32,
    pub require_full_recovery: bool,
    pub passed: bool,
    pub all_variants_injected: bool,
    pub all_variants_recovered: bool,
}

/// Why a sweep cannot certify a pass for the running test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnifiedSimRejection {
    MissingEvidence,
    WrongTest,
    WrongDispatch,
    StaleRun,
    IncompleteCoverage,
    IncompleteRecovery,
    SweepFailed,
}

pub type UnifiedSimOutcome = Result<(), UnifiedSimRejection>;

/// Identity and policy of a fault sweep issued by the running plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnifiedSimRun {
    plan_id: u64,
    test: TestId,
    dispatch: UnifiedDispatch,
    run_seq: u64,
}

/// A checked sweep bound to its originating run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnifiedSimEvidence {
    run: UnifiedSimRun,
    outcome: UnifiedSimOutcome,
}

impl UnifiedSimRun {
    pub(crate) fn new(plan_id: u64, test: TestId, dispatch: UnifiedDispatch, run_seq: u64) -> Self {
        Self { plan_id, test, dispatch, run_seq }
    }

    /// Validate the summary against the policy selected at run start.
    pub fn complete_with_summary(self, summary: UnifiedSimSummary) -> UnifiedSimEvidence {
        let dispatch = self.dispatch;
        let outcome = if summary.error_union_variants == 0
            || summary.error_union_variants != dispatch.fault_sweep_variants()
            || summary.shrink_runs != dispatch.shrink_runs()
            || summary.require_full_recovery != dispatch.require_full_fault_recovery()
        {
            Err(UnifiedSimRejection::WrongDispatch)
        } else if !summary.all_variants_injected {
            Err(UnifiedSimRejection::IncompleteCoverage)
        } else if summary.require_full_recovery && !summary.all_variants_recovered {
            Err(UnifiedSimRejection::IncompleteRecovery)
        } else if !summary.passed {
            Err(UnifiedSimRejection::SweepFailed)
        } else {
            Ok(())
        };
        UnifiedSimEvidence { run: self, outcome }
    }

    /// Check the simulator's per-variant counters before discarding the report.
    /// Repeated injections of one variant cannot stand in for another.
    #[cfg(any(test, feature = "property-sim"))]
    pub fn complete_with_report<const N: usize>(
        self,
        report: &blaze_sim::UnifiedSimReport<N>,
    ) -> UnifiedSimEvidence {
        let summary = UnifiedSimSummary {
            error_union_variants: report.plan.error_union_variants(),
            shrink_runs: report.plan.shrink_runs(),
            require_full_recovery: report.plan.require_full_recovery(),
            passed: report.passed(),
            all_variants_injected: N == report.plan.error_union_variants() && report.coverage.is_complete(),
            all_variants_recovered: report.coverage.all_recovered(),
        };
        self.complete_with_summary(summary)
    }
}

impl UnifiedSimEvidence {
    pub fn check_run(&self, expected: UnifiedSimRun) -> UnifiedSimOutcome {
        if self.run.test != expected.test {
            Err(UnifiedSimRejection::WrongTest)
        } else if self.run.dispatch != expected.dispatch {
            Err(UnifiedSimRejection::WrongDispatch)
        } else if self.run.plan_id != expected.plan_id || self.run.run_seq != expected.run_seq {
            Err(UnifiedSimRejection::StaleRun)
        } else {
            self.outcome
        }
    }
}

impl UnifiedDispatch {
    pub const DEFAULT_SHRINK_RUNS: u32 = 4096;

    pub const fn from_facts(test: TestId, facts: TestSignatureFacts) -> Self {
        let kind = classify_test_entry(facts);
        let fault_sweep = FaultSweepPlan::for_entry(kind, facts.error_union_variants);
        Self {
            test,
            kind,
            facts,
            fault_sweep,
            shrink_runs: if kind.uses_shrinker() { Self::DEFAULT_SHRINK_RUNS } else { 0 },
            require_full_fault_recovery: fault_sweep.is_enabled(),
        }
    }

    pub const fn test(&self) -> TestId {
        self.test
    }

    pub const fn kind(&self) -> UnifiedTestKind {
        self.kind
    }

    pub const fn facts(&self) -> TestSignatureFacts {
        self.facts
    }

    pub const fn fault_sweep(&self) -> FaultSweepPlan {
        self.fault_sweep
    }

    pub const fn shrink_runs(&self) -> u32 {
        self.shrink_runs
    }

    pub const fn require_full_fault_recovery(&self) -> bool {
        self.require_full_fault_recovery
    }

    pub const fn with_shrink_runs(self, shrink_runs: u32) -> Self {
        Self { shrink_runs: if self.kind.uses_shrinker() { shrink_runs } else { 0 }, ..self }
    }

    pub const fn with_require_full_recovery(self, require: bool) -> Self {
        Self { require_full_fault_recovery: require && self.fault_sweep.is_enabled(), ..self }
    }

    pub const fn fault_sweep_variants(self) -> usize {
        self.fault_sweep.variant_count()
    }

    pub const fn to_asked<'r>(
        &self,
        path: &'r str,
        ignore: Option<&'r str>,
        should_panic: ShouldPanic<'r>,
    ) -> Asked<'r> {
        Asked { test: self.test, path, ignore, should_panic, bench: self.kind.is_bench() }
    }

    /// Compare the two shared fields. The derived equality on TestId is not const.
    pub const fn matches_asked(&self, asked: &Asked<'_>) -> bool {
        let mut left = self.test.0.as_slice();
        let mut right = asked.test.0.as_slice();
        while let ([a, rest_a @ ..], [b, rest_b @ ..]) = (left, right) {
            if *a != *b {
                return false;
            }
            left = rest_a;
            right = rest_b;
        }
        self.kind.is_bench() == asked.bench
    }
}
