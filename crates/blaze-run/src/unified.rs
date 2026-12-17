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

/// The runner's policy for one test. Only the benchmark flag travels in the existing plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnifiedDispatch {
    test: TestId,
    kind: UnifiedTestKind,
    facts: TestSignatureFacts,
    fault_sweep: FaultSweepPlan,
    shrink_runs: u32,
    require_full_fault_recovery: bool,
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
