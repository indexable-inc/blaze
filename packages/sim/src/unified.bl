//! The simulation branch of signature-driven test dispatch. The coverage policy is pure.
//! Running the search enters the panic-catching driver in [`crate::check`](mod@crate::check).

use core::cell::Cell;
use core::fmt;

use crate::check::{Outcome, search, search_with_case_observer};
use crate::error_fault::{ErrorVariantSet, UnionFaultCoverage, UnionFaultSpec};
use crate::search::{Config, Ended, Passed, Verdict};
use crate::tape::Tape;

/// Search budget and fault policy inferred from a simulation's signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnifiedCheckPlan {
    cases: u32,
    seed: u64,
    shrink_runs: u32,
    error_union_variants: usize,
    require_full_recovery: bool,
}

impl UnifiedCheckPlan {
    pub const fn cases(&self) -> u32 {
        self.cases
    }

    pub const fn seed(&self) -> u64 {
        self.seed
    }

    pub const fn shrink_runs(&self) -> u32 {
        self.shrink_runs
    }

    pub const fn error_union_variants(&self) -> usize {
        self.error_union_variants
    }

    pub const fn require_full_recovery(&self) -> bool {
        self.require_full_recovery
    }

    pub const fn sweep_union_errors(&self) -> bool {
        self.error_union_variants > 0
    }

    pub const fn for_sim_dst(error_union_variants: usize) -> Self {
        const DEFAULT: &Config = &Config::DEFAULT;
        Self {
            cases: DEFAULT.cases,
            seed: DEFAULT.first,
            error_union_variants,
            shrink_runs: DEFAULT.shrink_runs,
            require_full_recovery: error_union_variants > 0,
        }
    }

    pub const fn with_cases(self, cases: u32) -> Self {
        Self { cases, ..self }
    }

    pub const fn with_seed(self, seed: u64) -> Self {
        Self { seed, ..self }
    }

    pub const fn with_shrink_runs(self, shrink_runs: u32) -> Self {
        Self { shrink_runs, ..self }
    }

    pub const fn with_require_full_recovery(self, require: bool) -> Self {
        Self { require_full_recovery: require && self.sweep_union_errors(), ..self }
    }

    pub const fn fault_spec(&self) -> UnionFaultSpec {
        if self.sweep_union_errors() {
            UnionFaultSpec::Sweep
        } else {
            UnionFaultSpec::Disabled
        }
    }

    /// Budget at least one case per slot, rejecting unrepresentable sweeps.
    pub fn search_config(&self) -> Result<Config, UnifiedCoverageError> {
        Ok(self.config_and_slots()?.0)
    }

    fn config_and_slots(&self) -> Result<(Config, u32), UnifiedCoverageError> {
        let count = self.error_union_variants;
        let slots = u32::try_from(count)
            .map_err(|source| UnifiedCoverageError::VariantCountOverflow { count, source })?;
        let config = Config::cases(self.cases.max(slots)).first(self.seed).shrink_runs(self.shrink_runs);
        Ok((config, slots))
    }

    fn validate<const N: usize>(&self) -> Result<(), UnifiedCoverageError> {
        if self.error_union_variants() != N {
            return Err(UnifiedCoverageError::VariantCountMismatch {
                planned: self.error_union_variants(),
                actual: N,
            });
        }
        Ok(())
    }
}

/// The first unmet obligation, in variant slot order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnifiedCoverageError {
    VariantCountOverflow { count: usize, source: core::num::TryFromIntError },
    VariantCountMismatch {
        planned: usize,
        actual: usize,
    },
    InvalidVariant { index: usize, total: usize },
    MissingFaultInjection {
        first_missing_variant: usize,
        missing_variants: usize,
        covered: usize,
        total: usize,
    },
    MissingFaultRecovery {
        first_unrecovered_variant: usize,
        unrecovered_variants: usize,
        total: usize,
    },
}

impl fmt::Display for UnifiedCoverageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VariantCountOverflow { count, source } => {
                write!(f, "{count} error variants exceed the u32 case budget: {source}")
            }
            Self::VariantCountMismatch { planned, actual } => {
                write!(f, "planned {planned} error variants but the fault site has {actual}")
            }
            Self::InvalidVariant { index, total } => {
                write!(f, "cannot replay slot {index} of {total} variants")
            }
            Self::MissingFaultInjection { first_missing_variant, missing_variants, covered, total } => {
                write!(f, "injected {covered}/{total} variants, missing {missing_variants} starting at slot {first_missing_variant}")
            }
            Self::MissingFaultRecovery { first_unrecovered_variant, unrecovered_variants, total } => {
                write!(f, "incomplete recovery for {unrecovered_variants}/{total} variants starting at slot {first_unrecovered_variant}")
            }
        }
    }
}

fn unrecovered<const N: usize>(coverage: &UnionFaultCoverage<N>) -> impl Iterator<Item = usize> + '_ {
    (0..N).filter(move |&i| {
        let hits = coverage.hit_count(i);
        hits == 0 || coverage.recovered_count(i) < hits
    })
}

/// Verify the signature before checking injection and then recovery.
/// Full recovery requires a confirmation for every injection.
pub fn evaluate_fault_coverage<const N: usize>(
    plan: UnifiedCheckPlan,
    coverage: &UnionFaultCoverage<N>,
) -> Result<(), UnifiedCoverageError> {
    plan.validate::<N>()?;
    if let Err(first_missing_variant) = coverage.check_all_covered() {
        return Err(UnifiedCoverageError::MissingFaultInjection {
            first_missing_variant,
            missing_variants: coverage.missing_count(),
            covered: coverage.covered_count(),
            total: N,
        });
    }
    if plan.require_full_recovery() {
        let mut missing = unrecovered(coverage);
        if let Some(first_unrecovered_variant) = missing.next() {
            return Err(UnifiedCoverageError::MissingFaultRecovery {
                first_unrecovered_variant,
                unrecovered_variants: 1 + missing.count(),
                total: N,
            });
        }
    }
    Ok(())
}

/// Coordinates of a passing case that lacked a required recovery confirmation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnrecoveredCase {
    pub variant: usize,
    pub seed: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariantReplay {
    pub verdict: Verdict,
    pub recovered: bool,
}

/// The search verdict and the independent coverage result for generated cases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedSimReport<const N: usize> {
    pub plan: UnifiedCheckPlan,
    pub verdict: Verdict,
    /// The slot that stopped the sweep, including a vacuous search.
    pub failed_variant: Option<usize>,
    pub first_unrecovered: Option<UnrecoveredCase>,
    pub coverage: UnionFaultCoverage<N>,
    pub coverage_check: Result<(), UnifiedCoverageError>,
}

impl<const N: usize> UnifiedSimReport<N> {
    pub fn passed(&self) -> bool {
        match &self.verdict {
            Verdict::Passed(_) => self.coverage_ok(),
            Verdict::Failed(_)
            | Verdict::NotAFunction { .. }
            | Verdict::DrewNothing { .. }
            | Verdict::AllDiscarded { .. }
            | Verdict::Unreached { .. }
            | Verdict::Misfit { .. } => false,
        }
    }

    pub fn coverage_ok(&self) -> bool {
        self.coverage_check.is_ok()
    }

    pub fn missing_injection_count(&self) -> usize {
        self.coverage.missing_count()
    }

    pub fn unrecovered_count(&self) -> usize {
        unrecovered(&self.coverage).count()
    }
}

/// A passing body confirms recovery of its injected fault.
pub fn run_unified_sim<const N: usize, E, O, F>(
    plan: UnifiedCheckPlan,
    variants: &ErrorVariantSet<N, E>,
    mut body: F,
) -> Result<UnifiedSimReport<N>, UnifiedCoverageError>
where
    E: Copy,
    O: Outcome,
    F: FnMut(&Tape, Option<(usize, E)>) -> O,
{
    run_unified_sim_with_recovery(plan, variants, |tape, injected, recovery| {
        // Only the observer can credit a confirmation after the case passes.
        recovery.mark_recovered();
        body(tape, injected)
    })
}

/// Recovery confirmation for just one invocation, including during shrinking.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CaseFaultRecovery {
    recovered: bool,
}

impl CaseFaultRecovery {
    pub const fn new() -> Self {
        Self { recovered: false }
    }

    pub fn mark_recovered(&mut self) {
        self.recovered = true;
    }

    pub const fn is_recovered(&self) -> bool {
        self.recovered
    }
}

/// Observe only generated cases. Shrink candidates and final replays have no seed.
fn search_slot<const N: usize, E: Copy, O: Outcome>(
    config: Config,
    variants: &ErrorVariantSet<N, E>,
    slot: usize,
    mut body: impl FnMut(&Tape, Option<(usize, E)>, &mut CaseFaultRecovery) -> O,
    mut observe: impl FnMut(u64, &Ended, bool),
) -> Verdict {
    let confirmed = Cell::new(false);
    search_with_case_observer(
        config,
        |tape| {
            let mut recovery = CaseFaultRecovery::new();
            confirmed.set(false);
            let outcome = body(tape, variants.forced_variant(tape, slot), &mut recovery);
            confirmed.set(recovery.is_recovered());
            outcome
        },
        |seed, ended| {
            if let Some(seed) = seed {
                observe(seed, ended, confirmed.get());
            }
        },
    )
}

/// Rerun one failing seed independently. Forcing the slot consumes no tape choices.
pub fn run_variant_seed<const N: usize, E, O, F>(
    plan: UnifiedCheckPlan,
    variants: &ErrorVariantSet<N, E>,
    variant_idx: usize,
    seed: u64,
    mut body: F,
) -> Result<Verdict, UnifiedCoverageError>
where
    E: Copy,
    O: Outcome,
    F: FnMut(&Tape, Option<(usize, E)>) -> O,
{
    let replay = run_variant_seed_with_recovery(plan, variants, variant_idx, seed, |tape, injected, _| {
        body(tape, injected)
    })?;
    Ok(replay.verdict)
}

/// Replay one generated case. Only a passing verdict can confirm recovery.
pub fn run_variant_seed_with_recovery<const N: usize, E, O, F>(
    plan: UnifiedCheckPlan,
    variants: &ErrorVariantSet<N, E>,
    variant_idx: usize,
    seed: u64,
    body: F,
) -> Result<VariantReplay, UnifiedCoverageError>
where
    E: Copy,
    O: Outcome,
    F: FnMut(&Tape, Option<(usize, E)>, &mut CaseFaultRecovery) -> O,
{
    plan.validate::<N>()?;
    if variant_idx >= N {
        return Err(UnifiedCoverageError::InvalidVariant { index: variant_idx, total: N });
    }
    let config = Config { cases: 1, first: seed, ..plan.search_config()? };
    let mut recovered = false;
    let verdict = search_slot(config, variants, variant_idx, body, |_, _, confirmed| {
        recovered = confirmed;
    });
    let recovered = recovered && matches!(verdict, Verdict::Passed(_));
    Ok(VariantReplay { verdict, recovered })
}

/// Run an independent search per slot. The body must draw its own choices since a
/// forced injection only records reachability. Only generated cases count toward coverage.
pub fn run_unified_sim_with_recovery<const N: usize, E, O, F>(
    plan: UnifiedCheckPlan,
    variants: &ErrorVariantSet<N, E>,
    mut body: F,
) -> Result<UnifiedSimReport<N>, UnifiedCoverageError>
where
    E: Copy,
    O: Outcome,
    F: FnMut(&Tape, Option<(usize, E)>, &mut CaseFaultRecovery) -> O,
{
    plan.validate::<N>()?;
    let (config, slots) = plan.config_and_slots()?;
    let mut coverage = UnionFaultCoverage::new();
    let mut first_unrecovered = None;
    if slots == 0 {
        let verdict = search(config, |tape| body(tape, None, &mut CaseFaultRecovery::new()));
        return Ok(UnifiedSimReport {
            plan, verdict, failed_variant: None, first_unrecovered, coverage, coverage_check: Ok(()),
        });
    }

    // A fresh table has no prior site. Each slot receives at least one case.
    coverage.bind(variants.site_id());
    let base = config.cases / slots;
    let rem = config.cases % slots;
    let mut total = Passed { cases: 0, discarded: 0, choices: 0 };
    for (slot, offset) in (0..slots).enumerate() {
        let cases = base + u32::from(offset < rem);
        let first = config.first.wrapping_add(u64::from(offset));
        let slot_config = Config { cases, first, ..config.clone() };
        let verdict = search_slot(slot_config, variants, slot, &mut body, |seed, ended, confirmed| {
            if matches!(ended, Ended::Discarded) {
                return;
            }
            coverage.record_injected(slot);
            if !matches!(ended, Ended::Passed) {
                return;
            }
            if confirmed {
                coverage.record_recovered(slot);
            } else if plan.require_full_recovery() && first_unrecovered.is_none() {
                first_unrecovered = Some(UnrecoveredCase { variant: slot, seed });
            }
        });
        match verdict {
            Verdict::Passed(passed) => {
                // Partitions sum to config.cases. Each case draws at most u32::MAX choices.
                total.cases += passed.cases;
                total.discarded += passed.discarded;
                total.choices += passed.choices;
            }
            Verdict::Failed(_)
            | Verdict::NotAFunction { .. }
            | Verdict::DrewNothing { .. }
            | Verdict::AllDiscarded { .. }
            | Verdict::Unreached { .. }
            | Verdict::Misfit { .. } => {
                let coverage_check = evaluate_fault_coverage(plan, &coverage);
                return Ok(UnifiedSimReport {
                    plan, verdict, failed_variant: Some(slot), first_unrecovered, coverage, coverage_check,
                });
            }
        }
    }
    let coverage_check = evaluate_fault_coverage(plan, &coverage);
    Ok(UnifiedSimReport {
        plan, verdict: Verdict::Passed(total), failed_variant: None, first_unrecovered, coverage, coverage_check,
    })
}
