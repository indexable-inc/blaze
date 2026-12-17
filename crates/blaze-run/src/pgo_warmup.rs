//! Sans-IO startup PGO warm-up planner.
//!
//! Given decayed cross-run PGO weights and a predicate identifying symbols already placed in the
//! child's slots, [`plan_pgo_warmup`] deterministically selects the bounded highest-weight batch
//! of symbols to pre-warm on Tier-0 workers and flags the hottest subset for Tier-1 opt
//! promotion. Zero ambient state, zero `unsafe`, explicit allocation (`Alloc<'a>`).

#![blaze::sans_io]

use blaze_own::Alloc;

use crate::guarded::GuardedVec;

/// Resource and selection bounds for startup PGO warm-up planning (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WarmupBudget {
    /// Maximum number of warm-up candidates returned.
    pub max_jobs: usize,
    /// Maximum frontier expansion steps for callers walking transitive call edges.
    pub max_frontier_steps: usize,
    /// Minimum PGO weight required for a symbol to qualify for warm-up.
    pub min_weight: u64,
    /// Minimum PGO weight at which a candidate is flagged for Tier-1 opt optimization.
    pub opt_threshold: u64,
}

/// One symbol selected for speculative PGO warm-up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WarmupCandidate {
    pub symbol: [u8; 32],
    pub weight: u64,
    pub want_opt: bool,
}

/// Planted-bug controls for deterministic simulation verification (Rule 43).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WarmupPlant {
    None,
    /// Skips sorting candidates by `(weight DESC, symbol ASC)`.
    DropSort,
    /// Skips truncating candidates to `budget.max_jobs`.
    IgnoreCap,
}

#[cfg(test)]
impl blaze_own::planted::Plants for WarmupPlant {}

/// Plans the bounded, deterministically ordered set of startup PGO warm-up candidates.
///
/// - Filters out symbols where `already_placed(&symbol)` is `true` or `weight < budget.min_weight`.
/// - Sorts remaining candidates deterministically by `(weight DESC, symbol ASC)` (Rule 25).
/// - Truncates to `budget.max_jobs` (Rule 18).
/// - Sets `want_opt = weight >= budget.opt_threshold`.
pub fn plan_pgo_warmup<'a>(
    weights: &[([u8; 32], u64)],
    already_placed: &dyn Fn(&[u8; 32]) -> bool,
    budget: WarmupBudget,
    alloc: Alloc<'a>,
) -> GuardedVec<'a, WarmupCandidate> {
    with alloc = alloc {
        #[cfg(test)]
        let planned = plan_pgo_warmup_impl(weights, already_placed, budget, WarmupPlant::None);
        #[cfg(not(test))]
        let planned = plan_pgo_warmup_impl(weights, already_placed, budget);
        planned
    }
}

#[cfg(test)]
pub fn plan_pgo_warmup_planted<'a>(
    weights: &[([u8; 32], u64)],
    already_placed: &dyn Fn(&[u8; 32]) -> bool,
    budget: WarmupBudget,
    alloc: Alloc<'a>,
    plant: WarmupPlant,
) -> GuardedVec<'a, WarmupCandidate> {
    with alloc = alloc { plan_pgo_warmup_impl(weights, already_placed, budget, plant) }
}

fn plan_pgo_warmup_impl<'a>(
    weights: &[([u8; 32], u64)],
    already_placed: &dyn Fn(&[u8; 32]) -> bool,
    budget: WarmupBudget,
    #[cfg(test)] plant: WarmupPlant,
) -> GuardedVec<'a, WarmupCandidate> using alloc: Alloc<'a> {
    #[cfg(test)]
    let ignore_cap = plant == WarmupPlant::IgnoreCap;
    #[cfg(not(test))]
    let ignore_cap = false;

    #[cfg(test)]
    let drop_sort = plant == WarmupPlant::DropSort;
    #[cfg(not(test))]
    let drop_sort = false;

    if (!ignore_cap && budget.max_jobs == 0) || weights.is_empty() {
        return GuardedVec::new();
    }

    // Every k arrivals, keep just the best k. A discarded candidate can never
    // re-enter that prefix. Linear partitions cost O(n) in total and only
    // the final k rows need sorting.
    let k = if ignore_cap { weights.len() } else { budget.max_jobs };
    let batch = k.saturating_mul(2);
    let rank = |a: &WarmupCandidate, b: &WarmupCandidate| {
        b.weight.cmp(&a.weight).then_with(|| a.symbol.cmp(&b.symbol))
    };
    let mut out = GuardedVec::with_capacity(weights.len().min(k));
    for &(symbol, weight) in weights {
        if weight < budget.min_weight || already_placed(&symbol) {
            continue;
        }
        out.push(WarmupCandidate {
            symbol,
            weight,
            want_opt: weight >= budget.opt_threshold,
        });
        if out.len() == batch {
            if !drop_sort {
                out.as_mut_slice().select_nth_unstable_by(k, rank);
            }
            out.truncate(k);
        }
    }

    if !drop_sort {
        out.sort_unstable_by(rank);
    }
    if !ignore_cap {
        out.truncate(budget.max_jobs);
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::test_support::must_ok;
    use std::cmp::Reverse;
    use crate::guarded::GuardedVec;
    use std::collections::BTreeSet;
    use std::fmt;

    use blaze_sim::{Broken, Config, Tape, controls, plants};

    use super::{
        WarmupBudget, WarmupCandidate, WarmupPlant, plan_pgo_warmup, plan_pgo_warmup_planted,
    };

    #[derive(Debug)]
    enum WarmupBroken {
        ExceedsCap { got: usize, max_jobs: usize },
        AlreadyPlacedIncluded,
        BelowMinWeight { weight: u64, min_weight: u64 },
        WrongOptTag { weight: u64, threshold: u64, want_opt: bool },
        WrongOrder { why: &'static str },
    }

    impl fmt::Display for WarmupBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                WarmupBroken::ExceedsCap { got, max_jobs } => {
                    write!(f, "planned {got} warmup candidates, exceeding max_jobs={max_jobs}")
                }
                WarmupBroken::AlreadyPlacedIncluded => {
                    write!(f, "already-placed symbol was included in warmup plan")
                }
                WarmupBroken::BelowMinWeight { weight, min_weight } => {
                    write!(f, "candidate weight {weight} is below min_weight={min_weight}")
                }
                WarmupBroken::WrongOptTag { weight, threshold, want_opt } => {
                    write!(
                        f,
                        "candidate weight {weight} with opt_threshold={threshold} had want_opt={want_opt}"
                    )
                }
                WarmupBroken::WrongOrder { why } => write!(f, "warmup ordering violated: {why}"),
            }
        }
    }

    plants! {
        impl WarmupPlant breaks WarmupBroken {
            None,
            DropSort => WarmupBroken::WrongOrder { .. },
            IgnoreCap => WarmupBroken::ExceedsCap { .. },
        }
    }

    fn sym(tag: u8) -> [u8; 32] {
        [tag; 32]
    }

    fn reference_plan(
        weights: &[([u8; 32], u64)],
        placed: &BTreeSet<[u8; 32]>,
        budget: WarmupBudget,
    ) -> GuardedVec<'static, WarmupCandidate> {
        let mut expected: GuardedVec<'static, WarmupCandidate> = weights
            .iter()
            .copied()
            .filter(|&(symbol, weight)| weight >= budget.min_weight && !placed.contains(&symbol))
            .map(|(symbol, weight)| WarmupCandidate {
                symbol,
                weight,
                want_opt: weight >= budget.opt_threshold,
            })
            .collect();
        expected.sort_by_key(|c| (Reverse(c.weight), c.symbol));
        expected.truncate(budget.max_jobs);
        expected
    }

    fn warmup_case(tape: &Tape, plant: WarmupPlant) -> Result<(), Broken<WarmupBroken>> {
        let count = must_ok(usize::try_from(tape.range(2..24, "count")), "small");
        let max_jobs = must_ok(usize::try_from(tape.range(1..10, "max_jobs")), "small");
        let min_weight = tape.range(0..40, "min_weight");
        let opt_threshold = tape.range(min_weight..120, "opt_threshold");
        let max_frontier_steps = must_ok(usize::try_from(tape.range(1..64, "max_frontier_steps")), "small");
        let budget = WarmupBudget { max_jobs, max_frontier_steps, min_weight, opt_threshold };

        let mut weights: GuardedVec<'static, ([u8; 32], u64)> = GuardedVec::with_capacity_in(count, blaze_own::testing::heap().alloc());
        let mut placed: BTreeSet<[u8; 32]> = BTreeSet::new();
        for _ in 0..count {
            let b0 = must_ok(u8::try_from(tape.below(24, "sym_b0")), "small");
            let b1 = must_ok(u8::try_from(tape.below(8, "sym_b1")), "small");
            let mut symbol = [0u8; 32];
            symbol[0] = b0;
            symbol[1] = b1;
            let weight = tape.below(120, "weight");
            if tape.one_in(4, "placed") {
                placed.insert(symbol);
            }
            weights.push((symbol, weight));
        }

        let alloc = blaze_own::testing::heap().alloc();
        let got = plan_pgo_warmup_planted(&weights, &|s| placed.contains(s), budget, alloc, plant);

        // 1. Hard cap (Rule 18): checked first so `IgnoreCap` always trips `ExceedsCap`.
        if got.len() > budget.max_jobs {
            return Err(Broken::Oracle(WarmupBroken::ExceedsCap {
                got: got.len(),
                max_jobs: budget.max_jobs,
            }));
        }

        // 2. Filtering & opt tagging invariants.
        for cand in got.iter() {
            if placed.contains(&cand.symbol) {
                return Err(Broken::Oracle(WarmupBroken::AlreadyPlacedIncluded));
            }
            if cand.weight < budget.min_weight {
                return Err(Broken::Oracle(WarmupBroken::BelowMinWeight {
                    weight: cand.weight,
                    min_weight: budget.min_weight,
                }));
            }
            let expected_opt = cand.weight >= budget.opt_threshold;
            if cand.want_opt != expected_opt {
                return Err(Broken::Oracle(WarmupBroken::WrongOptTag {
                    weight: cand.weight,
                    threshold: budget.opt_threshold,
                    want_opt: cand.want_opt,
                }));
            }
        }

        // 3. Ordering & input-order determinism (Rule 25).
        for pair in got.as_slice().windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let ordered = a.weight > b.weight || (a.weight == b.weight && a.symbol <= b.symbol);
            if !ordered {
                return Err(Broken::Oracle(WarmupBroken::WrongOrder {
                    why: "adjacent candidates out of (weight DESC, symbol ASC) order",
                }));
            }
        }

        let expected = reference_plan(&weights, &placed, budget);
        if got.as_slice() != expected.as_slice() {
            return Err(Broken::Oracle(WarmupBroken::WrongOrder {
                why: "planned candidates diverged from reference sorted top-k",
            }));
        }

        let mut reversed = weights;
        reversed.reverse();
        let got_rev =
            plan_pgo_warmup_planted(&reversed, &|s| placed.contains(s), budget, alloc, plant);
        if got.as_slice() != got_rev.as_slice() {
            return Err(Broken::Oracle(WarmupBroken::WrongOrder {
                why: "reversing input order changed planned candidates",
            }));
        }

        Ok(())
    }

    #[test]
    fn plan_pgo_warmup_determinism_filtering_opt_and_cap() {
        let alloc = blaze_own::testing::heap().alloc();
        let placed_sym = sym(0x09);
        let weights = [
            (sym(0x05), 500),
            (sym(0x01), 500),
            (sym(0x03), 500),
            (placed_sym, 10_000),
            (sym(0x07), 99),
            (sym(0x08), 100),
            (sym(0x02), 900),
            (sym(0x04), 499),
        ];
        let budget = WarmupBudget {
            max_jobs: 5,
            max_frontier_steps: 16,
            min_weight: 100,
            opt_threshold: 500,
        };

        let got = plan_pgo_warmup(&weights, &|s| *s == placed_sym, budget, alloc);
        assert_eq!(
            got.as_slice(),
            &[
                WarmupCandidate { symbol: sym(0x02), weight: 900, want_opt: true },
                WarmupCandidate { symbol: sym(0x01), weight: 500, want_opt: true },
                WarmupCandidate { symbol: sym(0x03), weight: 500, want_opt: true },
                WarmupCandidate { symbol: sym(0x05), weight: 500, want_opt: true },
                WarmupCandidate { symbol: sym(0x04), weight: 499, want_opt: false },
            ]
        );

        // Input order independence: reversed input produces the exact same sequence.
        let mut reversed = weights;
        reversed.reverse();
        let got_rev = plan_pgo_warmup(&reversed, &|s| *s == placed_sym, budget, alloc);
        assert_eq!(got.as_slice(), got_rev.as_slice());

        // Tighter cap truncates deterministically; min_weight boundary (100) is included when uncapped.
        let uncapped = WarmupBudget { max_jobs: 10, ..budget };
        let got_all = plan_pgo_warmup(&weights, &|s| *s == placed_sym, uncapped, alloc);
        assert_eq!(got_all.len(), 6);
        assert_eq!(
            got_all[5],
            WarmupCandidate { symbol: sym(0x08), weight: 100, want_opt: false }
        );

        // Zero cap yields empty plan.
        let zero_budget = WarmupBudget { max_jobs: 0, ..budget };
        let got_zero = plan_pgo_warmup(&weights, &|_| false, zero_budget, alloc);
        assert!(got_zero.is_empty());
    }

    #[test]
    fn warmup_retains_only_two_batches_even_when_the_hottest_arrive_last() {
        let weights: GuardedVec<'static, _> = (0..4096u64).map(|weight| (sym(0), weight)).collect();
        let budget = WarmupBudget { max_jobs: 8, max_frontier_steps: 8, min_weight: 0, opt_threshold: 4092 };
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        {
            let got = plan_pgo_warmup(&weights, &|_| false, budget, erased.handle());
            assert_eq!(got.as_slice(), reference_plan(&weights, &BTreeSet::new(), budget).as_slice());
            assert!(counting.live_bytes() <= 2 * budget.max_jobs * core::mem::size_of::<WarmupCandidate>());
        }
        counting.assert_empty();
    }

    #[test]
    fn plan_pgo_warmup_dst_and_planted_bug_controls() {
        controls(Config::cases(128), warmup_case);
    }
}
