use blaze_own::testing::{every_failure, heap};
use blaze_own::{BrandedAlloc, Erased, LinearGuard};

use super::{HeatError, ParetoConfig, ParetoHotSet, WeightedPatriciaTree, WeightedSymbol};

use crate::tests::ok;

fn row(id: u8, weight: u64) -> WeightedSymbol {
    WeightedSymbol { symbol: [id; 32], weight }
}

fn select(weights: &[u64], config: ParetoConfig) -> ParetoHotSet<'static> {
    let rows = weights.iter().enumerate().map(|(i, &w)| row(ok(u8::try_from(i), "symbol index"), w));
    ok(ParetoHotSet::from_canonical_weights(rows, config, heap().alloc()), "ParetoHotSet::from_canonical_weights")
}

#[test]
fn shortest_prefix_at_95_percent() {
    for (weights, expected, sum) in [
        (&[][..], 0, 0),
        (&[0, 0], 0, 0),
        (&[7], 1, 7),
        (&[95, 5], 1, 95),
        (&[94, 4, 2], 2, 98),
        (&[700, 200, 50, 30, 20], 3, 950),
        (&[1; 20], 19, 19),
    ] {
        let hot = select(weights, ParetoConfig::DEFAULT);
        let stats = hot.stats();
        let total = weights.iter().map(|&w| u128::from(w)).sum::<u128>();
        assert_eq!(stats.total_weight, total);
        assert_eq!(stats.target_weight, total - total / 20);
        assert_eq!(stats.selected_weight, sum);
        assert_eq!(stats.selected_count, expected);
        assert_eq!(hot.len(), expected);
        assert_eq!(hot.is_empty(), expected == 0);
        assert!(!stats.budget_capped);
        for i in 0..weights.len() {
            assert_eq!(hot.contains(&[ok(u8::try_from(i), "symbol index"); 32]), i < expected);
        }
    }
}

#[test]
fn cap_only_binds_when_the_target_is_missed() {
    let empty = select(&[], ParetoConfig::DEFAULT.with_max_symbols(0));
    assert_eq!(empty.stats().root_digest, blaze_blake3::hash(&[0]));
    assert!(!empty.stats().budget_capped);
    for (limit, count, sum, cutoff, capped) in [
        (0, 0, 0, 0, true),
        (1, 1, 94, 94, true),
        (2, 2, 98, 4, false),
        (3, 2, 98, 4, false),
    ] {
        let hot = select(&[94, 4, 2], ParetoConfig::DEFAULT.with_max_symbols(limit));
        assert_eq!(hot.len(), count);
        assert_eq!(hot.stats().selected_weight, sum);
        assert_eq!(hot.stats().cutoff_weight, cutoff);
        assert_eq!(hot.stats().budget_capped, capped);
    }
}

#[test]
fn large_weights_and_general_coverage_do_not_overflow() {
    let max = u64::MAX;
    let total = 3 * u128::from(max);
    let hot = select(&[max; 3], ParetoConfig::DEFAULT);
    assert_eq!(hot.stats().target_weight, total - total / 20);
    assert_eq!(hot.stats().selected_weight, total);
    // The naive product overflows u128. Even the remainder product needs more than u64.
    let config = ParetoConfig { coverage_num: max - 1, coverage_den: max, max_hot_symbols: None };
    let near_full = select(&[max, max, max - 1], config);
    assert_eq!(near_full.stats().target_weight, total - 3);
    assert_eq!(near_full.stats().selected_weight, total - 1);
    let full = ParetoConfig { coverage_num: max, ..config };
    for weight in [u128::MAX, u128::MAX - 1] {
        assert_eq!(full.target(weight), Ok(weight));
        assert_eq!(config.target(weight), Ok(weight - weight / u128::from(max)));
    }
}

#[test]
fn canonical_stream_rejects_duplicate_symbols_and_invalid_ratios() {
    for rows in [[row(3, 1); 2], [row(3, 1), row(3, 2)], [row(3, 1), row(2, 1)]] {
        let hot = ParetoHotSet::from_canonical_weights(rows, ParetoConfig::DEFAULT, heap().alloc());
        assert_eq!(hot.err(), Some(HeatError::NonCanonicalSymbols));
    }
    let rows = [row(3, 0), row(2, 1), row(2, 0)];
    let hot = ParetoHotSet::from_canonical_weights(rows, ParetoConfig::DEFAULT, heap().alloc());
    assert_eq!(ok(hot, "select hot set").as_slice(), &[[2; 32]]);
    for (coverage_num, coverage_den) in [(0, 1), (1, 0), (2, 1)] {
        let config = ParetoConfig { coverage_num, coverage_den, max_hot_symbols: None };
        let hot = ParetoHotSet::from_canonical_weights([row(1, 1)], config, heap().alloc());
        assert_eq!(hot.err(), Some(HeatError::InvalidCoverage));
    }
}

fn check_node(tree: &WeightedPatriciaTree<'_>, node: u32, min_bit: u16) -> (u128, u32) {
    let Some(branch) = tree.branch(node) else {
        let leaf = tree.leaf(node);
        assert!(leaf.weight > 0);
        return (u128::from(leaf.weight), 1);
    };
    assert!((min_bit..320).contains(&branch.bit));
    let left = check_node(tree, branch.children[0], branch.bit + 1);
    let right = check_node(tree, branch.children[1], branch.bit + 1);
    let totals = (left.0 + right.0, left.1 + right.1);
    assert_eq!((branch.subtree_weight, branch.subtree_count), totals);
    totals
}

fn in_order(rows: &[WeightedSymbol], config: ParetoConfig) -> ParetoHotSet<'static> {
    BrandedAlloc::scope(heap().alloc(), |alloc| {
        let mut tree = LinearGuard::new(WeightedPatriciaTree::new(alloc.brand()), |t| t.free(alloc));
        for &input in rows {
            with alloc = heap().alloc() { ok(tree.insert_unique(input), "tree.insert_unique"); }
        }
        let totals = tree.root.map_or((0, 0), |node| check_node(&tree, node, 0));
        let hot = ok(tree.select_pareto(config, heap().alloc()), "tree.select_pareto");
        assert_eq!(totals.0, hot.stats().total_weight);
        assert_eq!(ok(usize::try_from(totals.1), "usize::try_from"), hot.stats().positive_symbol_count);
        hot
    })
}

#[test]
fn full_symbol_identity_and_structural_digest_are_order_independent() {
    let mut rows = [row(0, 1); 4];
    rows[1].symbol[31] = 1;
    rows[2].symbol[15] = 1;
    rows[3].symbol[0] = 128;
    let config = ParetoConfig::DEFAULT.with_max_symbols(3);
    let first = in_order(&rows, config);
    assert_eq!(first.as_slice(), &[rows[0].symbol, rows[1].symbol, rows[2].symbol]);
    assert!(!first.contains(&rows[3].symbol));
    for permutation in [[3usize, 2, 1, 0], [1, 3, 0, 2]] {
        let other = in_order(&permutation.map(|i| rows[i]), config);
        assert_eq!(other.as_slice(), first.as_slice());
        assert_eq!(other.stats(), first.stats());
    }
    // Even a change to an unselected leaf must change the commitment.
    rows[3].symbol[31] = 1;
    let changed = in_order(&rows, config);
    assert_eq!(changed.as_slice(), first.as_slice());
    assert_ne!(changed.stats().root_digest, first.stats().root_digest);
    rows[1].weight = 2;
    let reweighted = in_order(&rows, config);
    assert_ne!(reweighted.stats().root_digest, changed.stats().root_digest);
}

#[test]
fn random_distributions_match_the_full_sort_oracle() {
    let mut state = 0x8a7b_3ed1_a903_556du64;
    let mut rows = [row(0, 0); 96];
    for len in 1..=rows.len() {
        let input = &mut rows[..len];
        for (i, item) in input.iter_mut().enumerate() {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let weight = if len % 2 == 0 { state % 8 } else { state };
            *item = row(ok(u8::try_from(i), "symbol index"), weight);
        }
        input[0].weight |= 1;
        let hot = in_order(input, ParetoConfig::DEFAULT);
        input.sort_unstable_by(|a, b| b.weight.cmp(&a.weight).then(a.symbol.cmp(&b.symbol)));
        let ranked = in_order(input, ParetoConfig::DEFAULT);
        assert_eq!(hot.stats(), ranked.stats());
        assert_eq!(hot.as_slice(), ranked.as_slice());

        let stats = hot.stats();
        let total = input.iter().map(|r| u128::from(r.weight)).sum::<u128>();
        let target = total - total / 20;
        assert_eq!(stats.positive_symbol_count, input.iter().filter(|r| r.weight > 0).count());
        assert_eq!(stats.target_weight, target);
        let mut sum = 0;
        let mut k = 0;
        while sum < target {
            sum += u128::from(input[k].weight);
            k += 1;
        }
        assert_eq!(stats.selected_weight, sum);
        assert_eq!(stats.cutoff_weight, input[k - 1].weight);
        assert!(stats.selected_weight >= target);
        assert!(stats.selected_weight - u128::from(stats.cutoff_weight) < target);
        input[..k].sort_unstable_by_key(|r| r.symbol);
        assert_eq!(hot.len(), k);
        for (actual, expected) in hot.as_slice().iter().zip(&input[..k]) {
            assert_eq!(actual, &expected.symbol);
        }
    }
}

#[test]
fn canonical_selection_releases_scratch_and_output_on_ordinary_drop() {
    let points = ok(every_failure(&heap().alloc(), |failing| -> Result<(), HeatError> {
        let erased = Erased::new(failing);
        let hot = ParetoHotSet::from_canonical_weights(
            (0..32u8).map(|id| row(id, 1)),
            ParetoConfig::DEFAULT,
            erased.handle(),
        )?;
        assert_eq!(hot.len(), 31);
        Ok(())
    }), "scratch and the selected slice must both be released");
    assert!(points > 0);
}

#[test]
fn every_allocation_failure_preserves_the_prefix_and_releases_all_storage() {
    let base = heap().alloc();
    let points = ok(every_failure(&base, |failing| -> Result<(), HeatError> {
        let erased = Erased::new(failing);
        BrandedAlloc::scope(failing, |alloc| {
            let mut tree = LinearGuard::new(WeightedPatriciaTree::new(alloc.brand()), |t| t.free(alloc));
            for i in 0..32u8 {
                let inserted = with alloc = erased.handle() { tree.insert_unique(row(i, 1)) };
                if let Err(error) = inserted {
                    assert!(matches!(error, HeatError::Allocation(_)));
                    let before = select(&[1; 32][..usize::from(i)], ParetoConfig::DEFAULT);
                    let after = ok(tree.select_pareto(ParetoConfig::DEFAULT, base), "tree.select_pareto");
                    assert_eq!(tree.leaves.len(), usize::from(i));
                    assert_eq!(tree.branches.len(), usize::from(i.saturating_sub(1)));
                    if let Some(root) = tree.root {
                        assert_eq!(check_node(&tree, root, 0), (u128::from(i), u32::from(i)));
                    }
                    assert_eq!(after.stats(), before.stats());
                    assert_eq!(after.as_slice(), before.as_slice());
                    return Err(error);
                }
            }
            let hot = tree.select_pareto(ParetoConfig::DEFAULT, erased.handle())?;
            assert_eq!(hot.len(), 31);
            Ok(())
        })
    }), "all failed allocations must propagate without leaks");
    assert!(points > 0);
}
