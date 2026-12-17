//! [`blaze_rng::choose!`] from another crate, as every caller uses it: inside blaze-rng its
//! `$crate::choose!` recursion is refused (`macro_expanded_macro_exports_accessed_by_absolute_paths`,
//! issue #52234), so its test lives here and blaze-rng itself never calls it.

use blaze_rng::{SplitMix64, choose};

/// Each open arm about as often as the others, a closed one never.
#[test]
fn choose_takes_open_arms_evenly() {
    let mut rng = SplitMix64::new(11);
    let mut taken = [0u32; 4];
    for _ in 0..12_000 {
        let arm: usize = choose!(rng; 0, if false => 1, 2, 3);
        taken[arm] += 1;
    }
    assert_eq!(taken[1], 0, "{taken:?}");
    for n in [taken[0], taken[2], taken[3]] {
        assert!((3600..4400).contains(&n), "{taken:?}");
    }
}

#[test]
fn guarded_choices_return_an_option() {
    let mut rng = SplitMix64::new(0);
    assert_eq!(choose!(rng; if false => 0u8), None);
    assert_eq!(choose!(rng; if false => 0u8, if true => 1u8), Some(1));
}
