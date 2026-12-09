//! Native Blaze `using ord: &O` / `with ord = ...` surface over [`super::OrdStrategy`].
//!
//! Compiled under Blaze (`#[cfg(not(blaze_stage0_rustc))]`). Demonstrates:
//! - Canonical default fallback (`sort(&mut names)` with zero extra syntax -> `NaturalOrd`),
//! - Explicit lexical `with ord = AsciiCaseInsensitiveOrd { sort(&mut names); }`,
//! - Explicit lexical `with ord = ReverseOrd { sort(&mut nums); }`,
//! - Stateful runtime comparator `with ord = WeightedOrd::new(&weights) { sort(&mut ids); }`.

use super::{
    AsciiCaseInsensitiveOrd, OrdStrategy, ReverseOrd, WeightedOrd, binary_search_with,
    is_sorted_with, sort_with,
};

/// Sorts `slice` in place using the lexically active `ord` strategy (defaulting to
/// [`super::NaturalOrd`] when no `with ord = ...` scope is active).
#[inline]
pub fn sort<T, O: OrdStrategy<T>>(slice: &mut [T]) using ord: &O {
    sort_with(slice, ord);
}

/// Returns `true` iff `slice` is sorted under the lexically active `ord` strategy.
#[inline]
pub fn is_sorted<T, O: OrdStrategy<T>>(slice: &[T]) -> bool using ord: &O {
    is_sorted_with(slice, ord)
}

/// Binary-searches `slice` under the lexically active `ord` strategy.
#[inline]
pub fn binary_search<T, O: OrdStrategy<T>>(slice: &[T], target: &T) -> Result<usize, usize>
using ord: &O
{
    binary_search_with(slice, target, ord)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scoped_using_ord_canonical_default_and_explicit_with_overrides() {
        // 1. Canonical default fallback (no `with` block -> `NaturalOrd`).
        let mut names = ["beta", "Alpha", "gamma", "delta"];
        sort(&mut names);
        assert_eq!(names, ["Alpha", "beta", "delta", "gamma"]);
        assert!(is_sorted(&names));

        // 2. Explicit `with ord = AsciiCaseInsensitiveOrd { ... }` on foreign `&str`.
        let mut ci_names = ["charlie", "Bravo", "alpha"];
        with ord = AsciiCaseInsensitiveOrd {
            sort(&mut ci_names);
            assert!(is_sorted(&ci_names));
            assert_eq!(binary_search(&ci_names, &"BRAVO"), Ok(1));
        }
        assert_eq!(ci_names, ["alpha", "Bravo", "charlie"]);

        // 3. Explicit `with ord = ReverseOrd { ... }` — zero `Reverse<T>` wrapper newtypes.
        let mut nums = [10u32, 30, 20, 40];
        with ord = ReverseOrd {
            sort(&mut nums);
            assert!(is_sorted(&nums));
        }
        assert_eq!(nums, [40, 30, 20, 10]);

        // 4. Stateful runtime comparator `with ord = WeightedOrd::new(&weights) { ... }`.
        let weights = [100, 5, 42, 5];
        let mut ids = [0usize, 1, 2, 3];
        with ord = WeightedOrd::new(&weights) {
            sort(&mut ids);
            assert!(is_sorted(&ids));
            assert_eq!(binary_search(&ids, &2), Ok(2));
        }
        assert_eq!(ids, [1, 3, 2, 0]);
    }
}
