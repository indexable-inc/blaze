//! Deterministic traversal of a hash map.
#![forbid(unsafe_code)]

use core::alloc::Allocator;

use blaze_own::{AllocFailure, Vec};

use blaze_hash::Map;

/// Borrow entries in ascending key order, independent of insertion order and hasher.
/// Uses one scratch slot per entry and never clones keys or values.
pub fn sorted_entries<K: Ord, V, S, A: Allocator, B: Allocator>(
    map: &Map<K, V, S, A>,
    scratch: B,
) -> Result<Vec<(&K, &V), B>, AllocFailure> {
    let mut entries = Vec::try_with_capacity_in(map.len(), scratch)?;
    for entry in map {
        entries.push(entry);
    }
    entries.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(b.0));
    Ok(entries)
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_hash::{FixedState, MapOpts};

    #[test]
    fn entries_have_the_same_key_order_after_different_insertions() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut left = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let mut right = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) });
        assert!(sorted_entries(&left, alloc).expect("empty map").is_empty());
        for key in [3u32, 1, 2] {
            assert_eq!(left.insert(key, 10 - key), None);
        }
        for key in [2u32, 3, 1] {
            assert_eq!(right.insert(key, 10 - key), None);
        }
        let a = sorted_entries(&left, alloc).expect("scratch for three entries");
        let b = sorted_entries(&right, alloc).expect("scratch for three entries");
        assert_eq!(a.as_slice(), &[(&1, &9), (&2, &8), (&3, &7)]);
        assert_eq!(a.as_slice(), b.as_slice());
    }
}
