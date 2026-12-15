//! Capability-backed vector helpers for panic-safe [`DropWith`] teardown and
//! deterministic sorted tables (zero stored allocators, zero unsafe, zero unchecked indexing).

#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Refused, replace_linear};

/// Pushes a linear element onto `vec`, automatically tearing down the element on allocation
/// refusal so no backing memory leaks on error paths.
pub(crate) fn try_push_linear<T: for<'a> DropWith<Alloc<'a>>>(
    #[blaze::consumes] vec: &mut Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    // Keep ownership through the only operation that can allocate or unwind.
    let value = LinearGuard::new(value, |v| v.drop_with(alloc));
    vec.try_reserve(1)?;
    vec.push(LinearGuard::dismiss(value));
    Ok(())
}

/// Removes the element at `index` while preserving the relative order of remaining elements.
pub(crate) fn remove_shift<T>(
    #[blaze::consumes] vec: &mut Vec<T>,
    index: usize,
) -> Option<T> {
    if index >= vec.len() {
        return None;
    }
    Some(vec.remove_shift(index))
}

/// Compacts a vector of `Copy` elements in place, keeping elements for which `keep` returns `true`.
pub(crate) fn retain_copy<T: Copy>(
    vec: &mut Vec<T>,
    mut keep: impl FnMut(&T) -> bool,
) {
    let len = vec.len();
    let mut read = 0usize;
    let mut write = 0usize;
    while read < len {
        let item = match vec.as_slice().get(read) {
            Some(&v) => v,
            None => break,
        };
        if keep(&item) {
            if write != read {
                if let Some(slot) = vec.as_mut_slice().get_mut(write) {
                    *slot = item;
                }
            }
            write += 1;
        }
        read += 1;
    }
    vec.truncate(write);
}

/// Membership test on a strictly sorted slice.
#[inline]
pub(crate) fn sorted_set_contains<T: Ord>(set: &[T], value: &T) -> bool {
    set.binary_search(value).is_ok()
}

/// Inserts `value` into a strictly sorted [`Vec`] set.
/// Returns `Ok(true)` if newly inserted, `Ok(false)` if already present.
pub(crate) fn sorted_set_try_insert<T: Ord + Copy>(
    set: &mut Vec<T>,
    value: T,
) -> Result<bool, AllocFailure> using alloc: Alloc<'_> {
    match set.as_slice().binary_search(&value) {
        Ok(_) => Ok(false),
        Err(at) => set.try_insert_shift(at, value)
            .map(|()| true)
            .map_err(|refused| refused.why),
    }
}

/// Looks up `key` in a strictly sorted `(K, V)` slice.
#[inline]
pub(crate) fn sorted_map_get<'a, K: Ord, V>(map: &'a [(K, V)], key: &K) -> Option<&'a V> {
    let at = map.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    map.get(at).map(|(_, v)| v)
}

/// Inserts or replaces `(key, value)` in a strictly sorted `(K, V)` [`Vec`].
pub(crate) fn sorted_map_try_insert<K: Ord + Copy, V>(
    #[blaze::consumes] map: &mut Vec<(K, V)>,
    key: K,
    #[blaze::consumes] value: V,
) -> Result<Option<V>, Refused<(K, V)>> using alloc: Alloc<'_> {
    let at = match map.as_slice().binary_search_by(|(k, _)| k.cmp(&key)) {
        Ok(at) => match map.get_mut_at(at) {
            Some((_, existing)) => return Ok(Some(replace_linear(existing, value))),
            None => at,
        },
        Err(at) => at,
    };
    map.try_insert_shift(at, (key, value))?;
    Ok(None)
}

/// Removes `key` from a strictly sorted `(K, V)` [`Vec`].
pub(crate) fn sorted_map_remove<K: Ord + Copy, V>(
    #[blaze::consumes] map: &mut Vec<(K, V)>,
    key: &K,
) -> Option<V> {
    let at = map.as_slice().binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    let (_, value) = map.remove_shift(at);
    Some(value)
}
