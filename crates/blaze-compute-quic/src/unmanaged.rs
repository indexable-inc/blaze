//! Allocator-free branded [`UnmanagedVec`] helpers for panic-safe [`DropWith`] teardown and
//! deterministic sorted tables (zero stored allocators, zero unsafe, zero unchecked indexing).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::mem::DropGuard;

use blaze_own::{AllocFailure, BrandedAlloc, DropWith, Refused, UnmanagedVec};

/// Panic-safe contextual teardown for an [`UnmanagedVec`] whose elements themselves own
/// unmanaged allocations implementing [`DropWith`].
pub(crate) fn drop_vec_with<'a, 'id, T, A: Allocator>(
    vec: UnmanagedVec<'id, T>,
    alloc: &'a BrandedAlloc<'id, A>,
) where
    T: DropWith<&'a BrandedAlloc<'id, A>>,
{
    let mut guard = DropGuard::new(vec, |mut v| {
        while let Some(elem) = v.pop() {
            elem.drop_with(alloc);
        }
        v.free(alloc);
    });
    while let Some(elem) = guard.pop() {
        elem.drop_with(alloc);
    }
}

/// Pushes a linear element onto `vec`, automatically tearing down the element on allocation
/// refusal so no backing memory leaks on error paths.
pub(crate) fn try_push_linear<'a, 'id, T, A: Allocator>(
    vec: &mut UnmanagedVec<'id, T>,
    value: T,
    alloc: &'a BrandedAlloc<'id, A>,
) -> Result<(), AllocFailure>
where
    T: DropWith<&'a BrandedAlloc<'id, A>>,
{
    match vec.try_push(value, alloc) {
        Ok(()) => Ok(()),
        Err(refused) => {
            refused.value.drop_with(alloc);
            Err(refused.why)
        }
    }
}

/// Copies a `Copy` slice into a fresh [`UnmanagedVec`], freeing partial storage on OOM.
pub(crate) fn try_clone_slice<'id, T: Copy, A: Allocator>(
    slice: &[T],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, T>, AllocFailure> {
    let mut out = UnmanagedVec::try_with_capacity_in(slice.len(), alloc)?;
    if let Err(err) = out.try_extend_from_slice(slice, alloc) {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

/// Removes the element at `index` while preserving the relative order of remaining elements.
pub(crate) fn remove_shift<'id, T>(vec: &mut UnmanagedVec<'id, T>, index: usize) -> Option<T> {
    if index >= vec.len() {
        return None;
    }
    if let Some(tail) = vec.as_mut_slice().get_mut(index..) {
        tail.rotate_left(1);
    }
    vec.pop()
}

/// Inserts `value` at `index` while preserving the relative order of subsequent elements.
pub(crate) fn insert_shift<'id, T, A: Allocator>(
    vec: &mut UnmanagedVec<'id, T>,
    index: usize,
    value: T,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), Refused<T>> {
    vec.try_push(value, alloc)?;
    if let Some(tail) = vec.as_mut_slice().get_mut(index..) {
        tail.rotate_right(1);
    }
    Ok(())
}

/// Compacts a vector of `Copy` elements in place, keeping elements for which `keep` returns `true`.
pub(crate) fn retain_copy<'id, T: Copy>(
    vec: &mut UnmanagedVec<'id, T>,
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

/// Inserts `value` into a strictly sorted [`UnmanagedVec`] set.
/// Returns `Ok(true)` if newly inserted, `Ok(false)` if already present.
pub(crate) fn sorted_set_try_insert<'id, T: Ord, A: Allocator>(
    set: &mut UnmanagedVec<'id, T>,
    value: T,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<bool, AllocFailure> {
    match set.as_slice().binary_search(&value) {
        Ok(_) => Ok(false),
        Err(at) => insert_shift(set, at, value, alloc)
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

/// Mutably looks up `key` in a strictly sorted `(K, V)` slice.
#[cfg(test)]
#[inline]
pub(crate) fn sorted_map_get_mut<'a, K: Ord, V>(
    map: &'a mut [(K, V)],
    key: &K,
) -> Option<&'a mut V> {
    let at = map.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    map.get_mut(at).map(|(_, v)| v)
}

/// Inserts or replaces `(key, value)` in a strictly sorted `(K, V)` [`UnmanagedVec`].
pub(crate) fn sorted_map_try_insert<'id, K: Ord, V, A: Allocator>(
    map: &mut UnmanagedVec<'id, (K, V)>,
    key: K,
    value: V,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Option<V>, Refused<(K, V)>> {
    match map.as_slice().binary_search_by(|(k, _)| k.cmp(&key)) {
        Ok(at) => match map.as_mut_slice().get_mut(at) {
            Some((_, existing)) => Ok(Some(core::mem::replace(existing, value))),
            None => insert_shift(map, at, (key, value), alloc).map(|()| None),
        },
        Err(at) => insert_shift(map, at, (key, value), alloc).map(|()| None),
    }
}

/// Removes `key` from a strictly sorted `(K, V)` [`UnmanagedVec`].
pub(crate) fn sorted_map_remove<'id, K: Ord, V>(
    map: &mut UnmanagedVec<'id, (K, V)>,
    key: &K,
) -> Option<V> {
    let at = map.as_slice().binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    remove_shift(map, at).map(|(_, v)| v)
}
