//! Allocator-free branded [`UnmanagedVec`] helpers for panic-safe [`DropWith`] teardown,
//! bounded slice cloning, and deterministic sorted tables (zero stored allocators, zero unsafe,
//! zero unchecked indexing, zero recursion).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::{AllocFailure, BrandedAlloc, DropWith, Refused, UnmanagedVec};

/// Panic-safe contextual teardown for an [`UnmanagedVec`] whose elements themselves own
/// unmanaged allocations implementing [`DropWith`].
#[blaze::consumes]
pub(crate) fn drop_vec_with<'a, 'id, T, A: Allocator>(
    vec: UnmanagedVec<'id, T>,
    alloc: &'a BrandedAlloc<'id, A>,
) where
    T: DropWith<&'a BrandedAlloc<'id, A>>,
{
    vec.free_elements_with(alloc);
}

/// Pushes a linear element onto `vec`, automatically tearing down the element on allocation
/// refusal so no backing memory leaks on error paths.
pub(crate) fn try_push_linear<'a, 'id, T, A: Allocator>(
    #[blaze::consumes] vec: &mut UnmanagedVec<'id, T>,
    #[blaze::consumes] value: T,
    alloc: &'a BrandedAlloc<'id, A>,
) -> Result<(), AllocFailure>
where
    T: DropWith<&'a BrandedAlloc<'id, A>>,
{
    match vec.try_push(alloc, value) {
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
    let mut out = UnmanagedVec::try_with_capacity_in(alloc, slice.len())?;
    if let Err(err) = out.try_extend_from_slice(alloc, slice) {
        out.free(alloc);
        return Err(err);
    }
    Ok(out)
}

/// Removes the element at `index` while preserving the relative order of remaining elements.
pub(crate) fn remove_shift<'id, T>(
    #[blaze::consumes] vec: &mut UnmanagedVec<'id, T>,
    index: usize,
) -> Option<T> {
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
    #[blaze::consumes] vec: &mut UnmanagedVec<'id, T>,
    index: usize,
    #[blaze::consumes] value: T,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), Refused<T>> {
    vec.try_push(alloc, value)?;
    if let Some(tail) = vec.as_mut_slice().get_mut(index..) {
        tail.rotate_right(1);
    }
    Ok(())
}

/// Sorts `vec` in place with `compare` without dropping any element (preserves linear elements).
pub(crate) fn sort_unstable_by_linear<'id, T, F>(
    #[blaze::consumes] vec: &mut UnmanagedVec<'id, T>,
    compare: F,
) where
    F: FnMut(&T, &T) -> Ordering,
{
    vec.as_mut_slice().sort_unstable_by(compare);
}

/// Swaps elements at indices `a` and `b` in place without dropping either (preserves linear
/// elements).
#[inline]
pub(crate) fn swap_at<'id, T>(
    #[blaze::consumes] vec: &mut UnmanagedVec<'id, T>,
    a: usize,
    b: usize,
) {
    if a != b && a < vec.len() && b < vec.len() {
        vec.as_mut_slice().swap(a, b);
    }
}

/// Constant-time equality comparison for two 32-byte digests.
#[inline]
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    let mut idx = 0usize;
    while idx < 32 {
        if let (Some(&x), Some(&y)) = (a.get(idx), b.get(idx)) {
            diff |= x ^ y;
        }
        idx += 1;
    }
    diff == 0
}
