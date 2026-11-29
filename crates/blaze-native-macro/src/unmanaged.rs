//! Allocator-free branded [`UnmanagedVec`] helpers for panic-safe [`DropWith`] teardown,
//! bounded slice cloning, and deterministic sorted tables (zero stored allocators, zero unsafe,
//! zero unchecked indexing, zero recursion).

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
