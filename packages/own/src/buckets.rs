//! Fixed-count buckets share one final allocation in [`Buckets`].
//! Count first with [`BucketCounts`] and scatter with [`BucketWriter`], or
//! buffer a single pass in arena scratch with [`BucketBuilder`].

use core::{alloc::Allocator, iter::FusedIterator, marker::PhantomData, ops::Range};

use crate::{
    Alloc, Brand, BrandedBump, DropWith, Erased, Int, LinearGuard,
    cap::{BucketWriter, Buckets, CompactVec},
    error::{AllocFailure, fail_in},
    vec::{Refused, out_of_bounds},
};

const BUCKETS_WHAT: &str = "Buckets items (bucket ends are u32: at most u32::MAX total items)";

#[inline]
pub(crate) fn bucket_range(ends: &[u32], k: usize) -> Option<Range<usize>> {
    let end = ends.get(k)?.widen_to::<usize>();
    let start = ends.get(..k)?.last().copied().unwrap_or(0).widen_to::<usize>();
    Some(start..end)
}

/// Exact-size double-ended iterator over all `K` slices, including empty buckets.
pub struct BucketsIter<'a, T, const K: usize>(crate::lists::Iter<'a, T>);

impl<T, const K: usize> Buckets<T, K> {
    /// Like [`Self::iter`], retaining the number of buckets in the iterator type.
    #[inline]
    pub fn iter_buckets(&self) -> BucketsIter<'_, T, K> {
        BucketsIter(self.iter())
    }
}

impl<'a, T, const K: usize> Iterator for BucketsIter<'a, T, K> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<T, const K: usize> DoubleEndedIterator for BucketsIter<'_, T, K> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back()
    }
}

impl<T, const K: usize> ExactSizeIterator for BucketsIter<'_, T, K> {}
impl<T, const K: usize> FusedIterator for BucketsIter<'_, T, K> {}

/// Zero-allocation per-bucket counter. Pass the result to [`BucketWriter::try_begin`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BucketCounts<const K: usize> {
    counts: [u32; K],
}

impl<const K: usize> BucketCounts<K> {
    /// Creates all-zero counts for `K` buckets.
    #[inline]
    pub const fn new() -> Self {
        Self { counts: [0; K] }
    }

    /// Creates counts directly from an array `[u32; K]`.
    #[inline]
    pub const fn from_array(counts: [u32; K]) -> Self {
        Self { counts }
    }

    /// Increments bucket `bucket`'s count by 1, returning `CapacityOverflow` on `u32` overflow.
    ///
    /// # Panics
    ///
    /// Panics if `bucket >= K`.
    #[track_caller]
    #[inline]
    pub fn try_inc(&mut self, bucket: usize) -> Result<(), AllocFailure> {
        self.try_add(bucket, 1)
    }

    /// Increments bucket `bucket`'s count by 1.
    ///
    /// # Panics
    ///
    /// Panics if `bucket >= K` or on `u32` overflow.
    #[track_caller]
    #[inline]
    pub fn inc(&mut self, bucket: usize) {
        self.add(bucket, 1);
    }

    /// Adds `n` to bucket `bucket`'s count, returning `CapacityOverflow` on `u32` overflow.
    ///
    /// # Panics
    ///
    /// Panics if `bucket >= K`.
    #[track_caller]
    #[inline]
    pub fn try_add(&mut self, bucket: usize, n: u32) -> Result<(), AllocFailure> {
        let Some(count) = self.counts.get_mut(bucket) else {
            out_of_bounds("BucketCounts::add", bucket, K);
        };
        let Some(next) = count.checked_add(n) else {
            return Err(AllocFailure::CapacityOverflow {
                what: BUCKETS_WHAT,
                len: count.widen_to::<usize>(),
                additional: n.widen_to::<usize>(),
            });
        };
        *count = next;
        Ok(())
    }

    /// Adds `n` to bucket `bucket`'s count.
    ///
    /// # Panics
    ///
    /// Panics if `bucket >= K` or on `u32` overflow.
    #[track_caller]
    #[inline]
    pub fn add(&mut self, bucket: usize, n: u32) {
        if let Err(failure) = self.try_add(bucket, n) {
            crate::error::fail(failure);
        }
    }

    /// Count recorded for bucket `bucket`.
    #[track_caller]
    #[inline]
    pub fn count(&self, bucket: usize) -> u32 {
        self.counts.get(bucket).copied().unwrap_or_else(|| out_of_bounds("BucketCounts::count", bucket, K))
    }

    /// Raw counts array.
    #[inline]
    pub const fn counts(&self) -> &[u32; K] {
        &self.counts
    }

    /// Sum of all bucket counts. Panics if the total exceeds `usize::MAX`.
    #[inline]
    pub fn total(&self) -> usize {
        let mut sum = 0usize;
        for &count in &self.counts {
            let c = count.widen_to::<usize>();
            sum = sum.checked_add(c).unwrap_or_else(|| crate::error::fail(
                AllocFailure::CapacityOverflow { what: "BucketCounts::total", len: sum, additional: c }
            ));
        }
        sum
    }
}

impl<const K: usize> Default for BucketCounts<K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Stages tagged values in a bump arena, then scatters them into [`Buckets`]
/// in insertion order. The final allocation can outlive the scratch arena.
pub struct BucketBuilder<'a, T, const K: usize> {
    tagged: CompactVec<(u32, T)>,
    counts: BucketCounts<K>,
    _brand: PhantomData<Brand<'a>>,
}

impl<'a, T, const K: usize> BucketBuilder<'a, T, K> {
    /// Creates an empty builder with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { tagged: CompactVec::new(), counts: BucketCounts::new(), _brand: PhantomData }
    }

    /// Creates an empty builder pre-sized for `capacity` tagged items in `arena`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        let scratch = Erased::new(arena.inner());
        let tagged = with alloc = scratch.handle() { CompactVec::try_with_capacity(capacity) }?;
        Ok(Self { tagged, counts: BucketCounts::new(), _brand: PhantomData })
    }

    /// [`BucketBuilder::try_with_capacity_in`], panicking with [`AllocFailure`], naming the arena.
    #[track_caller]
    #[inline]
    pub fn with_capacity_in<A: Allocator>(arena: &BrandedBump<'a, A>, capacity: usize) -> Self {
        match Self::try_with_capacity_in(arena, capacity) {
            Ok(b) => b,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    /// Total items pushed across all buckets so far.
    #[inline]
    pub fn len(&self) -> usize {
        self.tagged.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tagged.is_empty()
    }

    /// Per-bucket counts accumulated so far.
    #[inline]
    pub const fn counts(&self) -> &BucketCounts<K> {
        &self.counts
    }

    /// Records `item` in `bucket` inside the scratch arena.
    ///
    /// # Panics
    ///
    /// Panics if `bucket >= K`.
    #[track_caller]
    #[inline]
    pub fn try_push<A: Allocator>(
        &mut self,
        arena: &BrandedBump<'a, A>,
        bucket: usize,
        item: T,
    ) -> Result<(), Refused<T>> {
        if bucket >= K {
            out_of_bounds("BucketBuilder::push", bucket, K);
        }
        if self.tagged.len() >= u32::MAX.widen_to::<usize>() {
            return Err(Refused {
                value: item,
                why: AllocFailure::CapacityOverflow {
                    what: BUCKETS_WHAT,
                    len: self.tagged.len(),
                    additional: 1,
                },
            });
        }
        let Ok(tag) = u32::try_from(bucket) else {
            return Err(Refused {
                value: item,
                why: AllocFailure::CapacityOverflow { what: "BucketBuilder bucket index", len: 0, additional: bucket },
            });
        };
        // SAFETY: only BrandedBump borrows for 'a supply the private tagged buffer.
        // The invariant marker ties the builder to those borrows even across arena
        // switches. Drop destroys the elements and leaves the blocks to their arenas.
        if let Err(refused) = unsafe { self.tagged.try_push_in_bump(arena, (tag, item)) } {
            return Err(Refused { value: refused.value.1, why: refused.why });
        }
        self.counts.inc(bucket);
        Ok(())
    }

    /// [`BucketBuilder::try_push`], panicking with [`AllocFailure`], naming the arena.
    #[track_caller]
    #[inline]
    pub fn push<A: Allocator>(&mut self, arena: &BrandedBump<'a, A>, bucket: usize, item: T) {
        if let Err(refused) = self.try_push(arena, bucket, item) {
            fail_in(refused.why, arena.inner());
        }
    }

    /// Allocates the final slab once. On failure, dropping the builder drops
    /// all staged values and leaves the scratch block to its arena.
    pub fn try_finish(mut self) -> Result<Buckets<T, K>, AllocFailure> using alloc: Alloc<'_> {
        let writer = BucketWriter::try_begin(self.counts)?;
        let mut guard = LinearGuard::new(writer, |writer| writer.drop_with(alloc));
        // Pop transfers ownership without cloning. Reverse once for FIFO order.
        self.tagged.as_mut_slice().reverse();
        while let Some((bucket, item)) = self.tagged.pop() {
            guard.push(bucket.widen_to::<usize>(), item);
        }
        Ok(LinearGuard::dismiss(guard).finish())
    }

    /// [`Self::try_finish`], panicking with the allocation failure on error.
    #[track_caller]
    pub fn finish(self) -> Buckets<T, K> using alloc: Alloc<'_> {
        match self.try_finish() {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, &alloc),
        }
    }
}

impl<T, const K: usize> Drop for BucketBuilder<'_, T, K> {
    #[blaze::consumes]
    fn drop(&mut self) {
        crate::replace_linear(&mut self.tagged, CompactVec::new()).drop_in_bump();
    }
}

impl<T, const K: usize> Default for BucketBuilder<'_, T, K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    use core::mem::size_of;

    assert!(size_of::<Buckets<u64, 4>>() == 32);
    assert!(size_of::<Option<Buckets<u64, 4>>>() == 32);
    assert!(size_of::<Buckets<u64, 7>>() == 48);
    assert!(size_of::<Option<Buckets<u64, 7>>>() == 48);
};

#[cfg(test)]
#[test]
fn builder_grows_across_scratch_arenas() {
    use crate::{Arena, Inline, testing::CountingBump};

    let a = Inline::<1024>::new();
    let b = Inline::<1024>::new();
    let first = Erased::new(CountingBump::new(&a));
    let second = Erased::new(CountingBump::new(&b));
    let left = Arena::of_frame(&first);
    let right = Arena::of_frame(&second);
    let mut builder = BucketBuilder::<u32, 2>::with_capacity_in(&left, 1);
    builder.push(&left, 1, 10);
    builder.push(&right, 0, 20);
    builder.push(&left, 1, 30);
    let buckets = with alloc = right.alloc() { builder.finish() };
    assert_eq!(buckets.as_slice(), &[20, 10, 30]);
    buckets.drop_with(right);
    for arena in [first.inner(), second.inner()] {
        assert_eq!((arena.frees(), arena.grows(), arena.shrinks()), (0, 0, 0));
    }
}
