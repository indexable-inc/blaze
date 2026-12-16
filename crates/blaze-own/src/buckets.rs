//! Single-allocation fixed-`K` disjoint same-type buckets: [`UnmanagedBuckets<'id, T, K>`]
//! (heap/linear with [`DropWith`]) and [`FrameBuckets<'a, T, K>`] (bump/frame arena).
//!
//! Eliminates structs carrying several separate vector fields of
//! the same element type (such as diff partitions `added`/`removed`/`modified`/...) by packing
//! all `K` buckets end to end into **one** backing buffer alongside an inline `ends: [u32; K]`
//! offset table so `bucket(k) -> &[T]` is O(1) zero-copy!
//!
//! Two ergonomic single-final-allocation construction paths:
//! 1. **Two-pass zero-scratch [`BucketCounts<K>`]**: count per bucket, call
//!    [`BucketCounts::begin_unmanaged`] / [`BucketCounts::begin_frame`], push items directly into
//!    their final contiguous slots, then [`UnmanagedBucketWriter::finish`] /
//!    [`FrameBucketWriter::finish`] (**1 allocation, 0 scratch**).
//! 2. **One-pass arena-scratch [`BucketBuilder<'a, T, K>`]**: push `(bucket, item)` into a bump
//!    arena scratch buffer (validating `bucket < K` and accumulating counts on the fly), then call
//!    [`BucketBuilder::finish_unmanaged`] / [`BucketBuilder::finish_frame`] to scatter all `N`
//!    items in O(N) into **1 exact-size final allocation**, preserving per-bucket insertion order.

#[cfg(target_pointer_width = "64")]
use core::mem::size_of;
use core::{
    alloc::Allocator,
    fmt,
    iter::FusedIterator,
    mem::{DropGuard, MaybeUninit},
    ops::Range,
    ptr,
};

use crate::{
    brand::{BrandedAlloc, BrandedBump, DropWith},
    error::{AllocFailure, fail_in},
    indexed_vec::{FrameVecIdx, UnmanagedVecIdx},
    vec::{Refused, out_of_bounds},
};

const BUCKETS_WHAT: &str = "Buckets items (bucket ends are u32: at most u32::MAX total items)";

/// Computes `(starts, ends, total)` prefix sums from per-bucket counts, failing cleanly on `u32`
/// overflow.
fn prefix_sums<const K: usize>(counts: &[u32; K]) -> Result<([u32; K], [u32; K], usize), AllocFailure> {
    let mut starts = [0u32; K];
    let mut ends = [0u32; K];
    let mut sum = 0u32;
    let mut k = 0;
    while k < K {
        starts[k] = sum;
        let Some(next) = sum.checked_add(counts[k]) else {
            return Err(AllocFailure::CapacityOverflow {
                what: BUCKETS_WHAT,
                len: sum as usize,
                additional: counts[k] as usize,
            });
        };
        ends[k] = next;
        sum = next;
        k += 1;
    }
    Ok((starts, ends, sum as usize))
}

#[inline]
fn bucket_range<const K: usize>(ends: &[u32; K], k: usize) -> Range<usize> {
    let start = if k == 0 { 0 } else { ends[k - 1] as usize };
    let end = ends[k] as usize;
    start..end
}

/// Drops initialized slots `[starts[k]..write_at[k])` for every bucket `k` inside `slots`.
///
/// # Safety
///
/// The ranges `starts[k]..write_at[k]` for `k < K` must be disjoint, in bounds and
/// filled with initialized `T`s. Ownership of those values passes to this function.
unsafe fn drop_partial_buckets<T, const K: usize>(
    slots: &mut [MaybeUninit<T>],
    starts: &[u32; K],
    write_at: &mut [u32; K],
) {
    let drop_bucket = |k: usize| {
        let start = starts[k] as usize;
        let written = write_at[k] as usize;
        write_at[k] = starts[k];
        let initialized = &mut slots[start..written];
        // SAFETY: exactly this prefix holds live, exclusively owned Ts. Slice
        // drop also visits the rest of the prefix if a destructor unwinds.
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
                initialized.as_mut_ptr().cast::<T>(),
                initialized.len(),
            ));
        }
    };
    // Advancing first leaves only the later buckets for the unwind guard.
    let mut pending = DropGuard::new((0..K, drop_bucket), |(rest, drop_bucket)| rest.for_each(drop_bucket));
    while let Some(k) = pending.0.next() {
        (pending.1)(k);
    }
}

/// Exact-size double-ended iterator over the `K` bucket slices of an [`UnmanagedBuckets`] or
/// [`FrameBuckets`].
pub struct BucketsIter<'a, T, const K: usize> {
    items: &'a [T],
    ends: &'a [u32; K],
    front: usize,
    back: usize,
}

impl<'a, T, const K: usize> Iterator for BucketsIter<'a, T, K> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.front >= self.back {
            return None;
        }
        let k = self.front;
        self.front += 1;
        Some(&self.items[bucket_range(self.ends, k)])
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back - self.front;
        (rem, Some(rem))
    }
}

impl<'a, T, const K: usize> DoubleEndedIterator for BucketsIter<'a, T, K> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        Some(&self.items[bucket_range(self.ends, self.back)])
    }
}

impl<T, const K: usize> ExactSizeIterator for BucketsIter<'_, T, K> {}
impl<T, const K: usize> FusedIterator for BucketsIter<'_, T, K> {}

// ---------------------------------------------------------------------------------------------
// Two-pass counting builder (`BucketCounts<K>` -> `UnmanagedBucketWriter` / `FrameBucketWriter`).

/// Zero-allocation per-bucket counter for two-pass single-allocation scatter into
/// [`UnmanagedBuckets<'id, T, K>`] or [`FrameBuckets<'a, T, K>`].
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
        if bucket >= K {
            out_of_bounds("BucketCounts::add", bucket, K);
        }
        let Some(next) = self.counts[bucket].checked_add(n) else {
            return Err(AllocFailure::CapacityOverflow {
                what: BUCKETS_WHAT,
                len: self.counts[bucket] as usize,
                additional: n as usize,
            });
        };
        self.counts[bucket] = next;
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
        if bucket >= K {
            out_of_bounds("BucketCounts::add", bucket, K);
        }
        self.counts[bucket] = self.counts[bucket]
            .checked_add(n)
            .expect("BucketCounts::add: bucket count overflowed u32");
    }

    /// Count recorded for bucket `bucket`.
    #[track_caller]
    #[inline]
    pub fn count(&self, bucket: usize) -> u32 {
        if bucket >= K {
            out_of_bounds("BucketCounts::count", bucket, K);
        }
        self.counts[bucket]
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
        for &c in &self.counts {
            sum = sum.checked_add(c as usize).expect("BucketCounts::total overflowed usize");
        }
        sum
    }

    /// Allocates **1** exact-size backing slab in `alloc` and returns an
    /// [`UnmanagedBucketWriter`] ready for O(1) per-bucket scatter writes.
    pub fn try_begin_unmanaged<'id, T, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedBucketWriter<'id, T, K>, AllocFailure> {
        let (starts, ends, total) = prefix_sums(&self.counts)?;
        let mut slots = UnmanagedVecIdx::<MaybeUninit<T>, u32>::try_with_capacity_in(alloc, total)?;
        // SAFETY: `try_with_capacity_in(alloc, total)` ensured `capacity >= total` and
        // `MaybeUninit<T>` requires no initialization.
        unsafe { slots.set_len_uninit(total) };
        Ok(UnmanagedBucketWriter { slots, starts, write_at: starts, ends })
    }

    /// [`BucketCounts::try_begin_unmanaged`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    pub fn begin_unmanaged<'id, T, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedBucketWriter<'id, T, K> {
        match self.try_begin_unmanaged(alloc) {
            Ok(writer) => writer,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Allocates **1** exact-size backing slab in `arena` and returns a [`FrameBucketWriter`]
    /// ready for O(1) per-bucket scatter writes.
    pub fn try_begin_frame<'a, T, A: Allocator>(
        &self,
        arena: &BrandedBump<'a, A>,
    ) -> Result<FrameBucketWriter<'a, T, K>, AllocFailure> {
        let (starts, ends, total) = prefix_sums(&self.counts)?;
        let mut slots = FrameVecIdx::<MaybeUninit<T>, u32>::try_with_capacity_in(arena, total)?;
        // SAFETY: `try_with_capacity_in(arena, total)` ensured `capacity >= total` and
        // `MaybeUninit<T>` requires no initialization.
        unsafe { slots.set_len_uninit(total) };
        Ok(FrameBucketWriter { slots, starts, write_at: starts, ends })
    }

    /// [`BucketCounts::try_begin_frame`], panicking with [`AllocFailure`], naming the arena.
    #[track_caller]
    pub fn begin_frame<'a, T, A: Allocator>(
        &self,
        arena: &BrandedBump<'a, A>,
    ) -> FrameBucketWriter<'a, T, K> {
        match self.try_begin_frame(arena) {
            Ok(writer) => writer,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }
}

impl<const K: usize> Default for BucketCounts<K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Linear single-allocation scatter writer producing [`UnmanagedBuckets<'id, T, K>`].
///
/// Every slot written by [`push`](Self::push) lands directly in its final contiguous bucket slice.
/// Consume via [`try_finish`](Self::try_finish), [`finish`](Self::finish), or [`abort`](Self::abort)
/// / [`DropWith`].
#[blaze::linear]
pub struct UnmanagedBucketWriter<'id, T, const K: usize> {
    slots: UnmanagedVecIdx<'id, MaybeUninit<T>, u32>,
    starts: [u32; K],
    write_at: [u32; K],
    ends: [u32; K],
}

// Only the unmanaged writer consumes linear arguments. Both advance the cursor after writing.
macro_rules! bucket_writer_methods {
    ($operation:literal, $($attr:tt)*) => {
        /// Writes `item` into the next free slot of `bucket` in O(1).
        ///
        /// # Panics
        ///
        /// Panics if `bucket >= K` or `bucket` has already received its promised count.
        #[track_caller]
        #[inline]
        pub fn push($($attr)* &mut self, bucket: usize, $($attr)* item: T) {
            if bucket >= K {
                out_of_bounds($operation, bucket, K);
            }
            let pos = self.write_at[bucket];
            assert!(
                pos < self.ends[bucket],
                "{}: bucket {} exceeded promised count {}",
                $operation,
                bucket,
                self.ends[bucket] - self.starts[bucket]
            );
            self.slots[pos as usize].write(item);
            self.write_at[bucket] = pos + 1;
        }

        /// Returns `true` iff every bucket has received its exact promised count.
        #[inline]
        pub fn is_complete(&self) -> bool {
            self.write_at == self.ends
        }
    };
}

impl<'id, T, const K: usize> UnmanagedBucketWriter<'id, T, K> {
    bucket_writer_methods!("UnmanagedBucketWriter::push", #[blaze::consumes]);

    /// Seals the writer into [`UnmanagedBuckets<'id, T, K>`] if every bucket received its exact
    /// promised count; otherwise returns `Err(self)` unchanged so the caller can keep writing or
    /// [`abort`](Self::abort) without leaking.
    #[blaze::consumes]
    pub fn try_finish(self) -> Result<UnmanagedBuckets<'id, T, K>, Self> {
        if !self.is_complete() {
            return Err(self);
        }
        let Self { slots, ends, .. } = self;
        // SAFETY: `write_at == ends` for every bucket `0..K`, and `[starts[k]..ends[k])`
        // partitions `0..slots.len()` with zero gaps, so every slot in `slots` is initialized.
        let items = unsafe { slots.assume_init() };
        Ok(UnmanagedBuckets { items, ends })
    }

    /// Seals the writer into [`UnmanagedBuckets<'id, T, K>`]. If any bucket was under-filled,
    /// cleanly drops all written items and frees the slab in `alloc` before panicking.
    #[track_caller]
    #[blaze::consumes]
    pub fn finish<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) -> UnmanagedBuckets<'id, T, K> {
        match self.try_finish() {
            Ok(buckets) => buckets,
            Err(incomplete) => {
                incomplete.abort(alloc);
                panic!("UnmanagedBucketWriter::finish: not all buckets reached their promised count");
            }
        }
    }

    /// Aborts writing, dropping every already-written item and freeing the single slab in `alloc`.
    #[blaze::consumes]
    pub fn abort<A: Allocator>(mut self, alloc: &BrandedAlloc<'id, A>) {
        let mut slots = crate::brand::LinearGuard::new(self.slots, |slots| slots.free(alloc));
        // SAFETY: each cursor advances only after writing within its bucket. The
        // prefixes are disjoint and the guard frees only MaybeUninit storage.
        unsafe { drop_partial_buckets(slots.as_mut_slice(), &self.starts, &mut self.write_at) };
    }
}

impl<'a, 'id, T, const K: usize, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedBucketWriter<'id, T, K>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.abort(cx);
    }
}

/// Arena-backed single-allocation scatter writer producing [`FrameBuckets<'a, T, K>`].
///
/// Dropping an unfinished `FrameBucketWriter` drops every already-written item without calling
/// `deallocate` on the bump arena.
pub struct FrameBucketWriter<'a, T, const K: usize> {
    slots: FrameVecIdx<'a, MaybeUninit<T>, u32>,
    starts: [u32; K],
    write_at: [u32; K],
    ends: [u32; K],
}

impl<'a, T, const K: usize> FrameBucketWriter<'a, T, K> {
    bucket_writer_methods!("FrameBucketWriter::push",);

    /// Seals the writer into [`FrameBuckets<'a, T, K>`] if every bucket received its promised
    /// count; otherwise returns `Err(self)`.
    pub fn try_finish(self) -> Result<FrameBuckets<'a, T, K>, Self> {
        if !self.is_complete() {
            return Err(self);
        }
        let this = core::mem::ManuallyDrop::new(self);
        // SAFETY: `this` is wrapped in `ManuallyDrop`, so its `Drop` will not run; `slots` and
        // `ends` are read out once and every slot in `0..slots.len()` is initialized.
        let slots = unsafe { core::ptr::read(&this.slots) };
        let ends = this.ends;
        // SAFETY: `write_at == ends` guarantees all slots `0..slots.len()` are initialized.
        let items = unsafe { slots.assume_init() };
        Ok(FrameBuckets { items, ends })
    }

    /// Seals the writer into [`FrameBuckets<'a, T, K>`], panicking (after dropping partial items)
    /// if any bucket was under-filled.
    #[track_caller]
    pub fn finish(self) -> FrameBuckets<'a, T, K> {
        match self.try_finish() {
            Ok(buckets) => buckets,
            Err(incomplete) => {
                drop(incomplete);
                panic!("FrameBucketWriter::finish: not all buckets reached their promised count");
            }
        }
    }
}

impl<T, const K: usize> Drop for FrameBucketWriter<'_, T, K> {
    fn drop(&mut self) {
        // SAFETY: each cursor advances only after writing within its bucket. The
        // prefixes are disjoint and dropping the MaybeUninit slots cannot drop T again.
        unsafe { drop_partial_buckets(self.slots.as_mut_slice(), &self.starts, &mut self.write_at) };
    }
}

// ---------------------------------------------------------------------------------------------
// One-pass arena-scratch builder (`BucketBuilder<'a, T, K>`).

/// One-pass arena-scratch builder for [`UnmanagedBuckets<'id, T, K>`] and
/// [`FrameBuckets<'b, T, K>`].
///
/// Accumulates tagged `(bucket, item)` pairs inside a temporary bump arena (`&Arena<'a>`) while
/// maintaining exact per-bucket counts, then scatters all items in O(N) into **1 exact-size final
/// allocation** (`finish_unmanaged` / `finish_frame`), preserving per-bucket insertion order.
pub struct BucketBuilder<'a, T, const K: usize> {
    tagged: FrameVecIdx<'a, (u32, T), u32>,
    counts: BucketCounts<K>,
}

impl<'a, T, const K: usize> BucketBuilder<'a, T, K> {
    /// Creates an empty builder with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self { tagged: FrameVecIdx::new(), counts: BucketCounts::new() }
    }

    /// Creates an empty builder pre-sized for `capacity` tagged items in `arena`.
    #[inline]
    pub fn try_with_capacity_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        capacity: usize,
    ) -> Result<Self, AllocFailure> {
        Ok(Self {
            tagged: FrameVecIdx::try_with_capacity_in(arena, capacity)?,
            counts: BucketCounts::new(),
        })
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
        if self.tagged.len() >= u32::MAX as usize {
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
        if let Err(refused) = self.tagged.try_push(arena, (tag, item)) {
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

    /// Scatters all buffered items into a **single** exact-size heap allocation in `alloc`,
    /// preserving per-bucket insertion order. On OOM, all buffered items are dropped cleanly with
    /// zero leaks.
    pub fn try_finish_unmanaged<'id, A: Allocator>(
        self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedBuckets<'id, T, K>, AllocFailure> {
        let mut writer = self.counts.try_begin_unmanaged::<T, A>(alloc)?;
        for (bucket, item) in self.tagged {
            writer.push(bucket as usize, item);
        }
        Ok(writer.finish(alloc))
    }

    /// [`BucketBuilder::try_finish_unmanaged`], panicking with [`AllocFailure`] on overflow/OOM.
    #[track_caller]
    pub fn finish_unmanaged<'id, A: Allocator>(
        self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedBuckets<'id, T, K> {
        match self.try_finish_unmanaged(alloc) {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Scatters all buffered items into a **single** exact-size allocation in `out_arena`,
    /// preserving per-bucket insertion order.
    pub fn try_finish_frame<'b, A: Allocator>(
        self,
        out_arena: &BrandedBump<'b, A>,
    ) -> Result<FrameBuckets<'b, T, K>, AllocFailure> {
        let mut writer = self.counts.try_begin_frame::<T, A>(out_arena)?;
        for (bucket, item) in self.tagged {
            writer.push(bucket as usize, item);
        }
        Ok(writer.finish())
    }

    /// [`BucketBuilder::try_finish_frame`], panicking with [`AllocFailure`], naming the arena.
    #[track_caller]
    pub fn finish_frame<'b, A: Allocator>(
        self,
        out_arena: &BrandedBump<'b, A>,
    ) -> FrameBuckets<'b, T, K> {
        match self.try_finish_frame(out_arena) {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, out_arena.inner()),
        }
    }
}

impl<T, const K: usize> Default for BucketBuilder<'_, T, K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------------------------
// Finished containers: `UnmanagedBuckets<'id, T, K>` and `FrameBuckets<'a, T, K>`.

/// Single-allocation, zero-stored-allocator linear container of `K` disjoint same-type buckets.
///
/// Packs all `K` buckets end to end inside one [`UnmanagedVecIdx<'id, T, u32>`] with inline `ends: [u32; K]`
/// so [`bucket(k)`](Self::bucket) is O(1) zero-copy (`size = 16 + align_up(4*K, 8)` bytes; e.g.,
/// **32 B** for `K = 4`, **48 B** for `K = 7` vs 112 B + 7 heap allocations for 7 separate vectors).
/// Consume via [`UnmanagedBuckets::free`], [`UnmanagedBuckets::free_elements_with`], or
/// [`DropWith::drop_with`] with `&BrandedAlloc<'id, A>`.
#[blaze::linear]
pub struct UnmanagedBuckets<'id, T, const K: usize> {
    items: UnmanagedVecIdx<'id, T, u32>,
    ends: [u32; K],
}

/// Single-allocation, zero-stored-allocator bump-arena container of `K` disjoint same-type buckets.
pub struct FrameBuckets<'a, T, const K: usize> {
    items: FrameVecIdx<'a, T, u32>,
    ends: [u32; K],
}

// Bucket boundaries are independent of storage. Keep allocation and teardown in the
// concrete impls and preserve the unmanaged receiver annotations on mutable views.
macro_rules! bucket_views {
    ($name:ident, $vec:ident, $lt:lifetime, $($attr:tt)*) => {
        impl<$lt, T, const K: usize> $name<$lt, T, K> {
            /// Creates empty buckets with zero allocations.
            #[inline]
            pub const fn new() -> Self {
                Self { items: $vec::new(), ends: [0; K] }
            }

            /// Number of buckets (`K`).
            #[inline]
            pub const fn num_buckets(&self) -> usize {
                K
            }

            /// Total number of items across all `K` buckets.
            #[inline]
            pub fn len(&self) -> usize {
                self.items.len()
            }

            /// Returns `true` iff all `K` buckets are empty.
            #[inline]
            pub fn is_empty(&self) -> bool {
                self.items.is_empty()
            }

            /// All items concatenated in bucket order `0..K`.
            #[inline]
            pub fn items(&self) -> &[T] {
                self.items.as_slice()
            }

            /// Mutable view of all items concatenated in bucket order `0..K`.
            #[inline]
            pub fn items_mut($($attr)* &mut self) -> &mut [T] {
                self.items.as_mut_slice()
            }

            /// Exclusive `u32` end offsets of each bucket in [`Self::items`].
            #[inline]
            pub const fn ends(&self) -> &[u32; K] {
                &self.ends
            }

            /// Zero-copy slice view of bucket `k`, or `None` if `k >= K`.
            #[inline]
            pub fn get(&self, k: usize) -> Option<&[T]> {
                if k >= K {
                    return None;
                }
                Some(&self.items[bucket_range(&self.ends, k)])
            }

            /// Mutable zero-copy slice view of bucket `k`, or `None` if `k >= K`.
            #[inline]
            pub fn get_mut($($attr)* &mut self, k: usize) -> Option<&mut [T]> {
                if k >= K {
                    return None;
                }
                let range = bucket_range(&self.ends, k);
                Some(&mut self.items[range])
            }

            /// Zero-copy O(1) slice view of bucket `k`.
            ///
            /// # Panics
            ///
            /// Panics if `k >= K`.
            #[track_caller]
            #[inline]
            pub fn bucket(&self, k: usize) -> &[T] {
                if k >= K {
                    out_of_bounds(concat!(stringify!($name), "::bucket"), k, K);
                }
                &self.items[bucket_range(&self.ends, k)]
            }

            /// Mutable zero-copy O(1) slice view of bucket `k`.
            ///
            /// # Panics
            ///
            /// Panics if `k >= K`.
            #[track_caller]
            #[inline]
            pub fn bucket_mut($($attr)* &mut self, k: usize) -> &mut [T] {
                if k >= K {
                    out_of_bounds(concat!(stringify!($name), "::bucket_mut"), k, K);
                }
                let range = bucket_range(&self.ends, k);
                &mut self.items[range]
            }

            /// Number of items in bucket `k`.
            #[track_caller]
            #[inline]
            pub fn bucket_len(&self, k: usize) -> usize {
                if k >= K {
                    out_of_bounds(concat!(stringify!($name), "::bucket_len"), k, K);
                }
                let range = bucket_range(&self.ends, k);
                range.end - range.start
            }

            /// Iterates over all `K` bucket slices in order `0..K`.
            #[inline]
            pub fn iter_buckets(&self) -> BucketsIter<'_, T, K> {
                BucketsIter { items: self.items.as_slice(), ends: &self.ends, front: 0, back: K }
            }

            /// Drops all items and zeroes all bucket ends while keeping the backing allocation.
            pub fn clear(&mut self) {
                self.ends = [0; K];
                self.items.clear();
            }
        }

        impl<T: fmt::Debug, const K: usize> fmt::Debug for $name<'_, T, K> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_list().entries(self.iter_buckets()).finish()
            }
        }

        impl<T: PartialEq, const K: usize> PartialEq<$name<'_, T, K>> for $name<'_, T, K> {
            #[inline]
            fn eq(&self, other: &$name<'_, T, K>) -> bool {
                self.ends == other.ends && self.items.as_slice() == other.items.as_slice()
            }
        }

        impl<T: Eq, const K: usize> Eq for $name<'_, T, K> {}
    };
}

bucket_views!(UnmanagedBuckets, UnmanagedVecIdx, 'id, #[blaze::consumes]);
bucket_views!(FrameBuckets, FrameVecIdx, 'a,);

impl<'id, T, const K: usize> UnmanagedBuckets<'id, T, K> {
    /// Builds `UnmanagedBuckets` in **1 allocation** from a slice of `(bucket, item)` pairs
    /// (two passes: count then scatter, preserving per-bucket order).
    ///
    /// # Panics
    ///
    /// Panics if any pair names `bucket >= K`.
    #[track_caller]
    pub fn try_from_tagged_slice_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        pairs: &[(usize, T)],
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let mut counts = BucketCounts::<K>::new();
        for &(bucket, _) in pairs {
            counts.try_inc(bucket)?;
        }
        let mut writer = counts.try_begin_unmanaged::<T, A>(alloc)?;
        // Guard `writer` so a panicking `T::clone` cleans up already-written slots and frees the slab.
        let mut guard = crate::brand::LinearGuard::new(writer, |w| w.abort(alloc));
        for (bucket, item) in pairs {
            let cloned = item.clone();
            guard.push(*bucket, cloned);
        }
        writer = crate::brand::LinearGuard::dismiss(guard);
        Ok(writer.finish(alloc))
    }

    /// [`UnmanagedBuckets::try_from_tagged_slice_in`], panicking with [`AllocFailure`] on OOM.
    #[track_caller]
    pub fn from_tagged_slice_in<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
        pairs: &[(usize, T)],
    ) -> Self
    where
        T: Clone,
    {
        match Self::try_from_tagged_slice_in(alloc, pairs) {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, alloc.alloc()),
        }
    }

    /// Tears down nested linear/unmanaged elements via `f(elem, alloc)` and zeroes all bucket
    /// ends while keeping the backing allocation.
    pub fn clear_elements_with<A: Allocator>(
        #[blaze::consumes] &mut self,
        alloc: &BrandedAlloc<'id, A>,
        f: impl FnMut(T, &BrandedAlloc<'id, A>),
    ) {
        self.ends = [0; K];
        self.items.clear_elements_with(alloc, f);
    }

    /// Consumes the buckets, dropping all elements and freeing the single backing slab in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.items.free(alloc);
    }

    /// Consumes the buckets, tearing down nested linear/unmanaged elements via
    /// [`DropWith::drop_with`] and freeing the single backing slab in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free_elements_with<'a, A: Allocator>(self, alloc: &'a BrandedAlloc<'id, A>)
    where
        T: DropWith<&'a BrandedAlloc<'id, A>>,
    {
        self.items.free_elements_with(alloc);
    }
}

impl<'a, 'id, T, const K: usize, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for UnmanagedBuckets<'id, T, K>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<'a, T, const K: usize> FrameBuckets<'a, T, K> {
    /// Builds `FrameBuckets` in **1 allocation** from a slice of `(bucket, item)` pairs.
    #[track_caller]
    pub fn try_from_tagged_slice_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        pairs: &[(usize, T)],
    ) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let mut counts = BucketCounts::<K>::new();
        for &(bucket, _) in pairs {
            counts.try_inc(bucket)?;
        }
        let mut writer = counts.try_begin_frame::<T, A>(arena)?;
        for (bucket, item) in pairs {
            writer.push(*bucket, item.clone());
        }
        Ok(writer.finish())
    }

    /// [`FrameBuckets::try_from_tagged_slice_in`], panicking with [`AllocFailure`], naming the arena.
    #[track_caller]
    pub fn from_tagged_slice_in<A: Allocator>(
        arena: &BrandedBump<'a, A>,
        pairs: &[(usize, T)],
    ) -> Self
    where
        T: Clone,
    {
        match Self::try_from_tagged_slice_in(arena, pairs) {
            Ok(buckets) => buckets,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }
}

impl<T, const K: usize> Default for FrameBuckets<'_, T, K> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<UnmanagedBuckets<'_, u64, 4>>() == 32);
    assert!(size_of::<Option<UnmanagedBuckets<'_, u64, 4>>>() == 32);
    assert!(size_of::<UnmanagedBuckets<'_, u64, 7>>() == 48);
    assert!(size_of::<Option<UnmanagedBuckets<'_, u64, 7>>>() == 48);
    assert!(size_of::<FrameBuckets<'_, u64, 4>>() == 32);
    assert!(size_of::<Option<FrameBuckets<'_, u64, 4>>>() == 32);
    assert!(size_of::<FrameBuckets<'_, u64, 7>>() == 48);
    assert!(size_of::<Option<FrameBuckets<'_, u64, 7>>>() == 48);
};
