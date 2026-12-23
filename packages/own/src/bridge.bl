//! The `std` feature exposes [`StdHeap`] and conversions for standard vectors and strings.
//! Host code can supply [`STD_HEAP`] wherever an allocator is required.

#![deny(unsafe_code)]

extern crate std;

/// Host paths for adapters to native filesystem APIs.
pub use self::std::path::{Path as StdPath, PathBuf as StdPathBuf};
use self::std::{alloc::Global, string::String as StdString, vec::Vec as StdVec};
use core::{
    alloc::{AllocError, Allocator, AllocatorClone, Layout, StaticAllocator},
    ptr::NonNull,
};

use crate::{
    Alloc, AllocFailure, DropWith, Erased, LinearGuard, Provide, SharedAlloc, String as OwnString, cap::Vec,
};

/// Zero-sized `Copy` allocator capability for ordinary `std` crates, delegating directly to
/// `std::alloc::Global`.
///
/// Pass [`STD_HEAP`] to APIs taking an allocator, or use [`StdHeap::alloc`] or
/// [`StdHeap::shared`] for an erased allocator.
///
/// Because `StdHeap` is zero-sized, `crate::Vec<T, StdHeap>` and `crate::String<StdHeap>`
/// carry zero size overhead relative to `std::vec::Vec<T>` and `std::string::String`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StdHeap;

const _: () = assert!(size_of::<StdHeap>() == 0);

/// Const instance of [`StdHeap`] for APIs that take an allocator.
pub const STD_HEAP: StdHeap = StdHeap;

/// Single static erased header for [`StdHeap`], backing [`StdHeap::alloc`] and
/// [`StdHeap::shared`] with zero allocation.
static STD_HEAP_ERASED: Erased<StdHeap> = Erased::new(StdHeap);

impl StdHeap {
    /// Returns a [`StdHeap`] handle.
    #[inline]
    #[must_use]
    pub const fn new() -> StdHeap {
        StdHeap
    }

    /// One-word erased [`Alloc`] handle for functions taking `Alloc`.
    #[inline]
    #[must_use]
    pub fn alloc(self) -> Alloc<'static> {
        STD_HEAP_ERASED.handle()
    }

    /// Thread-safe (`Send + Sync`) erased [`SharedAlloc`] handle for containers that cross
    /// thread boundaries.
    #[inline]
    #[must_use]
    pub fn shared(self) -> SharedAlloc<'static> {
        STD_HEAP_ERASED.shared()
    }
}

impl From<StdHeap> for Alloc<'static> {
    #[inline]
    fn from(heap: StdHeap) -> Alloc<'static> {
        heap.alloc()
    }
}

impl From<StdHeap> for SharedAlloc<'static> {
    #[inline]
    fn from(heap: StdHeap) -> SharedAlloc<'static> {
        heap.shared()
    }
}

impl<'a> Provide<'a, Alloc<'static>> for StdHeap {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'static> {
        self.alloc()
    }
}

impl<'a> Provide<'a, SharedAlloc<'static>> for StdHeap {
    #[inline(always)]
    fn provide(&'a self) -> SharedAlloc<'static> {
        self.shared()
    }
}

// SAFETY: Every method forwards directly to `std::alloc::Global` with the caller's arguments
// unchanged, preserving `Allocator`'s safety and validity invariants. `StdHeap` is a ZST whose
// every value refers to the one global allocator, so blocks allocated through any copy may be
// resized or deallocated through any other copy.
#[expect(
    unsafe_code,
    reason = "forwarding `core::alloc::Allocator` directly to `std::alloc::Global`, with its SAFETY"
)]
unsafe impl Allocator for StdHeap {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate_zeroed(layout)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: forwarded from `Allocator::deallocate`'s caller contract on the same global allocator.
        unsafe { Global.deallocate(ptr, layout) }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: forwarded from `Allocator::grow`'s caller contract on the same global allocator.
        unsafe { Global.grow(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: forwarded from `Allocator::grow_zeroed`'s caller contract on the same global allocator.
        unsafe { Global.grow_zeroed(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: forwarded from `Allocator::shrink`'s caller contract on the same global allocator.
        unsafe { Global.shrink(ptr, old_layout, new_layout) }
    }
}

// SAFETY: `StdHeap` is a zero-sized handle to `std::alloc::Global`; every copy names the same
// allocator, so cloning/copying/dropping never invalidates any live allocation and blocks may be
// freed through any copy.
#[expect(
    unsafe_code,
    reason = "`StdHeap` copies all name `std::alloc::Global`, with its SAFETY"
)]
unsafe impl AllocatorClone for StdHeap {}

// SAFETY: `std::alloc::Global` never reuses a live allocation until it is explicitly deallocated,
// grown, or shrunk; `StdHeap` has no `Drop`, no reset, and no safe bulk-free operation.
#[expect(
    unsafe_code,
    reason = "`std::alloc::Global` never reuses live blocks, with its SAFETY"
)]
unsafe impl StaticAllocator for StdHeap {}

/// Move the elements into a standard vector and free the source in its original allocator.
#[inline]
#[must_use]
pub fn into_std_vec<T>(#[blaze::consumes] v: Vec<T>) -> StdVec<T> using alloc: Alloc<'_> {
    let mut source = LinearGuard::new(v, move |v| v.drop_with(alloc));
    let mut out = StdVec::with_capacity(source.len());
    while let Some(item) = source.pop() {
        out.push(item);
    }
    out.reverse();
    out
}

/// Move a standard vector into the active allocator without cloning its elements.
#[inline]
pub fn from_std_vec<T>(v: StdVec<T>) -> Result<Vec<T>, AllocFailure> using alloc: Alloc<'_> {
    let mut out = LinearGuard::new(Vec::try_with_capacity(v.len())?, move |v| v.drop_with(alloc));
    out.try_extend_from_iter(v)?;
    Ok(LinearGuard::dismiss(out))
}

/// Clone a borrowed slice into the active allocator.
#[inline]
pub fn from_std_slice<T: Clone>(slice: &[T]) -> Result<Vec<T>, AllocFailure> using alloc: Alloc<'_> {
    Vec::try_from_slice(slice)
}

/// Converts a `crate::String<A>` into a `std::string::String` in one allocation with no
/// UTF-8 re-validation and no layout transmutation.
#[inline]
#[must_use]
pub fn into_std_string<A: Allocator>(s: OwnString<A>) -> StdString {
    let mut out = StdString::with_capacity(s.len());
    out.push_str(s.as_str());
    out
}

/// Copies a `&str` into a `crate::String<StdHeap>` in one exact allocation.
#[inline]
pub fn from_std_str(s: &str) -> Result<OwnString<StdHeap>, AllocFailure> {
    OwnString::try_from_str_in(s, STD_HEAP)
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc as StdArc;

    use super::{
        STD_HEAP, StdHeap, from_std_slice, from_std_str, from_std_vec, into_std_string,
        into_std_vec,
    };
    use crate::{Vec as OwnVec, cap::Vec as CapVec};

    #[test]
    fn std_heap_traits_and_erased_handles() {
        assert_eq!(size_of::<StdHeap>(), 0);
        assert_eq!(StdHeap::new(), STD_HEAP);
        assert_eq!(StdHeap::default(), STD_HEAP);

        // `AllocatorClone` allows `crate::Arc` / `Rc`, `StaticAllocator` allows `Box::pin_in`.
        let boxed = crate::Box::pin_in(42u64, STD_HEAP);
        assert_eq!(*boxed, 42);

        let shared = crate::Arc::new_in(99u64, STD_HEAP);
        let shared2 = crate::Arc::clone(&shared);
        assert_eq!(*shared + *shared2, 198);

        // Thread-safe `SharedAlloc` crosses OS threads cleanly.
        let mut cross = OwnVec::new_in(STD_HEAP.shared());
        cross.extend_from_slice(&[1u32, 2, 3, 4]);
        let sum = std::thread::spawn(move || cross.iter().sum::<u32>())
            .join()
            .expect("worker thread joined");
        assert_eq!(sum, 10);

        // `Provide` + `From` conversions.
        let a: crate::Alloc<'static> = STD_HEAP.into();
        with alloc = a {
            let mut av = CapVec::new();
            av.push(7u8);
            assert_eq!(into_std_vec(av), std::vec![7u8]);
        }
    }

    #[test]
    fn vec_and_string_round_trips_empty_large_and_zst() {
        // Empty vec & string
        let empty_v = with alloc = STD_HEAP.alloc() { from_std_vec(std::vec::Vec::<u32>::new()) }.expect("empty vec");
        assert!(empty_v.is_empty());
        assert!(with alloc = STD_HEAP.alloc() { into_std_vec(empty_v) }.is_empty());

        let empty_s = from_std_str("").expect("empty str");
        assert!(empty_s.is_empty());
        assert!(into_std_string(empty_s).is_empty());

        // Large vec (triggers non-trivial allocations)
        let large: std::vec::Vec<u64> = (0..10_000).collect();
        let own_large = with alloc = STD_HEAP.alloc() { from_std_vec(large.clone()) }.expect("large vec");
        assert_eq!(own_large.as_slice(), large.as_slice());
        assert_eq!(with alloc = STD_HEAP.alloc() { into_std_vec(own_large) }, large);

        // Slice helper (Copy + non-Copy)
        let copied = with alloc = STD_HEAP.alloc() { from_std_slice(&[10u8, 20, 30, 40]) }.expect("copy slice");
        assert_eq!(with alloc = STD_HEAP.alloc() { into_std_vec(copied) }, std::vec![10u8, 20, 30, 40]);

        let owned_strings = std::vec![std::string::String::from("a"), std::string::String::from("bb")];
        let cloned = with alloc = STD_HEAP.alloc() { from_std_slice(&owned_strings) }.expect("clone slice");
        assert_eq!(with alloc = STD_HEAP.alloc() { into_std_vec(cloned) }, owned_strings);

        // Unicode string round-trip
        let text = "blaze 🚀 bstd::bridge — naïve café 日本語";
        let own_s = from_std_str(text).expect("unicode str");
        assert_eq!(own_s.as_str(), text);
        assert_eq!(into_std_string(own_s), text);

        // ZST vec round-trip
        let zsts = std::vec![(); 256];
        let own_zsts = with alloc = STD_HEAP.alloc() { from_std_vec(zsts) }.expect("zst vec");
        assert_eq!(own_zsts.len(), 256);
        assert_eq!(with alloc = STD_HEAP.alloc() { into_std_vec(own_zsts) }.len(), 256);
    }

    #[test]
    fn drop_counted_elements_have_zero_leaks_and_zero_double_drops() {
        struct Tracked {
            id: usize,
            drops: StdArc<AtomicUsize>,
        }

        impl Drop for Tracked {
            fn drop(&mut self) {
                self.drops.fetch_add(1, Ordering::Relaxed);
            }
        }

        let drops = StdArc::new(AtomicUsize::new(0));
        let count = 64;
        let std_in: std::vec::Vec<Tracked> = (0..count)
            .map(|id| Tracked { id, drops: StdArc::clone(&drops) })
            .collect();

        let own = with alloc = STD_HEAP.alloc() { from_std_vec(std_in) }.expect("from_std_vec tracked");
        assert_eq!(drops.load(Ordering::Relaxed), 0, "move must not drop elements");
        assert_eq!(own.len(), count);
        assert_eq!(own[0].id, 0);
        assert_eq!(own[count - 1].id, count - 1);

        let std_out = with alloc = STD_HEAP.alloc() { into_std_vec(own) };
        assert_eq!(drops.load(Ordering::Relaxed), 0, "move back must not drop elements");
        assert_eq!(std_out.len(), count);
        assert_eq!(std_out[count - 1].id, count - 1);

        drop(std_out);
        assert_eq!(
            drops.load(Ordering::Relaxed),
            count,
            "every element must be dropped exactly once"
        );
    }
}
