//! Exercise zero-byte ownership and alignment before and after storage moves.

use core::{
    fmt::Debug,
    mem::{align_of, size_of},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};

use super::Wide;
use crate::{
    BrandedAlloc, Erased, LenIdx,
    cap::{self, tests::require_success},
    indexed_vec::RawParts,
    raw_soa::RawSoa,
    testing::{Counting, TestHeap},
};

mod oom;
mod unwind;

#[repr(align(64))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Z;

fn aligned<T>(ptr: *const T) {
    assert!(!ptr.is_null());
    assert_eq!(ptr.addr() % align_of::<T>(), 0);
}

fn vector_layout<T: Copy + Debug + Eq, I: LenIdx>(a: T, b: T) {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut v = cap::VecIdx::<T, I>::from_slice(&[a, b]);
        aligned(v.as_ptr());
        v.reserve_exact(5);
        aligned(v.as_mut_ptr());
        v.push(a);
        v.insert_shift(1, b);
        assert_eq!(v.remove_shift(0), a);
        assert_eq!(v.remove_swap(1), b);
        assert_eq!(v.as_slice(), &[b, a]);
        v.extend_from_slice(&[a, b]);
        v.resize(19, a);
        v.reserve(40);
        aligned(v.as_ptr());
        let mut keep = false;
        v.retain_mut(|_| {
            keep = !keep;
            keep
        });
        assert_eq!(v.len(), 10);
        let copy = v.clone_in();
        aligned(copy.as_ptr());
        assert_eq!(copy.as_slice(), v.as_slice());
        copy.free();
        v.clear_and_free();
        aligned(v.as_ptr());
        if size_of::<T>() == 0 {
            assert_eq!(v.capacity(), I::MAX_USIZE);
            v.reserve_exact(I::MAX_USIZE);
            v.push(a);
            assert!(v.try_reserve(I::MAX_USIZE).is_err());
            assert!(v.try_reserve_exact(I::MAX_USIZE).is_err());
            assert_eq!(v.pop(), Some(a));
        }
        v.free();
    }
    counting.assert_empty();
    if size_of::<T>() == 0 {
        assert_eq!(counting.allocations(), 0);
    }
}

fn owner_layout<T: Copy + Debug + Eq>(a: T, b: T) {
    vector_layout::<T, usize>(a, b);
    vector_layout::<T, u32>(a, b);
    vector_layout::<T, u16>(a, b);

    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |cx| {
        let mut v = cap::BrandedVec::from_elem_in(cx, a, 3);
        v.insert(cx, 1, b);
        v.reserve_exact(cx, 18);
        v.extend_from_slice(cx, &[b, a]);
        aligned(v.as_slice().as_ptr());
        assert_eq!(v.remove_swap(0), a);
        assert_eq!(v.remove_shift(1), b);
        assert_eq!(v.as_slice(), &[a, a, a, b]);
        v.free(cx);

        let mut boxed = cap::BrandedBox::new(cx, a);
        aligned::<T>(&*boxed);
        *boxed = b;
        assert_eq!(boxed.into_inner(cx), b);
    });
    counting.assert_empty();

    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut raw = cap::RawBuf::<T>::with_capacity(3);
        aligned(raw.ptr());
        raw.reserve(3, 14);
        aligned(raw.ptr());
        require_success(raw.try_shrink_to(2));
        aligned(raw.ptr());
        raw.shrink_to(0);
        aligned(raw.ptr());
        assert_eq!(raw.capacity(), if size_of::<T>() == 0 { usize::MAX } else { 0 });
        raw.free();

        let boxed = cap::Box::new(a);
        aligned::<T>(&*boxed);
        assert_eq!(boxed.into_inner(), a);

        let mut rows = cap::Soa::from_elem(((), a, Z), 3);
        aligned(rows.column::<1>().as_ptr());
        aligned(rows.column::<2>().as_ptr());
        rows.insert_shift(1, ((), b, Z));
        rows.reserve_exact(23);
        assert_eq!(rows.remove_shift(2), ((), a, Z));
        rows.shrink_to_fit();
        aligned(rows.column_mut::<1>().as_mut_ptr());
        aligned(rows.column_mut::<2>().as_mut_ptr());
        assert_eq!(rows.column::<1>(), &[a, b, a]);
        rows.clear();
        rows.shrink_to_fit();
        aligned(rows.column::<2>().as_ptr());
        rows.free();

        let buckets = cap::Buckets::<T, 3>::from_tagged_slice(&[(2, a), (0, a), (2, b)]);
        aligned(buckets.bucket(1).as_ptr());
        aligned(buckets.bucket(2).as_ptr());
        assert_eq!(buckets.bucket(2), &[a, b]);
        buckets.free();
        if size_of::<T>() == 0 {
            assert_eq!(counting.allocations(), 0);
        }

        // Even for zero-byte elements Lists needs its nonempty row-end buffer.
        let mut lists = cap::Lists::new();
        assert_eq!(lists.push_slice(&[a]), 0);
        let mut row = lists.open_row();
        row.push(b);
        row.extend_from_slice(&[a; 16]);
        assert_eq!(row.finish(), 1);
        aligned(lists.row(1).as_ptr());
        assert_eq!(lists.row(0), &[a]);
        assert_eq!(lists.row(1).first(), Some(&b));
        assert_eq!(lists.items_len(), 18);
        if size_of::<T>() == 0 {
            assert_eq!(counting.live(), 1);
        }
        lists.free();
    }
    counting.assert_empty();
}

#[test]
fn cap_layout_across_widths_and_storage_moves() {
    owner_layout((), ());
    owner_layout(Z, Z);
    owner_layout(Wide(7), Wide(99));
}

#[test]
fn cap_width_and_byte_limits_refuse_before_allocating() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let limit = usize::from(u16::MAX);
        let mut full = cap::SmallVec::from_elem(Z, limit);
        assert!(full.try_push(Z).is_err());
        assert!(full.try_insert_shift(0, Z).is_err());
        assert_eq!(full.len(), limit);
        assert_eq!(full.pop(), Some(Z));
        full.push(Z);
        full.free();

        let mut compact = cap::CompactVec::from_elem((), 1);
        assert!(compact.try_reserve_exact(<u32 as LenIdx>::MAX_USIZE).is_err());
        compact.free();

        // This many Wide elements fit in usize bytes but exceed isize::MAX.
        let too_many = (usize::MAX / 2) / size_of::<Wide>() + 1;
        let mut v = cap::Vec::<Wide>::new();
        assert!(v.try_reserve_exact(too_many).is_err());
        v.free();
        let mut raw = cap::RawBuf::<Wide>::new();
        assert!(raw.try_reserve_exact(0, too_many).is_err());
        raw.free();
    }
    assert_eq!(counting.allocations(), 0);
    counting.assert_empty();
}

#[test]
fn cap_aligned_zst_drops_once_per_logical_slot() {
    static DROPS: AtomicUsize = AtomicUsize::new(0);
    #[repr(align(64))]
    struct Token;
    impl Drop for Token {
        fn drop(&mut self) {
            aligned::<Token>(self);
            DROPS.fetch_add(1, Relaxed);
        }
    }

    let start = DROPS.load(Relaxed);
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut v = cap::SmallVec::new();
        v.extend_from_iter([Token, Token, Token]);
        v.truncate(1);
        assert_eq!(DROPS.load(Relaxed) - start, 2);
        v.free();
        cap::Box::new(Token).free();
        let mut rows = cap::Soa::new();
        rows.push((Token, Token));
        rows.free();
    }
    BrandedAlloc::scope(&counting, |cx| {
        cap::BrandedBox::new(cx, Token).free(cx);
    });
    assert_eq!(DROPS.load(Relaxed) - start, 7);
    assert_eq!(counting.allocations(), 0);
    counting.assert_empty();
}

#[test]
fn satisfied_raw_growth_requests_leave_storage_untouched() {
    let counting = Counting::new(TestHeap);
    let mut z = RawParts::<Z, u16>::new();
    let mut empty = RawSoa::<(Z, ())>::new();
    // SAFETY: neither owner has storage. Both use counting exclusively until free.
    unsafe {
        require_success(z.try_grow_in(&counting, 1, true));
        require_success(empty.try_grow_in(&counting, 1, false));
        assert_eq!(z.capacity(), usize::from(u16::MAX));
        assert_eq!(empty.capacity(), <u32 as LenIdx>::MAX_USIZE);
        z.free_in(&counting);
        empty.free_in(&counting);
    }
    assert_eq!(counting.allocations(), 0);

    let mut values = RawParts::<Wide, u16>::new();
    let mut rows = RawSoa::<(Wide, Z, u8)>::new();
    // SAFETY: both start empty and counting owns each subsequent block.
    // No references into the blocks survive a growth request or release.
    unsafe {
        require_success(values.try_grow_in(&counting, 8, true));
        require_success(rows.try_grow_in(&counting, 8, true));
        let base = values.as_ptr();
        require_success(values.try_grow_in(&counting, 1, true));
        require_success(rows.try_grow_in(&counting, 1, true));
        assert_eq!(values.as_ptr(), base);
        assert_eq!((values.capacity(), rows.capacity()), (8, 8));
        values.free_in(&counting);
        rows.free_in(&counting);
    }
    assert_eq!(counting.allocations(), 2);
    counting.assert_empty();
}

