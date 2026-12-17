//! Refuse each allocation in turn. Check the still-live prefix before the guard frees it.
//! Each workload stays below the Miri sampling threshold.

use crate::{
    AllocFailure, BrandedAlloc, DropWith, Erased, LinearGuard, cap,
    testing::{TestHeap, every_failure},
};

#[test]
fn vector_and_box_return_the_refused_value() {
    let events = every_failure(&TestHeap, |failing| -> Result<(), AllocFailure> {
        let erased = Erased::new(failing);
        let handle = erased.handle();
        with alloc = handle {
            let mut values = LinearGuard::new(cap::Vec::<usize>::new(), |v| v.drop_with(handle));
            for i in 0..41usize {
                if let Err(r) = values.try_push(i) {
                    assert_eq!(r.value, i);
                    assert_eq!(values.len(), i);
                    assert!(values.as_slice().iter().copied().eq(0..i));
                    return Err(r.why);
                }
            }

            // A refused box must return ownership of a live nested allocation.
            match cap::Box::try_new(LinearGuard::dismiss(values)) {
                Ok(b) => b.into_inner().free(),
                Err(r) => {
                    assert!(r.value.as_slice().iter().copied().eq(0..41));
                    r.value.free();
                    return Err(r.why);
                }
            }
            Ok(())
        }
    });
    assert!(events.expect("vector/box refusal") > 2);
}

#[test]
fn branded_vector_and_box_preserve_ownership_on_refusal() {
    let events = every_failure(&TestHeap, |failing| {
        BrandedAlloc::scope(failing, |cx| -> Result<(), AllocFailure> {
            let mut values = LinearGuard::new(cap::BrandedVec::<usize>::new(), |v| v.free(cx));
            for i in 0..41usize {
                if let Err(r) = values.try_push(cx, i) {
                    assert_eq!(r.value, i);
                    assert_eq!(values.len(), i);
                    assert!(values.as_slice().iter().copied().eq(0..i));
                    return Err(r.why);
                }
            }
            match cap::BrandedBox::try_new(cx, LinearGuard::dismiss(values)) {
                Ok(b) => b.drop_with_alloc_inner(cx),
                Err(r) => {
                    assert!(r.value.as_slice().iter().copied().eq(0..41));
                    r.value.free(cx);
                    return Err(r.why);
                }
            }
            Ok(())
        })
    });
    assert!(events.expect("branded vector/box refusal") > 2);
}

#[test]
fn soa_preserves_both_columns_on_refusal() {
    let events = every_failure(&TestHeap, |failing| -> Result<(), AllocFailure> {
        let erased = Erased::new(failing);
        let handle = erased.handle();
        with alloc = handle {
            let mut rows = LinearGuard::new(cap::Soa::<(u8, (), u64)>::new(), |s| s.drop_with(handle));
            for i in 0..41u8 {
                let row = (i, (), !u64::from(i));
                if let Err(r) = rows.try_insert_shift(0, row) {
                    assert_eq!(r.value, row);
                    assert_eq!(rows.len(), usize::from(i));
                    assert!(rows.column::<0>().iter().copied().eq((0..i).rev()));
                    assert!(rows.column::<2>().iter().copied().eq((0..i).rev().map(|n| !u64::from(n))));
                    return Err(r.why);
                }
            }
            let copy = rows.try_clone_in()?;
            assert_eq!(copy.columns(), rows.columns());
            copy.free();
            // Shrinking a slab allocates a fresh layout with different column offsets.
            let capacity = rows.capacity();
            assert!(capacity > rows.len());
            if let Err(why) = rows.try_shrink_to(0) {
                assert_eq!(rows.capacity(), capacity);
                assert!(rows.column::<0>().iter().copied().eq((0..41u8).rev()));
                assert!(rows.column::<2>().iter().copied().eq((0..41u8).rev().map(|n| !u64::from(n))));
                return Err(why);
            }
            assert_eq!(rows.capacity(), rows.len());
            Ok(())
        }
    });
    assert!(events.expect("SoA refusal") > 2);
}

#[test]
fn row_item_and_end_refusals_roll_back_before_scatter() {
    let events = every_failure(&TestHeap, |failing| -> Result<(), AllocFailure> {
        let erased = Erased::new(failing);
        let handle = erased.handle();
        with alloc = handle {
            let mut lists = LinearGuard::new(cap::Lists::<usize>::try_with_capacity(1, 1)?, |l| {
                l.drop_with(handle)
            });
            for i in 0..19usize {
                // Open directly so publishing the end can fail after both items were written.
                let result = {
                    let mut row = lists.open_row();
                    match row.try_extend_from_slice(&[i, !i]) {
                        Ok(()) => row.try_finish(),
                        Err(why) => Err(why),
                    }
                };
                if let Err(why) = result {
                    assert_eq!(lists.len(), i);
                    assert_eq!(lists.items_len(), i * 2);
                    for n in 0..i {
                        assert_eq!(lists.row(n), &[n, !n]);
                    }
                    return Err(why);
                }
            }
            let pairs = [(1, 11u32), (0, 22), (1, 33)];
            let buckets = cap::Buckets::<u32, 2>::try_from_tagged_slice(&pairs)?;
            assert_eq!(buckets.bucket(1), &[11, 33]);
            buckets.free();
            Ok(())
        }
    });
    assert!(events.expect("row/scatter refusal") > 3);
}

#[test]
fn utf8_and_packed_words_stay_whole_on_refusal() {
    let events = every_failure(&TestHeap, |failing| -> Result<(), AllocFailure> {
        let erased = Erased::new(failing);
        let handle = erased.handle();
        with alloc = handle {
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(handle));
            for n in 0..41usize {
                if let Err(why) = text.try_push('界') {
                    assert_eq!(text.as_str().len(), 3 * n);
                    assert!(text.as_str().chars().all(|c| c == '界'));
                    return Err(why);
                }
            }
            let mut bits = LinearGuard::new(cap::BitCol::new(), |b| b.drop_with(handle));
            let mut tags = LinearGuard::new(cap::SmallTagCol::<2>::new(), |t| t.drop_with(handle));
            for n in 0..521usize {
                if let Err(why) = bits.try_push(n % 3 == 0) {
                    assert_eq!(bits.len(), n);
                    assert!((0..n).all(|i| bits.get(i) == Some(i % 3 == 0)));
                    return Err(why);
                }
                if let Err(why) = tags.try_push(if n % 2 == 0 { 1 } else { 3 }) {
                    assert_eq!(tags.len(), n);
                    assert!((0..n).all(|i| tags.get(i) == Some(if i % 2 == 0 { 1 } else { 3 })));
                    return Err(why);
                }
            }
            Ok(())
        }
    });
    assert!(events.expect("string/tag refusal") > 5);
}
