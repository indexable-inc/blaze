//! Drop order for capability owners retaining their allocator.

use core::{
    cell::RefCell,
    sync::atomic::{AtomicUsize, Ordering::SeqCst},
};

use super::Counted;
use crate::{
    Erased,
    cap::{OwnedBox, OwnedSoa, OwnedVec},
    testing::{Counting, TestHeap},
};

#[test]
fn references_can_expire_before_the_owners_drop() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    {
        let mut values = OwnedVec::new_in(alloc);
        let boxed;
        let mut rows = OwnedSoa::new_in(alloc);
        {
            let value = 42u32;
            values.push_in(&value);
            boxed = OwnedBox::new_in(&value, alloc);
            rows.push_in((&value, 7u8));
            assert_eq!(values.as_slice(), &[&value]);
            assert_eq!(*boxed, &value);
            assert_eq!(rows.column::<0>(), &[&value]);
        }
        // All three buffers still exist after the referent goes out of scope.
        assert_eq!(counting.live(), 3);
    }
    counting.assert_empty();
}

#[test]
fn frozen_cache_borrow_can_end_before_teardown() {
    struct Cache<'n, 'a> {
        members: RefCell<OwnedVec<'a, &'n str>>,
    }

    // RefCell makes 'n invariant. The cache itself must be borrowable for 'n.
    fn record<'n>(cache: &'n Cache<'n, '_>, name: &'n str) {
        cache.members.borrow_mut().push_in(name);
        assert_eq!(cache.members.borrow().as_slice(), &[name]);
    }

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    {
        let cache = Cache { members: RefCell::new(OwnedVec::new_in(erased.handle())) };
        {
            let text = std::string::String::from("member");
            record(&cache, text.as_str());
        }
        assert_eq!(counting.live(), 1);
    }
    counting.assert_empty();
}

#[test]
fn owners_drop_each_payload_once_and_release_their_blocks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    let drops = AtomicUsize::new(0);
    {
        let mut values = OwnedVec::new_in(alloc);
        values.push_in(Counted(&drops));
        values.push_in(Counted(&drops));
        {
            let _boxed = OwnedBox::new_in(Counted(&drops), alloc);
            {
                let mut rows = OwnedSoa::new_in(alloc);
                rows.push_in((Counted(&drops), Counted(&drops)));
                assert_eq!(counting.live(), 3);
                assert_eq!(drops.load(SeqCst), 0);
            }
            assert_eq!(drops.load(SeqCst), 2);
            assert_eq!(counting.live(), 2);
        }
        assert_eq!(drops.load(SeqCst), 3);
        assert_eq!(counting.live(), 1);
    }
    assert_eq!(drops.load(SeqCst), 5);
    counting.assert_empty();
}

#[test]
fn dropping_owned_vec_releases_each_owned_box() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    {
        let mut boxes: OwnedVec<'_, OwnedBox<'_, u32>> = OwnedVec::with_capacity_in(2, alloc);
        boxes.push_in(OwnedBox::new_in(3, alloc));
        boxes.push_in(OwnedBox::new_in(7, alloc));
        assert_eq!(counting.live(), 3);
    }
    counting.assert_empty();
}

#[test]
fn retained_allocators_follow_clones_and_linear_extraction() {
    use crate::{DropWith, OwnedString, SharedOwned, cap::Vec};
    use core::{borrow::Borrow, fmt::Debug, hash::Hash};

    fn shared_key<T: Send + Sync + Borrow<[u32]> + Eq + Hash + Debug>() {}
    shared_key::<SharedOwned<'static, Vec<u32>>>();

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    {
        let mut values = OwnedVec::with_capacity_in(2, alloc);
        values.extend_from_slice_in(&[3u32, 1]);
        values.sort_unstable();
        let copy = values.clone();
        assert_eq!(copy, OwnedVec::from_slice_in(&[1, 3], alloc));
        assert_eq!(counting.live(), 2);
        // SAFETY: The clone uses this same live allocator. We tear it down
        // with that handle on this thread before the allocator goes away.
        let raw = unsafe { copy.into_inner() };
        assert_eq!(raw.as_slice(), &[1, 3]);
        raw.drop_with(alloc);
        assert_eq!(counting.live(), 1);
        let mut text = OwnedString::from_str_in("row", alloc);
        text.push_str_in("s");
        assert_eq!(text.clone().as_str(), "rows");
    }
    counting.assert_empty();
}

#[test]
fn owned_payload_lifetimes_can_shorten_together() {
    type Owners<'a, 'n> = (
        OwnedVec<'a, &'n u32>,
        OwnedBox<'a, &'n u32>,
        OwnedSoa<'a, (&'n u32, u8)>,
    );

    fn shorten<'a, 'long: 'short, 'short>(
        owners: Owners<'a, 'long>,
        value: &'short u32,
    ) -> Owners<'a, 'short> {
        let (mut values, mut boxed, mut rows): Owners<'a, 'short> = owners;
        values.push_in(value);
        *boxed = value;
        rows.push_in((value, 1));
        (values, boxed, rows)
    }

    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    {
        let value = 9;
        let owners: Owners<'_, 'static> = (
            OwnedVec::new_in(alloc),
            OwnedBox::new_in(&0, alloc),
            OwnedSoa::new_in(alloc),
        );
        let (values, boxed, rows) = shorten(owners, &value);
        assert_eq!(values.as_slice(), rows.column::<0>());
        assert_eq!(*boxed, &value);
    }
    counting.assert_empty();
}
