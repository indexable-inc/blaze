//! Shared primitive types and allocator brands with blaze-own.

use super::*;

#[test]
fn unified_primitives_share_nominal_types_with_blaze_own() {
    use core::any::TypeId;

    assert_eq!(TypeId::of::<FixedVec<u32, 4>>(), TypeId::of::<blaze_own::FixedVec<u32, 4>>());
    assert_eq!(TypeId::of::<crate::Full<u32>>(), TypeId::of::<blaze_own::Full<u32>>());
    assert_eq!(TypeId::of::<crate::NoPlant>(), TypeId::of::<blaze_own::planted::NoPlant>());
    assert_eq!(
        TypeId::of::<crate::Plant<TaskFramePlant>>(),
        TypeId::of::<blaze_own::planted::Plant<TaskFramePlant>>()
    );

    assert_eq!(TypeId::of::<crate::Brand<'static>>(), TypeId::of::<blaze_own::Brand<'static>>());

    let inline = Inline::<256>::new();
    let erased = Erased::new(&inline);
    let arena = Arena::of_frame(&erased);
    with alloc = arena.alloc() {
        let mut v = CompactVec::<u32>::new();
        v.push(42);
        assert_eq!(v.as_slice(), &[42]);
        v.drop_with(arena);
    }
    // The ring accepts the allocator's fresh brand directly.
    BrandedAlloc::scope(&inline, |branded| {
        let mut ring = BufferRing::<1>::with_words(RingGroupId(1), 4, branded.brand()).unwrap();
        let lease = ring.acquire_for_rx(16).unwrap();
        assert_eq!(ring.release(lease.into_return()), Ok(()));
        assert_eq!(ring.verify_drained(), Ok(()));
    });
}
