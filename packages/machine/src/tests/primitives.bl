//! Shared primitive types and allocator brands with blaze-own.

use blaze_own::{BrandedAlloc, Inline};

use crate::{BufferRing, FixedVec, RingGroupId, TaskFramePlant, must_ok};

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
    BrandedAlloc::scope(&inline, |branded| {
        let mut v = blaze_own::cap::BrandedVecIdx::<u32, u32>::new();
        v.push(branded, 42);
        assert_eq!(v.as_slice(), &[42]);
        v.free(branded);

        // The ring accepts the allocator's fresh brand directly.
        let mut ring = must_ok(BufferRing::<1>::with_words(RingGroupId(1), 4, branded.brand()));
        let lease = must_ok(ring.acquire_for_rx(16));
        assert_eq!(ring.release(lease.into_return()), Ok(()));
        assert_eq!(ring.verify_drained(), Ok(()));
    });
}
