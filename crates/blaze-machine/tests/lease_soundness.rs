#![forbid(unsafe_code)]

use blaze_machine::{BufferRing, Handler, LeaseError, RingGroupId, TaskFrame, with_brand};
use core::cell::Cell;

#[test]
fn misrouted_return_can_still_drain_the_owner() {
    with_brand(|brand| {
        let group = RingGroupId(9);
        let mut owner = BufferRing::new(group, 1, brand).unwrap();
        let mut peer = BufferRing::new(group, 1, brand).unwrap();
        let lease = owner.acquire_for_rx(u32::MAX).unwrap();
        let other = peer.acquire_for_rx(0).unwrap();
        let id = lease.buf_id();
        assert_eq!(other.buf_id(), id);

        let (request, error) = peer.try_release(lease.into_return()).unwrap_err();
        assert_eq!(error, LeaseError::InvalidBufId { buf_id: id });
        assert_eq!(request.lease.len(), u32::MAX);
        assert!(peer.is_in_flight(id));
        assert!(owner.is_in_flight(id));
        assert_eq!((peer.available(), owner.available()), (0, 0));

        owner.try_release(request).unwrap();
        let replacement = owner.acquire_for_rx(1).unwrap();
        assert_eq!(replacement.buf_id(), id);
        peer.discard(other.into_return()).unwrap();
        assert!(owner.is_in_flight(id));
        owner.discard(replacement.into_return()).unwrap();
        assert_eq!(peer.verify_drained(), Ok(()));
        assert_eq!(owner.verify_drained(), Ok(()));
    });
}

#[test]
fn abandoning_partially_drained_dma_retains_both_owners() {
    struct Witness<'a>(&'a Cell<u8>);
    impl Drop for Witness<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    let drops = Cell::new(0);
    let mut frame = TaskFrame::new(Witness(&drops), Witness(&drops));
    let pending = frame.start_dma().unwrap();
    let completed = frame.start_dma().unwrap();
    frame.try_complete_dma(completed).unwrap();
    let Err((frame, busy)) = frame.try_into_parts() else {
        panic!("frame released before the last completion");
    };
    assert_eq!(busy.in_flight_dma, 1);
    drop(frame);
    // The driver never received the original operation's terminal completion.
    let _pending = core::mem::ManuallyDrop::new(pending);
    assert_eq!(drops.get(), 0);
}
