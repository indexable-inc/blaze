#![forbid(unsafe_code)]

use blaze_machine::{BufferRing, Handler, LeaseError, RingGroupId, TaskFrame, with_brand};
use core::cell::Cell;

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected Ok, got Err({error:?})"),
    }
}

#[test]
fn misrouted_return_can_still_drain_the_owner() {
    with_brand(|brand| {
        let group = RingGroupId(9);
        let mut owner = must_ok(BufferRing::new(group, 1, brand));
        let mut peer = must_ok(BufferRing::new(group, 1, brand));
        let lease = must_ok(owner.acquire_for_rx(u32::MAX));
        let other = must_ok(peer.acquire_for_rx(0));
        let id = lease.buf_id();
        assert_eq!(other.buf_id(), id);

        let Err((request, error)) = peer.try_release(lease.into_return()) else {
            panic!("peer accepted another ring's lease");
        };
        assert_eq!(error, LeaseError::InvalidBufId { buf_id: id });
        assert_eq!(request.lease.len(), u32::MAX);
        assert!(peer.is_in_flight(id));
        assert!(owner.is_in_flight(id));
        assert_eq!((peer.available(), owner.available()), (0, 0));

        must_ok(owner.try_release(request));
        let replacement = must_ok(owner.acquire_for_rx(1));
        assert_eq!(replacement.buf_id(), id);
        must_ok(peer.discard(other.into_return()));
        assert!(owner.is_in_flight(id));
        must_ok(owner.discard(replacement.into_return()));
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
    let pending = must_ok(frame.start_dma());
    let completed = must_ok(frame.start_dma());
    must_ok(frame.try_complete_dma(completed));
    let Err((frame, busy)) = frame.try_into_parts() else {
        panic!("frame released before the last completion");
    };
    assert_eq!(busy.in_flight_dma, 1);
    drop(frame);
    // The driver never received the original operation's terminal completion.
    let _pending = core::mem::ManuallyDrop::new(pending);
    assert_eq!(drops.get(), 0);
}
