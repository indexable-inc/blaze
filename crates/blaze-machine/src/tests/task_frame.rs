//! Cross-thread frame moves and DMA cancellation drain simulation.

use super::*;

#[test]
fn misrouted_dma_can_still_drain_the_owner() {
    let mut owner = TaskFrame::new(1u8, 2u8);
    let mut other = TaskFrame::new((), ());
    let ticket = owner.start_dma().unwrap();
    let peer = other.start_dma().unwrap();
    assert_eq!(peer.id(), ticket.id());
    let returned = other.try_complete_dma(ticket).unwrap_err();
    assert_eq!(other.in_flight_dma(), 1);
    assert_eq!(owner.state(), Some(&2));
    assert_eq!(owner.try_parts().unwrap_err().in_flight_dma, 1);
    assert_eq!(owner.try_parts_mut().unwrap_err().in_flight_dma, 1);
    other.try_complete_dma(peer).unwrap();
    owner.try_complete_dma(returned).unwrap();
    assert_eq!(owner.try_parts().unwrap(), (&1, &2));
}

#[test]
fn task_frame_moves_across_threads_without_pin() {
    fn assert_send_and_unpin<T: Send + Unpin>(v: T) -> T {
        v
    }

    let frame = assert_send_and_unpin(TaskFrame::new(Inline::<256>::new(), 41u64));

    // Move `TaskFrame` by value into a `Send + Unpin` job: proves cross-thread transferability
    // with zero `Pin` and zero OS threads in unit tests (decision D72).
    let moved_job = assert_send_and_unpin(move || {
        let (inline, state) = frame.try_into_parts().expect("no DMA in flight");
        BrandedAlloc::scope(&inline, |alloc| {
            let mut buf = blaze_own::cap::BrandedVecIdx::<u8, u32>::new();
            buf.push(alloc, 1);
            buf.push(alloc, 2);
            assert_eq!(buf.as_slice(), &[1, 2]);
            buf.free(alloc);
        });
        state + 1
    });
    assert_eq!(moved_job(), 42);
}

/// The invariant: a `TaskFrame` arena is NEVER reset while any submitted or cancelled DMA buffer
/// remains in flight; once every `DmaTicket` drains, reset succeeds cleanly.
fn run_task_frame_dma_dst(plant: TaskFramePlant) {
    blaze_sim::check(Config::cases(200), |tape| {
        let mut frame = TaskFrame::with_plant(0u32, (), plant);
        let mut live = FixedVec::<crate::DmaTicket, 32>::new();
        let mut result = Ok(());
        let ops = tape.below(32, "ops");
        for _ in 0..ops {
            let action = tape.below(4, "action");
            match action {
                0 => {
                    // Submit a new DMA read/write buffer from this frame.
                    let Ok(ticket) = frame.start_dma() else {
                        result = Err(Broke::Oracle("DMA submission refused below the ticket limit".into()));
                        break;
                    };
                    live.push(ticket).expect("at most one ticket per operation");
                }
                1 => {
                    // Kernel CQE arrives for one in-flight (or cancelled) DMA op in any order.
                    if !live.is_empty() {
                        let idx = tape.index(live.len(), "complete_idx");
                        let ticket = live.remove_swap(idx);
                        frame.try_complete_dma(ticket).unwrap();
                    }
                }
                2 => {
                    // Attempt to reset the arena (e.g. immediately after cancellation).
                    let was_busy = !live.is_empty();
                    let res = frame.try_reset(|epoch| *epoch += 1);
                    if was_busy && res.is_ok() {
                        result = Err(Broke::Oracle(
                            "TaskFrame reset succeeded while DMA buffer was still in flight (DMA UAF)".into(),
                        ));
                        break;
                    }
                    if !was_busy && res.is_err() {
                        result = Err(Broke::Oracle(
                            "TaskFrame refused reset even though all DMA buffers had drained".into(),
                        ));
                        break;
                    }
                }
                _ => {
                    // Drain all remaining tickets then verify reset succeeds.
                    while let Some(ticket) = live.pop() {
                        frame.try_complete_dma(ticket).unwrap();
                    }
                    if frame.try_reset(|epoch| *epoch += 1).is_err() {
                        result = Err(Broke::Oracle("drained TaskFrame refused reset".into()));
                        break;
                    }
                }
            }
        }
        // Return every ticket even when a planted bug trips the oracle.
        while let Some(ticket) = live.pop() {
            frame.try_complete_dma(ticket).unwrap();
        }
        result?;
        if frame.in_flight_dma() != 0 {
            return Err(Broke::Oracle("in_flight_dma counter leaked after full drain".into()));
        }
        Ok(())
    });
}

#[test]
fn drained_frame_drops_state_before_its_arena() {
    use core::cell::Cell;

    struct Witness<'a>(&'a Cell<u8>, u8);
    impl Drop for Witness<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() * 10 + self.1);
        }
    }
    let order = Cell::new(0);
    let mut frame = TaskFrame::new(Witness(&order, 2), Witness(&order, 1));
    let ticket = frame.start_dma().unwrap();
    frame.try_complete_dma(ticket).unwrap();
    assert_eq!(order.get(), 0);
    drop(frame);
    assert_eq!(order.get(), 12);
}

#[test]
fn busy_frame_refuses_mutable_access_to_the_arena() {
    let mut frame = TaskFrame::new(1u8, ());
    let ticket = frame.start_dma().unwrap();
    assert_eq!(frame.try_parts_mut().unwrap_err().in_flight_dma, 1);
    frame.try_complete_dma(ticket).unwrap();
    let (arena, _) = frame.try_parts_mut().unwrap();
    *arena = 2;
    assert_eq!(frame.try_into_parts().unwrap(), (2, ()));
}

#[test]
fn task_frame_dma_cancellation_drain_invariant() {
    run_task_frame_dma_dst(TaskFramePlant::None);
}

#[test]
#[should_panic(expected = "DMA UAF")]
fn the_oracle_catches_frame_reset_with_in_flight_dma() {
    run_task_frame_dma_dst(TaskFramePlant::ResetWhileDmaInFlight);
}
