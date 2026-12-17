//! [`TaskFrame`]: cross-thread movable `(Arena, PausedState)` pairing with zero `Pin` and
//! kernel-DMA cancellation drain safety (`docs/plan/design/sans-io-machines.md`, section 1).
//!
//! Under `docs/plan/design/drop-with.md`, `blaze_own::cap::CompactVec<T>` and `Ref32<'id, T>` store
//! `NonNull<T>` into heap-allocated arena chunks (or 32-bit offsets) and **never** a back-pointer
//! to the arena header struct itself. Moving the `(Arena, PausedState)` pair to another worker
//! thread therefore invalidates zero pointers and needs no `Pin`—`TaskFrame<A, M>` is `Send`
//! whenever `A: Send` and `M: Send`.
//!
//! Safety invariant for `io_uring` / async DMA cancellation:
//! while any DMA buffer lent from this task's arena is still in flight in the kernel (including
//! after external cancellation until the original operation's terminal CQE), `in_flight_dma > 0`, and
//! [`TaskFrame::try_reset`] / [`TaskFrame::try_into_parts`] refuses with [`FrameBusy`] until
//! every [`DmaTicket`] has been returned via [`TaskFrame::complete_dma`].

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::planted::{NoPlant, Planted, Plants};

static NEXT_FRAME_ID: AtomicU64 = AtomicU64::new(1);

fn next_frame_id() -> Result<u64, FrameBusy> {
    NEXT_FRAME_ID
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur| cur.checked_add(1))
        .map_err(|_| FrameBusy { in_flight_dma: 0 })
}

/// Linear proof token representing one DMA buffer from a [`TaskFrame`] currently owned by the
/// kernel / IO driver. Return to [`TaskFrame::complete_dma`] only when the driver has
/// stopped accessing the buffer. A cancellation request's own CQE is insufficient.
/// Each ticket carries the submitting frame's unique owner id so cross-frame completions are
/// rejected by construction.
#[blaze::linear]
#[must_use = "return this ticket to the submitting frame after DMA drains"]
#[derive(Debug, PartialEq, Eq)]
pub struct DmaTicket {
    frame_id: u64,
    id: u32,
}

impl DmaTicket {
    /// Identifier of this in-flight DMA operation (deterministic per task).
    #[inline]
    pub const fn id(&self) -> u32 {
        self.id
    }
}

/// Refusal returned when a caller tries to reset or dismantle a [`TaskFrame`] while kernel DMA
/// operations referencing its arena memory have not yet completed. A zero count on
/// submission means that the global frame id space has been exhausted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FrameBusy {
    pub in_flight_dma: u32,
}

impl fmt::Display for FrameBusy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.in_flight_dma == 0 {
            return f.write_str("cannot submit DMA: task frame ids exhausted");
        }
        write!(
            f,
            "cannot reset or release task frame while {} DMA operation(s) are still in flight",
            self.in_flight_dma
        )
    }
}

/// Planted-bug switch for [`TaskFrame`] DST controls (rule 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum TaskFramePlant {
    #[default]
    None,
    /// Planted bug: allow resetting the arena even while `in_flight_dma > 0` (models kernel DMA
    /// use-after-free on cancellation).
    ResetWhileDmaInFlight,
}

impl Plants for TaskFramePlant {}

/// Pairs an owned task arena `A` with a paused machine state `M` and tracks in-flight kernel DMA
/// borrows referencing `A`.
///
/// DMA storage must be owned by the arena and remain at a stable address across moves.
/// Shared access to the paused state must not allow resetting the arena or accessing
/// buffers lent to the driver, including through interior mutability.
/// Drain before dropping the frame. Abandonment retains the pair to avoid freeing live buffers.
#[must_use = "drain DMA before dropping the task frame"]
pub struct TaskFrame<A, M, P: Planted<TaskFramePlant> = NoPlant> {
    // Drop the state before its arena. Only extraction and Drop take the pair.
    parts: Option<(M, A)>,
    frame_id: u64,
    in_flight_dma: u32,
    next_ticket: u32,
    plant: P,
}

impl<A, M, P: Planted<TaskFramePlant>> fmt::Debug for TaskFrame<A, M, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Even shared callbacks on the arena or state may touch a live DMA buffer.
        f.debug_struct("TaskFrame")
            .field("frame_id", &self.frame_id)
            .field("in_flight_dma", &self.in_flight_dma)
            .field("next_ticket", &self.next_ticket)
            .finish()
    }
}

impl<A, M, P: Planted<TaskFramePlant>> Drop for TaskFrame<A, M, P> {
    fn drop(&mut self) {
        if self.in_flight_dma != 0 {
            // Cancellation or unwinding can destroy the owner before the last CQE.
            // Reclamation would invalidate kernel pointers. Drivers must drain first
            // for normal reclamation, even when abandoning the paused machine.
            core::mem::forget(self.parts.take());
        }
    }
}

impl<A, M> TaskFrame<A, M, NoPlant> {
    /// Creates a new movable `(arena, state)` pair with zero in-flight DMA operations.
    #[inline]
    pub const fn new(arena: A, state: M) -> Self {
        Self::with_plant(arena, state, NoPlant)
    }
}

#[cfg(test)]
#[test]
fn ticket_reuse_waits_for_drain() {
    let mut frame = TaskFrame::new((), ());
    let first = frame.start_dma().unwrap();
    frame.next_ticket = u32::MAX - 1;
    let last = frame.start_dma().unwrap();
    frame.complete_dma(last);
    assert_eq!(frame.start_dma().unwrap_err().in_flight_dma, 1);
    frame.complete_dma(first);
    let reused = frame.start_dma().unwrap();
    assert_eq!(reused.id(), 0);
    frame.complete_dma(reused);
}

impl<A, M, P: Planted<TaskFramePlant>> TaskFrame<A, M, P> {
    /// Creates a `TaskFrame` with a planted-bug seam for DST controls.
    #[inline]
    pub const fn with_plant(arena: A, state: M, plant: P) -> Self {
        Self { parts: Some((state, arena)), frame_id: 0, in_flight_dma: 0, next_ticket: 0, plant }
    }

    /// Borrows the arena and paused state disjointly for one transition step.
    /// Panics while busy because mutable access permits replacing the arena.
    #[inline]
    pub fn parts_mut(&mut self) -> (&mut A, &mut M) {
        assert!(self.in_flight_dma == 0, "cannot replace arena during DMA");
        let Some((state, arena)) = self.parts.as_mut() else {
            Self::missing_parts()
        };
        (arena, state)
    }

    /// Borrows both owners only after the last DMA completion.
    #[inline]
    pub fn try_parts_mut(&mut self) -> Result<(&mut A, &mut M), FrameBusy> {
        match self.parts.as_mut() {
            Some((state, arena)) if self.in_flight_dma == 0 => Ok((arena, state)),
            Some(_) | None => Err(FrameBusy { in_flight_dma: self.in_flight_dma }),
        }
    }

    /// Borrows the pair when neither owner can be in use by the driver.
    #[inline]
    pub const fn try_parts(&self) -> Result<(&A, &M), FrameBusy> {
        match &self.parts {
            Some((state, arena)) if self.in_flight_dma == 0 => Ok((arena, state)),
            Some(_) | None => Err(FrameBusy { in_flight_dma: self.in_flight_dma }),
        }
    }

    // Only Drop and consuming extraction can take the pair. Neither can return
    // a frame without it.
    #[cold]
    const fn missing_parts() -> ! {
        panic!("live task frame")
    }

    const fn live_parts(&self) -> &(M, A) {
        match &self.parts {
            Some(parts) => parts,
            None => Self::missing_parts(),
        }
    }

    /// Read-only access to the paused state, including during DMA.
    #[inline]
    pub const fn state(&self) -> &M {
        &self.live_parts().0
    }

    /// Read-only access to the owned arena. Panics during DMA because some arenas
    /// permit reset through a shared reference.
    #[inline]
    pub const fn arena(&self) -> &A {
        assert!(self.in_flight_dma == 0, "cannot access arena during DMA");
        &self.live_parts().1
    }

    /// Number of DMA operations currently referencing memory in this frame.
    #[inline]
    pub const fn in_flight_dma(&self) -> u32 {
        self.in_flight_dma
    }

    /// Reserves one DMA buffer from this frame for submission to the driver/kernel.
    ///
    /// Reserve before submitting. After exhausting the ticket space, drain the frame
    /// before reusing ids, even if one old operation has remained pending throughout.
    #[inline]
    pub fn start_dma(&mut self) -> Result<DmaTicket, FrameBusy> {
        if self.next_ticket == u32::MAX {
            if self.in_flight_dma != 0 {
                return Err(FrameBusy { in_flight_dma: self.in_flight_dma });
            }
            self.next_ticket = 0;
        }
        let Some(next_count) = self.in_flight_dma.checked_add(1) else {
            return Err(FrameBusy { in_flight_dma: self.in_flight_dma });
        };
        if self.frame_id == 0 {
            self.frame_id = next_frame_id()?;
        }
        self.in_flight_dma = next_count;
        let id = self.next_ticket;
        self.next_ticket += 1;
        Ok(DmaTicket { frame_id: self.frame_id, id })
    }

    /// Records that the kernel/driver has finished with a submitted (or cancelled) DMA buffer,
    /// consuming its linear [`DmaTicket`]. Panics on a misrouted ticket.
    #[blaze::consumes]
    #[inline]
    pub fn complete_dma(&mut self, ticket: DmaTicket) {
        let completion = self.try_complete_dma(ticket);
        assert!(completion.is_ok(), "DMA ticket belongs to a different TaskFrame");
    }

    /// Preserve a misrouted completion so it can still drain the original frame.
    #[blaze::consumes]
    #[inline]
    pub fn try_complete_dma(&mut self, ticket: DmaTicket) -> Result<(), DmaTicket> {
        if self.frame_id == 0 || ticket.frame_id != self.frame_id || ticket.id >= self.next_ticket {
            return Err(ticket);
        }
        let Some(remaining) = self.in_flight_dma.checked_sub(1) else {
            return Err(ticket);
        };
        self.in_flight_dma = remaining;
        Ok(())
    }

    /// Runs `reset_arena` only when ZERO DMA operations remain in flight.
    ///
    /// Refuses with [`FrameBusy`] if any cancelled or pending DMA buffer has not drained yet.
    #[inline]
    pub fn try_reset(&mut self, reset_arena: impl FnOnce(&mut A)) -> Result<(), FrameBusy> {
        if !self.plant.has(TaskFramePlant::ResetWhileDmaInFlight) && self.in_flight_dma != 0 {
            return Err(FrameBusy { in_flight_dma: self.in_flight_dma });
        }
        let Some((_, arena)) = self.parts.as_mut() else {
            return Err(FrameBusy { in_flight_dma: self.in_flight_dma });
        };
        reset_arena(arena);
        Ok(())
    }

    /// Dismantles the `TaskFrame` into `(arena, state)` only when zero DMA operations are in
    /// flight; otherwise returns `(self, FrameBusy)` so the caller can wait for cancelled CQEs to
    /// drain before dropping the arena.
    #[inline]
    pub fn try_into_parts(mut self) -> Result<(A, M), (Self, FrameBusy)> {
        if !self.plant.has(TaskFramePlant::ResetWhileDmaInFlight) && self.in_flight_dma != 0 {
            let busy = FrameBusy { in_flight_dma: self.in_flight_dma };
            return Err((self, busy));
        }
        let Some((state, arena)) = self.parts.take() else {
            let busy = FrameBusy { in_flight_dma: self.in_flight_dma };
            return Err((self, busy));
        };
        Ok((arena, state))
    }
}
