//! Zero-alloc stackless [`VerifiedRace`] combinator and linear [`TransferHandle`] pattern for
//! `blaze-machine` (`Race<A, B>`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero heap allocation,
//! zero `Pin`, zero `core::fmt`, zero `as` casts, strictly bounded by `max_steps` (Rule 18).
//!
//! ## Exact-Microsecond Linear Cancellation Semantics
//!
//! Given two concurrent stackless [`RaceBranch`]es `A` and `B` plus verification predicates
//! `verify_first` and `verify_second`:
//!
//! 1. Branches are stepped deterministically according to a virtual-clock schedule
//!    `(RaceSlot, now_us)` (driving directly under `blaze-sim` DST).
//! 2. The **exact microsecond** (`now_us`) either branch yields [`BranchStep::Candidate`] that
//!    passes its verification predicate, [`VerifiedRace`] immediately invokes
//!    [`RaceBranch::cancel_linear`] on the losing branch with `Stopped::cancelled(grace)` at that
//!    exact `now_us` (0 us lag!), returning its typed [`RaceBranch::CancelReceipt`] so any
//!    `#[blaze::linear]` [`TransferHandle`] held by the loser is deterministically closed.
//! 3. If a faster branch yields a candidate that **fails** its verification predicate (e.g.
//!    corrupt checksum or invalid attestation), that branch is immediately cancelled and marked
//!    [`BranchFailure::RejectedByPredicate`], while the surviving branch continues racing.

use crate::graph::HandleSlot;
use crate::planted::{NoPlant, Planted, Plants};
use crate::{CancelReason, GraceBudget, Race, Stopped};

/// Proof receipt proving that a linear [`TransferHandle`] was explicitly cancelled at an exact
/// virtual-clock timestamp rather than silently dropped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CancelledTransfer<T> {
    pub handle_id: u32,
    pub slot: HandleSlot,
    pub reason: CancelReason,
    pub cancelled_at_us: u64,
    pub payload: T,
}

/// Linear handle representing an in-flight zero-copy / network / DMA transfer that MUST be
/// explicitly consumed via [`TransferHandle::commit`] or [`TransferHandle::cancel`] (never
/// silently dropped on race loss or early return).
#[blaze::handle]
#[blaze::linear]
#[derive(PartialEq, Eq, Debug)]
pub struct TransferHandle<T = ()> {
    handle_id: u32,
    slot: HandleSlot,
    payload: T,
}

impl<T> TransferHandle<T> {
    /// Opens a fresh linear transfer handle bound to `slot`.
    #[inline]
    pub const fn open(handle_id: u32, slot: HandleSlot, payload: T) -> Self {
        Self { handle_id, slot, payload }
    }

    /// Stable identifier of this transfer handle.
    #[inline]
    pub const fn id(&self) -> u32 {
        self.handle_id
    }

    /// Linear handle slot (`0..32`) tracked in [`crate::MachineGraph`].
    #[inline]
    pub const fn slot(&self) -> HandleSlot {
        self.slot
    }

    /// Borrows the transfer payload without consuming the handle.
    #[inline]
    pub const fn payload(&self) -> &T {
        &self.payload
    }

    /// Consumes and commits the transfer after winning verification, returning its payload.
    #[blaze::consumes]
    #[inline]
    pub fn commit(self) -> T {
        self.payload
    }

    /// Consumes and cancels the transfer at exact timestamp `at_us`, returning a typed
    /// [`CancelledTransfer`] receipt proving zero resource leak.
    #[blaze::consumes]
    #[inline]
    pub fn cancel(self, reason: CancelReason, at_us: u64) -> CancelledTransfer<T> {
        CancelledTransfer {
            handle_id: self.handle_id,
            slot: self.slot,
            reason,
            cancelled_at_us: at_us,
            payload: self.payload,
        }
    }
}

/// Which arm of a [`VerifiedRace`] a deterministic schedule step advances.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RaceSlot {
    First,
    Second,
}

/// One stackless polling step of a [`RaceBranch`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BranchStep<Out, Err> {
    /// Branch made bounded progress and is still waiting for its next event.
    Pending,
    /// Branch produced a candidate output ready for verification predicate evaluation.
    Candidate(Out),
    /// Branch terminated with a typed domain error (having released its own linear handles).
    Failed(Err),
}

/// Why a losing or unsuccessful branch of a [`VerifiedRace`] did not win.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BranchFailure<Err> {
    /// Branch returned [`BranchStep::Failed`].
    Domain(Err),
    /// Branch yielded a candidate output that failed the verification predicate at `at_us`.
    RejectedByPredicate { at_us: u64 },
}

/// Stackless zero-alloc concurrent branch interface driven by [`VerifiedRace`].
///
/// Implementations hold all state inline (no heap allocation, no `Pin`) and consume any owned
/// `#[blaze::linear]` [`TransferHandle`] inside [`RaceBranch::cancel_linear`] when the peer
/// branch wins verification.
pub trait RaceBranch: Sized {
    /// Candidate output evaluated by the race's verification predicate.
    type Output;
    /// Typed domain error if this branch fails before winning.
    type Error;
    /// Linear cancellation receipt proving every owned handle was torn down.
    type CancelReceipt;

    /// Advances this branch by one deterministic step at virtual timestamp `now_us`.
    fn poll_step(&mut self, now_us: u64) -> BranchStep<Self::Output, Self::Error>;

    /// Consumes this branch on linear cancellation at exact timestamp `now_us`, tearing down any
    /// owned [`TransferHandle`]s immediately.
    #[blaze::consumes]
    fn cancel_linear(self, stopped: Stopped, now_us: u64) -> Self::CancelReceipt;
}

/// Planted-bug seam for [`VerifiedRace`] DST invariant controls (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RacePlant {
    /// Planted bug: omit cancelling the losing branch when the winner passes verification.
    SkipLoserCancel,
    /// Planted bug: delay loser cancellation by `+1` microsecond instead of cancelling at exact
    /// verification timestamp `now_us`.
    DelayLoserCancel,
    /// Planted bug: skip the verification predicate and accept the first candidate blindly.
    SkipPredicate,
}

impl Plants for RacePlant {}

/// Terminal outcome of driving a [`VerifiedRace`] to completion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RaceVerdict<AOut, BOut, AErr, BErr, ACancel, BCancel> {
    /// First branch passed verification at `verified_at_us` and linearly cancelled the second
    /// branch (if still live) at `loser_cancelled_at_us`.
    FirstWon {
        winner: AOut,
        loser_cancel: Option<BCancel>,
        verified_at_us: u64,
        loser_cancelled_at_us: Option<u64>,
        other_failure: Option<BranchFailure<BErr>>,
    },
    /// Second branch passed verification at `verified_at_us` and linearly cancelled the first
    /// branch (if still live) at `loser_cancelled_at_us`.
    SecondWon {
        winner: BOut,
        loser_cancel: Option<ACancel>,
        verified_at_us: u64,
        loser_cancelled_at_us: Option<u64>,
        other_failure: Option<BranchFailure<AErr>>,
    },
    /// Both branches failed or were rejected by their verification predicates.
    BothFailed {
        first: BranchFailure<AErr>,
        second: BranchFailure<BErr>,
        finished_at_us: u64,
    },
    /// Neither branch reached a verified win before exhausting the bounded schedule or `max_steps`.
    StepBudgetExhausted { steps_taken: u32, max_steps: u32 },
}

/// Outcome of a single incremental step on [`VerifiedRace::step_with`].
#[derive(Debug)]
pub enum RaceProgress<A: RaceBranch, B: RaceBranch> {
    /// Race is still active; continue stepping with the updated stackless [`VerifiedRace`].
    Pending(VerifiedRace<A, B>),
    /// Race concluded with a terminal [`RaceVerdict`].
    Finished(
        RaceVerdict<
            A::Output,
            B::Output,
            A::Error,
            B::Error,
            A::CancelReceipt,
            B::CancelReceipt,
        >,
    ),
}

/// Zero-alloc stackless race state machine pairing two concurrent [`RaceBranch`]es with
/// deterministic exact-microsecond linear cancellation of the loser upon winner verification.
#[blaze::linear]
#[derive(Debug)]
pub struct VerifiedRace<A: RaceBranch, B: RaceBranch> {
    first: Option<A>,
    second: Option<B>,
    first_err: Option<BranchFailure<A::Error>>,
    second_err: Option<BranchFailure<B::Error>>,
    grace: GraceBudget,
}

impl<A: RaceBranch, B: RaceBranch> VerifiedRace<A, B> {
    /// Constructs a new stackless [`VerifiedRace`] from two branches and a bounded cleanup
    /// [`GraceBudget`].
    #[inline]
    pub const fn new(first: A, second: B, grace: GraceBudget) -> Self {
        Self {
            first: Some(first),
            second: Some(second),
            first_err: None,
            second_err: None,
            grace,
        }
    }

    /// Returns `true` if the first branch is still active.
    #[inline]
    pub const fn first_active(&self) -> bool {
        self.first.is_some()
    }

    /// Returns `true` if the second branch is still active.
    #[inline]
    pub const fn second_active(&self) -> bool {
        self.second.is_some()
    }

    /// Cancels any still-active branches externally at `now_us` (consuming `self` linearly).
    #[blaze::consumes]
    pub fn cancel_all(
        self,
        stopped: Stopped,
        now_us: u64,
    ) -> (Option<A::CancelReceipt>, Option<B::CancelReceipt>) {
        let VerifiedRace { first, second, .. } = self;
        let a = first.map(|b| b.cancel_linear(stopped, now_us));
        let b = second.map(|b| b.cancel_linear(stopped, now_us));
        (a, b)
    }

    /// Executes one deterministic step on `slot` at virtual timestamp `now_us` with zero planted
    /// bugs.
    #[blaze::consumes]
    #[inline]
    pub fn step<VF, VS>(
        self,
        slot: RaceSlot,
        now_us: u64,
        verify_first: &mut VF,
        verify_second: &mut VS,
    ) -> RaceProgress<A, B>
    where
        VF: FnMut(&A::Output) -> bool,
        VS: FnMut(&B::Output) -> bool,
    {
        self.step_with(slot, now_us, verify_first, verify_second, NoPlant)
    }

    /// Executes one deterministic step on `slot` at virtual timestamp `now_us` through the
    /// [`Planted`] seam for DST planted-bug controls.
    #[blaze::consumes]
    pub fn step_with<P, VF, VS>(
        self,
        slot: RaceSlot,
        now_us: u64,
        verify_first: &mut VF,
        verify_second: &mut VS,
        plant: P,
    ) -> RaceProgress<A, B>
    where
        P: Planted<RacePlant>,
        VF: FnMut(&A::Output) -> bool,
        VS: FnMut(&B::Output) -> bool,
    {
        let VerifiedRace { mut first, mut second, mut first_err, mut second_err, grace } = self;
        let cancel_at_us = if plant.has(RacePlant::DelayLoserCancel) {
            now_us.saturating_add(1)
        } else {
            now_us
        };

        match slot {
            RaceSlot::First => {
                if let Some(mut first_branch) = first.take() {
                    match first_branch.poll_step(now_us) {
                        BranchStep::Pending => {
                            first = Some(first_branch);
                        }
                        BranchStep::Candidate(out) => {
                            let verified =
                                plant.has(RacePlant::SkipPredicate) || verify_first(&out);
                            if verified {
                                let (loser_cancel, loser_cancelled_at_us) =
                                    if plant.has(RacePlant::SkipLoserCancel) {
                                        (None, None)
                                    } else {
                                        match second.take() {
                                            Some(loser) => (
                                                Some(loser.cancel_linear(
                                                    Stopped::cancelled(grace),
                                                    cancel_at_us,
                                                )),
                                                Some(cancel_at_us),
                                            ),
                                            None => (None, None),
                                        }
                                    };
                                return RaceProgress::Finished(RaceVerdict::FirstWon {
                                    winner: out,
                                    loser_cancel,
                                    verified_at_us: now_us,
                                    loser_cancelled_at_us,
                                    other_failure: second_err.take(),
                                });
                            }
                            let _rejected_receipt =
                                first_branch.cancel_linear(Stopped::cancelled(grace), now_us);
                            first_err =
                                Some(BranchFailure::RejectedByPredicate { at_us: now_us });
                        }
                        BranchStep::Failed(err) => {
                            first_err = Some(BranchFailure::Domain(err));
                        }
                    }
                }
            }
            RaceSlot::Second => {
                if let Some(mut second_branch) = second.take() {
                    match second_branch.poll_step(now_us) {
                        BranchStep::Pending => {
                            second = Some(second_branch);
                        }
                        BranchStep::Candidate(out) => {
                            let verified =
                                plant.has(RacePlant::SkipPredicate) || verify_second(&out);
                            if verified {
                                let (loser_cancel, loser_cancelled_at_us) =
                                    if plant.has(RacePlant::SkipLoserCancel) {
                                        (None, None)
                                    } else {
                                        match first.take() {
                                            Some(loser) => (
                                                Some(loser.cancel_linear(
                                                    Stopped::cancelled(grace),
                                                    cancel_at_us,
                                                )),
                                                Some(cancel_at_us),
                                            ),
                                            None => (None, None),
                                        }
                                    };
                                return RaceProgress::Finished(RaceVerdict::SecondWon {
                                    winner: out,
                                    loser_cancel,
                                    verified_at_us: now_us,
                                    loser_cancelled_at_us,
                                    other_failure: first_err.take(),
                                });
                            }
                            let _rejected_receipt =
                                second_branch.cancel_linear(Stopped::cancelled(grace), now_us);
                            second_err =
                                Some(BranchFailure::RejectedByPredicate { at_us: now_us });
                        }
                        BranchStep::Failed(err) => {
                            second_err = Some(BranchFailure::Domain(err));
                        }
                    }
                }
            }
        }

        if first.is_none()
            && second.is_none()
            && let (Some(fe), Some(se)) = (first_err.take(), second_err.take())
        {
            return RaceProgress::Finished(RaceVerdict::BothFailed {
                first: fe,
                second: se,
                finished_at_us: now_us,
            });
        }

        RaceProgress::Pending(VerifiedRace { first, second, first_err, second_err, grace })
    }

    /// Drives this [`VerifiedRace`] deterministically over `schedule` (bounded by `max_steps`)
    /// with zero planted bugs.
    #[blaze::consumes]
    #[inline]
    pub fn drive_schedule<VF, VS>(
        self,
        schedule: &[(RaceSlot, u64)],
        verify_first: VF,
        verify_second: VS,
        max_steps: u32,
    ) -> RaceVerdict<A::Output, B::Output, A::Error, B::Error, A::CancelReceipt, B::CancelReceipt>
    where
        VF: FnMut(&A::Output) -> bool,
        VS: FnMut(&B::Output) -> bool,
    {
        self.drive_schedule_with(schedule, verify_first, verify_second, max_steps, NoPlant)
    }

    /// Drives this [`VerifiedRace`] deterministically over `schedule` through the [`Planted`]
    /// seam (Rule 18 bounded by `max_steps`).
    #[blaze::consumes]
    pub fn drive_schedule_with<P, VF, VS>(
        self,
        schedule: &[(RaceSlot, u64)],
        mut verify_first: VF,
        mut verify_second: VS,
        max_steps: u32,
        plant: P,
    ) -> RaceVerdict<A::Output, B::Output, A::Error, B::Error, A::CancelReceipt, B::CancelReceipt>
    where
        P: Planted<RacePlant>,
        VF: FnMut(&A::Output) -> bool,
        VS: FnMut(&B::Output) -> bool,
    {
        let mut state = self;
        let mut steps_taken: u32 = 0;
        let mut last_us: u64 = 0;

        for &(slot, now_us) in schedule {
            if steps_taken >= max_steps {
                let grace = state.grace;
                let _ = state.cancel_all(Stopped::deadline(grace), last_us);
                return RaceVerdict::StepBudgetExhausted { steps_taken, max_steps };
            }
            steps_taken = steps_taken.saturating_add(1);
            last_us = now_us;
            match state.step_with(slot, now_us, &mut verify_first, &mut verify_second, plant) {
                RaceProgress::Pending(next) => state = next,
                RaceProgress::Finished(verdict) => return verdict,
            }
        }

        let grace = state.grace;
        let _ = state.cancel_all(Stopped::deadline(grace), last_us);
        RaceVerdict::StepBudgetExhausted { steps_taken, max_steps }
    }
}

impl<A: RaceBranch, B: RaceBranch> Race<A, B> {
    /// Converts this [`Race<A, B>`] into a zero-alloc stackless [`VerifiedRace<A, B>`] that
    /// linearly cancels the losing branch the exact microsecond the winning branch passes
    /// verification.
    #[blaze::consumes]
    #[inline]
    pub const fn into_verified(self, grace: GraceBudget) -> VerifiedRace<A, B> {
        VerifiedRace::new(self.first, self.second, grace)
    }

    /// Drives this [`Race<A, B>`] deterministically over `schedule` with exact-microsecond
    /// linear cancellation on verified win.
    #[blaze::consumes]
    #[inline]
    pub fn drive_verified<VF, VS>(
        self,
        grace: GraceBudget,
        schedule: &[(RaceSlot, u64)],
        verify_first: VF,
        verify_second: VS,
        max_steps: u32,
    ) -> RaceVerdict<A::Output, B::Output, A::Error, B::Error, A::CancelReceipt, B::CancelReceipt>
    where
        VF: FnMut(&A::Output) -> bool,
        VS: FnMut(&B::Output) -> bool,
    {
        self.into_verified(grace)
            .drive_schedule(schedule, verify_first, verify_second, max_steps)
    }
}
