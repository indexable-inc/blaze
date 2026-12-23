//! Stackless verified races and linear transfer handles.

use blaze_sim::{Broke, Config};

use crate::{CancelReason, FixedVec, GraceBudget, HandleSlot, Race, Stopped};

struct ReplicaTransferBranch {
    handle: crate::TransferHandle<u64>,
    ready_at_step: u8,
    steps: u8,
    valid_checksum: bool,
    fail_with: Option<u8>,
}

impl ReplicaTransferBranch {
    const fn new(
        handle_id: u32,
        slot: HandleSlot,
        payload: u64,
        ready_at_step: u8,
        valid_checksum: bool,
        fail_with: Option<u8>,
    ) -> Self {
        Self {
            handle: crate::TransferHandle::open(handle_id, slot, payload),
            ready_at_step,
            steps: 0,
            valid_checksum,
            fail_with,
        }
    }
}

impl crate::RaceBranch for ReplicaTransferBranch {
    type Output = (u64, bool);
    type Error = u8;
    type CancelReceipt = Option<crate::CancelledTransfer<u64>>;

    #[blaze::consumes]
    fn poll_step(mut self, now_us: u64) -> crate::BranchStep<Self, Self::Output, Self::Error> {
        self.steps = self.steps.saturating_add(1);
        if self.steps < self.ready_at_step {
            return crate::BranchStep::Pending(self);
        }
        let ReplicaTransferBranch { handle, valid_checksum, fail_with, .. } = self;
        if let Some(code) = fail_with {
            let _ = handle.cancel(CancelReason::Cancelled, now_us);
            return crate::BranchStep::Failed(code);
        }
        let payload = handle.commit();
        crate::BranchStep::Candidate((payload, valid_checksum))
    }

    #[blaze::consumes]
    fn cancel_linear(self, stopped: Stopped, now_us: u64) -> Self::CancelReceipt {
        Some(self.handle.cancel(stopped.reason, now_us))
    }
}

fn run_verified_race_dst<P: crate::Planted<crate::RacePlant>>(plant: P) {
    blaze_sim::check(Config::cases(200), |tape| {
        let ready_a = u8::try_from(tape.below(5, "ready_a") + 1).unwrap_or(1);
        let ready_b = u8::try_from(tape.below(5, "ready_b") + 1).unwrap_or(1);
        let valid_a = tape.below(3, "valid_a") != 0;
        let valid_b = tape.below(3, "valid_b") != 0;

        let branch_a = ReplicaTransferBranch::new(10, HandleSlot(0), 0xAA, ready_a, valid_a, None);
        let branch_b = ReplicaTransferBranch::new(20, HandleSlot(1), 0xBB, ready_b, valid_b, None);

        let mut schedule: FixedVec<(crate::RaceSlot, u64), 32> = FixedVec::new();
        let mut clock_us: u64 = 100;
        for _ in 0..32 {
            let slot = if tape.below(2, "slot") == 0 {
                crate::RaceSlot::First
            } else {
                crate::RaceSlot::Second
            };
            let delta = tape.below(50, "delta_us") + 1;
            clock_us = clock_us.saturating_add(delta);
            assert!(schedule.push((slot, clock_us)).is_ok());
        }

        let verdict = Race::new(branch_a, branch_b)
            .into_verified(GraceBudget::DEFAULT)
            .drive_schedule_with(
                schedule.as_slice(),
                |&(_payload, ok)| ok,
                |&(_payload, ok)| ok,
                64,
                plant,
            );

        match verdict {
            crate::RaceVerdict::FirstWon {
                winner: (payload, ok),
                loser_cancel,
                verified_at_us,
                loser_cancelled_at_us,
                other_failure,
            } => {
                if !ok || payload != 0xAA {
                    return Err(Broke::Oracle("verified race accepted unverified first candidate".into()));
                }
                if other_failure.is_none() {
                    if loser_cancelled_at_us != Some(verified_at_us) {
                        return Err(Broke::Oracle("loser cancellation timestamp lagged winner verification".into()));
                    }
                    let Some(Some(receipt)) = loser_cancel else {
                        return Err(Broke::Oracle("losing TransferHandle was not linearly cancelled".into()));
                    };
                    if receipt.handle_id != 20
                        || receipt.reason != CancelReason::Cancelled
                        || receipt.cancelled_at_us != verified_at_us
                    {
                        return Err(Broke::Oracle("loser TransferHandle receipt mismatch".into()));
                    }
                }
            }
            crate::RaceVerdict::SecondWon {
                winner: (payload, ok),
                loser_cancel,
                verified_at_us,
                loser_cancelled_at_us,
                other_failure,
            } => {
                if !ok || payload != 0xBB {
                    return Err(Broke::Oracle("verified race accepted unverified second candidate".into()));
                }
                if other_failure.is_none() {
                    if loser_cancelled_at_us != Some(verified_at_us) {
                        return Err(Broke::Oracle("loser cancellation timestamp lagged winner verification".into()));
                    }
                    let Some(Some(receipt)) = loser_cancel else {
                        return Err(Broke::Oracle("losing TransferHandle was not linearly cancelled".into()));
                    };
                    if receipt.handle_id != 10
                        || receipt.reason != CancelReason::Cancelled
                        || receipt.cancelled_at_us != verified_at_us
                    {
                        return Err(Broke::Oracle("loser TransferHandle receipt mismatch".into()));
                    }
                }
            }
            crate::RaceVerdict::BothFailed { .. } => {
                if valid_a || valid_b {
                    return Err(Broke::Oracle("both failed despite a valid branch".into()));
                }
            }
            crate::RaceVerdict::StepBudgetExhausted { .. } => {}
        }
        Ok(())
    });
}

#[test]
fn verified_race_exact_microsecond_linear_cancel_dst() {
    run_verified_race_dst(crate::NoPlant);
}

#[test]
#[should_panic(expected = "lagged winner verification")]
fn verified_race_planted_skip_loser_cancel_caught() {
    run_verified_race_dst(crate::RacePlant::SkipLoserCancel);
}

#[test]
#[should_panic(expected = "lagged winner verification")]
fn verified_race_planted_delay_loser_cancel_caught() {
    run_verified_race_dst(crate::RacePlant::DelayLoserCancel);
}

#[test]
#[should_panic(expected = "accepted unverified")]
fn verified_race_planted_skip_predicate_caught() {
    run_verified_race_dst(crate::RacePlant::SkipPredicate);
}
