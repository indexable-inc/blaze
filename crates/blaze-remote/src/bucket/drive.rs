//! Driver: the one loop that carries a [`Machine`]'s asks to a [`Bucket`] and its answers back,
//! handing each item the machine makes to a sink. It blocks in [`Bucket::wait`], so it is not
//! part of the sans-IO core around it ([`crate::bucket`]); it decides nothing: every choice is
//! the machine's, and every wait is bounded by an ask's deadline.

#![blaze::driver]

use blaze_own::Alloc;

use super::{Bucket, Failure, Machine, Misuse, Replies, STEPS_MOST, Step};

/// Drives `machine` on `bucket` to its end, handing each item to `sink`. A sink's refusal ends
/// the drive with the sink's [`Failure`] (a [`Failure::Sink`] in its own words, or the typed
/// refusal it met). `alloc` holds the answers between steps.
pub fn drive<'a, M: Machine<'a>>(machine: &mut M, bucket: &mut dyn Bucket<'a>, sink: &mut dyn FnMut(M::Item) -> Result<(), Failure<'a>>, alloc: Alloc<'a>) -> Result<M::Out, Failure<'a>> {
    let mut replies = Replies::new(alloc);
    // Bounded: STEPS_MOST steps, each waiting at most until the deadline of an ask in flight.
    let result = 'drive: {
        for _ in 0..STEPS_MOST {
            let now = bucket.now_ms();
            let step = machine.step(now, core::mem::replace(&mut replies, Replies::new(alloc)));
            while let Some(item) = machine.take() {
                if let Err(why) = sink(item) {
                    break 'drive Err(why);
                }
            }
            match step {
                Step::Done(out) => break 'drive out,
                Step::Ask(asked) => bucket.send(asked),
            }
            if bucket.in_flight() == 0 {
                break 'drive Err(Failure::Misused(Misuse::WaitsWithNothingAsked));
            }
            replies = bucket.wait();
            if replies.is_empty() {
                break 'drive Err(Failure::Misused(Misuse::WaitsWithNothingAsked));
            }
        }
        Err(Failure::Misused(Misuse::NoEnd { steps: STEPS_MOST }))
    };
    // Tickets restart at zero on the next drive, including after a refused item.
    let mut remaining = bucket.in_flight();
    while remaining != 0 {
        drop(bucket.wait());
        let after = bucket.in_flight();
        if after >= remaining {
            return result.and(Err(Failure::Misused(Misuse::WaitsWithNothingAsked)));
        }
        remaining = after;
    }
    result
}
