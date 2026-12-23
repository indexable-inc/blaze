//! [`Script`]: deterministic unit-test [`Handler`] that drives any [`crate::Machine`] from an
//! explicit inline list of expected requests and scripted answers (or injected cancellations) with
//! zero simulator, zero allocator, and zero dependencies.

use core::fmt;

use crate::fixed::FixedVec;
use crate::{Handler, Perform, Request, Stopped};

/// Default inline step capacity of [`Script`] and [`crate::RecordHandler`].
pub const DEFAULT_SCRIPT_CAP: usize = 64;

/// One expected step in a [`Script`].
#[derive(Debug)]
pub struct Expect<Req, Ans> {
    pub request: Req,
    pub outcome: Perform<Ans>,
}

impl<Req, Ans> Expect<Req, Ans> {
    /// Expects `request` and delivers `answer`.
    #[inline]
    pub const fn answer(request: Req, answer: Ans) -> Self {
        Self { request, outcome: Perform::Answered(answer) }
    }

    /// Expects `request` and injects external cancellation / deadline expiry `stopped`.
    #[inline]
    pub const fn stop(request: Req, stopped: Stopped) -> Self {
        Self { request, outcome: Perform::Stopped(stopped) }
    }
}

/// Typed mismatch failure produced by [`Script`], naming the exact step index.
#[derive(PartialEq, Eq, Debug)]
pub enum ScriptError<Req> {
    /// Machine emitted a request after the script had no more expected steps.
    UnexpectedRequest { step: usize, actual: Req },
    /// Machine emitted a different request than the script expected at `step`.
    Mismatch { step: usize, expected: Req, actual: Req },
    /// Machine terminated early while `remaining` scripted steps were never performed.
    UnconsumedSteps { step: usize, remaining: usize },
    /// Script exceeded its fixed inline capacity `cap` by `dropped` step(s).
    CapacityExceeded { cap: usize, dropped: usize },
}

impl<Req: fmt::Debug> fmt::Display for ScriptError<Req> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScriptError::UnexpectedRequest { step, actual } => {
                write!(f, "script step {step}: unexpected request {actual:?} after end of script")
            }
            ScriptError::Mismatch { step, expected, actual } => {
                write!(f, "script step {step}: expected {expected:?}, got {actual:?}")
            }
            ScriptError::UnconsumedSteps { step, remaining } => {
                write!(f, "script ended at step {step} with {remaining} unconsumed step(s)")
            }
            ScriptError::CapacityExceeded { cap, dropped } => {
                write!(f, "script exceeded inline capacity {cap} by {dropped} step(s)")
            }
        }
    }
}

/// Deterministic scripted [`Handler`] backed by an inline [`FixedVec`] (zero allocation).
pub struct Script<Req, Ans, const N: usize = DEFAULT_SCRIPT_CAP> {
    steps: FixedVec<Option<Expect<Req, Ans>>, N>,
    cursor: usize,
    overflowed: usize,
}

impl<Req, Ans> Script<Req, Ans, DEFAULT_SCRIPT_CAP> {
    /// Creates an empty script with default inline capacity (`64` steps).
    #[inline]
    pub const fn new() -> Self {
        Self::with_capacity()
    }
}

impl<Req, Ans, const N: usize> Script<Req, Ans, N> {
    /// Creates an empty script with compile-time inline capacity `N`.
    #[inline]
    pub const fn with_capacity() -> Self {
        Self { steps: FixedVec::new(), cursor: 0, overflowed: 0 }
    }

    /// Appends one expected `(request, answer)` step; records overflow cleanly if full.
    #[inline]
    pub fn expect_answer(#[blaze::consumes] &mut self, #[blaze::consumes] request: Req, answer: Ans) {
        if self.try_expect_answer(request, answer).is_err() {
            self.overflowed = self.overflowed.saturating_add(1);
        }
    }

    /// Appends one expected `(request, answer)` step, returning it on overflow.
    #[inline]
    pub fn try_expect_answer(
        #[blaze::consumes] &mut self,
        #[blaze::consumes] request: Req,
        answer: Ans,
    ) -> Result<(), Expect<Req, Ans>> {
        if let Err(Some(step)) = self.steps.try_push(Some(Expect::answer(request, answer))) {
            return Err(step);
        }
        Ok(())
    }

    /// Appends one expected `(request, Stopped)` cancellation step; records overflow cleanly if
    /// full.
    #[inline]
    pub fn expect_stop(#[blaze::consumes] &mut self, #[blaze::consumes] request: Req, stopped: Stopped) {
        if self.try_expect_stop(request, stopped).is_err() {
            self.overflowed = self.overflowed.saturating_add(1);
        }
    }

    /// Appends one expected `(request, Stopped)` cancellation step, returning it on overflow.
    #[inline]
    pub fn try_expect_stop(
        #[blaze::consumes] &mut self,
        #[blaze::consumes] request: Req,
        stopped: Stopped,
    ) -> Result<(), Expect<Req, Ans>> {
        if let Err(Some(step)) = self.steps.try_push(Some(Expect::stop(request, stopped))) {
            return Err(step);
        }
        Ok(())
    }

    /// Number of steps executed so far.
    #[inline]
    pub const fn steps_run(&self) -> usize {
        self.cursor
    }

    /// Number of steps dropped due to exceeding inline capacity `N`.
    #[inline]
    pub const fn overflowed(&self) -> usize {
        self.overflowed
    }

    #[inline]
    pub(crate) fn note_overflow(&mut self, dropped: usize) {
        self.overflowed = self.overflowed.saturating_add(dropped);
    }

    /// Verifies that no steps overflowed capacity and every scripted step was executed.
    #[inline]
    pub fn finish(&self) -> Result<(), ScriptError<Req>> {
        if self.overflowed != 0 {
            return Err(ScriptError::CapacityExceeded { cap: N, dropped: self.overflowed });
        }
        let remaining = self.steps.len().saturating_sub(self.cursor);
        if remaining == 0 {
            Ok(())
        } else {
            Err(ScriptError::UnconsumedSteps { step: self.cursor, remaining })
        }
    }

    /// Consumes a script holding `#[blaze::linear]` requests, draining any unconsumed step
    /// requests via `consume_req` and returning a linear-free summary status.
    #[inline]
    #[blaze::consumes]
    pub fn finish_with(
        self,
        mut consume_req: impl FnMut(Req),
    ) -> Result<(), ScriptError<()>> {
        let Self { mut steps, cursor, overflowed } = self;
        let len = steps.len();
        while let Some(slot) = steps.pop() {
            if let Some(expect) = slot {
                consume_req(expect.request);
            }
        }
        if overflowed != 0 {
            return Err(ScriptError::CapacityExceeded { cap: N, dropped: overflowed });
        }
        let remaining = len.saturating_sub(cursor);
        if remaining == 0 {
            Ok(())
        } else {
            Err(ScriptError::UnconsumedSteps { step: cursor, remaining })
        }
    }
}

impl<Req, Ans, const N: usize> Default for Script<Req, Ans, N> {
    #[inline]
    fn default() -> Self {
        Self::with_capacity()
    }
}

impl<Req, Ans, const N: usize> Handler<Req> for Script<Req, Ans, N>
where
    Req: Request + PartialEq,
    for<'s> Ans: Into<Req::Answer<'s>>,
{
    type Error = ScriptError<Req>;

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        // A script can span runs, so only explicit finish checks the suffix.
        // Overflow invalidates even runs that never reached perform.
        if self.overflowed != 0 {
            return Err(ScriptError::CapacityExceeded { cap: N, dropped: self.overflowed });
        }
        Ok(())
    }

    fn perform<Out>(
        &mut self,
        request: Req,
        deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        if self.overflowed != 0 {
            return Err(ScriptError::CapacityExceeded { cap: N, dropped: self.overflowed });
        }
        let step = self.cursor;
        if step >= self.steps.len() {
            return Err(ScriptError::UnexpectedRequest { step, actual: request });
        }
        let next = step + 1;
        let Some(expect) = self.steps.get_mut(step).and_then(Option::take) else {
            return Err(ScriptError::UnexpectedRequest { step, actual: request });
        };
        if expect.request != request {
            // The error owns both requests. Leave this slot empty and the cursor
            // here so a failed final match cannot pass finish() or resume replay.
            return Err(ScriptError::Mismatch { step, expected: expect.request, actual: request });
        }
        let perf = match expect.outcome {
            Perform::Answered(ans) => Perform::Answered(ans.into()),
            Perform::Stopped(s) => Perform::Stopped(s),
        };
        // Conversion can unwind. Commit only once the outcome is ready to deliver.
        self.cursor = next;
        Ok(deliver(perf))
    }
}

#[cfg(test)]
#[test]
fn exhausted_script_keeps_the_last_committed_step() {
    #[derive(Debug, PartialEq, Eq)]
    struct Tick;
    impl Request for Tick {
        type Answer<'s> = ();
    }

    let mut script = Script::<Tick, (), 1>::with_capacity();
    script.expect_answer(Tick, ());
    assert_eq!(script.perform(Tick, |_| ()), Ok(()));
    assert_eq!(
        script.perform(Tick, |_| ()),
        Err(ScriptError::UnexpectedRequest { step: 1, actual: Tick })
    );
    assert_eq!(script.steps_run(), 1);
}
