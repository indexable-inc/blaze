//! [`RecordHandler`]: deterministic transcript recorder wrapping any [`Handler`].
//!
//! Captures every `(request, outcome)` step inline in a [`FixedVec`] with zero heap allocation,
//! then converts any recorded live or simulated run directly into:
//! - an in-memory zero-IO [`Script`] via [`RecordHandler::into_script`], or
//! - copy-pasteable Rust [`Script`] unit-test source via [`RecordHandler::emit_script_source`].

use core::fmt;

use crate::fixed::FixedVec;
use crate::script::DEFAULT_SCRIPT_CAP;
use crate::{CancelReason, Handler, Perform, Request, Script, Stopped};

/// Duplicates a recorded request or answer value for [`RecordHandler`] without calling `.clone()`.
///
/// Implemented automatically for every `Copy` type; non-`Copy` recorded answers implement this
/// explicitly using their bounded/owned copy constructor.
pub trait StepCopy {
    fn copy_step(&self) -> Self;
}

impl<T: Copy> StepCopy for T {
    #[inline]
    fn copy_step(&self) -> Self {
        *self
    }
}

/// One recorded `(request, outcome)` transition captured by [`RecordHandler`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TranscriptEntry<Req, Ans> {
    /// The wrapped handler answered `req` with `ans`.
    Answered { req: Req, ans: Ans },
    /// The wrapped handler delivered external cancellation/deadline `stopped` for `req`.
    Stopped { req: Req, stopped: Stopped },
}

/// Transparent [`Handler`] wrapper that forwards every request to an inner handler `H` while
/// recording the exact `(request, outcome)` transcript inline with zero heap allocation.
pub struct RecordHandler<'h, H, Req, Ans, const N: usize = DEFAULT_SCRIPT_CAP> {
    inner: &'h mut H,
    entries: FixedVec<TranscriptEntry<Req, Ans>, N>,
    overflowed: usize,
}

impl<'h, H, Req, Ans> RecordHandler<'h, H, Req, Ans, DEFAULT_SCRIPT_CAP> {
    /// Wraps `inner` and stores up to `64` recorded transcript entries inline.
    #[inline]
    pub fn new(inner: &'h mut H) -> Self {
        Self::with_capacity(inner)
    }
}

impl<'h, H, Req, Ans, const N: usize> RecordHandler<'h, H, Req, Ans, N> {
    /// Wraps `inner` and stores up to `N` recorded transcript entries inline.
    #[inline]
    pub fn with_capacity(inner: &'h mut H) -> Self {
        Self { inner, entries: FixedVec::new(), overflowed: 0 }
    }

    /// Borrows all recorded transcript entries in execution order.
    #[inline]
    pub const fn entries(&self) -> &FixedVec<TranscriptEntry<Req, Ans>, N> {
        &self.entries
    }

    /// Number of recorded request/outcome steps.
    #[inline]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Number of steps that could not be recorded because inline capacity `N` was reached.
    #[inline]
    pub const fn overflowed(&self) -> usize {
        self.overflowed
    }

    /// Borrows the wrapped inner handler.
    #[inline]
    pub const fn inner(&self) -> &H {
        self.inner
    }

    /// Mutably borrows the wrapped inner handler.
    #[inline]
    pub fn inner_mut(&mut self) -> &mut H {
        self.inner
    }

    /// Consumes the recorder and returns the recorded entries vector.
    #[inline]
    pub fn into_entries(self) -> FixedVec<TranscriptEntry<Req, Ans>, N> {
        self.entries
    }

    /// Produces a zero-IO replayable [`Script`] from the recorded transcript.
    pub fn into_script(&self) -> Script<Req, Ans, N>
    where
        Req: StepCopy,
        Ans: StepCopy,
    {
        let mut script = Script::with_capacity();
        for entry in self.entries.iter() {
            match entry {
                TranscriptEntry::Answered { req, ans } => {
                    script.expect_answer(req.copy_step(), ans.copy_step());
                }
                TranscriptEntry::Stopped { req, stopped } => {
                    script.expect_stop(req.copy_step(), *stopped);
                }
            }
        }
        if self.overflowed != 0 {
            script.note_overflow(self.overflowed);
        }
        script
    }

    /// Emits Rust [`Script`] source for delivered outcomes. The caller's `Debug`
    /// implementations must produce Rust expressions in the replay scope.
    pub fn emit_script_source(&self, out: &mut impl fmt::Write) -> fmt::Result
    where
        Req: fmt::Debug,
        Ans: fmt::Debug,
    {
        if self.overflowed != 0 {
            return Err(fmt::Error);
        }
        if N == DEFAULT_SCRIPT_CAP {
            writeln!(out, "let mut script = Script::new();")?;
        } else {
            writeln!(out, "let mut script = Script::<_, _, {N}>::with_capacity();")?;
        }
        for entry in self.entries.iter() {
            match entry {
                TranscriptEntry::Answered { req, ans } => {
                    writeln!(out, "script.expect_answer({req:?}, {ans:?});")?;
                }
                TranscriptEntry::Stopped { req, stopped } => {
                    let ctor = match stopped.reason {
                        CancelReason::Cancelled => "Stopped::cancelled",
                        CancelReason::Deadline => "Stopped::deadline",
                    };
                    writeln!(
                        out,
                        "script.expect_stop({req:?}, {ctor}(GraceBudget {{ max_ns: {}, max_steps: {} }}));",
                        stopped.grace.max_ns, stopped.grace.max_steps
                    )?;
                }
            }
        }
        Ok(())
    }
}

/// A [`Request`] whose answer can be recorded into an owned value for [`RecordHandler`]
/// (supporting both owned answers and borrowed scratch-slice answers).
pub trait RecordableRequest: Request {
    /// Owned recorded form of [`Request::Answer`], kept in [`TranscriptEntry`].
    type Recorded;

    /// Extracts an owned recorded copy from one completed answer.
    fn record_answer(answer: &Self::Answer<'_>) -> Self::Recorded;
}

impl<H, Req, const N: usize> Handler<Req> for RecordHandler<'_, H, Req, Req::Recorded, N>
where
    H: Handler<Req>,
    Req: RecordableRequest + StepCopy,
{
    type Error = H::Error;

    fn discard(&mut self, #[blaze::consumes] request: Req) -> Result<(), Self::Error> {
        self.inner.discard(request)
    }

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        self.inner.finish_run()
    }

    fn perform<Out>(
        &mut self,
        request: Req,
        deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let req_copy = request.copy_step();
        let entries = &mut self.entries;
        let overflowed = &mut self.overflowed;
        self.inner.perform(request, |perf| match perf {
            Perform::Answered(ans) => {
                let recorded = Req::record_answer(&ans);
                if entries
                    .push(TranscriptEntry::Answered { req: req_copy, ans: recorded })
                    .is_err()
                {
                    *overflowed = overflowed.saturating_add(1);
                }
                deliver(Perform::Answered(ans))
            }
            Perform::Stopped(stopped) => {
                if entries.push(TranscriptEntry::Stopped { req: req_copy, stopped }).is_err() {
                    *overflowed = overflowed.saturating_add(1);
                }
                deliver(Perform::Stopped(stopped))
            }
        })
    }
}
