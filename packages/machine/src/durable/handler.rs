//! Live recording, deterministic replay and snapshot-driven hibernation.

use core::marker::PhantomData;

use super::codec::{decode_canonical, encoded};
use super::{
    DEFAULT_JOURNAL_CAP, DEFAULT_PAYLOAD_CAP, DurableCodec, DurableError, DurableHandlerError,
    DurableJournal, DurablePlant, DurableRequest, HibernateOutcome, JournalEntry, JournalKind, SchemaHash,
};
use crate::planted::{NoPlant, Planted};
use crate::{
    CancelAction, CancelReason, DriveBudget, DriveError, DriveOpts, GraceBudget, Handler, Machine,
    Perform, Stopped, Turn,
};

/// [`Handler`] wrapper that forwards every [`DurableRequest`] to `inner` and records every
/// `(Request, Answer)` pair into a [`DurableJournal`], with an optional step cap for clean
/// scale-to-zero hibernation.
pub struct DurableRecorder<
    'j,
    'h,
    H,
    Req,
    const MAX_ENTRIES: usize = DEFAULT_JOURNAL_CAP,
    const MAX_PAYLOAD: usize = DEFAULT_PAYLOAD_CAP,
> {
    inner: &'h mut H,
    journal: &'j mut DurableJournal<MAX_ENTRIES, MAX_PAYLOAD>,
    steps_recorded: usize,
    hibernate_after: Option<usize>,
    _req: PhantomData<fn() -> Req>,
}

impl<'j, 'h, H, Req, const E: usize, const P: usize> DurableRecorder<'j, 'h, H, Req, E, P> {
    /// Wraps `inner` and appends every completed step to `journal`.
    pub fn new(inner: &'h mut H, journal: &'j mut DurableJournal<E, P>) -> Self {
        Self {
            inner,
            journal,
            steps_recorded: 0,
            hibernate_after: None,
            _req: PhantomData,
        }
    }

    /// Configures a clean scale-to-zero hibernation trigger after `steps` recorded transitions.
    pub fn with_hibernate_after(
        inner: &'h mut H,
        journal: &'j mut DurableJournal<E, P>,
        steps: usize,
    ) -> Self {
        Self {
            inner,
            journal,
            steps_recorded: 0,
            hibernate_after: Some(steps),
            _req: PhantomData,
        }
    }

    #[inline]
    pub const fn steps_recorded(&self) -> usize {
        self.steps_recorded
    }
}

impl<H, Req, const E: usize, const P: usize> Handler<Req> for DurableRecorder<'_, '_, H, Req, E, P>
where
    H: Handler<Req>,
    Req: DurableRequest,
{
    type Error = DurableHandlerError<H::Error>;

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        self.inner.finish_run().map_err(DurableHandlerError::Inner)?;
        // A machine may terminate without ever calling perform.
        if self.steps_recorded == 0 {
            self.journal.validate_from::<Req>(0).map_err(DurableHandlerError::Durable)?;
        } else {
            // A later failed submission can leave a request after the last complete step.
            self.journal.check_tail().map_err(DurableHandlerError::Durable)?;
        }
        Ok(())
    }

    fn discard(&mut self, request: Req) -> Result<(), Self::Error> {
        self.inner.discard(request).map_err(DurableHandlerError::Inner)
    }

    fn perform<Out>(
        &mut self,
        request: Req,
        deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        if self.steps_recorded == 0 {
            if let Err(err) = self.journal.validate_from::<Req>(0) {
                self.discard(request)?;
                return Err(DurableHandlerError::Durable(err));
            }
        }
        if let Some(limit) = self.hibernate_after {
            if self.steps_recorded >= limit {
                self.discard(request)?;
                return Err(DurableHandlerError::Hibernated { steps_recorded: self.steps_recorded });
            }
        }
        let hibernate = &mut self.hibernate_after;
        record_step(self.inner, self.journal, &mut self.steps_recorded, request, |perf| {
            if matches!(&perf, Perform::Stopped(_)) {
                *hibernate = None;
            }
            deliver(perf)
        })
    }
}

// Only a specially tagged Event directly after a Request represents a stop.
fn stop_schema() -> SchemaHash {
    SchemaHash::of(b"blaze-machine:Stopped:v1")
}

fn decode_stop(bytes: &[u8]) -> Result<Stopped, DurableError> {
    let [tag, a, b, c, d, e, f, g, h, i, j, k, l] = bytes else {
        return Err(DurableError::CodecDecode { why: "Stopped requires 13 bytes" });
    };
    let grace = GraceBudget {
        max_ns: u64::from_le_bytes([*a, *b, *c, *d, *e, *f, *g, *h]),
        max_steps: u32::from_le_bytes([*i, *j, *k, *l]),
    };
    match *tag {
        0 => Ok(Stopped::cancelled(grace)),
        1 => Ok(Stopped::deadline(grace)),
        _ => Err(DurableError::CodecDecode { why: "invalid stop reason" }),
    }
}

fn paired_outcome<const P: usize>(
    seq: u64,
    next: Option<&JournalEntry<P>>,
) -> Result<Perform<&JournalEntry<P>>, DurableError> {
    let missing = DurableError::UnpairedRequest { seq };
    let entry = next.ok_or(missing)?;
    match entry.kind {
        JournalKind::Answer => Ok(Perform::Answered(entry)),
        JournalKind::Event if entry.schema_hash == stop_schema() => {
            Ok(Perform::Stopped(decode_stop(entry.payload.as_slice())?))
        }
        JournalKind::Event | JournalKind::Request => Err(missing),
    }
}

impl<const E: usize, const P: usize> DurableJournal<E, P> {
    // Direct restore has no request type, but cannot skip an uncertain effect.
    pub(super) fn validate_checkpoint_history(&self) -> Result<(), DurableError> {
        let mut entries = self.entries().iter();
        while let Some(entry) = entries.next() {
            match entry.kind {
                JournalKind::Request => {
                    let _ = paired_outcome(entry.seq, entries.next())?;
                }
                JournalKind::Event if entry.schema_hash != stop_schema() => {}
                JournalKind::Event | JournalKind::Answer => {
                    return Err(DurableError::ReplayDivergence { seq: entry.seq });
                }
            }
        }
        Ok(())
    }

    fn check_tail(&self) -> Result<(), DurableError> {
        if let Some(last) = self.entries().last() {
            if last.kind == JournalKind::Request {
                return Err(DurableError::UnpairedRequest { seq: last.seq });
            }
        }
        Ok(())
    }

    fn skip_events<Req: DurableRequest>(&self, cursor: &mut usize) -> Result<(), DurableError> {
        while let Some(entry) = self.entries().get(*cursor) {
            if entry.kind != JournalKind::Event {
                break;
            }
            // Old recorders omitted the stopped request. Never skip such
            // an event and accidentally submit that request again.
            if entry.schema_hash == stop_schema()
                || (entry.schema_hash == Req::REQ_SCHEMA_HASH && entry.payload.len() == 13)
            {
                return Err(DurableError::ReplayDivergence { seq: entry.seq });
            }
            *cursor = cursor.checked_add(1).ok_or(DurableError::JournalFull { cap: E })?;
        }
        Ok(())
    }

    fn read_step<Req: DurableRequest>(
        &self,
        cursor: &mut usize,
        request: Option<&Req>,
    ) -> Result<Option<Perform<Req::OwnedAnswer>>, DurableError> {
        self.skip_events::<Req>(cursor)?;
        let Some([req, rest @ ..]) = self.entries().get(*cursor..) else {
            return Ok(None);
        };
        if req.kind != JournalKind::Request {
            return Err(DurableError::ReplayDivergence { seq: req.seq });
        }
        if req.schema_hash != Req::REQ_SCHEMA_HASH {
            return Err(DurableError::SchemaMismatch {
                expected: Req::REQ_SCHEMA_HASH,
                actual: req.schema_hash,
            });
        }
        if let Some(request) = request {
            let mut buf = [0u8; P];
            let len = request.encode_request(&mut buf)?;
            if req.payload.as_slice() != encoded(&buf, len)? {
                return Err(DurableError::ReplayDivergence { seq: req.seq });
            }
        }
        match paired_outcome(req.seq, rest.first())? {
            Perform::Stopped(stop) => Ok(Some(Perform::Stopped(stop))),
            Perform::Answered(ans) => {
                for expected in [Req::ANS_SCHEMA_HASH, Req::OwnedAnswer::SCHEMA_HASH] {
                    if ans.schema_hash != expected {
                        return Err(DurableError::SchemaMismatch { expected, actual: ans.schema_hash });
                    }
                }
                let answer = decode_canonical::<Req::OwnedAnswer, P>(ans.payload.as_slice())?;
                Ok(Some(Perform::Answered(answer)))
            }
        }
    }

    // A later event must never hide an uncertain effect. During replay the
    // cursor already covers verified steps, so only inspect the remaining suffix.
    fn validate_from<Req: DurableRequest>(&self, mut cursor: usize) -> Result<(), DurableError> {
        while self.read_step::<Req>(&mut cursor, None)?.is_some() {
            cursor = cursor.checked_add(2).ok_or(DurableError::JournalFull { cap: E })?;
        }
        Ok(())
    }
}

fn record_step<H, Req, Out, const E: usize, const P: usize>(
    inner: &mut H,
    journal: &mut DurableJournal<E, P>,
    steps: &mut usize,
    request: Req,
    deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
) -> Result<Out, DurableHandlerError<H::Error>>
where
    H: Handler<Req>,
    Req: DurableRequest,
{
    // Reserve both slots before IO. An uncertain effect (handler or answer
    // codec failure) leaves an unmatched Request, blocking automatic retries.
    let mut begin = || {
        journal.check_tail()?;
        let full = DurableError::JournalFull { cap: E };
        let next = steps.checked_add(1).ok_or(full)?;
        if journal.len().checked_add(2).ok_or(full)? > E {
            return Err(full);
        }
        if Req::ANS_SCHEMA_HASH != Req::OwnedAnswer::SCHEMA_HASH {
            return Err(DurableError::SchemaMismatch {
                expected: Req::ANS_SCHEMA_HASH,
                actual: Req::OwnedAnswer::SCHEMA_HASH,
            });
        }
        let mut buf = [0u8; P];
        let len = request.encode_request(&mut buf)?;
        journal.append(Req::REQ_SCHEMA_HASH, JournalKind::Request, encoded(&buf, len)?)?;
        Ok(next)
    };
    let next = match begin() {
        Ok(next) => next,
        Err(err) => {
            inner.discard(request).map_err(DurableHandlerError::Inner)?;
            return Err(DurableHandlerError::Durable(err));
        }
    };
    let out = inner.perform(request, |perf| {
        match &perf {
            Perform::Answered(ans) => {
                let mut buf = [0u8; P];
                let len = Req::encode_answer(ans, &mut buf)?;
                let bytes = encoded(&buf, len)?;
                let owned = decode_canonical::<Req::OwnedAnswer, P>(bytes)?;
                let _ = journal.append(Req::ANS_SCHEMA_HASH, JournalKind::Answer, bytes)?;
                return Ok(Req::deliver_owned(owned, deliver));
            }
            Perform::Stopped(stopped) => {
                let tag = match stopped.reason {
                    CancelReason::Cancelled => 0,
                    CancelReason::Deadline => 1,
                };
                let [a, b, c, d, e, f, g, h] = stopped.grace.max_ns.to_le_bytes();
                let [i, j, k, l] = stopped.grace.max_steps.to_le_bytes();
                let ev = [tag, a, b, c, d, e, f, g, h, i, j, k, l];
                let _ = journal.append(stop_schema(), JournalKind::Event, &ev)?;
            }
        }
        Ok(deliver(perf))
    }).map_err(DurableHandlerError::Inner)?.map_err(DurableHandlerError::Durable)?;
    *steps = next;
    Ok(out)
}

/// Deterministic replay-then-live [`Handler`] backed by a restored [`DurableJournal`].
///
/// Replays every previously recorded `(Request, Answer)` pair directly from `journal` without
/// submitting IO to `inner` (strictly verifying each replayed request's schema hash and encoded payload),
/// then seamlessly switches to live execution against `inner` while continuing to append new
/// transitions to `journal`!
pub struct DurableReplayHandler<
    'j,
    'h,
    H,
    Req,
    P: Planted<DurablePlant> = NoPlant,
    const MAX_ENTRIES: usize = DEFAULT_JOURNAL_CAP,
    const MAX_PAYLOAD: usize = DEFAULT_PAYLOAD_CAP,
> {
    inner: &'h mut H,
    journal: &'j mut DurableJournal<MAX_ENTRIES, MAX_PAYLOAD>,
    cursor: usize,
    replayed_steps: usize,
    live_steps: usize,
    hibernate_after_total: Option<usize>,
    plant: P,
    _req: PhantomData<fn() -> Req>,
}

impl<'j, 'h, H, Req, const E: usize, const P: usize>
    DurableReplayHandler<'j, 'h, H, Req, NoPlant, E, P>
{
    pub fn new(inner: &'h mut H, journal: &'j mut DurableJournal<E, P>) -> Self {
        Self::with_plant(inner, journal, NoPlant)
    }
}

impl<'j, 'h, H, Req, Pl: Planted<DurablePlant>, const E: usize, const P: usize>
    DurableReplayHandler<'j, 'h, H, Req, Pl, E, P>
{
    pub fn with_plant(
        inner: &'h mut H,
        journal: &'j mut DurableJournal<E, P>,
        plant: Pl,
    ) -> Self {
        Self {
            inner,
            journal,
            cursor: 0,
            replayed_steps: 0,
            live_steps: 0,
            hibernate_after_total: None,
            plant,
            _req: PhantomData,
        }
    }

    /// Count both replayed and live transitions toward the hibernation limit.
    pub fn set_hibernate_after_total(&mut self, total_steps: usize) {
        self.hibernate_after_total = Some(total_steps);
    }

    /// Number of steps satisfied purely from the restored journal (zero live submissions).
    #[inline]
    pub const fn replayed_steps(&self) -> usize {
        self.replayed_steps
    }

    /// Number of new live steps executed through `inner` after replay caught up.
    #[inline]
    pub const fn live_steps(&self) -> usize {
        self.live_steps
    }
}

impl<H, Req, Pl, const E: usize, const P: usize> Handler<Req>
    for DurableReplayHandler<'_, '_, H, Req, Pl, E, P>
where
    H: Handler<Req>,
    Req: DurableRequest,
    Pl: Planted<DurablePlant>,
{
    type Error = DurableHandlerError<H::Error>;

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        // A divergent terminal state still ends the inner handler's run.
        self.inner.finish_run().map_err(DurableHandlerError::Inner)?;
        self.journal.skip_events::<Req>(&mut self.cursor).map_err(DurableHandlerError::Durable)?;
        if let Some(entry) = self.journal.entries().get(self.cursor) {
            return Err(DurableHandlerError::Durable(DurableError::ReplayDivergence {
                seq: entry.seq,
            }));
        }
        Ok(())
    }

    fn discard(&mut self, request: Req) -> Result<(), Self::Error> {
        self.inner.discard(request).map_err(DurableHandlerError::Inner)
    }

    fn perform<Out>(
        &mut self,
        request: Req,
        deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let full = || DurableHandlerError::Durable(DurableError::JournalFull { cap: E });
        let Some(total) = self.replayed_steps.checked_add(self.live_steps) else {
            self.discard(request)?;
            return Err(full());
        };
        if let Some(limit) = self.hibernate_after_total {
            if total >= limit {
                self.discard(request)?;
                // A limit can fall before an uncertain live effect in the
                // inherited suffix. Never report that journal as clean.
                self.journal.validate_from::<Req>(self.cursor).map_err(DurableHandlerError::Durable)?;
                return Err(DurableHandlerError::Hibernated { steps_recorded: total });
            }
        }
        let check = if self.plant.has(DurablePlant::IgnoreReplayMismatch) {
            None
        } else {
            Some(&request)
        };
        match self.journal.read_step(&mut self.cursor, check) {
            Err(err) => {
                self.discard(request)?;
                return Err(DurableHandlerError::Durable(err));
            }
            Ok(Some(perf)) => {
                self.discard(request)?;
                let next = self.cursor.checked_add(2).ok_or_else(full)?;
                self.replayed_steps = self.replayed_steps.checked_add(1).ok_or_else(full)?;
                self.cursor = next;
                return Ok(match perf {
                    Perform::Answered(ans) => Req::deliver_owned(ans, deliver),
                    Perform::Stopped(stop) => {
                        self.hibernate_after_total = None;
                        deliver(Perform::Stopped(stop))
                    }
                });
            }
            Ok(None) => {}
        }

        let hibernate = &mut self.hibernate_after_total;
        let out = record_step(self.inner, self.journal, &mut self.live_steps, request, |perf| {
            if matches!(&perf, Perform::Stopped(_)) {
                *hibernate = None;
            }
            deliver(perf)
        })?;
        self.cursor = self.journal.len();
        Ok(out)
    }
}

/// Drives a [`Machine`] + [`DurableCodec`] for up to `hibernate_after` steps, snapshotting the
/// paused machine state into `journal` right before returning [`HibernateOutcome::Hibernated`].
/// A nonzero checkpoint stores the waiting continuation. Its decoded
/// `start` must reissue the same pending request with the restored context.
/// Machines without this property must replay from the initial state.
/// Cleanup always runs under the original grace budget without hibernating.
pub fn drive_and_snapshot<M, Ctx, H, const E: usize, const P: usize>(
    handler: &mut H,
    cx: &mut Ctx,
    machine: M,
    journal: &mut DurableJournal<E, P>,
    suspend_point_id: u64,
    hibernate_after: Option<usize>,
    opts: DriveOpts,
) -> Result<HibernateOutcome<M::Out>, DriveError<M::Err, DurableHandlerError<H::Error>>>
where
    M: Machine<Ctx> + DurableCodec,
    M::Req: DurableRequest,
    H: Handler<M::Req>,
{
    if journal.machine_schema() != M::SCHEMA_HASH {
        return Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::SchemaMismatch {
                expected: journal.machine_schema(),
                actual: M::SCHEMA_HASH,
            },
        )));
    }
    journal.validate_from::<M::Req>(0)
        .map_err(|e| DriveError::Handler(DurableHandlerError::Durable(e)))?;
    if hibernate_after == Some(0) {
        journal.capture_state(suspend_point_id, &machine)
            .map_err(|e| DriveError::Handler(DurableHandlerError::Durable(e)))?;
        return Ok(HibernateOutcome::Hibernated { steps: 0 });
    }
    let mut turn = machine.start(cx);
    let mut budget = DriveBudget::Running { steps: 0 };
    let mut recorded = 0;
    let terminal = loop {
        match turn {
            Turn::Done(out) => break Ok(HibernateOutcome::Done(out)),
            Turn::Fail(err) => break Err(DriveError::Machine(err)),
            Turn::Ask { request, next } => {
                if hibernate_after == Some(recorded) && matches!(budget, DriveBudget::Running { .. }) {
                    handler.discard(request)
                        .map_err(|e| DriveError::Handler(DurableHandlerError::Inner(e)))?;
                    journal.capture_state(suspend_point_id, &next)
                        .map_err(|e| DriveError::Handler(DurableHandlerError::Durable(e)))?;
                    return Ok(HibernateOutcome::Hibernated { steps: recorded });
                }
                if let Err(exhausted) = budget.charge(opts) {
                    handler.discard(request)
                        .map_err(|e| DriveError::Handler(DurableHandlerError::Inner(e)))?;
                    if matches!(&exhausted, DriveError::Stopped(_)) {
                        break Err(exhausted);
                    }
                    return Err(exhausted);
                }
                let outcome = record_step(handler, journal, &mut recorded, request, |perf| match perf {
                    Perform::Answered(ans) => Ok(next.resume(ans, cx)),
                    Perform::Stopped(stopped) => {
                        let (original, notice) = budget.stop(stopped);
                        match next.on_cancel(notice, cx) {
                            CancelAction::Abandon => Err(original),
                            CancelAction::Cleanup(cleanup) => Ok(cleanup),
                        }
                    }
                }).map_err(DriveError::Handler)?;
                turn = match outcome {
                    Ok(next_turn) => next_turn,
                    Err(stopped) => break Err(DriveError::Stopped(stopped)),
                };
            }
        }
    };
    handler.finish_run().map_err(|e| DriveError::Handler(DurableHandlerError::Inner(e)))?;
    terminal
}
