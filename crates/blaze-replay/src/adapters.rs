//! Deterministic record-or-replay adapters ([`ReplayClock`], [`ReplayRng`], [`ReplayEnv`]).
//!
//! Any Blaze program, actor, or sans-IO state machine taking `&mut impl ClockProvider` and/or
//! `&mut impl RngProvider` can switch between live execution (recording boundary inputs into a
//! `BZRL01` stream) and deterministic bit-for-bit replay (feeding recorded boundary inputs back
//! from a `BZRL01` stream) with **zero code changes** and **zero ambient state** (Rule 75).

#![blaze::sans_io]

use blaze_rng::SplitMix64;

use crate::log::{BoundaryEvent, LogSink, ReplayError, ReplayReader, ReplayRecorder};

/// Deterministic or host-backed monotonic clock seam (nanoseconds).
pub trait ClockProvider {
    /// Returns the next monotonic timestamp in nanoseconds.
    fn now_mono_ns(&mut self) -> Result<u64, ReplayError>;
}

/// Deterministic or host-backed randomness seam.
pub trait RngProvider {
    /// Fills `dst` completely with random bytes.
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), ReplayError>;

    /// Draws one little-endian `u64` through [`fill_bytes`](Self::fill_bytes).
    fn next_u64(&mut self) -> Result<u64, ReplayError> {
        let mut buf = [0u8; 8];
        self.fill_bytes(&mut buf)?;
        Ok(u64::from_le_bytes(buf))
    }

    /// Draws one little-endian `u32` through [`fill_bytes`](Self::fill_bytes).
    fn next_u32(&mut self) -> Result<u32, ReplayError> {
        let mut buf = [0u8; 4];
        self.fill_bytes(&mut buf)?;
        Ok(u32::from_le_bytes(buf))
    }
}

/// Deterministic synthetic monotonic clock advancing by a fixed nanosecond step per read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyntheticClock {
    current_ns: u64,
    step_ns: u64,
}

impl SyntheticClock {
    /// Creates a synthetic clock starting at `start_ns` and advancing by `step_ns` on each read.
    #[inline]
    #[must_use]
    pub const fn new(start_ns: u64, step_ns: u64) -> Self {
        Self { current_ns: start_ns, step_ns }
    }

    /// Returns the next timestamp that will be emitted without advancing.
    #[inline]
    #[must_use]
    pub const fn peek_ns(&self) -> u64 {
        self.current_ns
    }

    /// Explicitly jumps the synthetic clock forward by `delta_ns` nanoseconds.
    #[inline]
    pub fn advance_by(&mut self, delta_ns: u64) {
        self.current_ns = self.current_ns.saturating_add(delta_ns);
    }
}

impl ClockProvider for SyntheticClock {
    fn now_mono_ns(&mut self) -> Result<u64, ReplayError> {
        let ts = self.current_ns;
        self.current_ns = self.current_ns.saturating_add(self.step_ns);
        Ok(ts)
    }
}

/// Deterministic seeded PRNG backed by `blaze_rng::SplitMix64` implementing [`RngProvider`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeededRng {
    rng: SplitMix64,
}

impl SeededRng {
    /// Creates a new seeded RNG from `seed`.
    #[inline]
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { rng: SplitMix64::new(seed) }
    }

    /// Returns the underlying SplitMix64 state word.
    #[inline]
    #[must_use]
    pub const fn state(&self) -> u64 {
        self.rng.state()
    }
}

impl RngProvider for SeededRng {
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), ReplayError> {
        let mut chunks = dst.chunks_exact_mut(8);
        for chunk in &mut chunks {
            let word = self.rng.next_u64().to_le_bytes();
            chunk.copy_from_slice(&word);
        }
        let tail = chunks.into_remainder();
        if !tail.is_empty() {
            let word = self.rng.next_u64().to_le_bytes();
            for (dst, byte) in tail.iter_mut().zip(word) {
                *dst = byte;
            }
        }
        Ok(())
    }
}

/// Record-or-replay monotonic clock provider over a `BZRL01` stream.
#[derive(Debug)]
pub enum ReplayClock<'r, 'log, C, S> {
    /// Live mode: queries `live` and appends a `BoundaryEvent::ClockTick` to `recorder`.
    Record {
        live: C,
        recorder: &'r mut ReplayRecorder<S>,
    },
    /// Replay mode: reads the next `BoundaryEvent::ClockTick` from `reader` and refuses divergence.
    Replay {
        reader: &'r mut ReplayReader<'log>,
    },
}

impl<'r, 'log, C, S> ReplayClock<'r, 'log, C, S> {
    /// Constructs a live recording clock wrapping `live` and `recorder`.
    #[inline]
    pub fn recording(live: C, recorder: &'r mut ReplayRecorder<S>) -> Self {
        Self::Record { live, recorder }
    }

    /// Constructs a deterministic replay clock reading from `reader`.
    #[inline]
    pub fn replaying(reader: &'r mut ReplayReader<'log>) -> Self {
        Self::Replay { reader }
    }

    /// Returns `true` when operating in live recording mode.
    #[inline]
    #[must_use]
    pub const fn is_recording(&self) -> bool {
        matches!(self, Self::Record { .. })
    }
}

impl<C: ClockProvider, S: LogSink> ClockProvider for ReplayClock<'_, '_, C, S> {
    fn now_mono_ns(&mut self) -> Result<u64, ReplayError> {
        match self {
            ReplayClock::Record { live, recorder } => record_clock_tick(live, recorder),
            ReplayClock::Replay { reader } => replay_clock_tick(reader),
        }
    }
}

/// Record-or-replay randomness provider over a `BZRL01` stream.
#[derive(Debug)]
pub enum ReplayRng<'r, 'log, R, S> {
    /// Live mode: draws from `live` and appends a `BoundaryEvent::RngDraw` to `recorder`.
    Record {
        live: R,
        recorder: &'r mut ReplayRecorder<S>,
    },
    /// Replay mode: reads the next `BoundaryEvent::RngDraw` from `reader` and refuses divergence.
    Replay {
        reader: &'r mut ReplayReader<'log>,
    },
}

impl<'r, 'log, R, S> ReplayRng<'r, 'log, R, S> {
    /// Constructs a live recording RNG wrapping `live` and `recorder`.
    #[inline]
    pub fn recording(live: R, recorder: &'r mut ReplayRecorder<S>) -> Self {
        Self::Record { live, recorder }
    }

    /// Constructs a deterministic replay RNG reading from `reader`.
    #[inline]
    pub fn replaying(reader: &'r mut ReplayReader<'log>) -> Self {
        Self::Replay { reader }
    }

    /// Returns `true` when operating in live recording mode.
    #[inline]
    #[must_use]
    pub const fn is_recording(&self) -> bool {
        matches!(self, Self::Record { .. })
    }
}

impl<R: RngProvider, S: LogSink> RngProvider for ReplayRng<'_, '_, R, S> {
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), ReplayError> {
        match self {
            ReplayRng::Record { live, recorder } => record_rng_draw(live, recorder, dst),
            ReplayRng::Replay { reader } => replay_rng_draw(reader, dst),
        }
    }
}

/// Unified record-or-replay boundary environment sharing ONE `BZRL01` stream across interleaved
/// clock reads, RNG draws, network/actor payloads, filesystem reads, and user input.
#[derive(Debug)]
pub enum ReplayEnv<'r, 'log, C, R, S> {
    /// Live mode: calls `clock` / `rng` and records every boundary input into `recorder`.
    Record {
        clock: C,
        rng: R,
        recorder: &'r mut ReplayRecorder<S>,
    },
    /// Replay mode: serves every boundary input deterministically from `reader`.
    Replay {
        reader: &'r mut ReplayReader<'log>,
    },
}

impl<'r, 'log, C, R, S> ReplayEnv<'r, 'log, C, R, S> {
    /// Creates a live recording environment over `clock`, `rng`, and `recorder`.
    #[inline]
    pub fn recording(clock: C, rng: R, recorder: &'r mut ReplayRecorder<S>) -> Self {
        Self::Record { clock, rng, recorder }
    }

    /// Creates a deterministic replay environment reading from `reader`.
    #[inline]
    pub fn replaying(reader: &'r mut ReplayReader<'log>) -> Self {
        Self::Replay { reader }
    }

    /// Returns `true` when operating in live recording mode.
    #[inline]
    #[must_use]
    pub const fn is_recording(&self) -> bool {
        matches!(self, Self::Record { .. })
    }
}

impl<C: ClockProvider, R, S: LogSink> ClockProvider for ReplayEnv<'_, '_, C, R, S> {
    fn now_mono_ns(&mut self) -> Result<u64, ReplayError> {
        match self {
            ReplayEnv::Record { clock, recorder, .. } => record_clock_tick(clock, recorder),
            ReplayEnv::Replay { reader } => replay_clock_tick(reader),
        }
    }
}

impl<C, R: RngProvider, S: LogSink> RngProvider for ReplayEnv<'_, '_, C, R, S> {
    fn fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), ReplayError> {
        match self {
            ReplayEnv::Record { rng, recorder, .. } => record_rng_draw(rng, recorder, dst),
            ReplayEnv::Replay { reader } => replay_rng_draw(reader, dst),
        }
    }
}

impl<C, R, S: LogSink> ReplayEnv<'_, '_, C, R, S> {
    /// Records an incoming network payload in live mode or copies the recorded payload into `out`
    /// during replay, returning `(conn_id, payload_len)`.
    pub fn net_recv<F>(&mut self, live_recv: F, out: &mut [u8]) -> Result<(u64, usize), ReplayError>
    where
        F: FnOnce(&mut [u8]) -> Result<(u64, usize), ReplayError>,
    {
        match self {
            ReplayEnv::Record { recorder, .. } => {
                recorder.require_open()?;
                let (conn_id, n) = live_recv(out)?;
                let slice = out.get(..n).ok_or(ReplayError::PayloadLengthMismatch {
                    seq: crate::log::EventSeq(recorder.event_count()),
                    expected: out.len(),
                    found: n,
                })?;
                let _ = recorder.record(&BoundaryEvent::NetRecv { conn_id, payload: slice })?;
                Ok((conn_id, n))
            }
            ReplayEnv::Replay { reader } => {
                let saved = (**reader).clone();
                let expected_seq = reader.next_seq();
                let Some(rec) = reader.next_event()? else {
                    **reader = saved;
                    return Err(ReplayError::UnexpectedEndOfLog { expected_seq });
                };
                match rec.event {
                    BoundaryEvent::NetRecv { conn_id, payload } => {
                        let Some(target) = out.get_mut(..payload.len()) else {
                            **reader = saved;
                            return Err(ReplayError::PayloadLengthMismatch {
                                seq: rec.seq,
                                expected: out.len(),
                                found: payload.len(),
                            });
                        };
                        target.copy_from_slice(payload);
                        Ok((conn_id, payload.len()))
                    }
                    BoundaryEvent::ActorIngress { .. }
                    | BoundaryEvent::ClockTick { .. }
                    | BoundaryEvent::RngDraw { .. }
                    | BoundaryEvent::SyscallReturn { .. }
                    | BoundaryEvent::FsRead { .. }
                    | BoundaryEvent::UserInput { .. }
                    | BoundaryEvent::PanicMarker { .. } => {
                        **reader = saved;
                        Err(ReplayError::UnexpectedEventKind {
                            seq: rec.seq,
                            expected: "NetRecv",
                            found: rec.event.kind_name(),
                        })
                    }
                }
            }
        }
    }

    /// Records an incoming actor mailbox message in live mode or replays it into `out`, returning
    /// `(dst_actor_id, payload_len)`.
    pub fn actor_ingress<F>(&mut self, live_ingress: F, out: &mut [u8]) -> Result<(u64, usize), ReplayError>
    where
        F: FnOnce(&mut [u8]) -> Result<(u64, usize), ReplayError>,
    {
        match self {
            ReplayEnv::Record { recorder, .. } => {
                recorder.require_open()?;
                let (dst, n) = live_ingress(out)?;
                let slice = out.get(..n).ok_or(ReplayError::PayloadLengthMismatch {
                    seq: crate::log::EventSeq(recorder.event_count()),
                    expected: out.len(),
                    found: n,
                })?;
                let _ = recorder.record(&BoundaryEvent::ActorIngress { dst, payload: slice })?;
                Ok((dst, n))
            }
            ReplayEnv::Replay { reader } => {
                let saved = (**reader).clone();
                let expected_seq = reader.next_seq();
                let Some(rec) = reader.next_event()? else {
                    **reader = saved;
                    return Err(ReplayError::UnexpectedEndOfLog { expected_seq });
                };
                match rec.event {
                    BoundaryEvent::ActorIngress { dst, payload } => {
                        let Some(target) = out.get_mut(..payload.len()) else {
                            **reader = saved;
                            return Err(ReplayError::PayloadLengthMismatch {
                                seq: rec.seq,
                                expected: out.len(),
                                found: payload.len(),
                            });
                        };
                        target.copy_from_slice(payload);
                        Ok((dst, payload.len()))
                    }
                    BoundaryEvent::NetRecv { .. }
                    | BoundaryEvent::ClockTick { .. }
                    | BoundaryEvent::RngDraw { .. }
                    | BoundaryEvent::SyscallReturn { .. }
                    | BoundaryEvent::FsRead { .. }
                    | BoundaryEvent::UserInput { .. }
                    | BoundaryEvent::PanicMarker { .. } => {
                        **reader = saved;
                        Err(ReplayError::UnexpectedEventKind {
                            seq: rec.seq,
                            expected: "ActorIngress",
                            found: rec.event.kind_name(),
                        })
                    }
                }
            }
        }
    }
}

fn record_clock_tick<C: ClockProvider, S: LogSink>(
    live: &mut C,
    recorder: &mut ReplayRecorder<S>,
) -> Result<u64, ReplayError> {
    // The timestamp has fixed width. Check for offset overflow before reading the clock.
    recorder.checked_body_len(&BoundaryEvent::ClockTick { mono_ns: 0 })?;
    let mono_ns = live.now_mono_ns()?;
    let _ = recorder.record(&BoundaryEvent::ClockTick { mono_ns })?;
    Ok(mono_ns)
}

fn replay_clock_tick(reader: &mut ReplayReader<'_>) -> Result<u64, ReplayError> {
    let saved = (*reader).clone();
    let expected_seq = reader.next_seq();
    let Some(rec) = reader.next_event()? else {
        *reader = saved;
        return Err(ReplayError::UnexpectedEndOfLog { expected_seq });
    };
    match rec.event {
        BoundaryEvent::ClockTick { mono_ns } => Ok(mono_ns),
        BoundaryEvent::NetRecv { .. }
        | BoundaryEvent::ActorIngress { .. }
        | BoundaryEvent::RngDraw { .. }
        | BoundaryEvent::SyscallReturn { .. }
        | BoundaryEvent::FsRead { .. }
        | BoundaryEvent::UserInput { .. }
        | BoundaryEvent::PanicMarker { .. } => {
            *reader = saved;
            Err(ReplayError::UnexpectedEventKind {
                seq: rec.seq,
                expected: "ClockTick",
                found: rec.event.kind_name(),
            })
        }
    }
}

fn record_rng_draw<R: RngProvider, S: LogSink>(
    live: &mut R,
    recorder: &mut ReplayRecorder<S>,
    dst: &mut [u8],
) -> Result<(), ReplayError> {
    // The draw size is known before advancing the live RNG or modifying the caller's buffer.
    recorder.checked_body_len(&BoundaryEvent::RngDraw { bytes: dst })?;
    live.fill_bytes(dst)?;
    let _ = recorder.record(&BoundaryEvent::RngDraw { bytes: dst })?;
    Ok(())
}

fn replay_rng_draw(reader: &mut ReplayReader<'_>, dst: &mut [u8]) -> Result<(), ReplayError> {
    let saved = (*reader).clone();
    let expected_seq = reader.next_seq();
    let Some(rec) = reader.next_event()? else {
        *reader = saved;
        return Err(ReplayError::UnexpectedEndOfLog { expected_seq });
    };
    match rec.event {
        BoundaryEvent::RngDraw { bytes } => {
            if bytes.len() != dst.len() {
                *reader = saved;
                return Err(ReplayError::PayloadLengthMismatch {
                    seq: rec.seq,
                    expected: dst.len(),
                    found: bytes.len(),
                });
            }
            dst.copy_from_slice(bytes);
            Ok(())
        }
        BoundaryEvent::NetRecv { .. }
        | BoundaryEvent::ActorIngress { .. }
        | BoundaryEvent::ClockTick { .. }
        | BoundaryEvent::SyscallReturn { .. }
        | BoundaryEvent::FsRead { .. }
        | BoundaryEvent::UserInput { .. }
        | BoundaryEvent::PanicMarker { .. } => {
            *reader = saved;
            Err(ReplayError::UnexpectedEventKind {
                seq: rec.seq,
                expected: "RngDraw",
                found: rec.event.kind_name(),
            })
        }
    }
}
