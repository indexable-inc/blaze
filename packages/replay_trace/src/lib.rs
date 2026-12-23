//! Deterministic `using`-capability recording and time-travel replay (`BZTR01\0\0`).
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` compact wire format:
//! - Fixed 80-byte [`TraceHeader`] (`magic = BZTR01\0\0`, `code_id: [u8; 32]`, `event_count: u64`,
//!   `trace_blake3: [u8; 32]`) where `trace_blake3` authenticates both the header metadata and the
//!   entire canonical event stream.
//! - [`CapabilityRecorder`] deterministically records `(seq, kind, input_hash, payload_bytes)` and
//!   seals a BLAKE3-verified `BZTR01` byte stream using zero stored allocators.
//! - [`CapabilityReplayer`] verifies magic, BLAKE3 digest, framing, and monotonic sequence numbers
//!   **once on open**, serves recorded answers zero-copy in strict sequence order, fails loudly on
//!   any divergence (`KindMismatch`, `InputHashMismatch`, `UnexpectedEof`), and supports O(1)
//!   `cursor()` / `rewind_to(seq)` for time-travel reverse-step debugging.
#![cfg_attr(not(test), no_std)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(allocator_ext, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use blaze_digest::{Blake3, ct_eq};

/// Canonical 8-byte wire magic identifying a `BZTR01` capability replay trace.
pub const TRACE_MAGIC: [u8; 8] = *b"BZTR01\0\0";

/// Fixed wire size of [`TraceHeader`] in bytes (`8 + 32 + 8 + 32 = 80`).
pub const TRACE_HEADER_LEN: usize = 80;

/// Fixed per-event wire header size in bytes (`8 + 1 + 1 + 2 + 4 + 32 = 48`).
pub const EVENT_HEADER_LEN: usize = 48;

/// Hard upper bound on a single recorded capability payload (16 MiB) to prevent OOM DoS.
pub const MAX_EVENT_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;

/// Discriminant for a recorded `using`-capability answer in a `BZTR01` trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapabilityEventKind {
    ClockNowNs,
    RngBytes,
    EnvVar,
    FsRead,
    FsStat,
    NetRecv,
    ActorMsg,
    Custom(u16),
}

impl CapabilityEventKind {
    #[inline]
    const fn encode_wire(self) -> (u8, u16) {
        match self {
            Self::ClockNowNs => (0, 0),
            Self::RngBytes => (1, 0),
            Self::EnvVar => (2, 0),
            Self::FsRead => (3, 0),
            Self::FsStat => (4, 0),
            Self::NetRecv => (5, 0),
            Self::ActorMsg => (6, 0),
            Self::Custom(id) => (7, id),
        }
    }

    #[inline]
    const fn decode_wire(seq: u64, tag: u8, reserved: u8, custom_id: u16) -> Result<Self, ReplayError> {
        if reserved != 0 {
            return Err(ReplayError::MalformedEvent { seq });
        }
        match tag {
            0 if custom_id == 0 => Ok(Self::ClockNowNs),
            1 if custom_id == 0 => Ok(Self::RngBytes),
            2 if custom_id == 0 => Ok(Self::EnvVar),
            3 if custom_id == 0 => Ok(Self::FsRead),
            4 if custom_id == 0 => Ok(Self::FsStat),
            5 if custom_id == 0 => Ok(Self::NetRecv),
            6 if custom_id == 0 => Ok(Self::ActorMsg),
            0..=6 => Err(ReplayError::MalformedEvent { seq }),
            7 => Ok(Self::Custom(custom_id)),
            8..=u8::MAX => Err(ReplayError::UnknownEventKind { seq, tag }),
        }
    }
}

/// Authenticated 80-byte header at the start of every `BZTR01\0\0` capability trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceHeader {
    pub magic: [u8; 8],
    pub code_id: [u8; 32],
    pub event_count: u64,
    pub trace_blake3: [u8; 32],
}

/// Typed error returned while recording a capability trace event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordError {
    /// Payload length exceeded [`MAX_EVENT_PAYLOAD_BYTES`].
    PayloadTooLarge { len: usize, max: usize },
    /// Event sequence counter reached `u64::MAX`.
    SequenceOverflow,
    /// Underlying allocator refused buffer growth.
    Alloc(AllocFailure),
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::PayloadTooLarge { len, max } => {
                write!(f, "capability event payload ({len} bytes) exceeds limit ({max} bytes)")
            }
            Self::SequenceOverflow => write!(f, "capability trace sequence counter overflowed"),
            Self::Alloc(failure) => write!(f, "capability recorder allocation failed: {failure}"),
        }
    }
}

impl core::error::Error for RecordError {}

/// Typed error returned while opening, verifying, replaying, or rewinding a `BZTR01` trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// Input byte slice was shorter than [`TRACE_HEADER_LEN`].
    TruncatedHeader { actual_len: usize },
    /// Header magic did not match [`TRACE_MAGIC`] (`BZTR01\0\0`).
    InvalidMagic { found: [u8; 8] },
    /// Computed BLAKE3 digest did not match `header.trace_blake3` (tampered or corrupt trace).
    DigestMismatch { expected: [u8; 32], actual: [u8; 32] },
    /// Trace was recorded for a different `code_id` than requested.
    CodeIdMismatch { expected: [u8; 32], recorded: [u8; 32] },
    /// Event frame or payload ended before `event_count` events were decoded.
    TruncatedEvent { seq: u64 },
    /// Event wire header had a non-zero reserved byte or non-canonical custom ID.
    MalformedEvent { seq: u64 },
    /// Event wire header contained an unrecognized kind tag.
    UnknownEventKind { seq: u64, tag: u8 },
    /// Event payload length exceeded [`MAX_EVENT_PAYLOAD_BYTES`].
    PayloadTooLarge { seq: u64, len: u32 },
    /// Recorded event sequence number broke strict `0..event_count` ordering.
    SequenceMismatch { expected: u64, recorded: u64 },
    /// Unconsumed trailing bytes appeared after the final recorded event.
    TrailingBytes { remaining: usize },
    /// Replay requested another capability event after the end of the trace.
    UnexpectedEof { expected_seq: u64, total_events: u64 },
    /// Replayed program issued a different capability kind than recorded at `seq`.
    KindMismatch {
        seq: u64,
        expected: CapabilityEventKind,
        recorded: CapabilityEventKind,
    },
    /// Replayed program passed different capability inputs than recorded at `seq`.
    InputHashMismatch {
        seq: u64,
        expected: [u8; 32],
        recorded: [u8; 32],
    },
    /// `rewind_to(seq)` requested a sequence index past `event_count`.
    RewindOutOfBounds { requested: u64, total_events: u64 },
    /// Allocator refused allocating the verify-once event offset index.
    Alloc(AllocFailure),
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TruncatedHeader { actual_len } => write!(
                f,
                "truncated BZTR01 trace header: got {actual_len} bytes, need {TRACE_HEADER_LEN}"
            ),
            Self::InvalidMagic { .. } => write!(f, "invalid BZTR01 trace magic"),
            Self::DigestMismatch { .. } => {
                write!(f, "BZTR01 trace BLAKE3 digest mismatch (corrupt or tampered bytes)")
            }
            Self::CodeIdMismatch { .. } => write!(f, "BZTR01 trace code_id mismatch"),
            Self::TruncatedEvent { seq } => write!(f, "truncated BZTR01 event frame at seq {seq}"),
            Self::MalformedEvent { seq } => write!(f, "malformed BZTR01 event header at seq {seq}"),
            Self::UnknownEventKind { seq, tag } => {
                write!(f, "unknown BZTR01 capability event kind tag {tag} at seq {seq}")
            }
            Self::PayloadTooLarge { seq, len } => {
                write!(f, "BZTR01 event payload length {len} at seq {seq} exceeds limit")
            }
            Self::SequenceMismatch { expected, recorded } => write!(
                f,
                "BZTR01 event sequence mismatch: expected seq {expected}, found {recorded}"
            ),
            Self::TrailingBytes { remaining } => {
                write!(f, "BZTR01 trace has {remaining} unexpected trailing bytes")
            }
            Self::UnexpectedEof { expected_seq, total_events } => write!(
                f,
                "capability replay hit unexpected EOF at seq {expected_seq} (trace has {total_events} events)"
            ),
            Self::KindMismatch { seq, expected, recorded } => write!(
                f,
                "capability replay divergence at seq {seq}: expected {expected:?}, recorded {recorded:?}"
            ),
            Self::InputHashMismatch { seq, .. } => {
                write!(f, "capability replay input_hash divergence at seq {seq}")
            }
            Self::RewindOutOfBounds { requested, total_events } => write!(
                f,
                "cannot rewind capability replay to seq {requested} (trace has {total_events} events)"
            ),
            Self::Alloc(failure) => write!(f, "capability replayer allocation failed: {failure}"),
        }
    }
}

impl core::error::Error for ReplayError {}

/// Derives a canonical domain-separated BLAKE3 `input_hash` for capability call arguments.
#[must_use]
pub fn hash_capability_input(domain: &[u8], input: &[u8]) -> [u8; 32] {
    let domain_len = u64::try_from(domain.len()).unwrap_or(u64::MAX);
    let input_len = u64::try_from(input.len()).unwrap_or(u64::MAX);
    let mut h = Blake3::new();
    h.update(&TRACE_MAGIC);
    h.update(b"capability-input-v2\0");
    h.update(&domain_len.to_le_bytes());
    h.update(domain);
    h.update(&input_len.to_le_bytes());
    h.update(input);
    h.finalize()
}

fn compute_trace_blake3(code_id: &[u8; 32], event_count: u64, body: &[u8]) -> [u8; 32] {
    let mut h = Blake3::new();
    h.update(&TRACE_MAGIC);
    h.update(b"sealed-trace-v2\0");
    h.update(code_id);
    h.update(&event_count.to_le_bytes());
    h.update(body);
    h.finalize()
}

#[inline]
fn read_array<const N: usize>(bytes: &[u8], offset: usize) -> Option<[u8; N]> {
    let end = offset.checked_add(N)?;
    let slice = bytes.get(offset..end)?;
    slice.try_into().ok()
}

/// Deterministic `using`-capability event recorder producing a BLAKE3-sealed `BZTR01` byte stream.
///
/// Stores zero allocator bytes; free with [`DropWith::drop_with`] (or [`Self::into_sealed`]).
pub struct CapabilityRecorder {
    code_id: [u8; 32],
    event_count: u64,
    body: Vec<u8>,
}

impl DropWith<Alloc<'_>> for CapabilityRecorder {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.body.drop_with(alloc);
    }
}

impl fmt::Debug for CapabilityRecorder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapabilityRecorder")
            .field("event_count", &self.event_count)
            .field("body_bytes", &self.body.len())
            .finish()
    }
}

impl CapabilityRecorder {
    /// Creates an empty recorder tagged with `code_id`.
    #[inline]
    #[must_use]
    pub const fn new(code_id: [u8; 32]) -> Self {
        Self { code_id, event_count: 0, body: Vec::new() }
    }

    /// Creates a recorder with pre-reserved body byte capacity.
    pub fn try_with_capacity(code_id: [u8; 32], body_bytes: usize) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_>
    {
        let body = Vec::try_with_capacity(body_bytes)?;
        Ok(Self { code_id, event_count: 0, body })
    }

    /// Program/code identity recorded in the trace header.
    #[inline]
    #[must_use]
    pub const fn code_id(&self) -> &[u8; 32] {
        &self.code_id
    }

    /// Number of capability events recorded so far.
    #[inline]
    #[must_use]
    pub const fn event_count(&self) -> u64 {
        self.event_count
    }

    /// Appends one deterministic capability answer `(seq, kind, input_hash, payload)` and returns
    /// its assigned monotonic sequence number.
    pub fn record_event(
        &mut self,
        kind: CapabilityEventKind,
        input_hash: [u8; 32],
        payload: &[u8],
    ) -> Result<u64, RecordError>
    using alloc: Alloc<'_>
    {
        if payload.len() > MAX_EVENT_PAYLOAD_BYTES {
            return Err(RecordError::PayloadTooLarge {
                len: payload.len(),
                max: MAX_EVENT_PAYLOAD_BYTES,
            });
        }
        let Ok(payload_len_u32) = u32::try_from(payload.len()) else {
            return Err(RecordError::PayloadTooLarge {
                len: payload.len(),
                max: MAX_EVENT_PAYLOAD_BYTES,
            });
        };
        let Some(next_count) = self.event_count.checked_add(1) else {
            return Err(RecordError::SequenceOverflow);
        };
        let Some(frame_len) = EVENT_HEADER_LEN.checked_add(payload.len()) else {
            return Err(RecordError::PayloadTooLarge {
                len: payload.len(),
                max: MAX_EVENT_PAYLOAD_BYTES,
            });
        };
        self.body.try_reserve(frame_len).map_err(RecordError::Alloc)?;

        let seq = self.event_count;
        let (tag, custom_id) = kind.encode_wire();
        let mut header = [0u8; EVENT_HEADER_LEN];
        header[0..8].copy_from_slice(&seq.to_le_bytes());
        header[8] = tag;
        header[9] = 0;
        header[10..12].copy_from_slice(&custom_id.to_le_bytes());
        header[12..16].copy_from_slice(&payload_len_u32.to_le_bytes());
        header[16..48].copy_from_slice(&input_hash);

        self.body.try_extend_from_slice(&header).map_err(RecordError::Alloc)?;
        self.body.try_extend_from_slice(payload).map_err(RecordError::Alloc)?;
        self.event_count = next_count;
        Ok(seq)
    }

    /// Seals the recorded stream into a complete BLAKE3-authenticated `BZTR01\0\0` byte vector.
    pub fn seal(&self) -> Result<Vec<u8>, AllocFailure> using alloc: Alloc<'_> {
        let digest = compute_trace_blake3(&self.code_id, self.event_count, self.body.as_slice());
        let total = TRACE_HEADER_LEN.saturating_add(self.body.len());
        let mut out = LinearGuard::new(Vec::try_with_capacity(total)?, |v: Vec<u8>| {
            v.drop_with(alloc);
        });
        out.try_extend_from_slice(&TRACE_MAGIC)?;
        out.try_extend_from_slice(&self.code_id)?;
        out.try_extend_from_slice(&self.event_count.to_le_bytes())?;
        out.try_extend_from_slice(&digest)?;
        out.try_extend_from_slice(self.body.as_slice())?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Seals the trace and frees this recorder's working buffer.
    pub fn into_sealed(self) -> Result<Vec<u8>, AllocFailure> using alloc: Alloc<'_> {
        let recorder = LinearGuard::new(self, |r: Self| r.drop_with(alloc));
        recorder.seal()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct IndexedEvent {
    kind: CapabilityEventKind,
    input_hash: [u8; 32],
    payload_start: usize,
    payload_end: usize,
}

/// Verify-once, zero-copy deterministic capability replayer with O(1) time-travel rewind.
///
/// Stores zero allocator bytes; free with [`DropWith::drop_with`].
pub struct CapabilityReplayer<'a> {
    header: TraceHeader,
    bytes: &'a [u8],
    index: Vec<IndexedEvent>,
    cursor: u64,
}

impl DropWith<Alloc<'_>> for CapabilityReplayer<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.index.drop_with(alloc);
    }
}

impl fmt::Debug for CapabilityReplayer<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CapabilityReplayer")
            .field("header", &self.header)
            .field("cursor", &self.cursor)
            .finish()
    }
}

impl<'a> CapabilityReplayer<'a> {
    /// Verifies `BZTR01\0\0` magic, BLAKE3 integrity digest, framing bounds, and strict sequence
    /// ordering **once** and opens a zero-copy replay cursor at `seq = 0`.
    pub fn open(bytes: &'a [u8]) -> Result<Self, ReplayError> using alloc: Alloc<'_> {
        Self::open_inner(bytes, None)
    }

    /// Opens a `BZTR01` trace and verifies `header.code_id == expected_code_id` **before**
    /// allocating or indexing the event table.
    pub fn open_for_code(
        bytes: &'a [u8],
        expected_code_id: &[u8; 32],
    ) -> Result<Self, ReplayError>
    using alloc: Alloc<'_>
    {
        Self::open_inner(bytes, Some(expected_code_id))
    }

    fn open_inner(
        bytes: &'a [u8],
        expected_code_id: Option<&[u8; 32]>,
    ) -> Result<Self, ReplayError>
    using alloc: Alloc<'_>
    {
        let Some(hdr) = bytes.get(..TRACE_HEADER_LEN) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };
        let Some(magic) = read_array::<8>(hdr, 0) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };
        if magic != TRACE_MAGIC {
            return Err(ReplayError::InvalidMagic { found: magic });
        }
        let Some(code_id) = read_array::<32>(hdr, 8) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };
        let Some(count_bytes) = read_array::<8>(hdr, 40) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };
        let event_count = u64::from_le_bytes(count_bytes);
        let Some(trace_blake3) = read_array::<32>(hdr, 48) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };

        let Some(body) = bytes.get(TRACE_HEADER_LEN..) else {
            return Err(ReplayError::TruncatedHeader { actual_len: bytes.len() });
        };
        let actual_digest = compute_trace_blake3(&code_id, event_count, body);
        if !ct_eq(&actual_digest, &trace_blake3) {
            return Err(ReplayError::DigestMismatch {
                expected: trace_blake3,
                actual: actual_digest,
            });
        }
        if let Some(expected) = expected_code_id {
            if !ct_eq(&code_id, expected) {
                return Err(ReplayError::CodeIdMismatch { expected: *expected, recorded: code_id });
            }
        }

        // Bound allocation against actual byte length before reserving the index vector.
        let max_possible = body.len() / EVENT_HEADER_LEN;
        let Ok(event_count_usize) = usize::try_from(event_count) else {
            return Err(ReplayError::TruncatedEvent {
                seq: u64::try_from(max_possible).unwrap_or(u64::MAX),
            });
        };
        if event_count_usize > max_possible {
            return Err(ReplayError::TruncatedEvent {
                seq: u64::try_from(max_possible).unwrap_or(u64::MAX),
            });
        }

        let mut index = LinearGuard::new(
            Vec::try_with_capacity(event_count_usize).map_err(ReplayError::Alloc)?,
            |v: Vec<IndexedEvent>| v.drop_with(alloc),
        );

        let mut offset = TRACE_HEADER_LEN;
        for expected_seq in 0..event_count {
            let Some(payload_start) = offset.checked_add(EVENT_HEADER_LEN) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let Some(ehdr) = bytes.get(offset..payload_start) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let Some(seq_bytes) = read_array::<8>(ehdr, 0) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let recorded_seq = u64::from_le_bytes(seq_bytes);
            if recorded_seq != expected_seq {
                return Err(ReplayError::SequenceMismatch {
                    expected: expected_seq,
                    recorded: recorded_seq,
                });
            }
            let Some(&tag) = ehdr.get(8) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let Some(&reserved) = ehdr.get(9) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let Some(custom_bytes) = read_array::<2>(ehdr, 10) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let custom_id = u16::from_le_bytes(custom_bytes);
            let kind = CapabilityEventKind::decode_wire(expected_seq, tag, reserved, custom_id)?;

            let Some(len_bytes) = read_array::<4>(ehdr, 12) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            let payload_len_u32 = u32::from_le_bytes(len_bytes);
            let Ok(payload_len) = usize::try_from(payload_len_u32) else {
                return Err(ReplayError::PayloadTooLarge {
                    seq: expected_seq,
                    len: payload_len_u32,
                });
            };
            if payload_len > MAX_EVENT_PAYLOAD_BYTES {
                return Err(ReplayError::PayloadTooLarge {
                    seq: expected_seq,
                    len: payload_len_u32,
                });
            }

            let Some(input_hash) = read_array::<32>(ehdr, 16) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };

            let Some(payload_end) = payload_start.checked_add(payload_len) else {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            };
            if payload_end > bytes.len() {
                return Err(ReplayError::TruncatedEvent { seq: expected_seq });
            }

            index
                .try_push(IndexedEvent { kind, input_hash, payload_start, payload_end })
                .map_err(|r| ReplayError::Alloc(r.why))?;
            offset = payload_end;
        }

        if offset != bytes.len() {
            return Err(ReplayError::TrailingBytes { remaining: bytes.len() - offset });
        }

        Ok(Self {
            header: TraceHeader { magic, code_id, event_count, trace_blake3 },
            bytes,
            index: LinearGuard::dismiss(index),
            cursor: 0,
        })
    }

    /// Verified trace header.
    #[inline]
    #[must_use]
    pub const fn header(&self) -> &TraceHeader {
        &self.header
    }

    /// Current replay sequence cursor (`0..=header.event_count`).
    #[inline]
    #[must_use]
    pub const fn cursor(&self) -> u64 {
        self.cursor
    }

    /// Number of recorded events remaining from the current cursor.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> u64 {
        self.header.event_count.saturating_sub(self.cursor)
    }

    /// Peeks the next recorded [`CapabilityEventKind`] without advancing the cursor.
    #[must_use]
    pub fn peek_kind(&self) -> Option<CapabilityEventKind> {
        let idx = usize::try_from(self.cursor).ok()?;
        self.index.as_slice().get(idx).map(|entry| entry.kind)
    }

    /// Serves the next recorded capability payload in strict sequence order.
    ///
    /// Fails loudly without advancing the cursor on EOF, kind mismatch, or input hash mismatch.
    pub fn next_event(
        &mut self,
        expected_kind: CapabilityEventKind,
        input_hash: [u8; 32],
    ) -> Result<&'a [u8], ReplayError> {
        let Ok(idx) = usize::try_from(self.cursor) else {
            return Err(ReplayError::UnexpectedEof {
                expected_seq: self.cursor,
                total_events: self.header.event_count,
            });
        };
        let Some(&entry) = self.index.as_slice().get(idx) else {
            return Err(ReplayError::UnexpectedEof {
                expected_seq: self.cursor,
                total_events: self.header.event_count,
            });
        };
        if entry.kind != expected_kind {
            return Err(ReplayError::KindMismatch {
                seq: self.cursor,
                expected: expected_kind,
                recorded: entry.kind,
            });
        }
        if !ct_eq(&entry.input_hash, &input_hash) {
            return Err(ReplayError::InputHashMismatch {
                seq: self.cursor,
                expected: input_hash,
                recorded: entry.input_hash,
            });
        }
        let Some(payload) = self.bytes.get(entry.payload_start..entry.payload_end) else {
            return Err(ReplayError::TruncatedEvent { seq: self.cursor });
        };
        self.cursor = self.cursor.saturating_add(1);
        Ok(payload)
    }

    /// Rewinds (or seeks) the replay cursor to `seq` (`0..=event_count`) in O(1) for time-travel
    /// reverse-step debugging.
    pub fn rewind_to(&mut self, seq: u64) -> Result<(), ReplayError> {
        if seq > self.header.event_count {
            return Err(ReplayError::RewindOutOfBounds {
                requested: seq,
                total_events: self.header.event_count,
            });
        }
        self.cursor = seq;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;
    use blaze_own::testing::heap;
    use blaze_own::{DropWith, LinearGuard};

    use super::{
        CapabilityEventKind, CapabilityRecorder, CapabilityReplayer, ReplayError, TRACE_HEADER_LEN,
        TRACE_MAGIC, compute_trace_blake3, hash_capability_input,
    };

    #[test]
    fn capability_input_and_sealed_trace_have_distinct_hash_domains() {
        // Without role tags, LE64(24) followed by the domain equals the code ID,
        // and the empty input's length equals the zero event count.
        let domain = [0u8; 24];
        let mut code_id = [0u8; 32];
        code_id[0] = 24;
        assert_ne!(hash_capability_input(&domain, b""), compute_trace_blake3(&code_id, 0, b""));
    }

    /// Rule 23 causal test:
    /// full record -> seal `BZTR01` -> verify-once open -> deterministic replay across
    /// Clock/Rng/Fs/Net/Custom events -> `rewind_to(seq)` reverse-step reproduces identical output
    /// -> tampered byte, wrong kind, wrong `input_hash`, and EOF are ALL refused loudly.
    #[test]
    fn record_seal_replay_rewind_and_refuse_divergence_or_tamper() {
        let alloc = heap().alloc();
        let code_id = hash_capability_input(b"code", b"demo-binary-v1");

        let clock_in = hash_capability_input(b"clock", b"monotonic");
        let rng_in = hash_capability_input(b"rng", b"len=8");
        let fs_in = hash_capability_input(b"fs.read", b"/etc/config.toml");
        let net_in = hash_capability_input(b"net.recv", b"conn:42");
        let custom_in = hash_capability_input(b"custom.9", b"sensor-frame");

        let clock_ans = 1_700_000_000_123_456u64.to_le_bytes();
        let rng_ans = [0xDEu8, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33, 0x44];
        let fs_ans = b"mode = \"strict\"\n";
        let net_ans = b"HTTP/1.1 200 OK";
        let custom_ans = [0xAAu8, 0x55, 0x99];

        // 1. Record and seal into BZTR01\0\0 wire bytes.
        let sealed = LinearGuard::new(
            with alloc = alloc {
                let mut rec = LinearGuard::new(CapabilityRecorder::new(code_id), |r: CapabilityRecorder| {
                    r.drop_with(alloc);
                });
                assert_eq!(
                    rec.record_event(CapabilityEventKind::ClockNowNs, clock_in, &clock_ans)
                        .expect("record clock"),
                    0
                );
                assert_eq!(
                    rec.record_event(CapabilityEventKind::RngBytes, rng_in, &rng_ans)
                        .expect("record rng"),
                    1
                );
                assert_eq!(
                    rec.record_event(CapabilityEventKind::FsRead, fs_in, fs_ans)
                        .expect("record fs"),
                    2
                );
                assert_eq!(
                    rec.record_event(CapabilityEventKind::NetRecv, net_in, net_ans)
                        .expect("record net"),
                    3
                );
                assert_eq!(
                    rec.record_event(CapabilityEventKind::Custom(9), custom_in, &custom_ans)
                        .expect("record custom"),
                    4
                );
                assert_eq!(rec.event_count(), 5);
                rec.seal().expect("seal BZTR01")
            },
            |v: Vec<u8>| v.drop_with(alloc),
        );

        assert_eq!(sealed.as_slice().get(..TRACE_MAGIC.len()), Some(TRACE_MAGIC.as_slice()));

        // 2. Verify-once open and replay all 5 events deterministically.
        let mut replayer = LinearGuard::new(
            with alloc = alloc {
                CapabilityReplayer::open_for_code(sealed.as_slice(), &code_id)
                    .expect("valid BZTR01 trace")
            },
            |r: CapabilityReplayer<'_>| r.drop_with(alloc),
        );
        assert_eq!(replayer.header().event_count, 5);
        assert_eq!(replayer.cursor(), 0);
        assert_eq!(replayer.remaining(), 5);

        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::ClockNowNs, clock_in)
                .expect("replay clock"),
            clock_ans.as_slice()
        );
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::RngBytes, rng_in)
                .expect("replay rng"),
            rng_ans.as_slice()
        );
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::FsRead, fs_in)
                .expect("replay fs"),
            fs_ans.as_slice()
        );
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::NetRecv, net_in)
                .expect("replay net"),
            net_ans.as_slice()
        );
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::Custom(9), custom_in)
                .expect("replay custom"),
            custom_ans.as_slice()
        );
        assert_eq!(replayer.cursor(), 5);
        assert_eq!(replayer.remaining(), 0);

        // 3. Past-end call fails loudly with UnexpectedEof.
        assert_eq!(
            replayer.next_event(CapabilityEventKind::ClockNowNs, clock_in),
            Err(ReplayError::UnexpectedEof { expected_seq: 5, total_events: 5 })
        );

        // 4. Time-travel rewind_to(seq) reproduces exact earlier events.
        replayer.rewind_to(2).expect("rewind to fs read");
        assert_eq!(replayer.cursor(), 2);
        assert_eq!(replayer.peek_kind(), Some(CapabilityEventKind::FsRead));
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::FsRead, fs_in)
                .expect("replayed fs after rewind"),
            fs_ans.as_slice()
        );
        assert_eq!(
            replayer
                .next_event(CapabilityEventKind::NetRecv, net_in)
                .expect("replayed net after rewind"),
            net_ans.as_slice()
        );

        // 5. Wrong kind and wrong input_hash fail loudly without advancing cursor.
        replayer.rewind_to(1).expect("rewind to rng");
        assert_eq!(
            replayer.next_event(CapabilityEventKind::EnvVar, rng_in),
            Err(ReplayError::KindMismatch {
                seq: 1,
                expected: CapabilityEventKind::EnvVar,
                recorded: CapabilityEventKind::RngBytes,
            })
        );
        assert_eq!(replayer.cursor(), 1, "failed kind check must not advance cursor");

        let wrong_in = hash_capability_input(b"rng", b"len=16");
        assert_eq!(
            replayer.next_event(CapabilityEventKind::RngBytes, wrong_in),
            Err(ReplayError::InputHashMismatch {
                seq: 1,
                expected: wrong_in,
                recorded: rng_in,
            })
        );
        assert_eq!(replayer.cursor(), 1, "failed input_hash check must not advance cursor");

        assert_eq!(
            replayer.rewind_to(6),
            Err(ReplayError::RewindOutOfBounds { requested: 6, total_events: 5 })
        );

        // 6. Any tampered byte (payload, header code_id, or magic) is refused on open.
        let mut tampered_payload = LinearGuard::new(
            with alloc = alloc { sealed.clone_in() },
            |v: Vec<u8>| v.drop_with(alloc),
        );
        let last_idx = tampered_payload.len() - 1;
        tampered_payload.as_mut_slice()[last_idx] ^= 0x01;
        let payload_err = with alloc = alloc {
            CapabilityReplayer::open(tampered_payload.as_slice()).unwrap_err()
        };
        assert!(matches!(payload_err, ReplayError::DigestMismatch { .. }));

        let mut tampered_header = LinearGuard::new(
            with alloc = alloc { sealed.clone_in() },
            |v: Vec<u8>| v.drop_with(alloc),
        );
        tampered_header.as_mut_slice()[8] ^= 0x80;
        let header_err = with alloc = alloc {
            CapabilityReplayer::open(tampered_header.as_slice()).unwrap_err()
        };
        assert!(matches!(header_err, ReplayError::DigestMismatch { .. }));

        let mut bad_magic = LinearGuard::new(
            with alloc = alloc { sealed.clone_in() },
            |v: Vec<u8>| v.drop_with(alloc),
        );
        bad_magic.as_mut_slice()[0] = b'X';
        let magic_err = with alloc = alloc {
            CapabilityReplayer::open(bad_magic.as_slice()).unwrap_err()
        };
        assert!(matches!(magic_err, ReplayError::InvalidMagic { .. }));

        let wrong_code = hash_capability_input(b"code", b"other-binary-v2");
        let code_err = with alloc = alloc {
            CapabilityReplayer::open_for_code(sealed.as_slice(), &wrong_code).unwrap_err()
        };
        assert_eq!(
            code_err,
            ReplayError::CodeIdMismatch { expected: wrong_code, recorded: code_id }
        );

        let short_err = with alloc = alloc {
            CapabilityReplayer::open(&sealed.as_slice()[..TRACE_HEADER_LEN - 1]).unwrap_err()
        };
        assert_eq!(
            short_err,
            ReplayError::TruncatedHeader { actual_len: TRACE_HEADER_LEN - 1 }
        );
    }
}
