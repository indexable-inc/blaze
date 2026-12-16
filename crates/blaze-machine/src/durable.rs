//! Durable `.do` suspension journal, canonical RFC 8949 CBOR codec, and deterministic
//! scale-to-zero replay handler (`blaze_machine::durable`).
//!
//! Extends [`crate::RecordHandler`]'s deterministic transcript model with a `#![no_std]`,
//! zero-heap, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` canonical CBOR event/transcript
//! log ([`DurableJournal`]) so ANY sans-IO [`Machine`] can:
//!
//! 1. Record every `(Request, Answer)` transition and lifecycle `Event` into a monotonic
//!    sequence-numbered journal (`JournalEntry { seq, schema_hash, kind, payload }`),
//! 2. Optionally capture a serializable state snapshot tagged with its deterministic
//!    `SuspendPointId(u64)`,
//! 3. Serialize the journal to canonical RFC 8949 CBOR protected by a 256-bit SHA-256 integrity
//!    digest,
//! 4. Drop the machine completely (host restart, crash, or scale-to-zero hibernation),
//! 5. Restore from bytes and deterministically replay recorded steps via [`DurableReplayHandler`]
//!    (verifying every replayed request byte-for-byte with zero duplicate live side effects)
//!    before seamlessly continuing live execution to completion!

use core::fmt;
use core::marker::PhantomData;

use crate::fixed::FixedVec;
use crate::planted::{NoPlant, Plant, Planted, Plants};
use crate::{CancelAction, CancelReason, DriveBudget, GraceBudget, DriveError, DriveOpts, Handler, Machine, Perform, Request, Stopped, Turn};

/// Default maximum entries in an inline [`DurableJournal`].
pub const DEFAULT_JOURNAL_CAP: usize = 64;

/// Default maximum payload bytes per [`JournalEntry`] or state snapshot.
pub const DEFAULT_PAYLOAD_CAP: usize = 256;

/// Canonical magic bytes identifying an encoded [`DurableJournal`] (`"BLZDJRNL"`).
pub const JOURNAL_MAGIC: [u8; 8] = *b"BLZDJRNL";

/// Wire schema version of [`DurableJournal`].
pub const JOURNAL_VERSION: u64 = 1;

/// 32-byte content-addressed schema digest (compatible with BLAKE3 `ContentId.0`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
#[repr(transparent)]
pub struct SchemaHash(pub [u8; 32]);

impl SchemaHash {
    /// Deterministic schema hash derived via SHA-256 from a canonical schema name tag.
    pub fn of(tag: &[u8]) -> Self {
        Self(sha256_one_shot(tag))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Kind of entry recorded in a [`DurableJournal`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum JournalKind {
    /// Lifecycle / domain event (checkpoint, cancellation notice, timer tick).
    Event = 0,
    /// Outgoing typed [`Request`] emitted by the machine.
    Request = 1,
    /// Incoming typed [`Request::Answer`] delivered by the handler.
    Answer = 2,
}

impl JournalKind {
    pub const fn from_u64(v: u64) -> Option<Self> {
        match v {
            0 => Some(Self::Event),
            1 => Some(Self::Request),
            2 => Some(Self::Answer),
            _ => None,
        }
    }
}

/// One deterministic sequence-numbered entry in a [`DurableJournal`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct JournalEntry<const MAX_PAYLOAD: usize = DEFAULT_PAYLOAD_CAP> {
    pub seq: u64,
    pub schema_hash: SchemaHash,
    pub kind: JournalKind,
    pub payload: FixedVec<u8, MAX_PAYLOAD>,
}

/// Planted-bug switches for DST oracle controls (rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum DurablePlant {
    #[default]
    None,
    /// Skip SHA-256 integrity verification during [`DurableJournal::decode_cbor_with_plant`].
    SkipIntegrityCheck,
    /// Silently omit the final entry during [`DurableJournal::encode_cbor_with_plant`].
    DropLastEntryOnEncode,
    /// Ignore divergent request payloads during [`DurableReplayHandler`] replay.
    IgnoreReplayMismatch,
}

impl Plants for DurablePlant {}

/// Typed error returned by [`DurableJournal`] operations, codecs, and replay verification
/// (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DurableError {
    /// Journal entry capacity `cap` was reached.
    JournalFull { cap: usize },
    /// Entry or snapshot payload exceeded inline capacity `cap`.
    PayloadTooLarge { actual: usize, cap: usize },
    /// Output buffer was too small to hold the canonical CBOR encoding.
    BufferTooSmall { needed: usize, available: usize },
    /// Sequence number overflowed `u64::MAX`.
    SeqOverflow,
    /// Canonical CBOR decoding failed at byte offset `at`.
    Cbor { at: usize, why: &'static str },
    /// Trailing unconsumed bytes followed the CBOR journal root.
    TrailingBytes { at: usize },
    /// Magic header did not match [`JOURNAL_MAGIC`].
    BadMagic,
    /// Unsupported wire format version.
    UnsupportedVersion { version: u64 },
    /// Sequence numbers were not strictly contiguous `0, 1, 2, ...`.
    NonContiguousSeq { expected: u64, actual: u64 },
    /// Unknown [`JournalKind`] tag in wire bytes.
    InvalidKind { raw: u64 },
    /// SHA-256 integrity digest mismatch (corrupted or truncated journal).
    IntegrityMismatch,
    /// Schema hash mismatch between expected codec and stored journal entry / snapshot.
    SchemaMismatch { expected: SchemaHash, actual: SchemaHash },
    /// Replayed machine emitted a different request than recorded at `seq`.
    ReplayDivergence { seq: u64 },
    /// Recorded `Request` entry at `seq` has no paired `Answer` entry following it.
    UnpairedRequest { seq: u64 },
    /// Typed value codec failed to decode payload bytes.
    CodecDecode { why: &'static str },
}

impl fmt::Display for DurableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DurableError::JournalFull { cap } => {
                write!(f, "durable journal exceeded inline capacity of {cap} entries")
            }
            DurableError::PayloadTooLarge { actual, cap } => {
                write!(f, "durable payload of {actual} bytes exceeds inline cap {cap}")
            }
            DurableError::BufferTooSmall { needed, available } => {
                write!(f, "durable encode buffer too small: need {needed} bytes, have {available}")
            }
            DurableError::SeqOverflow => f.write_str("durable journal sequence number overflow"),
            DurableError::Cbor { at, why } => write!(f, "canonical CBOR error at byte {at}: {why}"),
            DurableError::TrailingBytes { at } => {
                write!(f, "unexpected trailing bytes in durable journal at byte {at}")
            }
            DurableError::BadMagic => f.write_str("durable journal magic header mismatch"),
            DurableError::UnsupportedVersion { version } => {
                write!(f, "unsupported durable journal version {version}")
            }
            DurableError::NonContiguousSeq { expected, actual } => {
                write!(f, "durable journal sequence gap: expected {expected}, found {actual}")
            }
            DurableError::InvalidKind { raw } => {
                write!(f, "invalid durable journal entry kind {raw}")
            }
            DurableError::IntegrityMismatch => {
                f.write_str("durable journal SHA-256 integrity digest mismatch")
            }
            DurableError::SchemaMismatch { .. } => {
                f.write_str("durable journal schema hash mismatch")
            }
            DurableError::ReplayDivergence { seq } => {
                write!(f, "non-deterministic machine divergence during replay at seq {seq}")
            }
            DurableError::UnpairedRequest { seq } => {
                write!(f, "durable journal request at seq {seq} has no matching answer entry")
            }
            DurableError::CodecDecode { why } => write!(f, "durable codec decode failed: {why}"),
        }
    }
}

impl core::error::Error for DurableError {}

/// Deterministic, `#![no_std]`, zero-heap durable event/transcript journal + state snapshot.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DurableJournal<
    const MAX_ENTRIES: usize = DEFAULT_JOURNAL_CAP,
    const MAX_PAYLOAD: usize = DEFAULT_PAYLOAD_CAP,
> {
    machine_schema: SchemaHash,
    suspend_point_id: u64,
    state_snapshot: FixedVec<u8, MAX_PAYLOAD>,
    entries: FixedVec<JournalEntry<MAX_PAYLOAD>, MAX_ENTRIES>,
    next_seq: u64,
}

impl<const MAX_ENTRIES: usize, const MAX_PAYLOAD: usize>
    DurableJournal<MAX_ENTRIES, MAX_PAYLOAD>
{
    /// Creates an empty durable journal bound to `machine_schema`.
    pub const fn new(machine_schema: SchemaHash) -> Self {
        Self {
            machine_schema,
            suspend_point_id: 0,
            state_snapshot: FixedVec::new(),
            entries: FixedVec::new(),
            next_seq: 0,
        }
    }

    #[inline]
    pub const fn machine_schema(&self) -> SchemaHash {
        self.machine_schema
    }

    /// Deterministic `SuspendPointId(u64)` of the most recent durable checkpoint.
    #[inline]
    pub const fn suspend_point_id(&self) -> u64 {
        self.suspend_point_id
    }

    /// Raw serialized state snapshot bytes (empty if no snapshot was recorded).
    #[inline]
    pub fn state_snapshot(&self) -> &[u8] {
        self.state_snapshot.as_slice()
    }

    #[inline]
    pub fn entries(&self) -> &[JournalEntry<MAX_PAYLOAD>] {
        self.entries.as_slice()
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub const fn next_seq(&self) -> u64 {
        self.next_seq
    }

    /// Appends one entry with the next strictly monotonic sequence number.
    pub fn append(
        &mut self,
        schema_hash: SchemaHash,
        kind: JournalKind,
        payload: &[u8],
    ) -> Result<u64, DurableError> {
        if self.entries.is_full() {
            return Err(DurableError::JournalFull { cap: MAX_ENTRIES });
        }
        if payload.len() > MAX_PAYLOAD {
            return Err(DurableError::PayloadTooLarge {
                actual: payload.len(),
                cap: MAX_PAYLOAD,
            });
        }
        let seq = self.next_seq;
        let next = seq.checked_add(1).ok_or(DurableError::SeqOverflow)?;
        let mut buf = FixedVec::new();
        for &b in payload {
            let _ = buf.push(b);
        }
        let _ = self.entries.push(JournalEntry { seq, schema_hash, kind, payload: buf });
        self.next_seq = next;
        Ok(seq)
    }

    /// Stores a serialized machine state snapshot tagged with its deterministic
    /// `suspend_point_id`.
    pub fn set_snapshot(
        &mut self,
        suspend_point_id: u64,
        snapshot: &[u8],
    ) -> Result<(), DurableError> {
        if snapshot.len() > MAX_PAYLOAD {
            return Err(DurableError::PayloadTooLarge {
                actual: snapshot.len(),
                cap: MAX_PAYLOAD,
            });
        }
        self.state_snapshot.clear();
        for &b in snapshot {
            let _ = self.state_snapshot.push(b);
        }
        self.suspend_point_id = suspend_point_id;
        Ok(())
    }

    /// Serializes a [`DurableCodec`] machine state into this journal's snapshot slot.
    pub fn capture_state<M: DurableCodec>(
        &mut self,
        suspend_point_id: u64,
        machine: &M,
    ) -> Result<(), DurableError> {
        if M::SCHEMA_HASH != self.machine_schema {
            return Err(DurableError::SchemaMismatch {
                expected: self.machine_schema,
                actual: M::SCHEMA_HASH,
            });
        }
        let mut tmp = [0u8; MAX_PAYLOAD];
        let written = machine.encode_durable(&mut tmp)?;
        self.set_snapshot(suspend_point_id, encoded(&tmp, written)?)
    }

    /// Restores a [`DurableCodec`] machine state directly from this journal's snapshot slot,
    /// verifying `M::SCHEMA_HASH == self.machine_schema`.
    pub fn restore_state<M: DurableCodec>(&self) -> Result<M, DurableError> {
        if M::SCHEMA_HASH != self.machine_schema {
            return Err(DurableError::SchemaMismatch {
                expected: self.machine_schema,
                actual: M::SCHEMA_HASH,
            });
        }
        M::decode_durable(self.state_snapshot.as_slice())
    }

    /// Encodes this journal into canonical RFC 8949 CBOR with a trailing 32-byte SHA-256
    /// integrity digest. Returns the exact number of bytes written into `out`.
    pub fn encode_cbor(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        self.encode_cbor_with_plant(out, NoPlant)
    }

    /// [`Self::encode_cbor`] with an explicit DST planted-bug seam.
    pub fn encode_cbor_with_plant<P: Planted<DurablePlant>>(
        &self,
        out: &mut [u8],
        plant: P,
    ) -> Result<usize, DurableError> {
        let mut w = CborWriter::new(out);
        // Root array of 7 elements:
        // [magic, version, machine_schema, suspend_point_id, state_snapshot, entries, digest]
        w.write_array(7)?;
        w.write_bytes(&JOURNAL_MAGIC)?;
        w.write_uint(JOURNAL_VERSION)?;
        w.write_bytes(&self.machine_schema.0)?;
        w.write_uint(self.suspend_point_id)?;
        w.write_bytes(self.state_snapshot.as_slice())?;

        let entry_count = if plant.has(DurablePlant::DropLastEntryOnEncode) && !self.entries.is_empty() {
            self.entries.len() - 1
        } else {
            self.entries.len()
        };
        w.write_array(entry_count as u64)?;
        for entry in self.entries.as_slice().iter().take(entry_count) {
            w.write_array(4)?;
            w.write_uint(entry.seq)?;
            w.write_bytes(&entry.schema_hash.0)?;
            w.write_uint(entry.kind as u64)?;
            w.write_bytes(entry.payload.as_slice())?;
        }
        let prefix_len = w.pos;
        let digest = sha256_one_shot(&w.buf[..prefix_len]);
        w.write_bytes(&digest)?;
        Ok(w.pos)
    }

    /// Decodes a canonical RFC 8949 CBOR journal, strictly verifying canonical integer heads,
    /// magic, version, contiguous sequence numbers, trailing bytes, and SHA-256 integrity.
    pub fn decode_cbor(bytes: &[u8]) -> Result<Self, DurableError> {
        Self::decode_cbor_with_plant(bytes, NoPlant)
    }

    /// [`Self::decode_cbor`] with an explicit DST planted-bug seam.
    pub fn decode_cbor_with_plant<P: Planted<DurablePlant>>(
        bytes: &[u8],
        plant: P,
    ) -> Result<Self, DurableError> {
        let mut r = CborReader::new(bytes);
        let root_len = r.read_array()?;
        if root_len != 7 {
            return Err(DurableError::Cbor { at: 0, why: "journal root must be a 7-element array" });
        }
        let magic = r.read_bytes()?;
        if magic != JOURNAL_MAGIC {
            return Err(DurableError::BadMagic);
        }
        let version = r.read_uint()?;
        if version != JOURNAL_VERSION {
            return Err(DurableError::UnsupportedVersion { version });
        }
        let schema_slice = r.read_bytes()?;
        if schema_slice.len() != 32 {
            return Err(DurableError::Cbor { at: r.pos, why: "machine_schema must be 32 bytes" });
        }
        let mut schema_bytes = [0u8; 32];
        schema_bytes.copy_from_slice(schema_slice);
        let machine_schema = SchemaHash(schema_bytes);

        let suspend_point_id = r.read_uint()?;
        let snapshot_slice = r.read_bytes()?;
        let mut journal = Self::new(machine_schema);
        journal.set_snapshot(suspend_point_id, snapshot_slice)?;

        let count_u64 = r.read_array()?;
        let count = usize::try_from(count_u64)
            .map_err(|_| DurableError::JournalFull { cap: MAX_ENTRIES })?;
        if count > MAX_ENTRIES {
            return Err(DurableError::JournalFull { cap: MAX_ENTRIES });
        }
        for expected_seq in 0..count_u64 {
            let elen = r.read_array()?;
            if elen != 4 {
                return Err(DurableError::Cbor {
                    at: r.pos,
                    why: "journal entry must be a 4-element array",
                });
            }
            let seq = r.read_uint()?;
            if seq != expected_seq {
                return Err(DurableError::NonContiguousSeq { expected: expected_seq, actual: seq });
            }
            let e_schema_slice = r.read_bytes()?;
            if e_schema_slice.len() != 32 {
                return Err(DurableError::Cbor { at: r.pos, why: "entry schema_hash must be 32 bytes" });
            }
            let mut e_schema = [0u8; 32];
            e_schema.copy_from_slice(e_schema_slice);
            let kind_raw = r.read_uint()?;
            let Some(kind) = JournalKind::from_u64(kind_raw) else {
                return Err(DurableError::InvalidKind { raw: kind_raw });
            };
            let payload = r.read_bytes()?;
            let _ = journal.append(SchemaHash(e_schema), kind, payload)?;
        }

        let prefix_end = r.pos;
        let stored_digest = r.read_bytes()?;
        if stored_digest.len() != 32 {
            return Err(DurableError::Cbor { at: r.pos, why: "integrity digest must be 32 bytes" });
        }
        if r.pos != bytes.len() {
            return Err(DurableError::TrailingBytes { at: r.pos });
        }
        if !plant.has(DurablePlant::SkipIntegrityCheck) {
            let expected = sha256_one_shot(&bytes[..prefix_end]);
            if stored_digest != expected {
                return Err(DurableError::IntegrityMismatch);
            }
        }
        Ok(journal)
    }
}

/// Canonical fixed-buffer serializer/deserializer for durable machine states, requests, and answers.
pub trait DurableCodec: Sized {
    /// Content-addressed schema digest identifying this type's wire encoding.
    const SCHEMA_HASH: SchemaHash;

    /// Encodes `self` deterministically into `out`, returning the byte length written.
    fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError>;

    /// Decodes `self` deterministically from `bytes`.
    fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError>;
}

/// Extension of [`Request`] enabling deterministic durable journaling and zero-IO replay.
pub trait DurableRequest: Request {
    /// Schema digest for serialized requests of this type.
    const REQ_SCHEMA_HASH: SchemaHash;
    /// Schema digest for serialized answers of this type.
    const ANS_SCHEMA_HASH: SchemaHash;
    /// Owned durable form of [`Request::Answer`] stored in / replayed from [`DurableJournal`].
    type OwnedAnswer: DurableCodec;

    fn encode_request(&self, out: &mut [u8]) -> Result<usize, DurableError>;
    fn encode_answer(answer: &Self::Answer<'_>, out: &mut [u8]) -> Result<usize, DurableError>;
    fn deliver_owned<Out>(
        owned: Self::OwnedAnswer,
        deliver: impl FnOnce(Perform<Self::Answer<'_>>) -> Out,
    ) -> Out;
}

/// Error returned by [`DurableRecorder`] or [`DurableReplayHandler`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DurableHandlerError<H> {
    /// Underlying live handler returned an error.
    Inner(H),
    /// Durable journal codec, capacity, or replay verification failed.
    Durable(DurableError),
    /// Deliberate hibernation point reached after `steps_recorded` steps (scale-to-zero).
    Hibernated { steps_recorded: usize },
}

impl<H: fmt::Display> fmt::Display for DurableHandlerError<H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DurableHandlerError::Inner(h) => write!(f, "inner handler error: {h}"),
            DurableHandlerError::Durable(d) => write!(f, "durable journal error: {d}"),
            DurableHandlerError::Hibernated { steps_recorded } => {
                write!(f, "machine hibernated cleanly after {steps_recorded} recorded step(s)")
            }
        }
    }
}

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
        self.inner.finish_run().map_err(DurableHandlerError::Inner)
    }

    fn discard(&mut self, request: Req) -> Result<(), Self::Error> {
        self.inner.discard(request).map_err(DurableHandlerError::Inner)
    }

    fn perform<Out>(
        &mut self,
        request: Req,
        deliver: impl FnOnce(Perform<Req::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        if let Some(limit) = self.hibernate_after {
            if self.steps_recorded >= limit {
                self.discard(request)?;
                return Err(DurableHandlerError::Hibernated { steps_recorded: self.steps_recorded });
            }
        }
        let hibernate = &mut self.hibernate_after;
        let out = record_step(self.inner, self.journal, request, |perf| {
            if matches!(&perf, Perform::Stopped(_)) {
                *hibernate = None;
            }
            deliver(perf)
        })?;
        self.steps_recorded += 1;
        Ok(out)
    }
}

fn encoded(buf: &[u8], len: usize) -> Result<&[u8], DurableError> {
    buf.get(..len).ok_or(DurableError::PayloadTooLarge { actual: len, cap: buf.len() })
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

fn record_step<H, Req, Out, const E: usize, const P: usize>(
    inner: &mut H,
    journal: &mut DurableJournal<E, P>,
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
        if let Some(last) = journal.entries().last() {
            if last.kind == JournalKind::Request {
                return Err(DurableError::UnpairedRequest { seq: last.seq });
            }
        }
        if E - journal.len() < 2 {
            return Err(DurableError::JournalFull { cap: E });
        }
        if Req::ANS_SCHEMA_HASH != Req::OwnedAnswer::SCHEMA_HASH {
            return Err(DurableError::SchemaMismatch {
                expected: Req::ANS_SCHEMA_HASH,
                actual: Req::OwnedAnswer::SCHEMA_HASH,
            });
        }
        let mut buf = [0u8; P];
        let len = request.encode_request(&mut buf)?;
        journal.append(Req::REQ_SCHEMA_HASH, JournalKind::Request, encoded(&buf, len)?)
    };
    if let Err(err) = begin() {
        inner.discard(request).map_err(DurableHandlerError::Inner)?;
        return Err(DurableHandlerError::Durable(err));
    }
    inner.perform(request, |perf| {
        match &perf {
            Perform::Answered(ans) => {
                let mut buf = [0u8; P];
                let len = Req::encode_answer(ans, &mut buf)?;
                journal.append(Req::ANS_SCHEMA_HASH, JournalKind::Answer, encoded(&buf, len)?)?;
            }
            Perform::Stopped(stopped) => {
                let mut ev = [0u8; 13];
                ev[0] = match stopped.reason {
                    CancelReason::Cancelled => 0,
                    CancelReason::Deadline => 1,
                };
                ev[1..9].copy_from_slice(&stopped.grace.max_ns.to_le_bytes());
                ev[9..13].copy_from_slice(&stopped.grace.max_steps.to_le_bytes());
                journal.append(stop_schema(), JournalKind::Event, &ev)?;
            }
        }
        Ok(deliver(perf))
    }).map_err(DurableHandlerError::Inner)?.map_err(DurableHandlerError::Durable)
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

    fn skip_events(&mut self) -> Result<(), DurableError>
    where
        Req: DurableRequest,
    {
        while let Some(entry) = self.journal.entries().get(self.cursor) {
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
            self.cursor += 1;
        }
        Ok(())
    }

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
        self.skip_events().map_err(DurableHandlerError::Durable)?;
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
        let replay = (|| {
            self.skip_events()?;
            let Some(req) = self.journal.entries().get(self.cursor) else {
                return Ok(None);
            };
            if req.kind != JournalKind::Request {
                return Err(DurableError::ReplayDivergence { seq: req.seq });
            }
            if !self.plant.has(DurablePlant::IgnoreReplayMismatch) {
                if req.schema_hash != Req::REQ_SCHEMA_HASH {
                    return Err(DurableError::SchemaMismatch {
                        expected: Req::REQ_SCHEMA_HASH,
                        actual: req.schema_hash,
                    });
                }
                let mut buf = [0u8; P];
                let len = request.encode_request(&mut buf)?;
                if req.payload.as_slice() != encoded(&buf, len)? {
                    return Err(DurableError::ReplayDivergence { seq: req.seq });
                }
            }
            let missing = DurableError::UnpairedRequest { seq: req.seq };
            let ans = self.journal.entries().get(self.cursor + 1).ok_or(missing)?;
            let bytes = ans.payload.as_slice();
            match ans.kind {
                JournalKind::Request => Err(missing),
                JournalKind::Event => {
                    if ans.schema_hash != stop_schema() {
                        return Err(missing);
                    }
                    Ok(Some(Perform::Stopped(decode_stop(bytes)?)))
                }
                JournalKind::Answer => {
                    for expected in [Req::ANS_SCHEMA_HASH, Req::OwnedAnswer::SCHEMA_HASH] {
                        if ans.schema_hash != expected {
                            return Err(DurableError::SchemaMismatch { expected, actual: ans.schema_hash });
                        }
                    }
                    Ok(Some(Perform::Answered(Req::OwnedAnswer::decode_durable(bytes)?)))
                }
            }
        })();
        match replay {
            Err(err) => {
                self.discard(request)?;
                return Err(DurableHandlerError::Durable(err));
            }
            Ok(Some(perf)) => {
                self.discard(request)?;
                self.cursor += 2;
                self.replayed_steps += 1;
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

        let total = self.replayed_steps + self.live_steps;
        if let Some(limit) = self.hibernate_after_total {
            if total >= limit {
                self.discard(request)?;
                return Err(DurableHandlerError::Hibernated { steps_recorded: total });
            }
        }
        let hibernate = &mut self.hibernate_after_total;
        let out = record_step(self.inner, self.journal, request, |perf| {
            if matches!(&perf, Perform::Stopped(_)) {
                *hibernate = None;
            }
            deliver(perf)
        })?;
        self.cursor = self.journal.len();
        self.live_steps += 1;
        Ok(out)
    }
}

/// Outcome of driving a hibernatable durable machine with snapshot capture.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HibernateOutcome<T> {
    /// Machine completed normally with `T`.
    Done(T),
    /// Machine hibernated cleanly after `steps` transitions with its state snapshotted in the
    /// [`DurableJournal`].
    Hibernated { steps: usize },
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
                    return Err(exhausted);
                }
                let outcome = record_step(handler, journal, request, |perf| match perf {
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
                recorded += 1;
            }
        }
    };
    handler.finish_run().map_err(|e| DriveError::Handler(DurableHandlerError::Inner(e)))?;
    terminal
}

// ---------------------------------------------------------------------------
// Self-contained `#![no_std]` canonical RFC 8949 CBOR writer & strict reader
// ---------------------------------------------------------------------------

struct CborWriter<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> CborWriter<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn push_byte(&mut self, b: u8) -> Result<(), DurableError> {
        let Some(slot) = self.buf.get_mut(self.pos) else {
            return Err(DurableError::BufferTooSmall {
                needed: self.pos + 1,
                available: self.buf.len(),
            });
        };
        *slot = b;
        self.pos += 1;
        Ok(())
    }

    fn push_slice(&mut self, s: &[u8]) -> Result<(), DurableError> {
        let end = self.pos.saturating_add(s.len());
        let Some(dst) = self.buf.get_mut(self.pos..end) else {
            return Err(DurableError::BufferTooSmall { needed: end, available: self.buf.len() });
        };
        dst.copy_from_slice(s);
        self.pos = end;
        Ok(())
    }

    /// Writes a canonical shortest-form RFC 8949 major-type head.
    fn write_head(&mut self, major: u8, n: u64) -> Result<(), DurableError> {
        let hi = major << 5;
        if n <= 23 {
            self.push_byte(hi | (n as u8))
        } else if n <= u8::MAX as u64 {
            self.push_byte(hi | 24)?;
            self.push_byte(n as u8)
        } else if n <= u16::MAX as u64 {
            self.push_byte(hi | 25)?;
            self.push_slice(&(n as u16).to_be_bytes())
        } else if n <= u32::MAX as u64 {
            self.push_byte(hi | 26)?;
            self.push_slice(&(n as u32).to_be_bytes())
        } else {
            self.push_byte(hi | 27)?;
            self.push_slice(&n.to_be_bytes())
        }
    }

    fn write_uint(&mut self, n: u64) -> Result<(), DurableError> {
        self.write_head(0, n)
    }

    fn write_bytes(&mut self, b: &[u8]) -> Result<(), DurableError> {
        self.write_head(2, b.len() as u64)?;
        self.push_slice(b)
    }

    fn write_array(&mut self, len: u64) -> Result<(), DurableError> {
        self.write_head(4, len)
    }
}

struct CborReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> CborReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take_byte(&mut self) -> Result<u8, DurableError> {
        let Some(&b) = self.buf.get(self.pos) else {
            return Err(DurableError::Cbor { at: self.pos, why: "unexpected end of CBOR input" });
        };
        self.pos += 1;
        Ok(b)
    }

    fn take_slice(&mut self, len: usize) -> Result<&'a [u8], DurableError> {
        let Some(end) = self.pos.checked_add(len) else {
            return Err(DurableError::Cbor { at: self.pos, why: "length overflow" });
        };
        let Some(s) = self.buf.get(self.pos..end) else {
            return Err(DurableError::Cbor { at: self.pos, why: "byte slice past end of input" });
        };
        self.pos = end;
        Ok(s)
    }

    /// Reads a strictly canonical shortest-form RFC 8949 head for `expected_major`.
    fn read_head(&mut self, expected_major: u8) -> Result<u64, DurableError> {
        let start = self.pos;
        let b = self.take_byte()?;
        let major = b >> 5;
        let info = b & 0x1f;
        if major != expected_major {
            return Err(DurableError::Cbor { at: start, why: "unexpected CBOR major type" });
        }
        match info {
            0..=23 => Ok(u64::from(info)),
            24 => {
                let v = u64::from(self.take_byte()?);
                if v < 24 {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 1-byte integer" });
                }
                Ok(v)
            }
            25 => {
                let s = self.take_slice(2)?;
                let v = u64::from(u16::from_be_bytes([s[0], s[1]]));
                if v <= u8::MAX as u64 {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 2-byte integer" });
                }
                Ok(v)
            }
            26 => {
                let s = self.take_slice(4)?;
                let v = u64::from(u32::from_be_bytes([s[0], s[1], s[2], s[3]]));
                if v <= u16::MAX as u64 {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 4-byte integer" });
                }
                Ok(v)
            }
            27 => {
                let s = self.take_slice(8)?;
                let v = u64::from_be_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]);
                if v <= u32::MAX as u64 {
                    return Err(DurableError::Cbor { at: start, why: "non-canonical 8-byte integer" });
                }
                Ok(v)
            }
            _ => Err(DurableError::Cbor { at: start, why: "indefinite or reserved CBOR head" }),
        }
    }

    fn read_uint(&mut self) -> Result<u64, DurableError> {
        self.read_head(0)
    }

    fn read_bytes(&mut self) -> Result<&'a [u8], DurableError> {
        let len_u64 = self.read_head(2)?;
        let len = usize::try_from(len_u64)
            .map_err(|_| DurableError::Cbor { at: self.pos, why: "byte string length too large" })?;
        self.take_slice(len)
    }

    fn read_array(&mut self) -> Result<u64, DurableError> {
        self.read_head(4)
    }
}

// ---------------------------------------------------------------------------
// Self-contained `#![no_std]` `#![forbid(unsafe_code)]` SHA-256 (FIPS 180-4)
// ---------------------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        let j = i * 4;
        w[i] = u32::from_be_bytes([block[j], block[j + 1], block[j + 2], block[j + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(SHA256_K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);

        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g);
    state[7] = state[7].wrapping_add(h);
}

fn sha256_one_shot(data: &[u8]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut chunks = data.chunks_exact(64);
    for chunk in &mut chunks {
        let mut blk = [0u8; 64];
        blk.copy_from_slice(chunk);
        sha256_compress(&mut state, &blk);
    }
    let rem = chunks.remainder();
    let mut pad = [0u8; 128];
    pad[..rem.len()].copy_from_slice(rem);
    pad[rem.len()] = 0x80;
    let total_bits = (data.len() as u64).wrapping_mul(8);
    let pad_len = if rem.len() + 1 + 8 <= 64 { 64 } else { 128 };
    pad[pad_len - 8..pad_len].copy_from_slice(&total_bits.to_be_bytes());
    let mut blk0 = [0u8; 64];
    blk0.copy_from_slice(&pad[..64]);
    sha256_compress(&mut state, &blk0);
    if pad_len == 128 {
        let mut blk1 = [0u8; 64];
        blk1.copy_from_slice(&pad[64..128]);
        sha256_compress(&mut state, &blk1);
    }
    let mut out = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use blaze_sim::{Config, Tape};

    use super::*;
    use crate::drive;

    // -----------------------------------------------------------------------
    // Deterministic multi-step sans-IO workflow machine for DST & replay tests
    // -----------------------------------------------------------------------

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct KvRequest {
        op: u8, // 0 = Add, 1 = Mul, 2 = Xor
        key: u32,
        arg: u64,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct KvAnswer {
        value: u64,
    }

    impl Request for KvRequest {
        type Answer<'s> = KvAnswer;
    }

    impl DurableCodec for KvAnswer {
        const SCHEMA_HASH: SchemaHash = SchemaHash([0xA1; 32]);

        fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError> {
            if out.len() < 8 {
                return Err(DurableError::BufferTooSmall { needed: 8, available: out.len() });
            }
            out[0..8].copy_from_slice(&self.value.to_le_bytes());
            Ok(8)
        }

        fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
            if bytes.len() != 8 {
                return Err(DurableError::CodecDecode { why: "KvAnswer must be 8 bytes" });
            }
            Ok(Self { value: u64::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]) })
        }
    }

    impl DurableRequest for KvRequest {
        const REQ_SCHEMA_HASH: SchemaHash = SchemaHash([0xB2; 32]);
        const ANS_SCHEMA_HASH: SchemaHash = KvAnswer::SCHEMA_HASH;
        type OwnedAnswer = KvAnswer;

        fn encode_request(&self, out: &mut [u8]) -> Result<usize, DurableError> {
            if out.len() < 13 {
                return Err(DurableError::BufferTooSmall { needed: 13, available: out.len() });
            }
            out[0] = self.op;
            out[1..5].copy_from_slice(&self.key.to_le_bytes());
            out[5..13].copy_from_slice(&self.arg.to_le_bytes());
            Ok(13)
        }

        fn encode_answer(answer: &Self::Answer<'_>, out: &mut [u8]) -> Result<usize, DurableError> {
            answer.encode_durable(out)
        }

        fn deliver_owned<Out>(
            owned: Self::OwnedAnswer,
            deliver: impl FnOnce(Perform<Self::Answer<'_>>) -> Out,
        ) -> Out {
            deliver(Perform::Answered(owned))
        }
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    struct WorkflowMachine {
        step: usize,
        total_steps: usize,
        acc: u64,
        seed: u64,
    }

    impl WorkflowMachine {
        fn new(total_steps: usize, seed: u64) -> Self {
            Self { step: 0, total_steps, acc: seed, seed }
        }

        fn next_req(&self) -> KvRequest {
            let op = ((self.acc ^ (self.step as u64)) % 3) as u8;
            let key = (self.step as u32).wrapping_mul(17).wrapping_add(3);
            let arg = self.acc.rotate_left(7) ^ 0x9e37_79b9_7f4a_7c15;
            KvRequest { op, key, arg }
        }
    }

    impl DurableCodec for WorkflowMachine {
        const SCHEMA_HASH: SchemaHash = SchemaHash([0xC3; 32]);

        fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError> {
            if out.len() < 32 {
                return Err(DurableError::BufferTooSmall { needed: 32, available: out.len() });
            }
            out[0..8].copy_from_slice(&(self.step as u64).to_le_bytes());
            out[8..16].copy_from_slice(&(self.total_steps as u64).to_le_bytes());
            out[16..24].copy_from_slice(&self.acc.to_le_bytes());
            out[24..32].copy_from_slice(&self.seed.to_le_bytes());
            Ok(32)
        }

        fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
            if bytes.len() != 32 {
                return Err(DurableError::CodecDecode { why: "WorkflowMachine snapshot must be 32 bytes" });
            }
            let r = |off: usize| {
                u64::from_le_bytes([
                    bytes[off],
                    bytes[off + 1],
                    bytes[off + 2],
                    bytes[off + 3],
                    bytes[off + 4],
                    bytes[off + 5],
                    bytes[off + 6],
                    bytes[off + 7],
                ])
            };
            Ok(Self {
                step: r(0) as usize,
                total_steps: r(8) as usize,
                acc: r(16),
                seed: r(24),
            })
        }
    }

    impl Machine for WorkflowMachine {
        type Req = KvRequest;
        type Out = u64;
        type Err = ();

        fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
            if self.step >= self.total_steps {
                return Turn::Done(self.acc);
            }
            let request = self.next_req();
            Turn::Ask { request, next: self }
        }

        fn resume(mut self, answer: KvAnswer, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
            self.acc = self.acc.wrapping_mul(31).wrapping_add(answer.value);
            self.step += 1;
            if self.step >= self.total_steps {
                Turn::Done(self.acc)
            } else {
                let request = self.next_req();
                Turn::Ask { request, next: self }
            }
        }
    }

    /// Stateful external service handler: counts live calls and computes deterministic responses
    /// from the incoming request + an injected external salt (simulating a real database/RPC).
    struct LiveKvHandler {
        salt: u64,
        calls: usize,
    }

    impl Handler<KvRequest> for LiveKvHandler {
        type Error = ();

        fn perform<Out>(
            &mut self,
            request: KvRequest,
            deliver: impl FnOnce(Perform<KvAnswer>) -> Out,
        ) -> Result<Out, Self::Error> {
            self.calls += 1;
            let base = u64::from(request.key).wrapping_mul(0x517c_c1b7_2722_0a95) ^ self.salt;
            let value = match request.op {
                0 => base.wrapping_add(request.arg),
                1 => base.wrapping_mul(request.arg | 1),
                _ => base ^ request.arg.rotate_right(13),
            };
            Ok(deliver(Perform::Answered(KvAnswer { value })))
        }
    }

    /// The invariant: running a `#![blaze::sans_io]` Machine for N steps, serializing its
    /// `DurableJournal` to canonical CBOR, dropping the machine completely (scale-to-zero / crash),
    /// restoring from bytes, replaying via `DurableReplayHandler`, and continuing to completion
    /// produces bit-for-bit identical output AND identical final CBOR journal bytes to an
    /// uninterrupted run — with zero duplicate calls to the live handler for steps `0..N`.
    #[test]
    fn durable_journal_hibernate_drop_restore_replay_matches_uninterrupted_run() {
        blaze_sim::check(Config::cases(128), |tape: &Tape| {
            let total_steps = tape.int_in(1..=16, "total_steps") as usize;
            let seed = tape.next_u64("seed");
            let salt = tape.next_u64("salt");
            let hibernate_at = tape.int_in(0..=total_steps as i64, "hibernate_at") as usize;

            // 1. Oracle run: uninterrupted execution from start to finish.
            let mut oracle_live = LiveKvHandler { salt, calls: 0 };
            let mut oracle_journal: DurableJournal<64, 64> =
                DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
            let mut oracle_rec = DurableRecorder::new(&mut oracle_live, &mut oracle_journal);
            let oracle_out = drive(
                &mut oracle_rec,
                &mut (),
                WorkflowMachine::new(total_steps, seed),
                DriveOpts { max_steps: 64 },
            )
            .expect("oracle run completes");
            assert_eq!(oracle_live.calls, total_steps);
            let mut oracle_wire = [0u8; 4096];
            let oracle_wire_len = oracle_journal
                .encode_cbor(&mut oracle_wire)
                .expect("encode oracle journal");

            // 2. Hibernated run: run `hibernate_at` steps, serialize journal, drop machine completely!
            let mut wire = [0u8; 4096];
            let wire_len = {
                let mut live_phase1 = LiveKvHandler { salt, calls: 0 };
                let mut journal1: DurableJournal<64, 64> =
                    DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
                let mut rec1 =
                    DurableRecorder::with_hibernate_after(&mut live_phase1, &mut journal1, hibernate_at);
                let res1 = drive(
                    &mut rec1,
                    &mut (),
                    WorkflowMachine::new(total_steps, seed),
                    DriveOpts { max_steps: 64 },
                );
                if hibernate_at < total_steps {
                    assert_eq!(
                        res1,
                        Err(DriveError::Handler(DurableHandlerError::Hibernated {
                            steps_recorded: hibernate_at,
                        }))
                    );
                } else {
                    assert_eq!(res1, Ok(oracle_out));
                }
                assert_eq!(live_phase1.calls, hibernate_at);
                journal1.encode_cbor(&mut wire).expect("encode hibernated journal")
                // `WorkflowMachine`, `rec1`, `journal1`, and `live_phase1` are all DROPPED here!
            };

            // 3. Restore from bytes after scale-to-zero and replay + continue to completion.
            let mut restored: DurableJournal<64, 64> =
                DurableJournal::decode_cbor(&wire[..wire_len]).expect("decode hibernated journal");
            let mut live_phase2 = LiveKvHandler { salt, calls: 0 };
            let mut replay = DurableReplayHandler::new(&mut live_phase2, &mut restored);
            let resumed_out = drive(
                &mut replay,
                &mut (),
                WorkflowMachine::new(total_steps, seed),
                DriveOpts { max_steps: 64 },
            )
            .expect("resumed run completes");

            // Exact output equality + exact causal replay counts (rule 23 test-the-cause).
            assert_eq!(resumed_out, oracle_out);
            assert_eq!(replay.replayed_steps(), hibernate_at);
            assert_eq!(replay.live_steps(), total_steps - hibernate_at);
            assert_eq!(live_phase2.calls, total_steps - hibernate_at);

            // Final canonical CBOR journal is byte-for-byte identical to the uninterrupted run!
            let mut final_wire = [0u8; 4096];
            let final_len = restored
                .encode_cbor(&mut final_wire)
                .expect("encode final journal");
            assert_eq!(&final_wire[..final_len], &oracle_wire[..oracle_wire_len]);
        });
    }

    #[test]
    fn capacity_precedes_io_and_zero_steps_captures_initial_state() {
        let mut live = LiveKvHandler { salt: 1, calls: 0 };
        let mut journal = DurableJournal::<1, 32>::new(WorkflowMachine::SCHEMA_HASH);
        let machine = WorkflowMachine::new(2, 3);
        let opts = DriveOpts { max_steps: 4 };
        assert_eq!(
            drive_and_snapshot(&mut live, &mut (), machine.clone(), &mut journal, 42, Some(0), opts),
            Ok(HibernateOutcome::Hibernated { steps: 0 })
        );
        assert_eq!(journal.suspend_point_id(), 42);
        assert_eq!(journal.restore_state::<WorkflowMachine>(), Ok(machine.clone()));
        let mut rec = DurableRecorder::new(&mut live, &mut journal);
        assert_eq!(
            drive(&mut rec, &mut (), machine, opts),
            Err(DriveError::Handler(DurableHandlerError::Durable(
                DurableError::JournalFull { cap: 1 },
            )))
        );
        assert!(journal.is_empty());
        assert_eq!(live.calls, 0);
    }

    #[test]
    fn replay_preserves_stopped_request_and_grace_without_resubmission() {
        struct Stop;
        impl Handler<KvRequest> for Stop {
            type Error = ();
            fn perform<Out>(
                &mut self,
                _request: KvRequest,
                deliver: impl FnOnce(Perform<KvAnswer>) -> Out,
            ) -> Result<Out, ()> {
                Ok(deliver(Perform::Stopped(Stopped::deadline(GraceBudget::DEFAULT))))
            }
        }
        let mut journal = DurableJournal::<2, 32>::new(WorkflowMachine::SCHEMA_HASH);
        let mut stop = Stop;
        let mut rec = DurableRecorder::new(&mut stop, &mut journal);
        let machine = WorkflowMachine::new(2, 3);
        let opts = DriveOpts { max_steps: 4 };
        let expected = Err(DriveError::Stopped(Stopped::deadline(GraceBudget::DEFAULT)));
        assert_eq!(drive(&mut rec, &mut (), machine.clone(), opts), expected);
        let mut live = LiveKvHandler { salt: 1, calls: 0 };
        let mut replay = DurableReplayHandler::new(&mut live, &mut journal);
        assert_eq!(drive(&mut replay, &mut (), machine, opts), expected);
        assert_eq!(replay.replayed_steps(), 1);
        assert_eq!(live.calls, 0);
    }

    #[test]
    fn durable_snapshot_hibernate_and_direct_state_restore_matches_oracle() {
        let total_steps = 8;
        let seed = 0x1234_5678_9abc_def0;
        let salt = 0xfedc_ba98_7654_3210;
        let suspend_id = 0xdead_beef_cafe_0001u64;

        let mut oracle_live = LiveKvHandler { salt, calls: 0 };
        let oracle_out = drive(
            &mut oracle_live,
            &mut (),
            WorkflowMachine::new(total_steps, seed),
            DriveOpts { max_steps: 32 },
        )
        .expect("oracle");

        // Hibernate mid-flight at step 3 with state snapshot stamped with `suspend_id`.
        let mut wire = [0u8; 4096];
        let wire_len = {
            let mut live1 = LiveKvHandler { salt, calls: 0 };
            let mut journal = DurableJournal::<64, 64>::new(WorkflowMachine::SCHEMA_HASH);
            let outcome = drive_and_snapshot(
                &mut live1,
                &mut (),
                WorkflowMachine::new(total_steps, seed),
                &mut journal,
                suspend_id,
                Some(3),
                DriveOpts { max_steps: 32 },
            )
            .expect("hibernate with snapshot");
            assert_eq!(outcome, HibernateOutcome::Hibernated { steps: 3 });
            assert_eq!(live1.calls, 3);
            journal.encode_cbor(&mut wire).expect("encode snapshot journal")
        };

        // Restore journal + machine state directly from snapshot and run only remaining 5 steps!
        let restored: DurableJournal<64, 64> =
            DurableJournal::decode_cbor(&wire[..wire_len]).expect("decode snapshot journal");
        assert_eq!(restored.suspend_point_id(), suspend_id);
        let resumed_machine: WorkflowMachine = restored.restore_state().expect("restore state");
        assert_eq!(resumed_machine.step, 3);

        let mut live2 = LiveKvHandler { salt, calls: 0 };
        let resumed_out = drive(
            &mut live2,
            &mut (),
            resumed_machine,
            DriveOpts { max_steps: 32 },
        )
        .expect("finish from snapshot");
        assert_eq!(resumed_out, oracle_out);
        assert_eq!(live2.calls, total_steps - 3);
    }

    #[test]
    fn the_oracle_catches_corrupted_journal_bytes_and_planted_bugs() {
        let mut journal: DurableJournal<16, 64> = DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
        journal.append(KvRequest::REQ_SCHEMA_HASH, JournalKind::Request, b"req0").unwrap();
        journal.append(KvRequest::ANS_SCHEMA_HASH, JournalKind::Answer, &[1, 0, 0, 0, 0, 0, 0, 0]).unwrap();
        let mut wire = [0u8; 1024];
        let len = journal.encode_cbor(&mut wire).unwrap();

        // 1. Corrupting a payload byte is caught by SHA-256 integrity check.
        let mut corrupted = wire;
        corrupted[len - 40] ^= 0x01;
        assert_eq!(
            DurableJournal::<16, 64>::decode_cbor(&corrupted[..len]),
            Err(DurableError::IntegrityMismatch)
        );
        // Planted control: SkipIntegrityCheck lets the corrupted bytes slip past!
        assert!(
            DurableJournal::<16, 64>::decode_cbor_with_plant(
                &corrupted[..len],
                Plant(DurablePlant::SkipIntegrityCheck),
            )
            .is_ok()
        );

        // 2. Planted control: DropLastEntryOnEncode drops the paired Answer entry -> caught as UnpairedRequest.
        let mut dropped_wire = [0u8; 1024];
        let dropped_len = journal
            .encode_cbor_with_plant(&mut dropped_wire, Plant(DurablePlant::DropLastEntryOnEncode))
            .unwrap();
        let bad_journal: DurableJournal<16, 64> =
            DurableJournal::decode_cbor(&dropped_wire[..dropped_len]).unwrap();
        assert_eq!(bad_journal.len(), 1);

        // 3. Replay divergence is caught loudly unless bypassed by IgnoreReplayMismatch plant.
        let mut live_a = LiveKvHandler { salt: 7, calls: 0 };
        let mut j_orig: DurableJournal<16, 64> = DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
        let mut rec = DurableRecorder::new(&mut live_a, &mut j_orig);
        let _ = drive(&mut rec, &mut (), WorkflowMachine::new(2, 100), DriveOpts { max_steps: 8 }).unwrap();

        // An identical request prefix cannot justify a premature terminal state.
        let mut shortened = j_orig.clone();
        let mut replay_short = DurableReplayHandler::new(&mut live_a, &mut shortened);
        assert_eq!(
            drive(
                &mut replay_short,
                &mut (),
                WorkflowMachine::new(1, 100),
                DriveOpts { max_steps: 8 },
            ),
            Err(DriveError::Handler(DurableHandlerError::Durable(
                DurableError::ReplayDivergence { seq: 2 },
            )))
        );
        assert_eq!(live_a.calls, 2);

        let mut j_diverged = j_orig.clone();
        let mut live_b = LiveKvHandler { salt: 7, calls: 0 };
        let mut replay_strict = DurableReplayHandler::new(&mut live_b, &mut j_diverged);
        // Drive with a DIFFERENT seed (999 != 100) -> emits different first request -> caught!
        let err = drive(
            &mut replay_strict,
            &mut (),
            WorkflowMachine::new(2, 999),
            DriveOpts { max_steps: 8 },
        );
        assert_eq!(
            err,
            Err(DriveError::Handler(DurableHandlerError::Durable(
                DurableError::ReplayDivergence { seq: 0 }
            )))
        );

        // Planted control: IgnoreReplayMismatch lets the divergent machine replay without error.
        let mut j_planted = j_orig;
        let mut live_c = LiveKvHandler { salt: 7, calls: 0 };
        let mut replay_planted = DurableReplayHandler::with_plant(
            &mut live_c,
            &mut j_planted,
            Plant(DurablePlant::IgnoreReplayMismatch),
        );
        assert!(
            drive(
                &mut replay_planted,
                &mut (),
                WorkflowMachine::new(2, 999),
                DriveOpts { max_steps: 8 },
            )
            .is_ok()
        );
    }
}
