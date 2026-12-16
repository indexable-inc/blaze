//! Durable `.do` suspension journal, canonical RFC 8949 CBOR codec, and deterministic
//! scale-to-zero replay handler (`blaze_machine::durable`).
//!
//! Extends [`crate::RecordHandler`]'s deterministic transcript model with a `#![no_std]`,
//! zero-heap, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` canonical CBOR event/transcript
//! log ([`DurableJournal`]) so ANY sans-IO [`crate::Machine`] can:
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

mod codec;
mod handler;
mod journal;
#[cfg(test)]
mod tests;

use core::fmt;

use crate::planted::Plants;
use crate::{Perform, Request};

pub use self::handler::{DurableRecorder, DurableReplayHandler, drive_and_snapshot};
pub use self::journal::{DurableJournal, JournalEntry, JournalKind};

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
        Self(codec::sha256_one_shot(tag))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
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

/// Outcome of driving a hibernatable durable machine with snapshot capture.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HibernateOutcome<T> {
    /// Machine completed normally with `T`.
    Done(T),
    /// Machine hibernated cleanly after `steps` transitions with its state snapshotted in the
    /// [`DurableJournal`].
    Hibernated { steps: usize },
}
