//! Bounded journal storage and its versioned wire format.

use super::codec::{CborReader, CborWriter, decode_canonical, encoded, sha256_one_shot};
use super::{
    DEFAULT_JOURNAL_CAP, DEFAULT_PAYLOAD_CAP, DurableCodec, DurableError, DurablePlant,
    JOURNAL_MAGIC, JOURNAL_VERSION, SchemaHash,
};
use crate::fixed::FixedVec;
use crate::planted::{NoPlant, Planted};

/// Kind of entry recorded in a [`DurableJournal`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum JournalKind {
    /// Lifecycle / domain event (checkpoint, cancellation notice, timer tick).
    Event = 0,
    /// Outgoing typed [`crate::Request`] emitted by the machine.
    Request = 1,
    /// Incoming typed [`crate::Request::Answer`] delivered by the handler.
    Answer = 2,
}

impl JournalKind {
    const fn wire_tag(self) -> u64 {
        match self {
            Self::Event => 0,
            Self::Request => 1,
            Self::Answer => 2,
        }
    }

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
    /// Either half of a transition invalidates a prior checkpoint.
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
        buf.try_extend(payload.iter().copied())
            .map_err(|full| DurableError::PayloadTooLarge { actual: payload.len(), cap: full.cap })?;
        // A stopped outcome is encoded as an event immediately after a request.
        let transition = kind != JournalKind::Event
            || self.entries().last().is_some_and(|entry| entry.kind == JournalKind::Request);
        self.entries.push(JournalEntry { seq, schema_hash, kind, payload: buf })
            .map_err(|full| DurableError::JournalFull { cap: full.cap })?;
        self.next_seq = next;
        if transition {
            self.state_snapshot.clear();
            self.suspend_point_id = 0;
        }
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
        self.state_snapshot.try_extend(snapshot.iter().copied())
            .map_err(|full| DurableError::PayloadTooLarge { actual: snapshot.len(), cap: full.cap })?;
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
        if written == 0 && suspend_point_id == 0 {
            return Err(DurableError::CodecDecode { why: "empty snapshot needs a nonzero ID" });
        }
        let bytes = encoded(&tmp, written)?;
        self.validate_checkpoint_history()?;
        drop(decode_canonical::<M, MAX_PAYLOAD>(bytes)?);
        self.set_snapshot(suspend_point_id, bytes)
    }

    /// Restores a [`DurableCodec`] machine state directly from this journal's snapshot slot,
    /// verifying `M::SCHEMA_HASH == self.machine_schema`.
    /// Version 1 cannot distinguish an empty snapshot at ID zero from no snapshot.
    /// Use a nonzero ID for empty states. The absent marker is never decoded.
    pub fn restore_state<M: DurableCodec>(&self) -> Result<M, DurableError> {
        if M::SCHEMA_HASH != self.machine_schema {
            return Err(DurableError::SchemaMismatch {
                expected: self.machine_schema,
                actual: M::SCHEMA_HASH,
            });
        }
        if self.suspend_point_id == 0 && self.state_snapshot.is_empty() {
            return Err(DurableError::CodecDecode { why: "no durable snapshot" });
        }
        self.validate_checkpoint_history()?;
        decode_canonical::<M, MAX_PAYLOAD>(self.state_snapshot.as_slice())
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
        let Ok(count) = u64::try_from(entry_count) else {
            return Err(DurableError::Cbor { at: w.pos, why: "array length too large" });
        };
        w.write_array(count)?;
        for entry in self.entries.as_slice().iter().take(entry_count) {
            w.write_array(4)?;
            w.write_uint(entry.seq)?;
            w.write_bytes(&entry.schema_hash.0)?;
            w.write_uint(entry.kind.wire_tag())?;
            w.write_bytes(entry.payload.as_slice())?;
        }
        let digest = sha256_one_shot(encoded(w.buf, w.pos)?);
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

        let count_u64 = r.read_array()?;
        if !matches!(usize::try_from(count_u64), Ok(count) if count <= MAX_ENTRIES) {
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
            let expected = sha256_one_shot(encoded(bytes, prefix_end)?);
            if stored_digest != expected {
                return Err(DurableError::IntegrityMismatch);
            }
        }
        // The snapshot belongs to the end of the encoded history.
        journal.set_snapshot(suspend_point_id, snapshot_slice)?;
        Ok(journal)
    }
}
