//! A plain store segment, as the bucket needs it: a push takes the record list from it (to index
//! it and to digest each value), and a pull checks a fetched segment before handing it on.
//!
//! The vocabulary has one home, blaze-keyed's store (crates/blaze-keyed/src/store.rs): the
//! segment's geometry, [`SegmentRef`] (56 bytes in a bundle or an outcome), [`SegmentLen`] and
//! the [`Statement`](blaze_keyed::store::Statement). The layout has one reader and one writer,
//! the plain store's (crates/blaze-cas/src/plain/format.rs): this module reads a segment only
//! through `check_segment` and the store's entry decoder, and writes one only through
//! `seal_segment` (rule 30). What is this crate's own is the digest of a record's value the
//! index carries ([`value_digest`]).
//!
//! [`make`] alone names `std`, under `sign` or a test: blaze-cas's `seal_segment` writes into a
//! `std` vector (in the allocator named here), and no shipped read path makes a segment.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::plain::{self, ENTRY, FOOTER, HEADER, Namespace, Segment};
use blaze_ids::ContentId;
pub use blaze_keyed::store::{SegmentId, SegmentLen, SegmentRef};
use blaze_keyed::{exec::RecordRef, kind::Tag, store::StoreError};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap, replace_linear};

use crate::trust::{Check, Ledger};

/// One record of a segment: its key, where its payload is, its kind's tag and the digest of
/// (tag, payload) the index carries ([`value_digest`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rec {
    pub key: [u8; 32],
    pub at: u64,
    pub len: u32,
    pub tag: Tag,
    pub value: ContentId,
}

impl Rec {
    /// The record as the core names it.
    pub fn record(&self) -> RecordRef {
        RecordRef { tag: self.tag, key: ContentId(self.key) }
    }
}

/// A whole segment, checked by the store's `check_segment`, and its records.
pub struct Read<'a> {
    pub namespace: Namespace,
    pub segment: SegmentRef,
    records: cap::Vec<Rec>,
    alloc: Alloc<'a>,
}

impl Read<'_> {
    pub fn records(&self) -> &[Rec] {
        self.records.as_slice()
    }
}

impl core::fmt::Debug for Read<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Read")
            .field("namespace", &self.namespace)
            .field("segment", &self.segment)
            .field("records", &self.records())
            .finish()
    }
}

impl Drop for Read<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.records, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The digest of a record's value as the index carries it: the tag (u16, little-endian), then
/// the payload. Two builders of one key must produce equal ones (rule deterministic-output).
pub fn value_digest(tag: Tag, payload: &[u8]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new("blaze-remote value 2");
    hasher.update(&tag.0.to_le_bytes()).update(payload);
    hasher.finish()
}

/// Checks a whole segment with the store's own check and reads its records with the store's own
/// entry decoder, its records in `alloc`; the digest check counted in `ledger`. Why not, as the
/// store says it.
pub fn read<'a>(bytes: &[u8], alloc: Alloc<'a>, ledger: &Ledger<'_>) -> Result<Read<'a>, StoreError> {
    let len = crate::wide(bytes.len());
    let described = if crate::planted(crate::Plant::SkipSegmentDigest) {
        // The plant: the header and footer only, as a ranged read sees them, its digest unchecked.
        bytes.len().checked_sub(FOOTER)
            .filter(|&at| at >= HEADER)
            .and_then(|at| plain::describe(bytes.get(..HEADER)?, bytes.get(at..)?, len))
            .ok_or(StoreError::Other { what: "its header and footer are not a plain segment's" })?
    } else {
        plain::check_segment(bytes)?
    };
    ledger.note(Check::Digest, described.digest.0);
    let id = SegmentId(described.digest);
    let segment = SegmentRef::new(id, len, described.index_at, described.count).map_err(|why| StoreError::Wire { what: "a segment's reference", why })?;
    let run = Segment::of(&described, len).run(bytes);
    // SegmentRef proves count * ENTRY consumes exactly the index before the footer.
    if described.count > crate::read::form::COUNT_MOST {
        return Err(StoreError::Layout { segment: id, what: "too many records for a remote segment", at: described.index_at });
    }
    let allocation = |cause| StoreError::Other { what: match cause {
        AllocFailure::CapacityOverflow { .. } => "remote segment record capacity overflow",
        AllocFailure::Refused { .. } => "allocator refused the remote segment's records",
    } };
    let records = with alloc = alloc { cap::Vec::try_with_capacity(run.chunks(ENTRY).len()) }
        .map_err(allocation)?;
    let mut records = LinearGuard::new(records, |v| v.drop_with(alloc));
    // The store checks each range independently. Bound total work as well, so
    // repeated references to one large payload cannot amplify value hashing.
    let mut remaining = described.index_at - crate::wide(HEADER);
    for (i, chunk) in run.chunks(ENTRY).enumerate() {
        let at = described.index_at + crate::wide(i * ENTRY);
        let entry = plain::Entry::decode(chunk).map_err(|what| StoreError::Layout { segment: id, what, at })?;
        remaining = remaining.checked_sub(u64::from(entry.len)).ok_or(StoreError::Layout {
            segment: id,
            what: "the combined record lengths exceed the segment's payload area",
            at,
        })?;
        let outside = || StoreError::Layout { segment: id, what: "an entry places its payload outside the segment", at };
        let end = entry
            .at
            .checked_add(u64::from(entry.len))
            .filter(|end| *end <= described.index_at)
            .ok_or_else(outside)?;
        let Ok(start) = usize::try_from(entry.at) else {
            return Err(StoreError::Layout { segment: id, what: "record start exceeds address space", at });
        };
        let Ok(end) = usize::try_from(end) else {
            return Err(StoreError::Layout { segment: id, what: "record end exceeds address space", at });
        };
        let payload = bytes.get(start..end).ok_or_else(outside)?;
        if plain::record_crc(&entry.key, entry.tag, payload) != entry.crc {
            return Err(StoreError::Layout { segment: id, what: "record CRC-32C mismatch", at });
        }
        let record = Rec { key: entry.key.0, at: entry.at, len: entry.len, tag: entry.tag, value: value_digest(entry.tag, payload) };
        with alloc = alloc { records.try_push(record) }.map_err(|refused| allocation(refused.why))?;
    }
    Ok(Read { namespace: described.namespace, segment, records: LinearGuard::dismiss(records), alloc })
}

/// A segment of `namespace` holding `records` (each record's kind and key, its payload), written
/// by the store's own writer, in `alloc`: what a test or a remote worker hands a push.
///
/// A `std` vector because blaze-cas's `seal_segment` writes one (it is not yet on blaze-own's);
/// so only under `sign` or a test, where `std` is linked.
#[cfg(any(feature = "sign", test))]
pub fn make<'a, P: AsRef<[u8]>>(namespace: Namespace, records: &[(RecordRef, P)], alloc: Alloc<'a>) -> Result<std::vec::Vec<u8, Alloc<'a>>, StoreError> {
    if crate::wide(records.len()) > u64::from(crate::read::form::COUNT_MOST) {
        return Err(StoreError::Other { what: "too many records for a remote segment" });
    }
    let mut refs = LinearGuard::new(cap::Vec::<(RecordRef, &[u8])>::new(), |v| v.drop_with(alloc));
    with alloc = alloc {
        refs.try_extend_from_iter(records.iter().map(|(record, payload)| (*record, payload.as_ref())))
            .map_err(|cause| StoreError::Other { what: match cause {
                AllocFailure::CapacityOverflow { .. } => "remote segment record reference capacity overflow",
                AllocFailure::Refused { .. } => "allocator refused the remote segment's record references",
            } })?;
    }
    let mut out = std::vec::Vec::new_in(alloc);
    plain::seal_segment(namespace, refs.as_slice(), &mut out)?;
    Ok(out)
}
