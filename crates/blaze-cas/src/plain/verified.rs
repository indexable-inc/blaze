//! The proof that a segment's bytes are what its generation names, made once and carried by the
//! type (decision 18 of 2026-11-13, "verify once, by construction"): every read of a segment
//! goes through a [`Verified`], and nothing that holds one checks a byte again.
//!
//! A mapped segment enters as an [`Unverified`], whose bytes cannot be read. The manifest can
//! prove it through [`Verified::from_row`] in two ways. Otherwise it needs a full check.
//!
//! - [`ProofKind::Recorded`]: its manifest row says this boot holds it whole: this process or
//!   another wrote it in this boot (the page cache holds what a write handed it, and a process
//!   crash loses none of it), or an open of this boot checked it in full and recorded the
//!   boot by a flip, or a fetch of this boot checked its statement and digest before writing
//!   it and adopted it with this boot. The framing and index still need checking.
//! - [`ProofKind::Sealed`]: a segment of an earlier boot its row names sealed: a barrier
//!   covered its file before the flip that said so (the exit tail, store-next.md), so the
//!   generation that names it is proof its bytes reached the media first. As with a
//!   recorded segment, the framing must match the row and the index must be valid.
//! - [`Verified::check`]: a segment of an earlier boot not sealed, checked in full once (its length, its
//!   layout, the BLAKE3 digest of every byte, the digest, namespace and count its row names),
//!   consuming the [`Unverified`]. The open's next flip records the boot, so no later process
//!   of this boot checks it again.
//!
//! The brand: a [`Verified`] holds for the [`Boot`] it was made in, and a process lives in one
//! boot, so the proof cannot outlive what it proves; a new boot is a new process, whose
//! segments of the boot before are [`Unverified`] until their one check. There is no function
//! that checks a [`Verified`]: only [`Verified::scrub_into`], the caller's explicit ask, evaluates
//! the per-record CRCs, to name a record whose bytes changed on the disk since.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_core::{FileName, Mapping};
use blaze_int::Int;
use blaze_keyed::store::{ALIGN, ENTRY, FOOTER, Generation, HEADER, SegmentId, SegmentProof, StoreError};
use blaze_own::Share;

use super::extent::{ExtentError, ExtentLend, ExtentLoc, checked_record};
use super::format::{self, Entry, Segment, record_crc};
use super::par::{Par, Serial};
use super::sidecar::{self, SIDECAR_ALLOC, SealedAccel};
use crate::{Corrupt, CorruptWhy, Key};

/// What a read returns as its segment's proof ([`blaze_keyed::store::SegmentProof`]): the
/// segment and the generation the reading process mapped, made only from a [`Verified`]
/// ([`Verified::proof`]). A `Verified` itself cannot be `Copy` (it holds the mapping), so the
/// trait's proof is this brand of it: two words, no pointer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Proof {
    segment: SegmentId,
    generation: Generation,
}

impl Proof {
    /// The proof of a record this process put and has not committed: its segment is this
    /// process's own, not yet written (the zero id names none), trusted as written.
    pub(crate) fn own(generation: Generation) -> Proof {
        Proof { segment: SegmentId(blaze_ids::ContentId([0; 32])), generation }
    }

    /// Whether this is [`Proof::own`]'s: a record this process put and has not committed.
    pub(crate) fn is_own(&self) -> bool {
        self.segment.0.0 == [0; 32]
    }
}

impl SegmentProof for Proof {
    fn segment(&self) -> SegmentId {
        self.segment
    }

    fn generation(&self) -> Generation {
        self.generation
    }
}

/// The boot this process runs in (a hash of the kernel's boot id): what a proof holds for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Boot(pub(crate) u64);

/// Which proof a row can support, before comparing the mapped file's length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ProofKind {
    Recorded,
    Sealed,
    Check,
}

impl Boot {
    pub(crate) fn proof(self, seg: &Segment) -> ProofKind {
        // Zero denotes an unknown boot. Two unknowns never establish identity.
        if seg.local && self.0 != 0 && self.0 == seg.boot {
            ProofKind::Recorded
        } else if seg.local && seg.sealed {
            ProofKind::Sealed
        } else {
            ProofKind::Check
        }
    }
}

/// A segment mapped and not yet proved: its bytes are not readable.
pub(crate) struct Unverified {
    seg: Segment,
    file: FileName,
    map: Mapping,
}

impl Unverified {
    pub(crate) fn new(seg: Segment, file: FileName, map: Mapping) -> Unverified {
        Unverified { seg, file, map }
    }

    pub(crate) fn seg(&self) -> &Segment {
        &self.seg
    }

    pub(crate) fn into_file(self) -> FileName {
        self.file
    }

    /// Its length on the disk (from the mapping, not a byte of it): what its row names, or the
    /// file is not the one named.
    pub(crate) fn len(&self) -> u64 {
        self.map.bytes().len().widen_to::<u64>()
    }

    pub(crate) fn length_error(&self, kind: ProofKind) -> StoreError {
        let what = match kind {
            ProofKind::Sealed => "it is sealed, and its file's length is not the one its generation names",
            ProofKind::Recorded | ProofKind::Check => "its file's length is not the one its generation names",
        };
        StoreError::Layout { segment: SegmentId(self.seg.digest), what, at: self.len() }
    }

    /// Whether its index, NOT YET PROVED, names `key`: read only to decide whether the one
    /// full check is due now (its first hit, probe.rs); nothing read here is returned or
    /// trusted. Bounded on any bytes: the index's place is its row's (a manifest's, checked),
    /// the length was compared with the row, and the search stays inside the run.
    pub(crate) fn names(&self, key: &Key) -> bool {
        let bytes = self.map.bytes();
        if bytes.len().widen_to::<u64>() != self.seg.file_len() {
            return false;
        }
        format::find(self.seg.run(bytes), &key.0).is_some()
    }
}

/// A segment whose bytes are proved, for its [`Boot`]: read in place with no check.
pub(crate) struct Verified {
    seg: Segment,
    file: FileName,
    map: Mapping,
    boot: Boot,
}

pub(crate) enum IndexProbe {
    Sorted(Option<usize>),
    Learned(Option<usize>),
    RibbonRejected,
    Perfect(Option<usize>),
}

impl IndexProbe {
    pub(crate) fn row(self) -> Option<usize> {
        match self {
            Self::Sorted(row) | Self::Learned(row) | Self::Perfect(row) => row,
            Self::RibbonRejected => None,
        }
    }
}

/// How many full checks one process made: one per segment of an earlier boot at most.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Checks {
    /// Segments checked in full (length, layout, digest of every byte).
    pub full: u64,
    /// Records read through a proof.
    pub reads: u64,
    /// Checks a read made: none exists in the code (a read takes a `Verified`, and nothing
    /// that holds one checks), so this stays zero; counted so the oracle states it.
    pub per_read: u64,
}

impl Verified {
    fn from_proof(it: Unverified, boot: Boot) -> Self {
        Self { seg: it.seg, file: it.file, map: it.map, boot }
    }

    /// A recorded boot or local seal can skip payload hashing. Return an unproved
    /// mapping for length recovery or a full check, and propagate validation errors.
    pub(crate) fn from_row(it: Unverified, boot: Boot) -> Result<Result<Verified, Unverified>, StoreError> {
        if boot.proof(&it.seg) == ProofKind::Check || it.len() != it.seg.file_len() {
            return Ok(Err(it));
        }
        // Equal lengths do not rule out a swapped file or a damaged index.
        // Bind both ends to the manifest before trusting its index geometry.
        let bytes = it.map.bytes();
        let claimed = SegmentId(it.seg.digest);
        let described = bytes.get(..HEADER).zip(bytes.get(bytes.len().saturating_sub(FOOTER)..))
            .and_then(|(head, foot)| format::describe(head, foot, it.len()));
        let run = it.seg.run(bytes);
        if described != Some(format::Described {
            digest: it.seg.digest, namespace: it.seg.namespace, count: it.seg.count, index_at: it.seg.index_at,
        }) || format::temperature(bytes) != Some(it.seg.temperature) || run.len() / ENTRY != it.seg.count.widen_to::<usize>() {
            return Err(StoreError::Layout { segment: claimed, what: "mapped segment framing disagrees with its manifest row", at: 0 });
        }
        format::check_index(run, it.seg.index_at, claimed, &Serial, SIDECAR_ALLOC)?;
        Ok(Ok(Self::from_proof(it, boot)))
    }

    /// The one full check of a segment of an earlier boot: its length, layout and the digest of
    /// every byte, and that it is the segment its row names. Consumes it: a proved segment is
    /// never checked again. `Err` names what failed, with the segment and file.
    pub(crate) fn check(it: Unverified, boot: Boot, checks: &mut Checks) -> Result<Verified, (Segment, FileName, StoreError)> {
        Verified::check_par(it, boot, checks, &Serial, SIDECAR_ALLOC)
    }

    /// Parallel twin of [`Verified::check`]: verifies large segments (`>= 128 KiB`) via
    /// [`format::check_segment_par`] using `par`. Both passes run serially below
    /// the threshold or when `par.workers() <= 1`.
    pub(crate) fn check_par<P: Par, B: Allocator + Copy>(
        it: Unverified,
        boot: Boot,
        checks: &mut Checks,
        par: &P,
        alloc: B,
    ) -> Result<Verified, (Segment, FileName, StoreError)> {
        let len = it.len();
        let segment = SegmentId(it.seg.digest);
        if len != it.seg.file_len() {
            let why = it.length_error(ProofKind::Check);
            return Err((it.seg, it.file, why));
        }
        checks.full = checks.full.saturating_add(1);
        let checked = format::check_segment_par(it.map.bytes(), par, alloc).and_then(|described| {
            (described.digest == it.seg.digest && described.namespace == it.seg.namespace && described.count == it.seg.count
                && described.index_at == it.seg.index_at && format::temperature(it.map.bytes()) == Some(it.seg.temperature))
                .then_some(())
                .ok_or(StoreError::Layout { segment, what: "it is a whole segment, but not the one its generation names", at: 0 })
        });
        match checked {
            Ok(()) => Ok(Self::from_proof(it, boot)),
            Err(why) => Err((it.seg, it.file, why)),
        }
    }

    /// Its proof as a read returns it: this segment, branded with the generation the reading
    /// process mapped.
    pub(crate) fn proof(&self, generation: Generation) -> Proof {
        Proof { segment: SegmentId(self.seg.digest), generation }
    }

    /// The mapping, for a reader that keeps it alive beside the proof (the store handle's
    /// table, never unmapped while the process runs).
    pub(crate) fn mapping(&self) -> &Mapping {
        &self.map
    }

    /// The planted bug of `super::tests` (`Plant::TrustBoot`): a segment of an earlier boot
    /// taken as proved without its check. Only tests can make one this way.
    #[cfg(test)]
    pub(crate) fn unchecked_for_a_plant(it: Unverified, boot: Boot) -> Verified {
        Self::from_proof(it, boot)
    }

    pub(crate) fn seg(&self) -> &Segment {
        &self.seg
    }

    pub(crate) fn update_seal(&mut self, segment: &Segment) {
        if self.seg.digest == segment.digest {
            self.seg.sealed = segment.sealed;
        }
    }

    pub(crate) fn file(&self) -> &FileName {
        &self.file
    }

    /// The mapping still holds the same inode after the private name is installed.
    pub(super) fn renamed(&mut self, file: FileName) {
        self.file = file;
    }

    pub(crate) fn boot(&self) -> Boot {
        self.boot
    }

    /// Every byte, proved.
    pub(crate) fn bytes(&self) -> &[u8] {
        self.map.bytes()
    }

    /// The sorted index, proved.
    pub(crate) fn run(&self) -> &[u8] {
        self.seg.run(self.map.bytes())
    }

    /// Check the mapped envelope before the caller chooses its failure policy.
    pub(super) fn checked_extent_location(&self, entry: Entry) -> Option<ExtentLoc> {
        let record = self.checked_payload(&entry)?;
        checked_record(&self.seg, entry, record)
    }

    pub(super) fn extent_location(&self, entry: Entry) -> Result<ExtentLoc, ExtentError> {
        self.checked_extent_location(entry).ok_or_else(|| {
            if entry.at > usize::MAX.widen_to::<u64>() { ExtentError::LengthOverflow } else { ExtentError::CorruptEnvelope }
        })
    }

    pub(super) fn lend_extent(&self, loc: ExtentLoc, generation: u64) -> Result<ExtentLend<'_>, ExtentError> {
        loc.lend(self.bytes(), self.proof(Generation(generation)))
    }

    pub(crate) fn find(&self, key: &Key, accel: Option<SealedAccel<'_>>) -> IndexProbe {
        sidecar::probe_segment(accel, self.run(), key)
    }

    fn checked_payload(&self, entry: &Entry) -> Option<&[u8]> {
        let Ok(start) = usize::try_from(entry.at) else { return None };
        self.bytes().get(start..)?.get(..entry.len.widen_to::<usize>())
    }

    /// The segment proof covers every entry span. As in `Plain::got`, an
    /// incompatible entry lends no bytes. Scrub reports a bad span separately.
    pub(crate) fn payload(&self, entry: &Entry) -> &[u8] {
        self.checked_payload(entry).unwrap_or_default()
    }

    /// The caller's explicit ask, never a read's: every record's CRC-32C evaluated against its
    /// bytes as they lie now, naming each that changed on the disk after its proof was made.
    /// Report findings in index order.
    pub(crate) fn scrub_into(&self, report: impl FnMut(Corrupt)) {
        self.scrub_from(0, u64::MAX, report);
    }

    /// [`Verified::scrub_into`] from entry `from`, stopping after the entry that takes the payload
    /// bytes walked to `budget` or more (at least one entry): the background pass's slice
    /// (store-next.md). Returns the next entry and the bytes walked.
    pub(crate) fn scrub_from(&self, from: usize, budget: u64, mut report: impl FnMut(Corrupt)) -> (usize, u64) {
        let run = self.run();
        let count = self.seg.count.widen_to::<usize>();
        let mut walked = 0u64;
        let mut i = from;
        for row in run.chunks_exact(ENTRY).take(count).skip(from) {
            if i > from && walked >= budget {
                break;
            }
            let len = self.scrub_entry(row, &mut report);
            walked = walked.saturating_add(u64::from(len)).saturating_add(ENTRY.widen_to::<u64>());
            i += 1;
        }
        (i, walked)
    }

    /// Check one index entry against its payload's CRC-32C and report any failure.
    fn scrub_entry(&self, row: &[u8], report: &mut impl FnMut(Corrupt)) -> u32 {
        let entry = match Entry::decode(row) {
            Ok(entry) => entry,
            Err(what) => {
                // The row is exactly ENTRY bytes. Even a damaged place leaves the
                // key and declared length available for reporting and accounting.
                let raw = Entry::read(row);
                report(Corrupt { key: Key(raw.key), pack: self.file.share(), what: CorruptWhy::Entry(what) });
                return raw.len;
            }
        };
        // Reject rotted offsets that overlap the header, violate alignment, overflow, or run past
        // the index BEFORE slicing payload bytes (prevents OOB panic or hashing header bytes).
        let valid_span = entry.at >= HEADER.widen_to::<u64>()
            && entry.at % ALIGN == 0
            && entry.at.checked_add(u64::from(entry.len)).is_some_and(|end| end <= self.seg.index_at);
        let Some(payload) = self.checked_payload(&entry).filter(|_| valid_span) else {
            report(Corrupt {
                key: Key(entry.key),
                pack: self.file.share(),
                what: CorruptWhy::Entry("a rotted index entry's payload span lies outside the segment's payload area"),
            });
            return entry.len;
        };
        if record_crc(&entry.key, entry.tag, payload) != entry.crc {
            report(Corrupt {
                key: Key(entry.key),
                pack: self.file.share(),
                what: CorruptWhy::Crc { len: entry.len, at: entry.at, crc: entry.crc },
            });
        }
        entry.len
    }
}

#[cfg(test)]
mod tests {
    use super::{Boot, ENTRY, FileName, Mapping, SIDECAR_ALLOC, Segment, StoreError, Unverified, Verified, format};
    use crate::{must_ok, must_some};
    use blaze_ids::ContentId;
    use blaze_keyed::{exec::RecordRef, kind::{Namespace, Tag}};

    #[test]
    fn recorded_and_sealed_rows_reject_substituted_files_and_damaged_indexes() {
        let first = RecordRef { key: ContentId([1; 32]), tag: Tag(1) };
        let second = RecordRef { key: ContentId([2; 32]), tag: Tag(1) };
        let mut bytes = Vec::new_in(SIDECAR_ALLOC);
        let desc = must_ok(
            format::seal_segment(Namespace::LOCAL, &[(first, b"a"), (second, b"b")], &mut bytes),
            "seal original segment",
        );
        let mut seg = Segment::of(&desc, must_ok(u64::try_from(bytes.len()), "segment length"));
        seg.boot = 1;
        seg.sealed = true;
        let mut swapped = Vec::new_in(SIDECAR_ALLOC);
        must_ok(
            format::seal_segment(Namespace::LOCAL, &[(first, b"x"), (second, b"y")], &mut swapped),
            "seal substituted segment",
        );
        assert_eq!(bytes.len(), swapped.len());
        let at = must_ok(usize::try_from(desc.index_at), "index offset");
        with (alloc = super::sidecar::SIDECAR_OWNER.handle()) {
            let mut duplicate = blaze_own::cap::Vec::from_slice(bytes.as_slice());
            duplicate.copy_within(at..at + 32, at + ENTRY);
            let mut overlap = blaze_own::cap::Vec::from_slice(bytes.as_slice());
            overlap.copy_within(at + 32..at + 40, at + ENTRY + 32);
            for boot in [Boot(1), Boot(2)] {
                let prove = |data: &[u8]| {
                    let file = must_some(FileName::new("seg"), "segment file name");
                    Verified::from_row(Unverified::new(seg, file, Mapping::copy(data)), boot)
                };
                assert!(matches!(prove(&bytes), Ok(Ok(_))));
                for bad in [swapped.as_slice(), duplicate.as_slice(), overlap.as_slice()] {
                    assert!(matches!(prove(bad), Err(StoreError::Layout { .. })));
                }
            }
        }
    }
}
