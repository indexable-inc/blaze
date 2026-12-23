//! One BZEX01 store bundle per BLPS record. Its graph root is the record key,
//! so family, schema, logical identity and extent all participate in lookup.
//! Placement and tail padding are physical and do not change that key.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_ids::{
    ContentId,
    extent::{
        EXTENT_ENTRY_LEN, ExtentEntry, ExtentId, ExtentKind, ExtentManifestMode, ExtentRef, MANIFEST_HEADER_LEN,
        ManifestError, ManifestHeader, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
    },
};
use blaze_int::{Cast, Int};
use blaze_keyed::store::{SegmentProof, StoreError};

use super::{Described, ENTRY, Entry, FOOTER, HEADER, LentError, Namespace, Proof, SEGMENT_MOST, Segment, SnapshotError, Tag, format};
use crate::Key;

pub(super) const EXTENT_TAG: Tag = Tag(0x425a);
const EXTENT_CONTRACT_TAG: [u8; 4] = *b"BCAS";
const EXTENT_CONTRACT_REV: u8 = 1;
const EXTENT_CONTRACT_LEN: usize = 72;
const PREFIX: usize = MANIFEST_HEADER_LEN + EXTENT_CONTRACT_LEN + EXTENT_ENTRY_LEN;
// fits: the store alignment is 16 KiB on every supported target.
pub const EXTENT_ENVELOPE_HEAD_LEN: usize = Cast::<u64, usize>::narrow_or_stop(STORE_EXTENT_ALIGNMENT) - HEADER;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ExtentFamily {
    ApiShard = 1,
    PrivShard = 2,
    CodeRecord = 3,
    PgoPatricia = 4,
    VerifiedSourceTree = 5,
    LaunchDescriptor = 6,
}

impl ExtentFamily {
    pub const fn tag(self) -> u8 {
        match self {
            Self::ApiShard => 1,
            Self::PrivShard => 2,
            Self::CodeRecord => 3,
            Self::PgoPatricia => 4,
            Self::VerifiedSourceTree => 5,
            Self::LaunchDescriptor => 6,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::ApiShard),
            2 => Some(Self::PrivShard),
            3 => Some(Self::CodeRecord),
            4 => Some(Self::PgoPatricia),
            5 => Some(Self::VerifiedSourceTree),
            6 => Some(Self::LaunchDescriptor),
            _ => None,
        }
    }

    pub const fn kind(self) -> ExtentKind {
        match self {
            Self::LaunchDescriptor => ExtentKind::Metadata,
            Self::ApiShard | Self::PrivShard | Self::CodeRecord | Self::PgoPatricia | Self::VerifiedSourceTree => ExtentKind::ReadOnly,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExtentSpec {
    pub family: ExtentFamily,
    pub schema: ContentId,
    pub logical: ContentId,
    pub extent: ExtentRef,
}

// Deriving a directory key is pure. It cannot fail with a store, lend or snapshot error.
#[blaze::must_handle]
pub(super) enum SpecError {
    Misaligned,
    InvalidSpec,
    Manifest(ManifestError),
}

impl From<SpecError> for ExtentError {
    fn from(error: SpecError) -> Self {
        match error {
            SpecError::Misaligned => Self::Misaligned,
            SpecError::InvalidSpec => Self::InvalidSpec,
            SpecError::Manifest(why) => Self::Store(StoreError::Other { what: manifest_problem(why) }),
        }
    }
}

impl ExtentSpec {
    pub fn validate(self) -> Result<(), ExtentError> {
        self.validate_spec().map_err(ExtentError::from)
    }

    fn validate_spec(self) -> Result<(), SpecError> {
        if self.extent.alignment != STORE_EXTENT_ALIGNMENT {
            return Err(SpecError::Misaligned);
        }
        if self.extent.kind != self.family.kind() {
            return Err(SpecError::InvalidSpec);
        }
        Ok(())
    }

    /// The authenticated manifest prefix, without any physical padding.
    pub fn encode(self) -> Result<[u8; PREFIX], ExtentError> {
        self.encode_spec().map_err(ExtentError::from)
    }

    fn encode_spec(self) -> Result<[u8; PREFIX], SpecError> {
        self.validate_spec()?;
        let mut out = [0; PREFIX];
        let (header, body) = out.split_at_mut(MANIFEST_HEADER_LEN);
        let (contract, edge) = body.split_at_mut(EXTENT_CONTRACT_LEN);
        contract.get_mut(..4).ok_or(SpecError::InvalidSpec)?.copy_from_slice(&EXTENT_CONTRACT_TAG);
        *contract.get_mut(4).ok_or(SpecError::InvalidSpec)? = EXTENT_CONTRACT_REV;
        *contract.get_mut(5).ok_or(SpecError::InvalidSpec)? = self.family.tag();
        contract.get_mut(8..40).ok_or(SpecError::InvalidSpec)?.copy_from_slice(&self.schema.0);
        contract.get_mut(40..).ok_or(SpecError::InvalidSpec)?.copy_from_slice(&self.logical.0);
        edge.copy_from_slice(&ExtentEntry { extent: self.extent, startup: false }.encode());
        header.copy_from_slice(&UnifiedExtentManifest::encode(
            ExtentManifestMode::LocalStore, ManifestRole::StoreBundle, contract, edge,
        ).map_err(SpecError::Manifest)?);
        Ok(out)
    }

    pub fn key(self) -> Result<Key, ExtentError> {
        self.directory_key().map_err(ExtentError::from)
    }

    pub(super) fn directory_key(self) -> Result<Key, SpecError> {
        prefix_key(&self.encode_spec()?)
    }

    pub fn decode(prefix: &[u8]) -> Result<Self, ExtentError> {
        Self::parse(prefix).map(|(spec, _)| spec).ok_or_else(|| ExtentError::CorruptEnvelope)
    }

    fn parse(prefix: &[u8]) -> Option<(Self, Key)> {
        if prefix.len() != PREFIX {
            return None;
        }
        let Ok(view) = UnifiedExtentManifest::decode(prefix) else { return None };
        let contract = view.contract;
        if view.header.mode != ExtentManifestMode::LocalStore || view.header.role != ManifestRole::StoreBundle
            || view.header.count != 1 || contract.len() != EXTENT_CONTRACT_LEN || contract.get(..4)? != EXTENT_CONTRACT_TAG
            || *contract.get(4)? != EXTENT_CONTRACT_REV || contract.get(6..8)? != [0; 2]
        {
            return None;
        }
        let family = ExtentFamily::from_tag(*contract.get(5)?)?;
        let ExtentEntry { extent, startup } = view.entry(0)?;
        if startup || extent.kind != family.kind() || extent.alignment != STORE_EXTENT_ALIGNMENT {
            return None;
        }
        let schema = ContentId(*crate::prefix(contract.get(8..40)?)?);
        let logical = ContentId(*crate::prefix(contract.get(40..)?)?);
        Some((Self { family, schema, logical, extent }, Key(ContentId(view.header.root))))
    }
}

// The public ExtentError is matched exhaustively by the CLI. Keep every distinct
// BZEX01 failure in the existing Store channel, shared with directory frames.
pub(super) const fn manifest_problem(why: ManifestError) -> &'static str {
    match why {
        ManifestError::Truncated => "truncated extent manifest",
        ManifestError::Magic => "invalid extent manifest magic",
        ManifestError::Mode => "invalid extent manifest mode",
        ManifestError::Role => "invalid extent manifest role",
        ManifestError::Reserved => "nonzero reserved extent manifest field",
        ManifestError::Overflow => "extent manifest length overflow",
        ManifestError::TableLength => "invalid extent manifest table length",
        ManifestError::Startup => "invalid extent manifest startup flag",
        ManifestError::Kind => "invalid extent manifest kind",
        ManifestError::Alignment => "invalid extent manifest alignment",
        ManifestError::RootMismatch => "extent manifest root mismatch",
        ManifestError::TrailingBytes => "trailing extent manifest bytes",
    }
}

fn prefix_key(prefix: &[u8; PREFIX]) -> Result<Key, SpecError> {
    let header = ManifestHeader::parse(prefix).map_err(SpecError::Manifest)?;
    Ok(Key(ContentId(header.root)))
}

/// The whole envelope is one ordinary BLPS record. In a run, include the
/// trailing zeroes in the record length and CRC so canonical packing keeps them.
pub(super) fn record_len(payload_len: u64, multi: bool) -> Option<u32> {
    let len = EXTENT_ENVELOPE_HEAD_LEN.widen_to::<u64>().checked_add(payload_len)?;
    let len = if multi { crate::ceil_ratio_u64(len, STORE_EXTENT_ALIGNMENT).checked_mul(STORE_EXTENT_ALIGNMENT)? } else { len };
    let Ok(len) = u32::try_from(len) else { return None };
    Some(len)
}

pub(super) fn segment_len(spec: ExtentSpec) -> Result<usize, ExtentError> {
    spec.validate()?;
    let len = record_len(spec.extent.len, false).ok_or_else(|| ExtentError::LengthOverflow)?;
    let total = format::aligned(HEADER.widen_to::<u64>() + u64::from(len)) + (ENTRY + FOOTER).widen_to::<u64>();
    // A single mapping must also fit in a Rust slice on the target.
    if total > SEGMENT_MOST || total > (usize::MAX >> 1).widen_to::<u64>() {
        return Err(ExtentError::LengthOverflow);
    }
    // fits: checked against the target slice limit above.
    Ok(total.narrow_or_stop::<usize>())
}

/// The producer already wrote the payload into its final place. Only write
/// framing, zeroes, index and footer, hashing the extent exactly once.
pub(super) fn seal_segment_in_place(ns: Namespace, spec: ExtentSpec, bytes: &mut [u8]) -> Result<(Key, Described), ExtentError> {
    if bytes.len() != segment_len(spec)? {
        return Err(ExtentError::LengthOverflow);
    }
    let payload = spec.extent.checked_range(STORE_EXTENT_ALIGNMENT, bytes.len().widen_to::<u64>()).ok_or_else(|| ExtentError::LengthOverflow)?;
    let (head, rest) = bytes.split_at_mut(payload.start);
    let (data, tail) = rest.split_at_mut(payload.len());
    seal_segment_parts(ns, spec, head, data, tail)
}

pub(super) fn seal_segment_parts(
    ns: Namespace, spec: ExtentSpec, head: &mut [u8], data: &[u8], tail: &mut [u8],
) -> Result<(Key, Described), ExtentError> {
    if head.len() != HEADER + EXTENT_ENVELOPE_HEAD_LEN {
        return Err(ExtentError::Misaligned);
    }
    if !spec.extent.matches_bytes(data) {
        return Err(ExtentError::DigestMismatch);
    }
    let prefix = spec.encode()?;
    let key = prefix_key(&prefix)?;
    head.get_mut(HEADER..HEADER + PREFIX).ok_or(ExtentError::LengthOverflow)?.copy_from_slice(&prefix);
    head.get_mut(HEADER + PREFIX..).ok_or(ExtentError::LengthOverflow)?.fill(0);
    let described = format::seal_one(ns, key.0, EXTENT_TAG, head, data, tail).ok_or_else(|| ExtentError::LengthOverflow)?;
    Ok((key, described))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExtentLoc {
    pub(crate) segment: u64,
    pub(crate) segment_digest: ContentId,
    pub(crate) record_at: u64,
    pub(crate) payload_at: u64,
    pub(crate) payload_len: u64,
    pub(crate) spec: ExtentSpec,
}

/// Check the envelope of an already proved BLPS record. This touches only the
/// prefix and padding. The immutable payload was verified at admission.
pub(super) fn checked_record(seg: &Segment, entry: Entry, record: &[u8]) -> Option<ExtentLoc> {
    if entry.tag != EXTENT_TAG || entry.len.widen_to::<usize>() != record.len() {
        return None;
    }
    let (spec, key) = ExtentSpec::parse(record.get(..PREFIX)?)?;
    let payload_len = spec.extent.len;
    let payload_at = entry.at.checked_add(EXTENT_ENVELOPE_HEAD_LEN.widen_to::<u64>())?;
    let tail = record_len(payload_len, false)?.widen_to::<usize>();
    let loc = ExtentLoc { segment: seg.id, segment_digest: seg.digest, record_at: entry.at, payload_at, payload_len, spec };
    if entry.key != key.0 || entry.len != loc.record_len_in(seg)?
        || record.get(PREFIX..EXTENT_ENVELOPE_HEAD_LEN)?.iter().any(|&b| b != 0)
        || record.get(tail..)?.iter().any(|&b| b != 0)
    {
        return None;
    }
    Some(loc)
}

impl ExtentLoc {
    /// Directory rows omit physical padding. Check the entire stride against
    /// the live index boundary and leave a minimum stride for every other row.
    pub(super) fn record_len_in(&self, seg: &Segment) -> Option<u32> {
        let start = HEADER.widen_to::<u64>();
        let others = seg.count.checked_sub(1)?;
        let len = record_len(self.payload_len, others != 0)?;
        let end = self.record_at.checked_add(u64::from(len))?;
        if self.record_at < start || end > seg.index_at || seg.index_at > SEGMENT_MOST
            || !self.spec.extent.is_store_aligned(self.payload_at)
            || self.record_at.checked_add(EXTENT_ENVELOPE_HEAD_LEN.widen_to::<u64>())? != self.payload_at
        {
            return None;
        }
        if others == 0 {
            return (self.record_at == start && format::aligned(end) == seg.index_at).then_some(len);
        }
        let body = seg.index_at - start;
        (body % STORE_EXTENT_ALIGNMENT == 0
            && body >= u64::from(len) + u64::from(others) * STORE_EXTENT_ALIGNMENT).then_some(len)
    }

    pub(super) fn from_record(seg: &Segment, entry: Entry, record: &[u8]) -> Result<Self, ExtentError> {
        checked_record(seg, entry, record).ok_or_else(|| ExtentError::CorruptEnvelope)
    }

    pub(super) fn admitted(self, key: Key) -> AdmittedExtent {
        AdmittedExtent { key, loc: self }
    }

    pub(super) fn lend(self, map: &[u8], proof: Proof) -> Result<ExtentLend<'_>, ExtentError> {
        self.checked_lend(map, proof).ok_or_else(|| ExtentError::CorruptEnvelope)
    }

    pub(super) fn checked_lend(self, map: &[u8], proof: Proof) -> Option<ExtentLend<'_>> {
        let extent = self.spec.extent;
        if proof.segment().0 != self.segment_digest || extent.len != self.payload_len
            || !extent.is_store_aligned(self.payload_at)
            || self.record_at.checked_add(EXTENT_ENVELOPE_HEAD_LEN.widen_to::<u64>()) != Some(self.payload_at)
        {
            return None;
        }
        let range = extent.checked_range(self.payload_at, map.len().widen_to::<u64>())?;
        let verified = VerifiedExtentBytes(ExtentPayload { spec: self.spec, bytes: map.get(range)? });
        Some(ExtentLend { verified, proof, file_offset: self.payload_at })
    }
}

/// Receipt for a successful manifest flip.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmittedExtent {
    key: Key,
    loc: ExtentLoc,
}

impl AdmittedExtent {
    pub fn spec(&self) -> ExtentSpec { self.loc.spec }
    pub fn key(&self) -> Key { self.key }
    pub fn segment(&self) -> u64 { self.loc.segment }
    pub fn segment_digest(&self) -> ContentId { self.loc.segment_digest }
    pub fn record_at(&self) -> u64 { self.loc.record_at }
    pub fn payload_at(&self) -> u64 { self.loc.payload_at }
    pub fn payload_len(&self) -> u64 { self.loc.payload_len }
}

/// Read-only field access through an extent lend. A detached payload is not a proof.
#[derive(Clone, Copy, Debug)]
pub struct ExtentPayload<'a> {
    pub spec: ExtentSpec,
    pub bytes: &'a [u8],
}

/// The authenticated extent and its original mapped range, inseparable outside this module.
/// The extent ID covers the payload, not the semantics of an embedded record format.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedExtentBytes<'a>(ExtentPayload<'a>);

impl<'a> VerifiedExtentBytes<'a> {
    pub fn bytes(&self) -> &'a [u8] { self.0.bytes }
    pub fn spec(&self) -> ExtentSpec { self.0.spec }
    pub fn content_id(&self) -> ExtentId { self.0.spec.extent.id }

    /// Narrow the extent before passing it to `admit_code_extent!`.
    pub fn code_record(self) -> Result<CodeExtent<'a>, ExtentError> {
        if self.0.spec.family != ExtentFamily::CodeRecord {
            return Err(ExtentError::InvalidSpec);
        }
        Ok(CodeExtent(self))
    }
}

/// An authenticated CodeRecord extent. The tier still validates the row format.
pub struct CodeExtent<'a>(VerifiedExtentBytes<'a>);

impl<'a> CodeExtent<'a> {
    pub fn bytes(self) -> &'a [u8] { self.0.bytes() }
}

/// Bridge the sibling crates in a caller that depends on both. Pass the result
/// of `lend.verified_bytes().code_record()?` once, then keep the returned
/// `VerifiedRecordBytes` for repeated `blaze_tier::record::read_preverified` calls.
/// With a renamed tier dependency use `admit_code_extent!(tier_alias, extent)`.
#[macro_export]
macro_rules! admit_code_extent {
    ($extent:expr $(,)?) => {
        $crate::admit_code_extent!(blaze_tier, $extent)
    };
    ($tier:ident, $extent:expr $(,)?) => {{
        // Evaluate in the caller's scope, outside the adapter's item namespace.
        let code_extent: $crate::plain::extent::CodeExtent<'_> = $extent;
        {
            struct StoreCode<'a>($crate::plain::extent::CodeExtent<'a>);
            // SAFETY: CodeExtent's private field comes from a CodeRecord family
            // check on a range of a proved segment. into_bytes consumes that
            // wrapper and returns the very same immutable mapped slice for 'a.
            // No caller-supplied replacement bytes or lifetime extension occur here.
            unsafe impl<'a> ::$tier::record::AuthenticatedCode<'a> for StoreCode<'a> {
                fn into_bytes(self) -> &'a [u8] {
                    $crate::plain::extent::CodeExtent::bytes(self.0)
                }
            }
            ::$tier::record::admit_record(StoreCode(code_extent))
        }
    }};
}

/// A direct borrow of immutable bytes covered by the segment proof.
#[derive(Debug)]
#[non_exhaustive]
pub struct ExtentLend<'a> {
    verified: VerifiedExtentBytes<'a>,
    pub proof: Proof,
    pub file_offset: u64,
}

// Keep field reads without allowing a caller to replace the proved slice or descriptor.
impl<'a> core::ops::Deref for ExtentLend<'a> {
    type Target = ExtentPayload<'a>;

    fn deref(&self) -> &Self::Target { &self.verified.0 }
}

impl<'a> ExtentLend<'a> {
    pub fn verified_bytes(&self) -> VerifiedExtentBytes<'a> { self.verified }

    /// Explicit scrub only. A repeat lookup never hashes the payload.
    pub fn verify_bytes(&self) -> bool {
        self.spec.extent.matches_bytes(self.bytes)
    }

    pub(super) fn reborrow<'b>(self, bytes: &'b [u8]) -> Result<ExtentLend<'b>, ExtentError> {
        if !core::ptr::eq(self.bytes, bytes) {
            return Err(ExtentError::CorruptEnvelope);
        }
        let verified = VerifiedExtentBytes(ExtentPayload { spec: self.spec, bytes });
        Ok(ExtentLend { verified, proof: self.proof, file_offset: self.file_offset })
    }
}

#[derive(Clone, Debug)]
#[blaze::must_handle]
pub enum ExtentError {
    Misaligned,
    InvalidSpec,
    DigestMismatch,
    LengthOverflow,
    CorruptEnvelope,
    Store(StoreError),
    Lent(LentError),
    Snapshot(SnapshotError),
    Conflict,
}

impl From<StoreError> for ExtentError {
    fn from(error: StoreError) -> Self { Self::Store(error) }
}

impl From<LentError> for ExtentError {
    fn from(error: LentError) -> Self { Self::Lent(error) }
}

impl From<SnapshotError> for ExtentError {
    fn from(error: SnapshotError) -> Self { Self::Snapshot(error) }
}

impl fmt::Display for ExtentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Misaligned => f.write_str("extent requires 16 KiB alignment"),
            Self::InvalidSpec => f.write_str("invalid extent contract or family kind"),
            Self::DigestMismatch => f.write_str("extent bytes disagree with the declared identity"),
            Self::LengthOverflow => f.write_str("extent does not fit the segment or mapping"),
            Self::CorruptEnvelope => f.write_str("invalid BZEX01 extent envelope or location"),
            Self::Store(e) => fmt::Display::fmt(e, f),
            Self::Lent(e) => fmt::Display::fmt(e, f),
            Self::Snapshot(e) => fmt::Display::fmt(e, f),
            Self::Conflict => f.write_str("extent conflicts with an existing record"),
        }
    }
}

impl core::error::Error for ExtentError {}
