//! Sealing a namespace's segments into the objects an origin holds (remote-read.md, "Objects"):
//! each segment is checked whole by the store's own check, then its index (each entry with its
//! value's digest), its summary (filter, fences, page digests), the manifest and the signed
//! head are laid out. Pure: the caller writes the objects (only CI, and later the remote
//! workers, write a shared origin). Every object but the head is named by a digest, so an
//! origin is filled by adding objects and then replacing the head.

use blaze_cas::plain::{Entry, Namespace, check_segment};
use blaze_hex::Hex;
use blaze_ids::ContentId;
use blaze_keyed::store::{ENTRY, StoreError};
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, Vec, cap};

use super::form::{self, Head, Object, PAGE_ENTRIES_MOST, REMOTE_ENTRY, Row};
use crate::pack::{PackEncodeError, PackRecord, PackSegment, encode_pack_index};
use crate::trust::Signer;
use crate::wire_segment::{self, WireSegmentError};

/// Why segments were not sealed into an origin's objects: each names the segment.
#[derive(Debug)]
pub enum PublishError {
    /// The store's own check refused it.
    Segment(StoreError),
    Namespace { segment: ContentId, found: Namespace, wanted: Namespace },
    Entry { segment: ContentId, index: u32, what: &'static str },
    /// Encoding the `BZS1` wire segment failed.
    Wire { segment: ContentId, error: WireSegmentError },
    /// Encoding the `BZPK` v1 pack index failed.
    Pack(PackEncodeError),
    TooMany { segments: u64 },
    /// The prefix would be past what any reader takes (`form::PREFIX_MOST`).
    PrefixTooLarge { len: u64 },
}

impl From<StoreError> for PublishError {
    fn from(error: StoreError) -> PublishError {
        PublishError::Segment(error)
    }
}

impl core::fmt::Display for PublishError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fn hex(id: &ContentId) -> Hex<'_> {
            Hex(id.0.get(..6).unwrap_or(&id.0))
        }
        match self {
            PublishError::Segment(error) => write!(f, "{error}"),
            PublishError::Namespace { segment, found, wanted } => write!(f, "segment {}: of namespace {:#x}, not {:#x}", hex(segment), found.0, wanted.0),
            PublishError::Entry { segment, index, what } => write!(f, "segment {}, entry {index}: {what}", hex(segment)),
            PublishError::Wire { segment, error } => write!(f, "segment {} wire encode: {error}", hex(segment)),
            PublishError::Pack(error) => write!(f, "pack index encode: {error}"),
            PublishError::TooMany { segments } => write!(f, "{segments} segments, past the {} a manifest names", form::ROWS_MOST),
            PublishError::PrefixTooLarge { len } => write!(f, "a prefix of {len} bytes, past the {} a reader takes", form::PREFIX_MOST),
        }
    }
}

impl core::error::Error for PublishError {}

/// One object to write: its name's object and its bytes.
pub struct Sealed<'a> {
    pub object: Object,
    pub bytes: Vec<u8, Alloc<'a>>,
}

fn records(bytes: &[u8], at: u64, count: u32) -> Result<core::slice::ChunksExact<'_, u8>, PublishError> {
    let bad = || StoreError::Other { what: "segment index outside segment" };
    let Ok(start) = usize::try_from(at) else {
        return Err(StoreError::Other { what: "segment index offset exceeds address space" }.into());
    };
    let len = crate::index(count).checked_mul(ENTRY).ok_or_else(bad)?;
    let run = bytes.get(start..).and_then(|tail| tail.get(..len)).ok_or_else(bad)?;
    Ok(run.chunks_exact(ENTRY))
}

fn payload<'a>(bytes: &'a [u8], entry: &Entry, segment: ContentId, index: u32) -> Result<&'a [u8], PublishError> {
    let bad = || PublishError::Entry { segment, index, what: "payload outside segment" };
    let Ok(at) = usize::try_from(entry.at) else {
        return Err(PublishError::Entry { segment, index, what: "payload offset exceeds address space" });
    };
    let len = crate::index(entry.len);
    bytes.get(at..)
        .and_then(|tail| tail.get(..len))
        .ok_or_else(bad)
}

/// The objects of an origin holding `segments` (whole plain segments of `namespace`), at
/// `generation`, signed by `signer`; the segments themselves are among them, unchanged. Each
/// segment is checked whole first; one that fails, or is of another namespace, stops it by name.
pub fn publish<'a>(namespace: Namespace, generation: u64, signer: &Signer, segments: &[&[u8]], page_entries: u32, alloc: Alloc<'a>) -> Result<Vec<Sealed<'a>, Alloc<'a>>, PublishError> {
    publish_bound(namespace, generation, signer, None, segments, page_entries, alloc)
}

/// [`publish`], the head's signature bound to `bound` when given (a published set's id,
/// blaze-remote published/set.rs `SetName::id`): signed over `bound || head[..HEAD_SIGNED]`, so
/// the head stands only for the set it was made for and a head of another set is refused.
pub fn publish_bound<'a>(
    namespace: Namespace,
    generation: u64,
    signer: &Signer,
    bound: Option<&ContentId>,
    segments: &[&[u8]],
    page_entries: u32,
    alloc: Alloc<'a>,
) -> Result<Vec<Sealed<'a>, Alloc<'a>>, PublishError> {
    if namespace == Namespace::LOCAL || !(1..=PAGE_ENTRIES_MOST).contains(&page_entries) {
        return Err(PublishError::Segment(StoreError::Other { what: "invalid remote namespace or index page size" }));
    }
    let mut out: Vec<Sealed<'a>, Alloc<'a>> = Vec::new_in(alloc);
    let mut summaries = BTreeMap::new_in(alloc);
    let mut prefix_len = crate::wide(form::HEAD_LEN + form::MANIFEST_HEADER);
    let mut rows = LinearGuard::new(cap::Vec::<Row>::new(), |v| v.drop_with(alloc));
    let mut wire_encoder = wire_segment::WireSegmentEncoder::new_in(alloc);
    for &bytes in segments {
        let described = check_segment(bytes)?;
        if described.namespace != namespace {
            return Err(PublishError::Namespace { segment: described.digest, found: described.namespace, wanted: namespace });
        }
        if summaries.contains_key(&described.digest) {
            continue;
        }
        if rows.len() >= crate::index(form::ROWS_MOST) {
            return Err(PublishError::TooMany { segments: crate::wide(rows.len()) + 1 });
        }
        let pages = form::pages_for(described.count, page_entries);
        if described.count > form::COUNT_MOST || crate::wide(form::SUMMARY_HEADER) + u64::from(pages) * crate::wide(form::FENCE) > form::SUMMARY_MOST {
            return Err(PublishError::Entry { segment: described.digest, index: described.count, what: "too many records or index pages for a summary" });
        }
        let run = records(bytes, described.index_at, described.count)?;
        let count = run.len();
        if count > (usize::MAX >> 1) / REMOTE_ENTRY {
            return Err(PublishError::Entry { segment: described.digest, index: described.count, what: "index too large for this platform" });
        }
        let mut remaining = described.index_at - crate::wide(blaze_keyed::store::HEADER);
        let mut index: Vec<u8, Alloc<'_>> = Vec::with_capacity_in(count * REMOTE_ENTRY, alloc);
        let mut keys = LinearGuard::new(with alloc = alloc { cap::Vec::<ContentId>::with_capacity(count) }, |v| v.drop_with(alloc));
        for (i, raw) in (0..described.count).zip(run) {
            let entry = Entry::decode(raw).map_err(|what| PublishError::Entry { segment: described.digest, index: i, what })?;
            let payload = payload(bytes, &entry, described.digest, i)?;
            remaining = remaining.checked_sub(u64::from(entry.len)).ok_or(PublishError::Entry {
                segment: described.digest, index: i, what: "records exceed the segment payload area",
            })?;
            index.extend_from_slice(raw);
            index.extend_from_slice(&crate::segment::value_digest(entry.tag, payload).0);
            with alloc = alloc { keys.push(entry.key); }
        }
        let page_size = crate::index(page_entries);
        let chunks = index.chunks(page_size * REMOTE_ENTRY);
        let mut digests = LinearGuard::new(with alloc = alloc { cap::Vec::<ContentId>::with_capacity(chunks.len()) }, |v| v.drop_with(alloc));
        with alloc = alloc { digests.extend_from_iter(chunks.map(form::page_digest)); }
        let mut summary = Vec::new_in(alloc);
        form::encode_summary(described.digest, keys.as_slice(), page_entries, digests.as_slice(), &mut summary)
            .map_err(|what| PublishError::Entry { segment: described.digest, index: described.count, what })?;
        prefix_len += crate::wide(form::ROW) + crate::wide(summary.len());
        if prefix_len > form::PREFIX_MOST {
            return Err(PublishError::PrefixTooLarge { len: prefix_len });
        }
        let mut wire = Vec::new_in(alloc);
        wire_encoder.encode(bytes, &mut wire).map_err(|error| PublishError::Wire { segment: described.digest, error })?;
        let item = Row {
            segment: described.digest,
            len: crate::wide(bytes.len()),
            index_at: described.index_at,
            count: described.count,
            pages,
            page_entries,
            summary: ContentId::of(form::SUMMARY_DOMAIN, &summary),
            summary_len: crate::wide(summary.len()),
            wire_len: crate::wide(wire.len()),
        };
        with alloc = alloc { rows.push(item); }
        let mut whole = Vec::with_capacity_in(bytes.len(), alloc);
        whole.extend_from_slice(bytes);
        out.push(Sealed { object: Object::Segment(described.digest), bytes: whole });
        out.push(Sealed { object: Object::SegmentWire(described.digest), bytes: wire });
        out.push(Sealed { object: Object::Index(described.digest), bytes: index });
        summaries.insert(described.digest, out.len());
        out.push(Sealed { object: Object::Summary(described.digest), bytes: summary });
    }
    rows.sort_unstable_by_key(|row| row.segment);
    let mut manifest = Vec::new_in(alloc);
    form::encode_manifest(namespace, generation, rows.as_slice(), &mut manifest)
        .map_err(|what| PublishError::Segment(StoreError::Other { what }))?;
    let digest = ContentId::of(form::MANIFEST_DOMAIN, &manifest);
    let head = Head { namespace, generation, manifest: digest, manifest_len: crate::wide(manifest.len()), signer: signer.public() };
    let head = head.encode(|domain, body| match bound {
        None => signer.sign(domain, body, alloc),
        Some(bound) => {
            let mut message = [0u8; 32 + form::HEAD_SIGNED];
            for (dst, src) in message.iter_mut().zip(bound.0.iter().chain(body)) {
                *dst = *src;
            }
            signer.sign(domain, &message, alloc)
        }
    });
    // The prefix (published.md): the head, the manifest, then each row's summary in row order,
    // the same bytes as the three objects, so each part is checked as they are.
    let Ok(capacity) = usize::try_from(prefix_len) else {
        return Err(PublishError::PrefixTooLarge { len: prefix_len });
    };
    let mut prefix = Vec::with_capacity_in(capacity, alloc);
    prefix.extend_from_slice(&head);
    prefix.extend_from_slice(&manifest);
    for row in rows.iter() {
        let summary = summaries.get(&row.segment).and_then(|&i| out.as_slice().get(i))
            .ok_or(PublishError::Entry { segment: row.segment, index: 0, what: "missing sealed summary" })?;
        prefix.extend_from_slice(&summary.bytes);
    }
    out.push(Sealed { object: Object::Manifest(digest), bytes: manifest });
    let mut bytes = Vec::with_capacity_in(head.len(), alloc);
    bytes.extend_from_slice(&head);
    out.push(Sealed { object: Object::Head, bytes });
    out.push(Sealed { object: Object::Prefix, bytes: prefix });
    Ok(out)
}

/// Seals a `BZPK` v1 pack index object (`Object::PackIndex`) over already-sealed `Object::Segment`
/// and `Object::SegmentWire` pairs belonging to `namespace` and `closure_id`.
pub fn seal_pack_index<'a>(
    namespace: Namespace,
    closure_id: ContentId,
    sealed_objects: &[Sealed<'_>],
    alloc: Alloc<'a>,
) -> Result<Sealed<'a>, PublishError> {
    let mut pack_segs = LinearGuard::new(cap::Vec::<PackSegment>::new(), |v| v.drop_with(alloc));
    let mut pack_recs = LinearGuard::new(cap::Vec::<PackRecord>::new(), |v| v.drop_with(alloc));
    let mut seen = BTreeSet::new_in(alloc);
    let mut wires = BTreeMap::new_in(alloc);
    if namespace == Namespace::LOCAL {
        return Err(PublishError::Segment(StoreError::Other { what: "a local namespace has no remote pack" }));
    }
    for sealed in sealed_objects {
        if let Object::SegmentWire(segment) = sealed.object {
            if wires.len() >= crate::index(form::PACK_SEGMENTS_MOST) {
                return Err(PublishError::TooMany { segments: crate::wide(wires.len()) + 1 });
            }
            if wires.insert(segment, sealed.bytes.as_slice()).is_some() {
                return Err(PublishError::Entry { segment, index: 0, what: "duplicate wire segment" });
            }
        }
    }
    for sealed in sealed_objects {
        let Object::Segment(seg_digest) = sealed.object else { continue };
        let bytes = sealed.bytes.as_slice();
        let described = check_segment(bytes)?;
        if described.namespace != namespace {
            return Err(PublishError::Namespace {
                segment: described.digest,
                found: described.namespace,
                wanted: namespace,
            });
        }
        if seg_digest != described.digest {
            return Err(PublishError::Entry { segment: seg_digest, index: 0, what: "segment name differs from its digest" });
        }
        if !seen.insert(seg_digest) {
            continue;
        }
        if pack_segs.len() >= crate::index(form::PACK_SEGMENTS_MOST) {
            return Err(PublishError::TooMany { segments: crate::wide(pack_segs.len()) + 1 });
        }
        let size = crate::wide(crate::pack::PACK_HEADER) + (crate::wide(pack_segs.len()) + 1) * crate::wide(crate::pack::PACK_SEG_ROW)
            + (crate::wide(pack_recs.len()) + u64::from(described.count)) * crate::wide(crate::pack::PACK_REC_ROW);
        if size > form::PACK_INDEX_MOST {
            return Err(PublishError::Pack(PackEncodeError::TooLarge { len: size, most: form::PACK_INDEX_MOST }));
        }
        let wire = *wires.get(&seg_digest).ok_or(PublishError::Entry { segment: seg_digest, index: 0, what: "missing wire segment" })?;
        let verified = wire_segment::decode_wire_segment_verified(wire, crate::wide(bytes.len()), alloc)
            .map_err(|error| PublishError::Wire { segment: seg_digest, error })?;
        if verified.described() != described {
            return Err(PublishError::Entry { segment: seg_digest, index: 0, what: "wire segment differs from its plain segment" });
        }
        let wire_len = crate::wide(wire.len());
        let Ok(seg_idx) = u16::try_from(pack_segs.len()) else {
            return Err(PublishError::TooMany { segments: crate::wide(pack_segs.len()) });
        };
        let item = PackSegment {
            segment: described.digest,
            raw_len: crate::wide(bytes.len()),
            wire_len,
            index_at: described.index_at,
            count: described.count,
        };
        with alloc = alloc { pack_segs.push(item); }
        let run = records(bytes, described.index_at, described.count)?;
        for (i, raw) in (0..described.count).zip(run) {
            let entry = Entry::decode(raw).map_err(|what| PublishError::Entry {
                segment: described.digest,
                index: i,
                what,
            })?;
            let payload = payload(bytes, &entry, described.digest, i)?;
            let item = PackRecord {
                key: entry.key,
                value_digest: crate::segment::value_digest(entry.tag, payload),
                offset: entry.at,
                len: entry.len,
                seg_idx,
                tag: entry.tag,
            };
            with alloc = alloc { pack_recs.push(item); }
        }
    }
    let mut out_bytes = Vec::new_in(alloc);
    let digest = encode_pack_index(
        namespace,
        closure_id,
        pack_segs.as_slice(),
        pack_recs.as_slice(),
        &mut out_bytes,
    )
    .map_err(PublishError::Pack)?;
    Ok(Sealed {
        object: Object::PackIndex(digest),
        bytes: out_bytes,
    })
}
