//! Append one BZEX01 frame per changed generation. Its contract binds the head,
//! its sole inline Metadata edge authenticates the packed locations. Only the
//! last frame can establish freshness. Older locations still need a matching
//! full digest in the active manifest before they can be used.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_ids::{
    ContentId,
    extent::{
        EXTENT_ENTRY_LEN, ExtentEntry, ExtentId, ExtentKind, ExtentManifestMode,
        ExtentRef, MANIFEST_HEADER_LEN, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
    },
};
use blaze_int::Int;

use super::{
    ENTRY, FOOTER, HEADER, SEGMENT_MOST,
    extent::{ExtentFamily, ExtentLoc, ExtentSpec},
    format::segment_id,
};
use crate::Key;

const EXTENT_DIR_TAG: [u8; 8] = *b"BLPSDIR1";
const CONTRACT: usize = 8 + 8 + 32;
const EDGE: usize = MANIFEST_HEADER_LEN + CONTRACT;
const PREFIX: usize = EDGE + EXTENT_ENTRY_LEN;
// Digest, payload offset and length, family, schema, logical ID, extent ID.
// The BLPS name, record offset, kind and BZEX01 root are all derived.
const ROW: usize = 32 + 4 + 4 + 1 + 3 * 32;

pub(super) fn encode(generation: u64, checksum: [u8; 32], rows: impl Iterator<Item = (Key, ExtentLoc)>) -> Vec<u8> {
    let mut out = vec![0; PREFIX];
    out.reserve(rows.size_hint().0.saturating_mul(ROW));
    for (_, loc) in rows {
        out.extend_from_slice(&loc.segment_digest.0);
        // fits: the 4 GiB BLPS cap includes the index and footer after the payload.
        out.extend_from_slice(&loc.payload_at.narrow_or_stop::<u32>().to_le_bytes());
        // fits: the record length includes this payload and is a u32.
        out.extend_from_slice(&loc.payload_len.narrow_or_stop::<u32>().to_le_bytes());
        out.push(loc.spec.family.tag());
        out.extend_from_slice(&loc.spec.schema.0);
        out.extend_from_slice(&loc.spec.logical.0);
        out.extend_from_slice(loc.spec.extent.id.as_bytes());
    }
    let (prefix, records) = out.split_at_mut(PREFIX);
    let (header, rest) = prefix.split_at_mut(MANIFEST_HEADER_LEN);
    let (contract, table) = rest.split_at_mut(CONTRACT);
    contract[..8].copy_from_slice(&EXTENT_DIR_TAG);
    contract[8..16].copy_from_slice(&generation.to_le_bytes());
    contract[16..].copy_from_slice(&checksum);
    let extent = ExtentRef::new(ExtentKind::Metadata, 1, records);
    table.copy_from_slice(&ExtentEntry { extent, startup: false }.encode());
    header.copy_from_slice(&UnifiedExtentManifest::encode(
        ExtentManifestMode::InlineStream, ManifestRole::StoreBundle, contract, table,
    ).expect("one canonical metadata edge"));
    out
}

fn location(row: &[u8; ROW]) -> Option<ExtentLoc> {
    let segment_digest = ContentId(row[..32].try_into().expect("digest"));
    let payload_at = u64::from(u32::from_le_bytes(row[32..36].try_into().expect("offset")));
    let payload_len = u64::from(u32::from_le_bytes(row[36..40].try_into().expect("length")));
    if payload_at < STORE_EXTENT_ALIGNMENT || !payload_at.is_multiple_of(STORE_EXTENT_ALIGNMENT)
        || payload_at + payload_len > SEGMENT_MOST - (ENTRY + FOOTER).widen_to::<u64>()
    {
        return None;
    }
    let family = ExtentFamily::from_tag(row[40])?;
    let spec = ExtentSpec {
        family,
        schema: ContentId(row[41..73].try_into().expect("schema")),
        logical: ContentId(row[73..105].try_into().expect("logical ID")),
        extent: ExtentRef {
            id: ExtentId(row[105..].try_into().expect("extent ID")),
            kind: family.kind(),
            alignment: STORE_EXTENT_ALIGNMENT,
            len: payload_len,
        },
    };
    Some(ExtentLoc {
        segment: segment_id(&segment_digest),
        segment_digest,
        record_at: payload_at - STORE_EXTENT_ALIGNMENT + HEADER.widen_to::<u64>(),
        payload_at,
        payload_len,
        spec,
    })
}

struct Frame<'a> {
    prefix: &'a [u8; PREFIX],
    rows: &'a [[u8; ROW]],
}

impl<'a> Frame<'a> {
    fn take(input: &mut &'a [u8]) -> Option<Self> {
        let (prefix, rest) = input.split_first_chunk::<PREFIX>()?;
        let Ok(edge) = ExtentEntry::decode(&prefix[EDGE..]) else { return None };
        let Ok(len) = usize::try_from(edge.extent.len) else { return None };
        let (body, next) = rest.split_at_checked(len)?;
        let (rows, extra) = body.as_chunks::<ROW>();
        if !extra.is_empty() {
            return None;
        }
        *input = next;
        Some(Self { prefix, rows })
    }

    fn authenticated_head(&self) -> Option<(u64, [u8; 32])> {
        let Ok(view) = UnifiedExtentManifest::decode(self.prefix) else { return None };
        if view.header.mode != ExtentManifestMode::InlineStream || view.header.role != ManifestRole::StoreBundle
            || view.header.count != 1 || view.contract.len() != CONTRACT || view.contract[..8] != EXTENT_DIR_TAG
        {
            return None;
        }
        let edge = view.entry(0)?;
        if edge.startup || edge.extent.kind != ExtentKind::Metadata || edge.extent.alignment != 1
            || !edge.extent.matches_bytes(self.rows.as_flattened())
        {
            return None;
        }
        let generation = u64::from_le_bytes(view.contract[8..16].try_into().expect("generation"));
        Some((generation, view.contract[16..].try_into().expect("segment set checksum")))
    }
}

/// A torn tail must leave the caller's directory untouched. Check the entire
/// immutable mapping before iterating the rows a second time without hashing it.
pub(super) fn replay(bytes: &[u8], generation: u64, checksum: [u8; 32], mut visit: impl FnMut(Key, ExtentLoc)) -> bool {
    let mut input = bytes;
    let mut head = None;
    while !input.is_empty() {
        let Some(frame) = Frame::take(&mut input) else { return false };
        let Some(binding) = frame.authenticated_head() else { return false };
        // An abandoned append can survive a torn slot. A later writer may
        // reuse its generation, but that does not commit the abandoned rows.
        if binding.0 == 0 || binding.0 > generation || head.is_some_and(|(previous, _)| previous >= binding.0) {
            return false;
        }
        if frame.rows.iter().any(|row| location(row).is_none()) {
            return false;
        }
        head = Some(binding);
    }
    if head != Some((generation, checksum)) {
        return false;
    }
    input = bytes;
    while !input.is_empty() {
        let Some(frame) = Frame::take(&mut input) else { return false };
        for row in frame.rows {
            let Some(loc) = location(row) else { return false };
            // The decoded family chooses the kind and alignment is fixed.
            let key = loc.spec.key().expect("valid store extent by construction");
            visit(key, loc);
        }
    }
    true
}

#[cfg(test)]
#[test]
fn a_bad_log_never_visits_even_a_whole_first_frame() {
    let spec = ExtentSpec {
        family: ExtentFamily::CodeRecord,
        schema: ContentId([3; 32]),
        logical: ContentId([4; 32]),
        extent: ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, b"record"),
    };
    let digest = ContentId([5; 32]);
    let loc = ExtentLoc {
        segment: segment_id(&digest),
        segment_digest: digest,
        record_at: HEADER.widen_to::<u64>(),
        payload_at: STORE_EXTENT_ALIGNMENT,
        payload_len: spec.extent.len,
        spec,
    };
    let key = spec.key().unwrap();
    let mut log = encode(1, [1; 32], core::iter::once((key, loc)));
    log.extend(encode(2, [2; 32], core::iter::empty()));
    let mut seen = None;
    assert!(replay(&log, 2, [2; 32], |k, l| seen = Some((k, l))));
    assert_eq!(seen, Some((key, loc)));
    let reject = |_: Key, _: ExtentLoc| -> () { panic!("visited a location from a stale or torn directory") };
    assert!(!replay(&log, 1, [2; 32], reject));
    assert!(!replay(&log, 2, [1; 32], reject));
    for stale in [2, 3] {
        let mut abandoned = encode(stale, [3; 32], core::iter::once((key, loc)));
        abandoned.extend(encode(2, [2; 32], core::iter::empty()));
        assert!(!replay(&abandoned, 2, [2; 32], reject));
    }
    for at in 0..log.len() {
        assert!(!replay(&log[..at], 2, [2; 32], reject));
        log[at] ^= 1;
        assert!(!replay(&log, 2, [2; 32], reject));
        log[at] ^= 1;
    }
}
