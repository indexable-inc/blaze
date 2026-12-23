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
use blaze_keyed::store::StoreError;

use super::{
    ENTRY, FOOTER, HEADER, SEGMENT_MOST,
    extent::{ExtentFamily, ExtentLoc, ExtentSpec, SpecError},
    format::segment_id,
};
use crate::Key;

const EXTENT_DIR_TAG: [u8; 8] = *b"BLPSDIR2";
const FRAME_CHECKPOINT: u8 = 0;
const FRAME_DELTA: u8 = 1;
const CONTRACT: usize = 8 + 1 + 8 + 32 + 8 + 32;
const EDGE: usize = MANIFEST_HEADER_LEN + CONTRACT;
const PREFIX: usize = EDGE + EXTENT_ENTRY_LEN;
// Digest, payload offset and length, family, schema, logical ID, extent ID.
// The BLPS name, record offset, kind and BZEX01 root are all derived.
const ROW: usize = 32 + 4 + 4 + 1 + 3 * 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct FrameHead {
    checkpoint: bool,
    generation: u64,
    checksum: [u8; 32],
    prev: Option<(u64, [u8; 32])>,
}

fn encode_frame(
    checkpoint: bool,
    generation: u64,
    checksum: [u8; 32],
    prev: Option<(u64, [u8; 32])>,
    rows: impl Iterator<Item = (Key, ExtentLoc)>,
) -> Result<Vec<u8>, StoreError> {
    let invalid = || StoreError::Manifest { generation, what: "invalid extent directory frame", at: 0 };
    let mut out = vec![0; PREFIX];
    for (_, loc) in rows {
        out.extend_from_slice(&loc.segment_digest.0);
        // fits: the 4 GiB BLPS cap includes the index and footer after the payload.
        let Ok(offset) = u32::try_from(loc.payload_at) else {
            return Err(StoreError::Manifest { generation, what: "extent payload offset exceeds u32", at: loc.payload_at });
        };
        out.extend_from_slice(&offset.to_le_bytes());
        // fits: the record length includes this payload and is a u32.
        let Ok(len) = u32::try_from(loc.payload_len) else {
            return Err(StoreError::Manifest { generation, what: "extent payload length exceeds u32", at: loc.payload_at });
        };
        out.extend_from_slice(&len.to_le_bytes());
        out.push(loc.spec.family.tag());
        out.extend_from_slice(&loc.spec.schema.0);
        out.extend_from_slice(&loc.spec.logical.0);
        out.extend_from_slice(loc.spec.extent.id.as_bytes());
    }
    let (prefix, records) = out.split_at_mut(PREFIX);
    let (header, rest) = prefix.split_at_mut(MANIFEST_HEADER_LEN);
    let (contract, table) = rest.split_at_mut(CONTRACT);
    contract.get_mut(..8).ok_or_else(invalid)?.copy_from_slice(&EXTENT_DIR_TAG);
    *contract.get_mut(8).ok_or_else(invalid)? = if checkpoint { FRAME_CHECKPOINT } else { FRAME_DELTA };
    contract.get_mut(9..17).ok_or_else(invalid)?.copy_from_slice(&generation.to_le_bytes());
    contract.get_mut(17..49).ok_or_else(invalid)?.copy_from_slice(&checksum);
    if let Some((prev_gen, prev_checksum)) = prev {
        contract.get_mut(49..57).ok_or_else(invalid)?.copy_from_slice(&prev_gen.to_le_bytes());
        contract.get_mut(57..89).ok_or_else(invalid)?.copy_from_slice(&prev_checksum);
    }
    let extent = ExtentRef::new(ExtentKind::Metadata, 1, records);
    table.copy_from_slice(&ExtentEntry { extent, startup: false }.encode());
    header.copy_from_slice(&UnifiedExtentManifest::encode(
        ExtentManifestMode::InlineStream, ManifestRole::StoreBundle, contract, table,
    ).map_err(|why| {
        let what = super::extent::manifest_problem(why);
        StoreError::Manifest { generation, what, at: 0 }
    })?);
    Ok(out)
}

pub(super) fn try_encode(generation: u64, checksum: [u8; 32], rows: impl Iterator<Item = (Key, ExtentLoc)>) -> Result<Vec<u8>, StoreError> {
    encode_frame(true, generation, checksum, None, rows)
}

pub(super) fn try_encode_delta(
    generation: u64,
    checksum: [u8; 32],
    prev: Option<(u64, [u8; 32])>,
    rows: impl Iterator<Item = (Key, ExtentLoc)>,
) -> Result<Vec<u8>, StoreError> {
    encode_frame(false, generation, checksum, prev, rows)
}

#[cfg(test)]
pub(super) fn encode(generation: u64, checksum: [u8; 32], rows: impl Iterator<Item = (Key, ExtentLoc)>) -> Vec<u8> {
    crate::must_ok(try_encode(generation, checksum, rows), "valid checkpoint fixture")
}

#[cfg(test)]
fn encode_delta(
    generation: u64,
    checksum: [u8; 32],
    prev: Option<(u64, [u8; 32])>,
    rows: impl Iterator<Item = (Key, ExtentLoc)>,
) -> Vec<u8> {
    crate::must_ok(try_encode_delta(generation, checksum, prev, rows), "valid delta fixture")
}

fn location(row: &[u8; ROW]) -> Option<ExtentLoc> {
    let segment_digest = ContentId(*crate::prefix(row.get(..32)?)?);
    let payload_at = u64::from(u32::from_le_bytes(*crate::prefix(row.get(32..36)?)?));
    let payload_len = u64::from(u32::from_le_bytes(*crate::prefix(row.get(36..40)?)?));
    if payload_at < STORE_EXTENT_ALIGNMENT || payload_at % STORE_EXTENT_ALIGNMENT != 0
        || payload_at + payload_len > SEGMENT_MOST - (ENTRY + FOOTER).widen_to::<u64>()
    {
        return None;
    }
    let family = ExtentFamily::from_tag(*row.get(40)?)?;
    let spec = ExtentSpec {
        family,
        schema: ContentId(*crate::prefix(row.get(41..73)?)?),
        logical: ContentId(*crate::prefix(row.get(73..105)?)?),
        extent: ExtentRef {
            id: ExtentId(*crate::prefix(row.get(105..)?)?),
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
        let (prefix, rest) = crate::split_prefix::<PREFIX>(input)?;
        let Ok(edge) = ExtentEntry::decode(prefix.get(EDGE..)?) else { return None };
        let Ok(len) = usize::try_from(edge.extent.len) else { return None };
        let (body, next) = (rest.get(..len)?, rest.get(len..)?);
        let (rows, extra) = crate::byte_rows::<ROW>(body);
        if !extra.is_empty() {
            return None;
        }
        *input = next;
        Some(Self { prefix, rows })
    }

    fn authenticated_head(&self) -> Option<FrameHead> {
        let Ok(view) = UnifiedExtentManifest::decode(self.prefix) else { return None };
        if view.header.mode != ExtentManifestMode::InlineStream || view.header.role != ManifestRole::StoreBundle
            || view.header.count != 1 || view.contract.len() != CONTRACT || view.contract.get(..8)? != EXTENT_DIR_TAG
        {
            return None;
        }
        let edge = view.entry(0)?;
        if edge.startup || edge.extent.kind != ExtentKind::Metadata || edge.extent.alignment != 1
            || !edge.extent.matches_bytes(blaze_own::pod::as_bytes_slice(self.rows))
        {
            return None;
        }
        let checkpoint = match *view.contract.get(8)? {
            FRAME_CHECKPOINT => true,
            FRAME_DELTA => false,
            _ => return None,
        };
        let generation = u64::from_le_bytes(*crate::prefix(view.contract.get(9..17)?)?);
        let checksum: [u8; 32] = *crate::prefix(view.contract.get(17..49)?)?;
        let prev_generation = u64::from_le_bytes(*crate::prefix(view.contract.get(49..57)?)?);
        let prev_checksum: [u8; 32] = *crate::prefix(view.contract.get(57..89)?)?;
        let prev = if prev_generation == 0 {
            if prev_checksum != [0; 32] {
                return None;
            }
            None
        } else {
            if checkpoint || prev_generation >= generation {
                return None;
            }
            Some((prev_generation, prev_checksum))
        };
        Some(FrameHead { checkpoint, generation, checksum, prev })
    }
}

fn replay_inner(
    bytes: &[u8],
    expected_prev: Option<(u64, [u8; 32])>,
    generation: u64,
    checksum: [u8; 32],
    mut visit: impl FnMut(Key, ExtentLoc),
) -> bool {
    let mut input = bytes;
    let mut head: Option<(u64, [u8; 32])> = None;
    while !input.is_empty() {
        let Some(frame) = Frame::take(&mut input) else { return false };
        let Some(binding) = frame.authenticated_head() else { return false };
        // An abandoned append can survive a torn slot. A later writer may
        // reuse its generation, but that does not commit the abandoned rows.
        if binding.generation == 0 || binding.generation > generation {
            return false;
        }
        match head {
            None => {
                if let Some(prev) = expected_prev {
                    // A delta tail reload MUST start with a delta frame cryptographically
                    // bound to the caller's exact previous head; a concurrent same-size
                    // checkpoint or unlinked frame forces a full replay from byte 0.
                    if binding.checkpoint || binding.prev != Some(prev) || binding.generation <= prev.0 {
                        return false;
                    }
                } else if binding.prev.is_some() {
                    return false;
                }
            }
            Some((previous_gen, previous_checksum)) => {
                if binding.checkpoint || previous_gen >= binding.generation {
                    return false;
                }
                if expected_prev.is_some() {
                    if binding.prev != Some((previous_gen, previous_checksum)) {
                        return false;
                    }
                } else if let Some(prev) = binding.prev {
                    if prev != (previous_gen, previous_checksum) {
                        return false;
                    }
                }
            }
        }
        if frame.rows.iter().any(|row| location(row).is_none()) {
            return false;
        }
        head = Some((binding.generation, binding.checksum));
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
            let key = match loc.spec.directory_key() {
                Ok(key) => key,
                Err(SpecError::Misaligned | SpecError::InvalidSpec | SpecError::Manifest(_)) => return false,
            };
            visit(key, loc);
        }
    }
    true
}

/// A torn tail must leave the caller's directory untouched. Check the entire
/// immutable mapping before iterating the rows a second time without hashing it.
pub(super) fn replay(bytes: &[u8], generation: u64, checksum: [u8; 32], visit: impl FnMut(Key, ExtentLoc)) -> bool {
    replay_inner(bytes, None, generation, checksum, visit)
}

/// Replay a delta tail starting past byte 0, requiring its first frame to be a
/// delta frame bound to the caller's exact previous `(generation, checksum)`.
pub(super) fn replay_delta(
    bytes: &[u8],
    prev: (u64, [u8; 32]),
    generation: u64,
    checksum: [u8; 32],
    visit: impl FnMut(Key, ExtentLoc),
) -> bool {
    replay_inner(bytes, Some(prev), generation, checksum, visit)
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
    let key = crate::must_ok(spec.key(), "extent key");
    let mut log = encode(1, [1; 32], core::iter::once((key, loc)));
    log.extend(encode_delta(2, [2; 32], Some((1, [1; 32])), core::iter::empty()));
    let mut seen = None;
    assert!(replay(&log, 2, [2; 32], |k, l| seen = Some((k, l))));
    assert_eq!(seen, Some((key, loc)));
    let reject = |_: Key, _: ExtentLoc| -> () { panic!("visited a location from a stale or torn directory") };
    assert!(!replay(&log, 1, [2; 32], reject));
    assert!(!replay(&log, 2, [1; 32], reject));
    for stale in [2, 3] {
        let mut abandoned = encode(stale, [3; 32], core::iter::once((key, loc)));
        abandoned.extend(encode_delta(2, [2; 32], None, core::iter::empty()));
        assert!(!replay(&abandoned, 2, [2; 32], reject));
    }
    for at in 0..log.len() {
        assert!(!replay(&log[..at], 2, [2; 32], reject));
        log[at] ^= 1;
        assert!(!replay(&log, 2, [2; 32], reject));
        log[at] ^= 1;
    }
}

#[cfg(test)]
#[test]
fn delta_replay_rejects_concurrent_same_size_checkpoint_and_unlinked_tail() {
    let make_loc = |tag: u8, payload: &[u8]| {
        let spec = ExtentSpec {
            family: ExtentFamily::CodeRecord,
            schema: ContentId([tag; 32]),
            logical: ContentId([tag.wrapping_add(1); 32]),
            extent: ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, payload),
        };
        let digest = ContentId([tag.wrapping_add(2); 32]);
        let loc = ExtentLoc {
            segment: segment_id(&digest),
            segment_digest: digest,
            record_at: HEADER.widen_to::<u64>(),
            payload_at: STORE_EXTENT_ALIGNMENT,
            payload_len: spec.extent.len,
            spec,
        };
        (crate::must_ok(spec.key(), "extent key"), loc)
    };
    let (k1, l1) = make_loc(1, b"first");
    let (k2, l2) = make_loc(2, b"second");
    let (k3, l3) = make_loc(3, b"third");

    // Process A saw gen 1 at `from` bytes.
    let gen1 = encode(1, [1; 32], core::iter::once((k1, l1)));
    let from = gen1.len();

    // Concurrent same-size checkpoint at gen 2 replaces [0..from], then gen 3 appends a delta.
    let mut disk = encode(2, [2; 32], core::iter::once((k2, l2)));
    assert_eq!(disk.len(), from, "concurrent checkpoint has the exact same size");
    disk.extend(encode_delta(3, [3; 32], Some((2, [2; 32])), core::iter::once((k3, l3))));

    let reject = |_: Key, _: ExtentLoc| -> () { panic!("split-brain delta must not visit rows") };
    assert!(!replay_delta(&disk[from..], (1, [1; 32]), 3, [3; 32], reject));

    // An unlinked delta appended after the concurrent checkpoint is also rejected for delta replay.
    let mut unlinked = encode(2, [2; 32], core::iter::once((k2, l2)));
    unlinked.extend(encode_delta(3, [3; 32], None, core::iter::once((k3, l3))));
    assert!(!replay_delta(&unlinked[from..], (1, [1; 32]), 3, [3; 32], reject));

    // Full replay from byte 0 recovers both gen 2's checkpoint row and gen 3's delta row.
    let mut expected = [(k2, l2), (k3, l3)].into_iter();
    assert!(replay(&disk, 3, [3; 32], |k, l| assert_eq!(expected.next(), Some((k, l)))));
    assert_eq!(expected.next(), None);

    // An unlinked intermediate frame in a delta tail must also be rejected.
    let mut broken_chain = encode_delta(2, [2; 32], Some((1, [1; 32])), core::iter::once((k2, l2)));
    broken_chain.extend(encode_delta(3, [3; 32], None, core::iter::once((k3, l3))));
    assert!(!replay_delta(&broken_chain, (1, [1; 32]), 3, [3; 32], reject));

    // Legitimate chained delta from (1, [1; 32]) -> (2, [2; 32]) succeeds on delta fast path.
    let delta = encode_delta(2, [2; 32], Some((1, [1; 32])), core::iter::once((k2, l2)));
    let mut expected = Some((k2, l2));
    assert!(replay_delta(&delta, (1, [1; 32]), 2, [2; 32], |k, l| assert_eq!(expected.take(), Some((k, l)))));
    assert_eq!(expected, None);
}
