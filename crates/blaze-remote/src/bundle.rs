//! A bundle: a signed manifest naming whole segments to fetch before a first build, for one
//! (namespace, toolchain, target, cfg set). Its records are the top tier only.
//!
//! Layout: `BLRB`, format u32, namespace u64, issued u64, key list serial u64, segments u32,
//! sketch format u32, then the toolchain, target and cfg names, each zero-padded to 64 bytes (232 bytes
//! so far). Then per segment 56 bytes: digest 32, length u64, index offset u64, records u32,
//! zero u32. Last come the signer's key (32) and signature (64).
//!
//! A bundle's id is inline (its parts are name parts, at most [`PART_MOST`] bytes); its segment
//! list is in the allocator `'a` its caller names; the signature check is noted in the caller's
//! [`Ledger`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_own::{Alloc, BTreeSet, FixedString, Vec};

#[cfg(feature = "sign")]
use crate::trust::Signer;
#[cfg(feature = "sign")]
use blaze_own::{DropWith, LinearGuard, cap};
use crate::{
    name::{self, BadName, ObjectName, PART_MOST, Toolchain},
    segment::SegmentRef,
    trust::{About, Ledger, PublicKey, Refusal, Why, verify_sig},
    wire::{Bounded, key_at, sig_at, u32_at, u64_at},
};

const DOMAIN: &str = "blaze-remote bundle 1";
const ROW: usize = SegmentRef::ROW;
const HEADER: usize = 232;
const SKETCH_FORMAT: u32 = 2;

pub(crate) fn has_sketch(verified_manifest: &[u8]) -> Option<bool> {
    Some(u32_at(verified_manifest, 36)? == SKETCH_FORMAT)
}

pub(crate) fn sketch_id(verified_manifest: &[u8]) -> ContentId {
    ContentId::of("blaze-remote bundle sketch 2", verified_manifest)
}
pub(crate) const SEGMENTS_MOST_WIRE: u32 = 4096;
/// The most segments a bundle names.
pub const SEGMENTS_MOST: usize = crate::index(SEGMENTS_MOST_WIRE);
/// The most bytes a manifest may be.
pub const MANIFEST_MOST: u64 = crate::wide(HEADER + SEGMENTS_MOST * ROW + 96);

/// What a bundle is for.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BundleId {
    pub toolchain: Toolchain,
    pub target: FixedString<PART_MOST>,
    pub cfg: FixedString<PART_MOST>,
}

impl BundleId {
    pub fn new(toolchain: &str, target: &str, cfg: &str) -> Result<BundleId, BadName> {
        name::part("target", target)?;
        name::part("cfg", cfg)?;
        Ok(BundleId { toolchain: Toolchain::new(toolchain)?, target: name::cut_to(target), cfg: name::cut_to(cfg) })
    }

    pub fn object(&self, namespace: Namespace) -> Result<ObjectName, BadName> {
        name::bundle(namespace, &self.toolchain, self.target.as_str(), self.cfg.as_str())
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Bundle<'a> {
    pub namespace: Namespace,
    pub id: BundleId,
    pub issued: u64,
    pub keys_serial: u64,
    pub segments: Bounded<SegmentRef, SEGMENTS_MOST, Alloc<'a>>,
}

/// A segment is fetched once and consumed once, even when a sketch is used.
pub(crate) fn checked_segments<'a>(segments: Vec<SegmentRef, Alloc<'a>>, alloc: Alloc<'a>) -> Result<Bounded<SegmentRef, SEGMENTS_MOST, Alloc<'a>>, Why> {
    let segments = Bounded::new(segments)?;
    let mut named = BTreeSet::new_in(alloc);
    for segment in &segments {
        if !named.try_insert(segment.digest()).map_err(|failure| Why::Allocation(failure.why))? {
            return Err(Why::Malformed("a bundle names one segment twice"));
        }
    }
    Ok(segments)
}

#[cfg(feature = "sign")]
fn padded(out: &mut cap::Vec<u8>, text: &str) using alloc: Alloc<'_> {
    // All three names are held in FixedString<PART_MOST>.
    let end = out.len() + PART_MOST;
    out.extend_from_slice(text.as_bytes());
    out.resize(end, 0);
}

fn unpadded(field: &[u8]) -> Option<&str> {
    let end = field.iter().position(|b| *b == 0).unwrap_or(field.len());
    if field.get(end..)?.iter().any(|b| *b != 0) {
        return None;
    }
    core::str::from_utf8(field.get(..end)?).ok()
}

impl<'a> Bundle<'a> {
    #[cfg(feature = "sign")]
    /// Release the signed manifest with `drop_with(alloc)`.
    pub fn encode(&self, signer: &Signer, alloc: Alloc<'_>) -> Result<cap::Vec<u8>, Why> {
        self.encode_manifest(signer, false, alloc)
    }

    #[cfg(feature = "sign")]
    pub(crate) fn encode_with_sketch(&self, signer: &Signer, alloc: Alloc<'_>) -> Result<cap::Vec<u8>, Why> {
        self.encode_manifest(signer, true, alloc)
    }

    #[cfg(feature = "sign")]
    fn encode_manifest(&self, signer: &Signer, sketch: bool, alloc: Alloc<'_>) -> Result<cap::Vec<u8>, Why> {
        let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            out.try_reserve_exact(HEADER + self.segments.len() * ROW + 96).map_err(Why::Allocation)?;
            out.extend_from_slice(b"BLRB");
            out.extend_from_slice(&1u32.to_le_bytes());
            out.extend_from_slice(&self.namespace.0.to_le_bytes());
            out.extend_from_slice(&self.issued.to_le_bytes());
            out.extend_from_slice(&self.keys_serial.to_le_bytes());
            // Bounded limits the count to SEGMENTS_MOST. An overflow marker is invalid on decode.
            out.extend_from_slice(&u32::try_from(self.segments.len()).unwrap_or(SEGMENTS_MOST_WIRE + 1).to_le_bytes());
            out.extend_from_slice(&(if sketch { SKETCH_FORMAT } else { 0 }).to_le_bytes());
            padded(&mut out, self.id.toolchain.as_str());
            padded(&mut out, self.id.target.as_str());
            padded(&mut out, self.id.cfg.as_str());
            for segment in &self.segments {
                out.extend_from_slice(&segment.encode());
            }
            out.extend_from_slice(&signer.public().0);
            let signature = signer.sign(DOMAIN, &out, alloc);
            out.extend_from_slice(&signature);
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// The manifest in `bytes`, its signature checked under the key it names, and its
    /// coordinates checked to be the ones asked for (an object binds where it lies).
    pub fn decode(object: &str, bytes: &[u8], namespace: Namespace, id: &BundleId, alloc: Alloc<'a>, ledger: &Ledger<'_>) -> Result<(Bundle<'a>, PublicKey), Refusal> {
        let refuse = |why| Refusal::new(object, None, why);
        let truncated = || refuse(Why::Malformed("truncated bundle manifest"));
        id.object(namespace).map_err(|why| refuse(Why::Name(why)))?;
        let len = crate::wide(bytes.len());
        if len > MANIFEST_MOST {
            return Err(refuse(Why::TooLarge { len, most: MANIFEST_MOST }));
        }
        if bytes.len() < HEADER + 96 || !bytes.starts_with(b"BLRB") || u32_at(bytes, 4).ok_or_else(truncated)? != 1 {
            return Err(refuse(Why::Malformed("not a bundle manifest of format 1")));
        }
        if !matches!(u32_at(bytes, 36).ok_or_else(truncated)?, 0 | SKETCH_FORMAT) {
            return Err(refuse(Why::Malformed("unknown bundle sketch format")));
        }
        let count = crate::index(u32_at(bytes, 32).ok_or_else(truncated)?);
        if count > SEGMENTS_MOST || bytes.len() != HEADER + count * ROW + 96 {
            return Err(refuse(Why::Length { len, wanted: crate::wide(HEADER + count.min(SEGMENTS_MOST) * ROW + 96) }));
        }
        let body = bytes.len() - 64;
        let signer = PublicKey(key_at(bytes, body - 32).ok_or_else(truncated)?);
        let signed = bytes.get(..body).ok_or_else(truncated)?;
        if let Err(why) = verify_sig(&signer, DOMAIN, signed, &sig_at(bytes, body).ok_or_else(truncated)?, ledger) {
            return Err(Refusal::new(object, Some(About::Signer(signer)), Why::Signature(why)));
        }
        let found = u64_at(bytes, 8).ok_or_else(truncated)?;
        if found != namespace.0 && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(refuse(Why::Namespace { found, wanted: namespace.0 }));
        }
        let names = (bytes.get(40..104).and_then(unpadded), bytes.get(104..168).and_then(unpadded), bytes.get(168..232).and_then(unpadded));
        if names != (Some(id.toolchain.as_str()), Some(id.target.as_str()), Some(id.cfg.as_str())) {
            return Err(refuse(Why::Malformed("a bundle manifest for other coordinates than where it lies")));
        }
        let mut segments = Vec::try_with_capacity_in(count, alloc).map_err(|error| refuse(Why::Allocation(error)))?;
        let rows = signed.get(HEADER..body - 32).ok_or_else(|| refuse(Why::Malformed("truncated bundle segment list")))?;
        for row in rows.chunks_exact(ROW) {
            segments.push(SegmentRef::decode(row).map_err(|why| refuse(Why::Wire(why)))?);
        }
        let segments = checked_segments(segments, alloc).map_err(refuse)?;
        Ok((Bundle {
            namespace, id: id.clone(),
            issued: u64_at(bytes, 16).ok_or_else(truncated)?,
            keys_serial: u64_at(bytes, 24).ok_or_else(truncated)?,
            segments,
        }, signer))
    }
}
