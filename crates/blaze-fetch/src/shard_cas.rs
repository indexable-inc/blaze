//! Signed Rule-21 shard lookups. The only effect is a wave of bounded GETs supplied
//! by the host. No store callbacks run while a batch can still fail authentication.
//!
//! BZSC01 uses little-endian integers and no padding. Magic, version (u16), count
//! (u16), target, producer, expiry (u64), key id precede strictly key-ordered rows.
//! Each row holds four digests, a u64 byte count and one mandatory alignment flag.
//! A signed bundle appends a detached Ed25519 signature over DOMAIN || manifest.
//! The inline resource is one such single-entry bundle followed immediately by
//! its complete extent object. Its address is known before any network I/O.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use alloc::alloc::Global;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;

use blaze_ids::extent::{
    ExtentKind, ExtentManifestMode, ManifestError, ManifestHeader, ManifestRole, STORE_EXTENT_ALIGNMENT,
    UnifiedExtentManifest,
};
use blaze_ids::{ContentId, b3};
use blaze_own::{DropWith, Erased, LinearGuard, cap::Vec as CapVec};

pub type Digest = [u8; 32];
pub const DOMAIN: &[u8] = b"blaze-bzsc01-shard-manifest-v1\0";
const MAGIC: &[u8; 8] = b"BZSC01\0\0";
const VERSION: u16 = 1;
const HEADER: usize = 8 + 2 + 2 + 32 + 32 + 8 + 32;
const ROW: usize = 4 * 32 + 8 + 1;
const SIGNATURE: usize = 64;
pub const INLINE_PREFIX: usize = HEADER + ROW + SIGNATURE;
pub const MAX_ENTRIES: usize = 1024;
pub const MAX_BUNDLE_BYTES: usize = HEADER + MAX_ENTRIES * ROW + SIGNATURE;
pub const MAX_EXTENT_BYTES: usize = 128 << 20;
pub const MAX_BATCH_BYTES: usize = 512 << 20;
const MAX_METADATA_BYTES: usize = 16 << 20;
pub const DEFAULT_IN_FLIGHT: usize = 8;
pub const MAX_IN_FLIGHT: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteShardMiss {
    Offline,
    Timeout,
    NotFound,
    Transport(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteShardSecurityError {
    MalformedManifest,
    InvalidLength,
    InvalidFlags,
    UnorderedKeys,
    UntrustedKey,
    Signature(blaze_ed25519::Refused),
    Expired,
    WrongTarget,
    WrongProducer,
    WrongKey,
    InvalidExtent,
    ExtentSize(core::num::TryFromIntError),
    Manifest(ManifestError),
    DigestMismatch,
    Response(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteShardError {
    Miss(RemoteShardMiss),
    Security(RemoteShardSecurityError),
    Local(String),
}

use RemoteShardError::{Local, Security};
use RemoteShardSecurityError as Refusal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub shard_key: Digest,
    pub api_shard_digest: Digest,
    pub sealed_shard_digest: Digest,
    pub extent_digest: Digest,
    pub byte_len: u64,
    pub align_16k: bool,
}

impl Entry {
    fn part_count(&self) -> u64 {
        if self.api_shard_digest == [0; 32] { 1 } else { 2 }
    }

    fn check(&self) -> Result<(), RemoteShardError> {
        if !self.align_16k {
            return Err(Security(Refusal::InvalidFlags));
        }
        // Each nonempty payload follows a separate, aligned descriptor page.
        if self.byte_len < self.part_count() * 2 * STORE_EXTENT_ALIGNMENT
            || self.byte_len > u64::try_from(MAX_EXTENT_BYTES).map_err(|why| Security(Refusal::ExtentSize(why)))?
            || self.byte_len % STORE_EXTENT_ALIGNMENT != 0
        {
            return Err(Security(Refusal::InvalidLength));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    pub target_triple_hash: Digest,
    pub semantic_producer_id: Digest,
    pub expires_at_unix_secs: u64,
    pub signing_key_id: Digest,
    pub entries: Vec<Entry>,
}

impl Manifest {
    fn check(&self) -> Result<(), RemoteShardError> {
        if !(1..=MAX_ENTRIES).contains(&self.entries.len()) {
            return Err(Security(Refusal::InvalidLength));
        }
        if self.entries.iter().zip(self.entries.iter().skip(1)).any(|(a, b)| a.shard_key >= b.shard_key) {
            return Err(Security(Refusal::UnorderedKeys));
        }
        self.entries.iter().try_for_each(Entry::check)
    }
}

/// Decoding is structural only. Trust begins with verify_bundle.
#[derive(Debug, PartialEq, Eq)]
pub struct SignedShardBundle {
    pub manifest: Manifest,
    pub signature: [u8; SIGNATURE],
}

pub fn key_id(public_key: &Digest) -> Digest {
    ContentId::of("blaze BZSC01 Ed25519 signing key 1", public_key).0
}

pub fn encode_manifest(manifest: &Manifest) -> Result<Vec<u8>, RemoteShardError> {
    manifest.check()?;
    let Ok(count) = u16::try_from(manifest.entries.len()) else {
        return Err(Security(Refusal::InvalidLength));
    };
    let capacity = manifest.entries.len().checked_mul(ROW)
        .and_then(|n| n.checked_add(HEADER + SIGNATURE))
        .ok_or(Security(Refusal::InvalidLength))?;
    let mut out = Vec::new();
    out.try_reserve_exact(capacity).map_err(|why| Local(alloc::format!("shard out: {why}")))?;
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&manifest.target_triple_hash);
    out.extend_from_slice(&manifest.semantic_producer_id);
    out.extend_from_slice(&manifest.expires_at_unix_secs.to_le_bytes());
    out.extend_from_slice(&manifest.signing_key_id);
    for entry in &manifest.entries {
        out.extend_from_slice(&entry.shard_key);
        out.extend_from_slice(&entry.api_shard_digest);
        out.extend_from_slice(&entry.sealed_shard_digest);
        out.extend_from_slice(&entry.extent_digest);
        out.extend_from_slice(&entry.byte_len.to_le_bytes());
        out.push(u8::from(entry.align_16k));
    }
    Ok(out)
}

fn split_field(bytes: &[u8], len: usize) -> Option<(&[u8], &[u8])> {
    Some((bytes.get(..len)?, bytes.get(len..)?))
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N], RemoteShardError> {
    let (field, tail) = split_field(bytes, N).ok_or(Security(Refusal::InvalidLength))?;
    let mut value = [0; N];
    value.copy_from_slice(field);
    *bytes = tail;
    Ok(value)
}

pub fn decode_manifest(mut bytes: &[u8]) -> Result<Manifest, RemoteShardError> {
    if &take::<8>(&mut bytes)? != MAGIC || u16::from_le_bytes(take(&mut bytes)?) != VERSION {
        return Err(Security(Refusal::MalformedManifest));
    }
    let count = usize::from(u16::from_le_bytes(take(&mut bytes)?));
    let target_triple_hash = take(&mut bytes)?;
    let semantic_producer_id = take(&mut bytes)?;
    let expires_at_unix_secs = u64::from_le_bytes(take(&mut bytes)?);
    let signing_key_id = take(&mut bytes)?;
    // Refuse an oversized count or any extra/absent byte before allocating a row.
    if !(1..=MAX_ENTRIES).contains(&count) || count.checked_mul(ROW) != Some(bytes.len()) {
        return Err(Security(Refusal::InvalidLength));
    }
    let mut entries = Vec::new();
    entries.try_reserve_exact(count).map_err(|why| Local(alloc::format!("shard entries: {why}")))?;
    for _ in 0..count {
        let shard_key = take(&mut bytes)?;
        let api_shard_digest = take(&mut bytes)?;
        let sealed_shard_digest = take(&mut bytes)?;
        let extent_digest = take(&mut bytes)?;
        let byte_len = u64::from_le_bytes(take(&mut bytes)?);
        if take::<1>(&mut bytes)? != [1] {
            return Err(Security(Refusal::InvalidFlags));
        }
        entries.push(Entry {
            shard_key, api_shard_digest, sealed_shard_digest, extent_digest, byte_len, align_16k: true,
        });
    }
    let manifest = Manifest { target_triple_hash, semantic_producer_id, expires_at_unix_secs, signing_key_id, entries };
    manifest.check()?;
    Ok(manifest)
}

pub fn encode_signed_bundle(
    manifest: &Manifest, signature: &[u8; SIGNATURE],
) -> Result<Vec<u8>, RemoteShardError> {
    let mut bytes = encode_manifest(manifest)?;
    bytes.extend_from_slice(signature);
    Ok(bytes)
}

pub fn decode_signed_bundle(bytes: &[u8]) -> Result<SignedShardBundle, RemoteShardError> {
    let len = bytes.len().checked_sub(SIGNATURE).ok_or(Security(Refusal::InvalidLength))?;
    let (body, mut suffix) = split_field(bytes, len).ok_or(Security(Refusal::InvalidLength))?;
    let signature = take(&mut suffix)?;
    Ok(SignedShardBundle { manifest: decode_manifest(body)?, signature })
}

/// Pins are raw public keys from local policy. A remote key id only selects a pin.
pub fn verify_bundle(
    bytes: &[u8], pins: &[Digest], now: u64, target: Digest, producer: Digest,
) -> Result<Manifest, RemoteShardError> {
    verify_pinned(bytes, &pin_index(pins)?, now, target, producer)
}

fn pin_index(pins: &[Digest]) -> Result<BTreeMap<Digest, Digest>, RemoteShardError> {
    if pins.len() > MAX_METADATA_BYTES / core::mem::size_of::<(Digest, Digest)>() {
        return Err(Local("shard pin index exceeds metadata limit".into()));
    }
    Ok(pins.iter().map(|pin| (key_id(pin), *pin)).collect())
}

fn verify_pinned(
    bytes: &[u8], pins: &BTreeMap<Digest, Digest>, now: u64, target: Digest, producer: Digest,
) -> Result<Manifest, RemoteShardError> {
    let SignedShardBundle { manifest, signature } = decode_signed_bundle(bytes)?;
    let public = pins.get(&manifest.signing_key_id).ok_or(Security(Refusal::UntrustedKey))?;
    let body = bytes.strip_suffix(&signature).ok_or(Security(Refusal::InvalidLength))?;
    blaze_ed25519::verify_parts(public, &[DOMAIN, body], &signature)
        .map_err(|why| Security(Refusal::Signature(why)))?;
    if manifest.expires_at_unix_secs <= now {
        return Err(Security(Refusal::Expired));
    }
    if manifest.target_triple_hash != target {
        return Err(Security(Refusal::WrongTarget));
    }
    if manifest.semantic_producer_id != producer {
        return Err(Security(Refusal::WrongProducer));
    }
    Ok(manifest)
}

/// Authenticate the transport object, BZEX01 layout and each payload hash.
/// The store adapter checks the CAS-specific contract and shard records.
pub fn verify_extent(entry: &Entry, bytes: &[u8]) -> Result<(), RemoteShardError> {
    entry.check()?;
    if usize::try_from(entry.byte_len) != Ok(bytes.len()) {
        return Err(Security(Refusal::InvalidLength));
    }
    if b3::hash(bytes) != entry.extent_digest {
        return Err(Security(Refusal::DigestMismatch));
    }
    let invalid = || Security(Refusal::InvalidExtent);
    let malformed = |why| Security(Refusal::Manifest(why));
    let block = usize::try_from(STORE_EXTENT_ALIGNMENT).map_err(|why| Security(Refusal::ExtentSize(why)))?;
    let mut remaining = bytes;
    for _ in 0..entry.part_count() {
        let (page, payload) = split_field(remaining, block).ok_or_else(invalid)?;
        let header = ManifestHeader::parse(page).map_err(malformed)?;
        if header.mode != ExtentManifestMode::LocalStore || header.role != ManifestRole::StoreBundle
            || header.count != 1
        {
            return Err(invalid());
        }
        let (prefix, gap) = split_field(page, header.prefix_len).ok_or_else(invalid)?;
        let graph = UnifiedExtentManifest::decode(prefix).map_err(malformed)?;
        let edge = graph.entry(0).ok_or_else(invalid)?;
        if gap.iter().any(|&byte| byte != 0) || edge.startup || edge.extent.kind != ExtentKind::ReadOnly
            || edge.extent.alignment != STORE_EXTENT_ALIGNMENT || edge.extent.len == 0
        {
            return Err(invalid());
        }
        let len = usize::try_from(edge.extent.len).map_err(|why| Security(Refusal::ExtentSize(why)))?;
        let padding = (block - len % block) % block;
        let padded = len.checked_add(padding).ok_or_else(invalid)?;
        let (part, tail) = split_field(payload, padded).ok_or_else(invalid)?;
        let (data, gap) = split_field(part, len).ok_or_else(invalid)?;
        if gap.iter().any(|&byte| byte != 0) {
            return Err(invalid());
        }
        if !edge.extent.matches_bytes(data) {
            return Err(Security(Refusal::DigestMismatch));
        }
        remaining = tail;
    }
    if !remaining.is_empty() {
        return Err(invalid());
    }
    Ok(())
}

pub fn manifest_path(key: Digest) -> String {
    alloc::format!("shard/v1/manifests/{}", blaze_hex::Hex(&key))
}

pub fn extent_path(digest: Digest) -> String {
    alloc::format!("shard/v1/extents/{}", blaze_hex::Hex(&digest))
}

pub fn inline_path(key: Digest) -> String {
    alloc::format!("shard/v1/inline/{}", blaze_hex::Hex(&key))
}

#[derive(Debug, PartialEq, Eq)]
pub struct Request {
    pub path: String,
    pub limit: usize,
}

fn wave(
    requests: &[Request], get: &mut impl FnMut(&[Request]) -> Result<Vec<Vec<u8>>, RemoteShardError>,
) -> Result<Vec<Vec<u8>>, RemoteShardError> {
    let replies = get(requests)?;
    if requests.len() != replies.len() || requests.iter().zip(&replies).any(|(req, bytes)| bytes.len() > req.limit) {
        return Err(Security(Refusal::InvalidLength));
    }
    Ok(replies)
}

// The public shard API uses Global. Bind scratch to that same allocator,
// including teardown when a request fails partway through a wave.
type BatchScratch<T> = LinearGuard<CapVec<T>, fn(CapVec<T>)>;

fn batch_scratch<T>(
    items: impl ExactSizeIterator<Item = Result<T, RemoteShardError>>,
) -> Result<BatchScratch<T>, RemoteShardError> {
    static HEAP: Erased<Global> = Erased::new(Global);
    fn release<T>(values: CapVec<T>) {
        values.drop_with(HEAP.handle());
    }
    with alloc = HEAP.handle() {
        let values = CapVec::try_with_capacity(items.len())
            .map_err(|why| Local(alloc::format!("shard batch: {why}")))?;
        let mut scratch: BatchScratch<T> = LinearGuard::new(values, release);
        for item in items {
            scratch.try_push(item?).map_err(|failure| Local(alloc::format!("shard batch: {}", failure.why)))?;
        }
        Ok(scratch)
    }
}

fn requested_keys(
    keys: &[Digest], pins: &[Digest],
) -> Result<BatchScratch<Digest>, RemoteShardError> {
    if keys.len() > MAX_ENTRIES {
        return Err(Local("invalid shard batch size or concurrency".into()));
    }
    if !keys.is_empty() && pins.is_empty() {
        return Err(Security(Refusal::UntrustedKey));
    }
    let mut requested = batch_scratch(keys.iter().copied().map(Ok))?;
    requested.sort_unstable();
    requested.dedup();
    Ok(requested)
}

/// Submit the entire deduplicated frontier once. The host bounds outstanding
/// bytes and concurrency while refilling slots as replies arrive. Only a real
/// HTTP 404 is an absent key. Defer other misses until every received body is
/// authenticated so an unavailable peer cannot mask a signature refusal.
pub fn fetch_inline_batch(
    keys: &[Digest], pins: &[Digest], now: u64, target: Digest, producer: Digest,
    get: impl FnOnce(&[Request]) -> Result<Vec<Result<Vec<u8>, RemoteShardError>>, RemoteShardError>,
) -> Result<(u64, Vec<(Entry, Arc<[u8]>)>), RemoteShardError> {
    let requested = requested_keys(keys, pins)?;
    let trusted = pin_index(pins)?;
    let mut rows = Vec::new();
    rows.try_reserve_exact(requested.len()).map_err(|why| Local(alloc::format!("shard rows: {why}")))?;
    let mut remaining = MAX_BATCH_BYTES;
    let mut expiry = u64::MAX;
    if requested.is_empty() {
        return Ok((expiry, rows));
    }
    let requests = batch_scratch(requested.iter().map(|&key| Ok(Request {
        path: inline_path(key), limit: INLINE_PREFIX + MAX_EXTENT_BYTES,
    })))?;
    let replies = get(requests.as_slice())?;
    if replies.len() != requested.len() {
        return Err(Security(Refusal::InvalidLength));
    }
    let mut miss = None;
    for (key, reply) in requested.iter().zip(replies) {
        let bytes = match reply {
            Ok(body) => body,
            Err(RemoteShardError::Miss(RemoteShardMiss::NotFound)) => continue,
            Err(why @ RemoteShardError::Miss(_)) => {
                miss = Some(why);
                continue;
            }
            Err(why) => return Err(why),
        };
        let (bundle, object) = split_field(&bytes, INLINE_PREFIX)
            .ok_or(Security(Refusal::InvalidLength))?;
        if object.len() > MAX_EXTENT_BYTES {
            return Err(Security(Refusal::InvalidLength));
        }
        remaining = remaining.checked_sub(object.len()).ok_or(Security(Refusal::InvalidLength))?;
        let manifest = verify_pinned(bundle, &trusted, now, target, producer)?;
        // The exact prefix length forces decode_manifest to accept only one row.
        let &[entry] = manifest.entries.as_slice() else {
            return Err(Security(Refusal::InvalidLength));
        };
        if entry.shard_key != *key {
            return Err(Security(Refusal::WrongKey));
        }
        verify_extent(&entry, object)?;
        expiry = expiry.min(manifest.expires_at_unix_secs);
        rows.push((entry, Arc::from(object)));
    }
    if let Some(why) = miss {
        return Err(why);
    }
    Ok((expiry, rows))
}

/// The host submits each wave concurrently under the same absolute batch
/// deadline and returns bodies in request order. Resolve the whole key frontier
/// before fetching its unique extents. Nothing escapes on partial success.
pub fn fetch_batch(
    keys: &[Digest], pins: &[Digest], now: u64, target: Digest, producer: Digest, max_in_flight: usize,
    mut get: impl FnMut(&[Request]) -> Result<Vec<Vec<u8>>, RemoteShardError>,
) -> Result<(u64, Vec<(Entry, Arc<[u8]>)>), RemoteShardError> {
    if !(1..=MAX_IN_FLIGHT).contains(&max_in_flight) {
        return Err(Local("invalid shard batch size or concurrency".into()));
    }
    let requested = requested_keys(keys, pins)?;
    let trusted = pin_index(pins)?;
    let mut unique = BTreeMap::<Digest, Entry>::new();
    let mut total = 0usize;
    let mut metadata = 0usize;
    let mut expiry = u64::MAX;
    let mut manifests = BTreeMap::new();
    let mut claims = BTreeMap::new();
    for group in requested.chunks(max_in_flight) {
        let requests = batch_scratch(group.iter().map(|&key| Ok(Request {
            path: manifest_path(key), limit: MAX_BUNDLE_BYTES,
        })))?;
        let replies = wave(requests.as_slice(), &mut get)?;
        for (key, bytes) in group.iter().zip(replies) {
            // Several key paths may point at the same signed release index.
            // Reuse only a byte-identical envelope under this batch's policy.
            let manifest = match manifests.entry(b3::hash(&bytes)) {
                alloc::collections::btree_map::Entry::Occupied(slot) => slot.into_mut(),
                alloc::collections::btree_map::Entry::Vacant(slot) => {
                    metadata = metadata.checked_add(bytes.len()).filter(|&n| n <= MAX_METADATA_BYTES)
                        .ok_or(Security(Refusal::InvalidLength))?;
                    let index = verify_pinned(&bytes, &trusted, now, target, producer)?;
                    // Multiple valid release indexes must agree on every shared
                    // requested key. Never splice conflicting generations.
                    for row in &index.entries {
                        if requested.binary_search(&row.shard_key).is_ok()
                            && claims.insert(row.shard_key, *row).is_some_and(|old| old != *row)
                        {
                            return Err(Security(Refusal::WrongKey));
                        }
                    }
                    slot.insert(index)
                }
            };
            expiry = expiry.min(manifest.expires_at_unix_secs);
            let rows = &manifest.entries;
            let Ok(index) = rows.binary_search_by_key(key, |row| row.shard_key) else {
                return Err(Security(Refusal::WrongKey));
            };
            let entry = *rows.get(index).ok_or(Security(Refusal::WrongKey))?;
            // Charge even aliases to bound downstream structural validation work.
            let len = usize::try_from(entry.byte_len).map_err(|why| Security(Refusal::ExtentSize(why)))?;
            total = total.checked_add(len).filter(|&n| n <= MAX_BATCH_BYTES)
                .ok_or(Security(Refusal::InvalidLength))?;
            if unique.insert(entry.extent_digest, entry)
                .is_some_and(|old| old.byte_len != entry.byte_len || old.part_count() != entry.part_count())
            {
                return Err(Security(Refusal::InvalidLength));
            }
        }
    }
    let extents = batch_scratch(unique.into_values().map(Ok))?;
    let mut verified = BTreeMap::<Digest, Arc<[u8]>>::new();
    for group in extents.chunks(max_in_flight) {
        let requests = batch_scratch(group.iter().map(|entry| {
            let limit = usize::try_from(entry.byte_len).map_err(|why| Security(Refusal::ExtentSize(why)))?;
            Ok(Request { path: extent_path(entry.extent_digest), limit })
        }))?;
        let replies = wave(requests.as_slice(), &mut get)?;
        for (entry, bytes) in group.iter().zip(replies) {
            verify_extent(entry, &bytes)?;
            verified.insert(entry.extent_digest, Arc::from(bytes));
        }
    }
    // Each requested key was found in its own manifest. Claims includes
    // exactly these keys in the original sorted, deduplicated order.
    let mut rows = Vec::new();
    rows.try_reserve_exact(claims.len()).map_err(|why| Local(alloc::format!("shard rows: {why}")))?;
    for entry in claims.into_values() {
        let object = verified.get(&entry.extent_digest).ok_or(Security(Refusal::InvalidExtent))?;
        rows.push((entry, Arc::clone(object)));
    }
    Ok((expiry, rows))
}

#[cfg(test)]
mod tests {
    use super::{
        Arc, DOMAIN, Digest, Entry, HEADER, INLINE_PREFIX, Local, MAX_BUNDLE_BYTES, MAX_IN_FLIGHT, Manifest,
        ROW, Refusal, RemoteShardError::Miss, RemoteShardMiss, Security, b3, decode_signed_bundle,
        encode_manifest, encode_signed_bundle, extent_path, fetch_batch, fetch_inline_batch, inline_path,
        key_id, verify_bundle, verify_extent,
    };
    use blaze_ids::extent::{ExtentEntry, ExtentKind, ExtentManifestMode, ExtentRef, ManifestRole, UnifiedExtentManifest};
    use blaze_pqc::ed25519_sign::Ed25519SigningKey;

    const TARGET: Digest = [10; 32];
    const PRODUCER: Digest = [20; 32];
    const NOW: u64 = 900;

    fn object(byte: u8) -> Vec<u8> {
        framed(ExtentRef::new(ExtentKind::ReadOnly, 16_384, &[byte]), byte)
    }

    fn framed(extent: ExtentRef, byte: u8) -> Vec<u8> {
        let contract = b"test shard";
        let edge = ExtentEntry { extent, startup: false }.encode();
        let header = UnifiedExtentManifest::encode(
            ExtentManifestMode::LocalStore, ManifestRole::StoreBundle, contract, &edge,
        ).expect("valid graph");
        let mut bytes = header.to_vec();
        bytes.extend_from_slice(contract);
        bytes.extend_from_slice(&edge);
        bytes.resize(16_384, 0);
        bytes.push(byte);
        bytes.resize(32_768, 0);
        bytes
    }

    fn row(key: u8, object: &[u8]) -> Entry {
        Entry {
            shard_key: [key; 32], api_shard_digest: [0; 32], sealed_shard_digest: [5; 32],
            extent_digest: b3::hash(object), byte_len: u64::try_from(object.len()).expect("test size"),
            align_16k: true,
        }
    }

    fn sign(entries: Vec<Entry>) -> (Manifest, Digest, Vec<u8>) {
        let signer = Ed25519SigningKey::from_seed(&[42; 32]);
        let public = *signer.public_key();
        let manifest = Manifest {
            target_triple_hash: TARGET, semantic_producer_id: PRODUCER, expires_at_unix_secs: NOW + 1,
            signing_key_id: key_id(&public), entries,
        };
        let body = encode_manifest(&manifest).expect("valid manifest");
        let signature = signer.sign_parts(&[DOMAIN, &body]);
        let bytes = encode_signed_bundle(&manifest, &signature).expect("signed envelope");
        (manifest, public, bytes)
    }

    fn inline(key: u8) -> (Digest, Vec<u8>) {
        let bytes = object(key);
        let (_, pin, mut bundle) = sign(vec![row(key, &bytes)]);
        bundle.extend_from_slice(&bytes);
        (pin, bundle)
    }

    #[test]
    fn inline_wave_fetches_each_key_once_and_keeps_hits_across_misses() {
        let (pin, first) = inline(1);
        let (_, last) = inline(3);
        let keys = [[3; 32], [1; 32], [2; 32], [3; 32], [2; 32]];
        let (expiry, rows) = fetch_inline_batch(&keys, &[pin], NOW, TARGET, PRODUCER, |wave| {
            assert_eq!(wave.len(), 3);
            for (request, key) in wave.iter().zip(1..=3) {
                assert_eq!(request.path, inline_path([key; 32]));
            }
            Ok(vec![Ok(first), Err(Miss(RemoteShardMiss::NotFound)), Ok(last)])
        }).expect("two authenticated hits");
        assert_eq!(expiry, NOW + 1);
        assert_eq!(rows.len(), 2);
        for ((entry, bytes), key) in rows.iter().zip([1, 3]) {
            assert_eq!(*entry, row(key, &object(key)));
            assert_eq!(bytes.as_ref(), object(key).as_slice());
        }

        let mut widths = Vec::new();
        let misses = fetch_inline_batch(&keys, &[pin], NOW, TARGET, PRODUCER, |wave| {
            widths.push(wave.len());
            Ok(vec![Err(Miss(RemoteShardMiss::NotFound)); wave.len()])
        }).expect("all absent");
        assert_eq!(widths, [3]);
        assert!(misses.1.is_empty());
    }

    #[test]
    fn inline_rejects_misdirected_or_tampered_last_hit_before_returning_any_rows() {
        let (pin, first) = inline(1);
        let (_, mut last) = inline(2);
        let check = |reply: &[u8]| {
            fetch_inline_batch(&[[1; 32], [2; 32]], &[pin], NOW, TARGET, PRODUCER, |_| {
                Ok(vec![Ok(first.clone()), Ok(reply.to_vec())])
            })
        };
        assert_eq!(check(&first), Err(Security(Refusal::WrongKey)));
        assert_eq!(check(&[]), Err(Security(Refusal::InvalidLength)));
        assert_eq!(check(&last[..INLINE_PREFIX - 1]), Err(Security(Refusal::InvalidLength)));
        assert_eq!(check(&last[..INLINE_PREFIX]), Err(Security(Refusal::InvalidLength)));
        last[INLINE_PREFIX - 1] ^= 1;
        assert!(matches!(check(&last), Err(Security(Refusal::Signature(_)))));
        last[INLINE_PREFIX - 1] ^= 1;
        for offset in [INLINE_PREFIX, INLINE_PREFIX + 16_384] {
            last[offset] ^= 1;
            assert_eq!(check(&last), Err(Security(Refusal::DigestMismatch)));
            last[offset] ^= 1;
        }
        last.push(0);
        assert_eq!(check(&last), Err(Security(Refusal::InvalidLength)));
    }

    #[test]
    fn inline_refuses_wrong_scope_and_incomplete_waves() {
        let (pin, hit) = inline(1);
        let keys = [[1; 32]];
        let check = |target, producer| {
            fetch_inline_batch(&keys, &[pin], NOW, target, producer, |_| Ok(vec![Ok(hit.clone())]))
        };
        assert_eq!(check(PRODUCER, PRODUCER), Err(Security(Refusal::WrongTarget)));
        assert_eq!(check(TARGET, TARGET), Err(Security(Refusal::WrongProducer)));
        let partial = fetch_inline_batch(&keys, &[pin], NOW, TARGET, PRODUCER, |_| Ok(Vec::new()));
        assert_eq!(partial, Err(Security(Refusal::InvalidLength)));
        let untrusted = fetch_inline_batch(&keys, &[], NOW, TARGET, PRODUCER, |_| panic!("unpinned fetch"));
        assert_eq!(untrusted, Err(Security(Refusal::UntrustedKey)));
    }

    #[test]
    fn inline_timeout_cannot_hide_a_bad_signature() {
        let (pin, mut hit) = inline(2);
        let check = |bytes: &[u8]| {
            fetch_inline_batch(&[[1; 32], [2; 32]], &[pin], NOW, TARGET, PRODUCER, |_| {
                Ok(vec![Err(Miss(RemoteShardMiss::Timeout)), Ok(bytes.to_vec())])
            })
        };
        assert_eq!(check(&hit), Err(Miss(RemoteShardMiss::Timeout)));
        hit[INLINE_PREFIX - 1] ^= 1;
        assert!(matches!(check(&hit), Err(Security(Refusal::Signature(_)))));
    }

    #[test]
    fn signed_round_trip_checks_pin_domain_expiry_and_seed() {
        let (manifest, pin, mut bytes) = sign(vec![row(1, &object(1))]);
        let check = |wire: &[u8]| verify_bundle(wire, &[pin], NOW, TARGET, PRODUCER);
        assert_eq!(check(&bytes).expect("trusted manifest"), manifest);
        let bundle = decode_signed_bundle(&bytes).expect("exact envelope");
        assert_eq!(encode_signed_bundle(&bundle.manifest, &bundle.signature).expect("encode"), bytes);
        assert_eq!(verify_bundle(&bytes, &[[0; 32]], NOW, TARGET, PRODUCER), Err(Security(Refusal::UntrustedKey)));
        assert_eq!(verify_bundle(&bytes, &[pin], NOW + 1, TARGET, PRODUCER), Err(Security(Refusal::Expired)));
        assert_eq!(verify_bundle(&bytes, &[pin], NOW, PRODUCER, PRODUCER), Err(Security(Refusal::WrongTarget)));
        assert_eq!(verify_bundle(&bytes, &[pin], NOW, TARGET, TARGET), Err(Security(Refusal::WrongProducer)));
        for at in [HEADER, HEADER + ROW] {
            bytes[at] ^= 1;
            assert!(matches!(check(&bytes), Err(Security(Refusal::Signature(_)))));
            bytes[at] ^= 1;
        }
        let signer = Ed25519SigningKey::from_seed(&[42; 32]);
        let unsigned = encode_manifest(&manifest).expect("body");
        let unbound = encode_signed_bundle(&manifest, &signer.sign(&unsigned)).expect("envelope");
        assert!(matches!(check(&unbound), Err(Security(Refusal::Signature(_)))));
    }

    #[test]
    fn canonical_rows_reject_every_truncation_and_ambiguous_encoding() {
        let bytes = object(1);
        let (mut manifest, _, wire) = sign(vec![row(1, &bytes), row(2, &bytes)]);
        for end in 0..wire.len() {
            assert!(matches!(decode_signed_bundle(&wire[..end]), Err(Security(_))));
        }
        let mut extra = wire.clone();
        extra.push(0);
        assert_eq!(decode_signed_bundle(&extra), Err(Security(Refusal::InvalidLength)));
        for (offset, value) in [(0, 0), (8, 2), (11, 255), (HEADER + ROW - 1, 0), (HEADER + ROW - 1, 3)] {
            let mut invalid = wire.clone();
            invalid[offset] = value;
            assert!(matches!(decode_signed_bundle(&invalid), Err(Security(_))));
        }
        let mut duplicate = wire;
        duplicate[HEADER + ROW..HEADER + ROW + 32].fill(1);
        assert_eq!(decode_signed_bundle(&duplicate), Err(Security(Refusal::UnorderedKeys)));
        manifest.entries.reverse();
        assert_eq!(encode_manifest(&manifest), Err(Security(Refusal::UnorderedKeys)));
        manifest.entries.reverse();
        for len in [0, 1, 16_384, 32_769, (128 << 20) + 16_384, u64::MAX] {
            manifest.entries[0].byte_len = len;
            assert_eq!(encode_manifest(&manifest), Err(Security(Refusal::InvalidLength)));
        }
    }

    #[test]
    fn exact_transport_object_includes_padding() {
        for extent in [
            ExtentRef::new(ExtentKind::ReadOnly, 16_384, &[]),
            ExtentRef::new(ExtentKind::ReadOnly, 4_096, &[1]),
            ExtentRef::new(ExtentKind::Executable, 16_384, &[1]),
        ] {
            let malformed = framed(extent, 1);
            assert_eq!(verify_extent(&row(1, &malformed), &malformed), Err(Security(Refusal::InvalidExtent)));
        }
        let mut bytes = object(1);
        let entry = row(1, &bytes);
        assert_eq!(verify_extent(&entry, &bytes), Ok(()));
        assert_eq!(verify_extent(&entry, &bytes[..16_383]), Err(Security(Refusal::InvalidLength)));
        bytes[16_383] ^= 1;
        assert_eq!(verify_extent(&entry, &bytes), Err(Security(Refusal::DigestMismatch)));
        assert_eq!(verify_extent(&row(1, &bytes), &bytes), Err(Security(Refusal::InvalidExtent)));
        bytes[16_383] ^= 1;
        bytes[32_767] ^= 1;
        assert_eq!(verify_extent(&row(1, &bytes), &bytes), Err(Security(Refusal::InvalidExtent)));
        bytes[32_767] ^= 1;
        bytes[16_384] ^= 1;
        assert_eq!(verify_extent(&row(1, &bytes), &bytes), Err(Security(Refusal::DigestMismatch)));
        bytes[16_384] ^= 1;
        bytes[0] = 0;
        assert!(matches!(verify_extent(&row(1, &bytes), &bytes), Err(Security(Refusal::Manifest(_)))));
        bytes.push(0);
        assert_eq!(verify_extent(&entry, &bytes), Err(Security(Refusal::InvalidLength)));
    }

    #[test]
    fn sorted_bounded_multi_flight_deduplicates_keys_and_shared_extents() {
        let a = object(1);
        let b = object(2);
        let (_, pin, wire) = sign(vec![row(1, &a), row(2, &b), row(3, &a)]);
        let a_path = extent_path(b3::hash(&a));
        let b_path = extent_path(b3::hash(&b));
        let keys = [[2; 32], [1; 32], [2; 32], [3; 32]];
        let mut widths = Vec::new();
        let (expiry, rows) = fetch_batch(&keys, &[pin], NOW, TARGET, PRODUCER, 2, |wave| {
            widths.push(wave.len());
            Ok(wave.iter().map(|request| {
                if request.path == a_path {
                    a.clone()
                } else if request.path == b_path {
                    b.clone()
                } else {
                    assert_eq!(request.limit, MAX_BUNDLE_BYTES);
                    assert!(request.path.starts_with("shard/v1/manifests/"));
                    wire.clone()
                }
            }).collect())
        }).expect("complete batch");
        assert_eq!(widths, [2, 1, 2]);
        assert_eq!(expiry, NOW + 1);
        assert_eq!(rows.len(), 3);
        assert!(Arc::ptr_eq(&rows[0].1, &rows[2].1));
        assert_eq!(rows[1].1.as_ref(), b.as_slice());
    }

    #[test]
    fn conflicting_release_indexes_fail_before_any_extent_request() {
        let a = object(1);
        let b = object(2);
        let (_, pin, first) = sign(vec![row(1, &a), row(2, &b)]);
        let (_, _, second) = sign(vec![row(2, &a)]);
        let mut replies = Some(vec![first, second]);
        let result = fetch_batch(&[[1; 32], [2; 32]], &[pin], NOW, TARGET, PRODUCER, 2, |wave| {
            assert_eq!(wave.len(), 2);
            Ok(replies.take().expect("only manifest requests"))
        });
        assert_eq!(result, Err(Security(Refusal::WrongKey)));
    }

    #[test]
    fn conflicting_alias_or_corrupt_last_extent_rejects_the_whole_wave() {
        let a = object(1);
        let b = object(2);
        let keys = [[1; 32], [2; 32]];
        let mut alias = row(2, &a);
        alias.byte_len *= 2;
        let (_, pin, conflict) = sign(vec![row(1, &a), alias]);
        let alias_result = fetch_batch(&keys, &[pin], NOW, TARGET, PRODUCER, 2, |wave| {
            assert!(wave.iter().all(|request| request.limit == MAX_BUNDLE_BYTES));
            Ok(vec![conflict.clone(), conflict.clone()])
        });
        assert_eq!(alias_result, Err(Security(Refusal::InvalidLength)));
        let (_, _, index) = sign(vec![row(1, &a), row(2, &b)]);
        let result = fetch_batch(&keys, &[pin], NOW, TARGET, PRODUCER, 2, |wave| {
            if wave[0].limit == MAX_BUNDLE_BYTES {
                return Ok(vec![index.clone(), index.clone()]);
            }
            let mut bodies: Vec<_> = wave.iter().map(|request| {
                if request.path == extent_path(b3::hash(&a)) { a.clone() } else { b.clone() }
            }).collect();
            bodies[1][1024] ^= 1;
            Ok(bodies)
        });
        assert_eq!(result, Err(Security(Refusal::DigestMismatch)));
    }

    #[test]
    fn misses_are_distinct_from_wrong_addresses_and_partial_batches() {
        let a = object(1);
        let (_, pin, singleton) = sign(vec![row(1, &a)]);
        let (_, _, index) = sign(vec![row(1, &a), row(2, &a)]);
        let missing = [[3; 32]];
        for wire in [singleton, index] {
            let mut reply = Some(wire);
            let wrong_key = fetch_batch(&missing, &[pin], NOW, TARGET, PRODUCER, 1, |_| {
                Ok(vec![reply.take().expect("only manifest requested")])
            });
            assert_eq!(wrong_key, Err(Security(Refusal::WrongKey)));
        }
        for why in [RemoteShardMiss::Offline, RemoteShardMiss::NotFound, RemoteShardMiss::Timeout] {
            let result = fetch_batch(&missing, &[pin], NOW, TARGET, PRODUCER, 1, |_| Err(Miss(why.clone())));
            assert_eq!(result, Err(Miss(why)));
        }
        let partial = fetch_batch(&missing, &[pin], NOW, TARGET, PRODUCER, 1, |_| Ok(Vec::new()));
        assert_eq!(partial, Err(Security(Refusal::InvalidLength)));
        for width in [0, MAX_IN_FLIGHT + 1] {
            let result = fetch_batch(&missing, &[pin], NOW, TARGET, PRODUCER, width, |_| panic!("bad plan issued IO"));
            assert!(matches!(result, Err(Local(_))));
        }
    }
}
