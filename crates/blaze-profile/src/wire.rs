//! A BZEX01 profile graph. The contract contains sorted CodeRecord identities,
//! apps referencing record keys, generation deltas and directory pins. Each
//! identity corresponds to one ordered extent descriptor. Packed payload bytes
//! follow the authenticated prefix in descriptor order.
//!
//! Decode authenticates the contract and table before allocating, checks the
//! exact payload bounds, then verifies each record, app and generation root.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_ids::extent::{
    EXTENT_ENTRY_LEN, ExtentManifestMode,
    MANIFEST_HEADER_LEN, ManifestHeader, ManifestRole, UnifiedExtentManifest,
};
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, cap::{CompactVec, Vec}};

use crate::ProfileStore;
use crate::dedup::{
    AppHash, CodeRecordContext, CodeRecordHash, CodeRecordIdentity, CodeRecordRef, DefHash,
    GenerationHash, MAX_CODE_RECORD_BYTES, MAX_MONO_ARGS_LEN, MAX_NAME_LEN,
    ProfileDigest, ProfileError, SharedCodeRegistry, page_entry, payload_kind,
};
use crate::generation::{GenerationId, GenerationLog, MAX_PATH_LEN};

/// Hard encode/decode bounds preventing untrusted inputs from triggering unbounded allocations.
pub const MAX_WIRE_PAGES: usize = 1_000_000;
pub const MAX_WIRE_PAYLOAD_BYTES: usize = MAX_CODE_RECORD_BYTES;
pub const MAX_WIRE_APPS: usize = 250_000;
pub const MAX_WIRE_REFS_PER_APP: usize = 1_000_000;
pub const MAX_WIRE_GENERATIONS: usize = 1_000_000;
pub const MAX_WIRE_BINDINGS_PER_GEN: usize = 250_000;
pub const MAX_WIRE_DIR_PINS: usize = 250_000;

/// Minimum wire byte footprint per record/entry used to reject inflated counts before allocation.
const PAGE_FIXED_BYTES: usize = 32 + 32 + 4 + 4 + (4 + 32 + 32 + 4 + 32);
const MIN_PAGE_WIRE_BYTES: usize = PAGE_FIXED_BYTES + 1;
const MIN_APP_WIRE_BYTES: usize = 32 + 4 + 1 + 4 + 1 + 4;
const MIN_REF_WIRE_BYTES: usize = 32;
const MIN_GEN_WIRE_BYTES: usize = 8 + 8 + 1 + 32 + 4;
const MIN_CHANGE_WIRE_BYTES: usize = 4 + 1 + 1;
const MIN_PIN_WIRE_BYTES: usize = 4 + 1 + 4 + 1 + 32;
const PIN_COUNT_BYTES: usize = 4;
const AFTER_APPS_BYTES: usize = 8 + 8 + 4 + PIN_COUNT_BYTES;
const CONTRACT_FIXED_BYTES: usize = 4 + AFTER_APPS_BYTES;

/// Owned serialized `BZEX01` wire image paired with its BLAKE3 root digest.
#[blaze::linear]
pub struct EncodedProfile<'id> {
    _brand: Brand<'id>,
    // The contract and payload slab each fit u32, but their concatenation may exceed it.
    bytes: Vec<u8>,
    pub root_digest: ProfileDigest,
}

impl<'id> EncodedProfile<'id> {
    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for EncodedProfile<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Decoded and cryptographically verified [`ProfileStore`] alongside its wire [`ProfileDigest`].
#[blaze::linear]
pub struct DecodedProfile<'id> {
    pub store: ProfileStore<'id>,
    pub root_digest: ProfileDigest,
}

impl<'id> DecodedProfile<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.store.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DecodedProfile<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[inline]
fn push_u32(out: &mut Vec<u8>, v: u32) -> Result<(), ProfileError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(&v.to_le_bytes())?;
    Ok(())
}

#[inline]
fn push_u64(out: &mut Vec<u8>, v: u64) -> Result<(), ProfileError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(&v.to_le_bytes())?;
    Ok(())
}

#[inline]
fn push_len_prefixed_bytes(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), ProfileError> using alloc: Alloc<'_> {
    let len = u32::try_from(bytes.len()).map_err(|cause| ProfileError::WireInteger { field: "byte string length", cause })?;
    push_u32(out, len)?;
    out.try_extend_from_slice(bytes)?;
    Ok(())
}

/// Encodes `(registry, log)` into a canonical, deterministic `BZEX01` binary image.
///
/// Enforces the exact same limits and referential integrity invariants as [`decode_profile`] so
/// every emitted image is guaranteed to round-trip cleanly.
pub fn encode_profile<'id, A: Allocator>(
    brand: &BrandedAlloc<'id, A>,
    registry: &SharedCodeRegistry<'id>,
    log: &GenerationLog<'id>,
) -> Result<EncodedProfile<'id>, ProfileError> {
    let erased = Erased::new(brand.alloc());
    with alloc = erased.handle() { encode(brand.brand(), registry, log) }
}

fn encode<'id>(
    brand: Brand<'id>,
    registry: &SharedCodeRegistry<'id>,
    log: &GenerationLog<'id>,
) -> Result<EncodedProfile<'id>, ProfileError> using alloc: Alloc<'_> {
    // Enforce encode/decode parity limits and referential integrity up front.
    if registry.live_page_count() > MAX_WIRE_PAGES
        || registry.app_count() > MAX_WIRE_APPS
        || log.generation_count() > MAX_WIRE_GENERATIONS
        || log.directory_pins().len() > MAX_WIRE_DIR_PINS
    {
        return Err(ProfileError::WireLimitExceeded);
    }
    registry.verify_no_orphan_pages()?;
    for pin in log.directory_pins() {
        if !registry.contains_app(&pin.app_hash) {
            return Err(ProfileError::AppNotFound { app_hash: pin.app_hash });
        }
    }

    let mut payload_len = 0usize;
    let mut expected_body_len = CONTRACT_FIXED_BYTES;
    for (page_id, _, _) in registry.live_pages_iter() {
        let Some(page) = registry.read_verified_page(page_id) else {
            return Err(ProfileError::WireTruncated);
        };
        let identity = page.identity();
        if page.bytes().len() > MAX_WIRE_PAYLOAD_BYTES || identity.mono_args.len() > MAX_MONO_ARGS_LEN
        {
            return Err(ProfileError::WireLimitExceeded);
        }
        let page_bytes = PAGE_FIXED_BYTES
            .checked_add(identity.mono_args.len())
            .and_then(|v| v.checked_add(identity.target_chip.len()))
            .ok_or(ProfileError::WireLimitExceeded)?;
        payload_len = payload_len.checked_add(page.bytes().len())
            .ok_or(ProfileError::WireLimitExceeded)?;
        expected_body_len = expected_body_len
            .checked_add(page_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    for manifest in registry.installed_apps() {
        let manifest = manifest.view();
        if manifest.code_records.len() > MAX_WIRE_REFS_PER_APP {
            return Err(ProfileError::WireLimitExceeded);
        }
        let refs_bytes = manifest
            .code_records
            .len()
            .checked_mul(MIN_REF_WIRE_BYTES)
            .ok_or(ProfileError::WireLimitExceeded)?;
        let app_bytes = 32usize
            .checked_add(4)
            .and_then(|v| v.checked_add(manifest.app_name.len()))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(manifest.target_triple.len()))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(refs_bytes))
            .ok_or(ProfileError::WireLimitExceeded)?;
        expected_body_len = expected_body_len
            .checked_add(app_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    for g in log.generations() {
        if g.bindings.len() > MAX_WIRE_BINDINGS_PER_GEN {
            return Err(ProfileError::WireLimitExceeded);
        }
        // Every inherited reference was checked when its originating delta was visited.
        let mut gen_bytes = MIN_GEN_WIRE_BYTES;
        for (name, value) in log.changes(g) {
            if let Some(app_hash) = value {
                if !registry.contains_app(&app_hash) {
                    return Err(ProfileError::AppNotFound { app_hash });
                }
            }
            gen_bytes = gen_bytes
                .checked_add(4 + name.len() + 1 + if value.is_some() { 32 } else { 0 })
                .ok_or(ProfileError::WireLimitExceeded)?;
        }
        expected_body_len = expected_body_len
            .checked_add(gen_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    for pin in log.directory_pins() {
        let pin_bytes = 4usize
            .checked_add(pin.dir().len())
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(pin.command_name().len()))
            .and_then(|v| v.checked_add(32))
            .ok_or(ProfileError::WireLimitExceeded)?;
        expected_body_len = expected_body_len
            .checked_add(pin_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    if u32::try_from(expected_body_len).is_err() {
        return Err(ProfileError::WireLimitExceeded);
    }
    let total_wire_len = registry.live_page_count().checked_mul(EXTENT_ENTRY_LEN)
        .and_then(|n| n.checked_add(MANIFEST_HEADER_LEN))
        .and_then(|n| n.checked_add(expected_body_len))
        .and_then(|n| n.checked_add(payload_len))
        .ok_or(ProfileError::WireLimitExceeded)?;

    let mut out = LinearGuard::new(
        Vec::try_with_capacity(total_wire_len)?,
        |v| v.drop_with(alloc),
    );

    out.try_resize(MANIFEST_HEADER_LEN, 0u8)?;

    // Section 1: Deduplicated live CodeRecord pages sorted strictly ascending by CodeRecordHash.
    let mut sorted_pages = LinearGuard::new(
        CompactVec::try_with_capacity(registry.live_page_count())?,
        |v| v.drop_with(alloc),
    );
    for (page_id, record_hash, _) in registry.live_pages_iter() {
        sorted_pages.try_push((record_hash, page_id))?;
    }
    sorted_pages.as_mut_slice().sort_unstable_by_key(|&(h, _)| h);

    for &(_, page_id) in sorted_pages.as_slice() {
        let Some(page) = registry.read_verified_page(page_id) else {
            return Err(ProfileError::WireTruncated);
        };
        let identity = page.identity();
        let context = identity.context;
        out.try_extend_from_slice(page.record_hash().as_bytes())?;
        out.try_extend_from_slice(identity.def_hash.as_bytes())?;
        push_len_prefixed_bytes(&mut out, identity.mono_args)?;
        push_len_prefixed_bytes(&mut out, identity.target_chip.as_bytes())?;
        push_u32(&mut out, context.abi_version)?;
        out.try_extend_from_slice(&context.cpu_features)?;
        out.try_extend_from_slice(&context.layout_digest)?;
        push_u32(&mut out, context.producer_semantics)?;
        out.try_extend_from_slice(&context.opt_assumptions)?;
    }

    // Section 2: Installed AppManifests sorted strictly ascending by AppHash.
    let mut sorted_apps = LinearGuard::new(
        CompactVec::try_with_capacity(registry.app_count())?,
        |v| v.drop_with(alloc),
    );
    for manifest in registry.installed_apps() {
        sorted_apps.try_push(manifest.root_hash)?;
    }
    sorted_apps.as_mut_slice().sort_unstable();

    let app_count =
        u32::try_from(sorted_apps.len()).map_err(|cause| ProfileError::WireInteger { field: "app count", cause })?;
    push_u32(&mut out, app_count)?;
    for &app_hash in sorted_apps.as_slice() {
        let Some(manifest) = registry.resolve_app(&app_hash) else {
            return Err(ProfileError::AppNotFound { app_hash });
        };
        out.try_extend_from_slice(manifest.root_hash.as_bytes())?;
        push_len_prefixed_bytes(&mut out, manifest.app_name.as_bytes())?;
        push_len_prefixed_bytes(&mut out, manifest.target_triple.as_bytes())?;
        let ref_count = u32::try_from(manifest.code_records.len())
            .map_err(|cause| ProfileError::WireInteger { field: "record count", cause })?;
        push_u32(&mut out, ref_count)?;
        for rec in manifest.code_records {
            out.try_extend_from_slice(rec.record_hash.as_bytes())?;
        }
    }

    // Section 3: GenerationLog (generations are already strictly ascending by GenerationId).
    push_u64(&mut out, log.next_generation_id())?;
    push_u64(
        &mut out,
        log.active_generation_id().map_or(0u64, GenerationId::raw),
    )?;
    let gen_count =
        u32::try_from(log.generation_count()).map_err(|cause| ProfileError::WireInteger { field: "generation count", cause })?;
    push_u32(&mut out, gen_count)?;
    for g in log.generations() {
        push_u64(&mut out, g.id.raw())?;
        push_u64(&mut out, g.parent.map_or(0u64, GenerationId::raw))?;
        out.try_push(u8::from(g.pinned))?;
        out.try_extend_from_slice(g.root_hash.as_bytes())?;
        let count_offset = out.len();
        let mut count = 0u32;
        push_u32(&mut out, count)?;
        for (name, value) in log.changes(g) {
            push_len_prefixed_bytes(&mut out, name.as_bytes())?;
            out.try_push(u8::from(value.is_some()))?;
            if let Some(app_hash) = value {
                out.try_extend_from_slice(app_hash.as_bytes())?;
            }
            // At most the sum of the two bounded generation sizes.
            count += 1;
        }
        out.as_mut_slice()
            .get_mut(count_offset..)
            .and_then(|tail| tail.get_mut(..4))
            .ok_or(ProfileError::WireTruncated)?
            .copy_from_slice(&count.to_le_bytes());
    }

    // Section 4: Per-directory pins (already strictly sorted by (dir, command_name)).
    let pin_count = u32::try_from(log.directory_pins().len())
        .map_err(|cause| ProfileError::WireInteger { field: "pin count", cause })?;
    push_u32(&mut out, pin_count)?;
    for pin in log.directory_pins() {
        push_len_prefixed_bytes(&mut out, pin.dir().as_bytes())?;
        push_len_prefixed_bytes(&mut out, pin.command_name().as_bytes())?;
        out.try_extend_from_slice(pin.app_hash.as_bytes())?;
    }

    let table_start = out.len();
    for &(_, page_id) in sorted_pages.as_slice() {
        let page = registry.read_verified_page(page_id).ok_or(ProfileError::WireTruncated)?;
        let kind = payload_kind(page.identity().target_chip);
        let len = u64::try_from(page.bytes().len()).map_err(|cause| ProfileError::WireInteger { field: "page length", cause })?;
        let entry = page_entry(kind, page.payload_digest(), len);
        out.try_extend_from_slice(&entry.encode())?;
    }
    let header = UnifiedExtentManifest::encode(
        ExtentManifestMode::ProfileGraph,
        ManifestRole::Profile,
        out.as_slice().get(MANIFEST_HEADER_LEN..table_start).ok_or(ProfileError::WireTruncated)?,
        out.as_slice().get(table_start..).ok_or(ProfileError::WireTruncated)?,
    ).map_err(ProfileError::WireManifest)?;
    let root_digest = ProfileDigest(ManifestHeader::parse(&header).map_err(ProfileError::WireManifest)?.root);
    out.as_mut_slice()
        .get_mut(..MANIFEST_HEADER_LEN)
        .ok_or(ProfileError::WireTruncated)?
        .copy_from_slice(&header);
    for &(_, page_id) in sorted_pages.as_slice() {
        let page = registry.read_verified_page(page_id).ok_or(ProfileError::WireTruncated)?;
        out.try_extend_from_slice(page.bytes())?;
    }
    Ok(EncodedProfile { _brand: brand, bytes: LinearGuard::dismiss(out), root_digest })
}

/// Bounds-checked cursor over untrusted wire bytes.
struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    #[inline]
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    #[inline]
    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    /// Exclude mandatory following records and section headers from the allocation budget.
    #[inline]
    fn check_count_fits(&self, count: usize, min_entry_bytes: usize, tail: usize) -> Result<(), ProfileError> {
        let min_total = count
            .checked_mul(min_entry_bytes)
            .and_then(|n| n.checked_add(tail))
            .ok_or(ProfileError::WireTruncated)?;
        if self.remaining() < min_total {
            return Err(ProfileError::WireTruncated);
        }
        Ok(())
    }

    fn read_exact(&mut self, n: usize) -> Result<&'a [u8], ProfileError> {
        let end = self.pos.checked_add(n).ok_or(ProfileError::WireTruncated)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(ProfileError::WireTruncated)?;
        self.pos = end;
        Ok(slice)
    }

    fn read_bool(&mut self) -> Result<bool, ProfileError> {
        match *self.read_exact(1)?.first().ok_or(ProfileError::WireTruncated)? {
            0 => Ok(false),
            1 => Ok(true),
            byte => Err(ProfileError::WireInvalidBool { byte }),
        }
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], ProfileError> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.read_exact(N)?);
        Ok(bytes)
    }

    fn read_u32(&mut self) -> Result<u32, ProfileError> {
        Ok(u32::from_le_bytes(self.read_array()?))
    }

    fn read_u64(&mut self) -> Result<u64, ProfileError> {
        Ok(u64::from_le_bytes(self.read_array()?))
    }

    fn read_hash32(&mut self) -> Result<[u8; 32], ProfileError> {
        self.read_array()
    }

    fn read_len_prefixed_bytes(&mut self, max_len: usize) -> Result<&'a [u8], ProfileError> {
        let len_u32 = self.read_u32()?;
        let len = usize::try_from(len_u32).map_err(|cause| ProfileError::WireInteger { field: "byte string length", cause })?;
        if len > max_len {
            return Err(ProfileError::WireLimitExceeded);
        }
        self.read_exact(len)
    }

    fn read_str(&mut self, max_len: usize) -> Result<&'a str, ProfileError> {
        let raw = self.read_len_prefixed_bytes(max_len)?;
        core::str::from_utf8(raw).map_err(|cause| ProfileError::WireInvalidUtf8 {
            // Strings are read from the contract immediately following the manifest header.
            at: MANIFEST_HEADER_LEN + (self.pos - raw.len()) + cause.valid_up_to(),
            cause,
        })
    }
}

/// Decodes and cryptographically verifies a `BZEX01` wire image into a [`DecodedProfile`].
///
/// Rejects any 1-bit corruption (header, body, or digest), truncated or trailing bytes,
/// forged `CodeRecordHash` keys, tampered `CodeRecord` payloads, mismatched manifest or
/// generation digests, dangling app or record references, orphan pages, cyclic/forward parent
/// links, invalid identifiers, noncanonical section ordering, or path traversal in directory pins.
pub fn decode_profile<'id, A: Allocator>(
    brand: &BrandedAlloc<'id, A>,
    wire: &[u8],
) -> Result<DecodedProfile<'id>, ProfileError> {
    let erased = Erased::new(brand.alloc());
    with alloc = erased.handle() { decode(brand, wire) }
}

fn decode<'id, A: Allocator>(
    brand: &BrandedAlloc<'id, A>,
    wire: &[u8],
) -> Result<DecodedProfile<'id>, ProfileError> using alloc: Alloc<'_> {
    // Bound the work before hashing a potentially hostile contract and table.
    let header = ManifestHeader::parse(wire).map_err(ProfileError::WireManifest)?;
    if header.mode != ExtentManifestMode::ProfileGraph || header.role != ManifestRole::Profile {
        return Err(ProfileError::WireWrongRole);
    }
    let page_count = usize::try_from(header.count).map_err(|cause| ProfileError::WireInteger { field: "page count", cause })?;
    if page_count > MAX_WIRE_PAGES || u32::try_from(header.contract_len).is_err() {
        return Err(ProfileError::WireLimitExceeded);
    }
    let manifest = UnifiedExtentManifest::decode(wire).map_err(ProfileError::WireManifest)?;
    let mut cur = Cursor::new(manifest.contract);
    cur.check_count_fits(page_count, MIN_PAGE_WIRE_BYTES, CONTRACT_FIXED_BYTES)?;
    let mut payloads = Cursor::new(wire.get(header.prefix_len..).ok_or(ProfileError::WireTruncated)?);
    // Every payload offset and the final slab length must fit u32. Check the
    // sum here, before copying or hashing any of the individual payloads.
    let mut expected = 0usize;
    for entry in manifest.entries() {
        let len = usize::try_from(entry.extent.len).map_err(|cause| ProfileError::WireInteger { field: "extent length", cause })?;
        if len == 0 {
            return Err(ProfileError::EmptyCodeRecord);
        }
        if len > MAX_WIRE_PAYLOAD_BYTES {
            return Err(ProfileError::WireLimitExceeded);
        }
        expected = expected.checked_add(len).ok_or(ProfileError::SlabOverflow)?;
    }
    if u32::try_from(expected).is_err() {
        return Err(ProfileError::SlabOverflow);
    }
    if expected > payloads.remaining() {
        return Err(ProfileError::WireTruncated);
    }
    if expected < payloads.remaining() {
        return Err(ProfileError::WireTrailingBytes { remaining: payloads.remaining() - expected });
    }
    let mut registry = LinearGuard::new(SharedCodeRegistry::new(), |r| r.free(brand));
    let mut log = LinearGuard::new(GenerationLog::new(), |l| l.free(brand));

    // Section 1: Deduplicated CodeRecord pages (strictly ascending by CodeRecordHash).
    let mut prev_page_hash: Option<CodeRecordHash> = None;
    for entry in manifest.entries() {
        let record_hash = CodeRecordHash::from_bytes(cur.read_hash32()?);
        if let Some(prev) = prev_page_hash {
            if record_hash == prev {
                return Err(ProfileError::WireDuplicatePage { record_hash });
            }
            if record_hash < prev {
                return Err(ProfileError::WireUnsortedPages);
            }
        }
        prev_page_hash = Some(record_hash);
        let payload_digest = entry.extent.id;
        let def_hash = DefHash::from_bytes(cur.read_hash32()?);
        let mono_args = cur.read_len_prefixed_bytes(MAX_MONO_ARGS_LEN)?;
        let target_chip = cur.read_str(MAX_NAME_LEN)?;
        let context = CodeRecordContext {
            abi_version: cur.read_u32()?,
            cpu_features: cur.read_hash32()?,
            layout_digest: cur.read_hash32()?,
            producer_semantics: cur.read_u32()?,
            opt_assumptions: cur.read_hash32()?,
        };
        let kind = payload_kind(target_chip);
        if entry != page_entry(kind, payload_digest, entry.extent.len) {
            return Err(ProfileError::WireRecordMetadataMismatch { record_hash });
        }
        let len = usize::try_from(entry.extent.len).map_err(|cause| ProfileError::WireInteger { field: "extent length", cause })?;
        let payload = payloads.read_exact(len)?;
        registry.insert_verified_wire_page(
            brand,
            record_hash,
            payload_digest,
            CodeRecordIdentity { def_hash, mono_args, target_chip, context },
            payload,
        )?;
    }

    // Section 2: Installed AppManifests (strictly ascending by AppHash).
    let app_count =
        usize::try_from(cur.read_u32()?).map_err(|cause| ProfileError::WireInteger { field: "app count", cause })?;
    if app_count > MAX_WIRE_APPS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(app_count, MIN_APP_WIRE_BYTES, AFTER_APPS_BYTES)?;
    let mut prev_app_hash: Option<AppHash> = None;
    for apps_left in (0..app_count).rev() {
        let root_hash = AppHash::from_bytes(cur.read_hash32()?);
        if let Some(prev) = prev_app_hash {
            if root_hash == prev {
                return Err(ProfileError::WireDuplicateApp { app_hash: root_hash });
            }
            if root_hash < prev {
                return Err(ProfileError::WireUnsortedApps);
            }
        }
        prev_app_hash = Some(root_hash);
        let app_name = cur.read_str(MAX_NAME_LEN)?;
        let target_triple = cur.read_str(MAX_NAME_LEN)?;
        let ref_count =
            usize::try_from(cur.read_u32()?).map_err(|cause| ProfileError::WireInteger { field: "record count", cause })?;
        // A manifest may reference each distinct page at most once.
        if ref_count > MAX_WIRE_REFS_PER_APP || ref_count > page_count {
            return Err(ProfileError::WireLimitExceeded);
        }
        let tail = apps_left * MIN_APP_WIRE_BYTES + AFTER_APPS_BYTES;
        cur.check_count_fits(ref_count, MIN_REF_WIRE_BYTES, tail)?;
        let mut refs = LinearGuard::new(
            CompactVec::try_with_capacity(ref_count)?,
            |v| v.drop_with(alloc),
        );
        for _ in 0..ref_count {
            let record_hash = CodeRecordHash::from_bytes(cur.read_hash32()?);
            let page = registry.read_verified_page_by_hash(&record_hash)
                .ok_or(ProfileError::WireMissingReferencedRecord { record_hash })?;
            let kind = payload_kind(page.identity().target_chip);
            refs.try_push(
                CodeRecordRef {
                    kind,
                    record_hash,
                    payload_digest: page.payload_digest(),
                    def_hash: page.identity().def_hash,
                    byte_len: u32::try_from(page.bytes().len()).map_err(|cause| ProfileError::WireInteger { field: "page length", cause })?,
                },
            )?;
        }
        registry.insert_verified_wire_manifest(
            brand,
            root_hash,
            app_name,
            target_triple,
            LinearGuard::dismiss(refs),
        )?;
    }

    // Reject unreferenced orphan pages that no installed AppManifest references.
    registry.verify_no_orphan_pages()?;

    // Section 3: GenerationLog.
    let next_gen_id = cur.read_u64()?;
    let active_gen_raw = cur.read_u64()?;
    let active_gen = GenerationId::new(active_gen_raw);
    let gen_count =
        usize::try_from(cur.read_u32()?).map_err(|cause| ProfileError::WireInteger { field: "generation count", cause })?;
    if gen_count > MAX_WIRE_GENERATIONS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(gen_count, MIN_GEN_WIRE_BYTES, PIN_COUNT_BYTES)?;

    for generations_left in (0..gen_count).rev() {
        let id = GenerationId::new(cur.read_u64()?).ok_or(ProfileError::GenerationIdOverflow)?;
        let parent = GenerationId::new(cur.read_u64()?);
        let pinned = cur.read_bool()?;
        let root_hash = GenerationHash::from_bytes(cur.read_hash32()?);
        let change_count =
            usize::try_from(cur.read_u32()?).map_err(|cause| ProfileError::WireInteger { field: "change count", cause })?;
        // Only inherited bindings can be removed. A pruned parent, like an
        // absent one, contributes no bindings to the replay.
        let inherited = parent.and_then(|pid| log.get_generation(pid))
            .map_or(0, |generation| generation.bindings.len());
        if change_count > inherited + MAX_WIRE_BINDINGS_PER_GEN {
            return Err(ProfileError::WireLimitExceeded);
        }
        // Every change beyond that removal budget must include an AppHash.
        let hash_bytes = change_count.saturating_sub(inherited) * 32;
        let tail = generations_left * MIN_GEN_WIRE_BYTES + PIN_COUNT_BYTES;
        cur.check_count_fits(change_count, MIN_CHANGE_WIRE_BYTES, hash_bytes + tail)?;

        let mut changes = LinearGuard::new(
            CompactVec::try_with_capacity(change_count)?,
            |v| v.drop_with(alloc),
        );
        for _ in 0..change_count {
            let cmd = cur.read_str(MAX_NAME_LEN)?;
            let value = if cur.read_bool()? {
                let app_hash = AppHash::from_bytes(cur.read_hash32()?);
                if !registry.contains_app(&app_hash) {
                    return Err(ProfileError::AppNotFound { app_hash });
                }
                Some(app_hash)
            } else {
                None
            };
            changes.try_push((cmd, value))?;
        }

        log.push_verified_wire_generation(
            brand,
            id,
            parent,
            pinned,
            root_hash,
            changes.as_slice(),
        )?;
    }

    log.set_wire_header_state(next_gen_id, active_gen)?;

    // Section 4: Per-directory pins.
    let pin_count =
        usize::try_from(cur.read_u32()?).map_err(|cause| ProfileError::WireInteger { field: "pin count", cause })?;
    if pin_count > MAX_WIRE_DIR_PINS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(pin_count, MIN_PIN_WIRE_BYTES, 0)?;
    for _ in 0..pin_count {
        let dir = cur.read_str(MAX_PATH_LEN)?;
        let cmd = cur.read_str(MAX_NAME_LEN)?;
        let app_hash = AppHash::from_bytes(cur.read_hash32()?);
        if !registry.contains_app(&app_hash) {
            return Err(ProfileError::AppNotFound { app_hash });
        }
        log.push_verified_wire_dir_pin(brand.brand(), dir, cmd, app_hash)?;
    }

    if cur.remaining() != 0 {
        return Err(ProfileError::WireTrailingBytes { remaining: cur.remaining() });
    }

    let store = ProfileStore::from_parts(
        LinearGuard::dismiss(registry),
        LinearGuard::dismiss(log),
    );
    Ok(DecodedProfile { store, root_digest: ProfileDigest(header.root) })
}
