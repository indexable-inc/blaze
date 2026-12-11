//! Deterministic `BZPROF01` binary wire format with BLAKE3 root digest & full integrity
//! verification on decode.
//!
//! Layout:
//! - Header (16 bytes):
//!   - `magic`: `[u8; 8]` = `b"BZPROF01"`
//!   - `version`: `u16` LE (`1`)
//!   - `flags`: `u16` LE (`0`)
//!   - `body_len`: `u32` LE
//! - Body (`body_len` bytes, canonical strictly sorted order — insertion-order independent):
//!   1. Deduplicated `CodeRecord` pages sorted strictly ascending by `CodeRecordHash`
//!      (`record_hash`, `payload_digest`, `def_hash`, `mono_args`, `target_chip`, `payload`)
//!   2. Installed `AppManifest`s sorted strictly ascending by `AppHash`
//!   3. `GenerationLog` (`next_gen_id`, `active_gen`, generations strictly ascending by
//!      `GenerationId`, bindings strictly ascending by `command_name`)
//!   4. Per-directory pins strictly ascending by `(canonical_dir, command_name)`
//! - Trailer (32 bytes):
//!   - `root_digest`:
//!     `BLAKE3(u64_le(len(DOMAIN)) || DOMAIN || u64_le(len(header || body)) || header || body)`
//!     where `DOMAIN = b"blaze-profile.v1.wire.BZPROF01"`.
//!
//! Decoding verifies `magic`, `version`, `flags`, exact byte length, and the 32-byte `BLAKE3`
//! root digest **before** allocating or decoding any section (Rule 74 + Trust rule), checks every
//! declared count against remaining wire bytes before reserving memory, and recomputes every
//! `CodeRecordHash`, `PayloadDigest`, `AppHash`, and `GenerationHash` once on load.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_blake3::{Engine, Hasher as Blake3Hasher, Mode};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::ProfileStore;
use crate::dedup::{
    AppHash, CodeRecordHash, CodeRecordRef, DefHash, GenerationHash, MAX_CODE_RECORD_BYTES,
    MAX_MONO_ARGS_LEN, MAX_NAME_LEN, PayloadDigest, ProfileDigest, ProfileError,
    SharedCodeRegistry, hash_bytes, validate_identifier,
};
use crate::generation::{CommandBinding, GenerationId, GenerationLog, MAX_PATH_LEN};

/// Canonical 8-byte wire magic header.
pub const WIRE_MAGIC: [u8; 8] = *b"BZPROF01";
/// Wire schema version.
pub const WIRE_VERSION: u16 = 1;
/// Wire flags (must be zero in v1).
pub const WIRE_FLAGS_NONE: u16 = 0;

/// Fixed header length in bytes (`8 + 2 + 2 + 4`).
pub const WIRE_HEADER_LEN: usize = 16;
/// Fixed trailer BLAKE3 digest length in bytes.
pub const WIRE_DIGEST_LEN: usize = 32;

/// Domain tag for the `BZPROF01` wire root digest.
const DOMAIN_WIRE_ROOT: &[u8] = b"blaze-profile.v1.wire.BZPROF01";

/// Hard encode/decode bounds preventing untrusted inputs from triggering unbounded allocations.
pub const MAX_WIRE_PAGES: usize = 1_000_000;
pub const MAX_WIRE_PAYLOAD_BYTES: usize = MAX_CODE_RECORD_BYTES;
pub const MAX_WIRE_APPS: usize = 250_000;
pub const MAX_WIRE_REFS_PER_APP: usize = 1_000_000;
pub const MAX_WIRE_GENERATIONS: usize = 1_000_000;
pub const MAX_WIRE_BINDINGS_PER_GEN: usize = 250_000;
pub const MAX_WIRE_DIR_PINS: usize = 250_000;

/// Minimum wire byte footprint per record/entry used to reject inflated counts before allocation.
const MIN_PAGE_WIRE_BYTES: usize = 32 + 32 + 32 + 4 + 4 + 1 + 4 + 1;
const MIN_APP_WIRE_BYTES: usize = 32 + 4 + 1 + 4 + 1 + 4;
const MIN_REF_WIRE_BYTES: usize = 32 + 32 + 32 + 4;
const MIN_GEN_WIRE_BYTES: usize = 8 + 8 + 1 + 32 + 4;
const MIN_BINDING_WIRE_BYTES: usize = 4 + 1 + 32;
const MIN_PIN_WIRE_BYTES: usize = 4 + 1 + 4 + 1 + 32;

/// Owned serialized `BZPROF01` wire image paired with its BLAKE3 root digest.
#[blaze::linear]
pub struct EncodedProfile<'id> {
    pub bytes: UnmanagedVec<'id, u8>,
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
        self.bytes.free(alloc);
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

/// Computes the domain-separated BLAKE3 root digest over `header || body`:
/// `BLAKE3(u64_le(len(DOMAIN)) || DOMAIN || u64_le(len(header_and_body)) || header_and_body)`.
#[must_use]
pub fn compute_wire_root_digest(header_and_body: &[u8]) -> ProfileDigest {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    hash_bytes(&mut h, DOMAIN_WIRE_ROOT);
    hash_bytes(&mut h, header_and_body);
    ProfileDigest(h.finalize())
}

#[inline]
fn push_u16<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    out: &mut UnmanagedVec<'id, u8>,
    v: u16,
) -> Result<(), ProfileError> {
    out.try_extend_from_slice(alloc, &v.to_le_bytes())?;
    Ok(())
}

#[inline]
fn push_u32<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    out: &mut UnmanagedVec<'id, u8>,
    v: u32,
) -> Result<(), ProfileError> {
    out.try_extend_from_slice(alloc, &v.to_le_bytes())?;
    Ok(())
}

#[inline]
fn push_u64<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    out: &mut UnmanagedVec<'id, u8>,
    v: u64,
) -> Result<(), ProfileError> {
    out.try_extend_from_slice(alloc, &v.to_le_bytes())?;
    Ok(())
}

#[inline]
fn push_len_prefixed_bytes<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
) -> Result<(), ProfileError> {
    let len = u32::try_from(bytes.len()).map_err(|_| ProfileError::WireLimitExceeded)?;
    push_u32(alloc, out, len)?;
    out.try_extend_from_slice(alloc, bytes)?;
    Ok(())
}

/// Encodes `(registry, log)` into a canonical, deterministic `BZPROF01` binary image.
///
/// Enforces the exact same limits and referential integrity invariants as [`decode_profile`] so
/// every emitted image is guaranteed to round-trip cleanly.
pub fn encode_profile<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    registry: &SharedCodeRegistry<'id>,
    log: &GenerationLog<'id>,
) -> Result<EncodedProfile<'id>, ProfileError> {
    // Enforce encode/decode parity limits and referential integrity up front.
    if registry.live_page_count() > MAX_WIRE_PAGES
        || registry.app_count() > MAX_WIRE_APPS
        || log.generation_count() > MAX_WIRE_GENERATIONS
        || log.directory_pins().len() > MAX_WIRE_DIR_PINS
    {
        return Err(ProfileError::WireLimitExceeded);
    }
    registry.verify_no_orphan_pages()?;
    for g in log.generations() {
        if g.bindings.len() > MAX_WIRE_BINDINGS_PER_GEN {
            return Err(ProfileError::WireLimitExceeded);
        }
        for b in g.bindings.as_slice() {
            if !registry.contains_app(&b.app_hash) {
                return Err(ProfileError::AppNotFound { app_hash: b.app_hash });
            }
        }
    }
    for pin in log.directory_pins() {
        if !registry.contains_app(&pin.app_hash) {
            return Err(ProfileError::AppNotFound { app_hash: pin.app_hash });
        }
    }

    // Pre-compute exact wire body size and verify it fits in `u32` before allocating/copying.
    let mut expected_body_len = 4usize // page_count
        + 4 // app_count
        + 8 + 8 + 4 // next_gen_id + active_gen + gen_count
        + 4; // pin_count
    for (page_id, _, _) in registry.live_pages_iter() {
        let Some(page) = registry.read_verified_page(page_id) else {
            return Err(ProfileError::WireTruncated);
        };
        if page.bytes().len() > MAX_WIRE_PAYLOAD_BYTES || page.mono_args().len() > MAX_MONO_ARGS_LEN
        {
            return Err(ProfileError::WireLimitExceeded);
        }
        let page_bytes = 32usize
            .checked_add(32)
            .and_then(|v| v.checked_add(32))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(page.mono_args().len()))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(page.target_chip().len()))
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(page.bytes().len()))
            .ok_or(ProfileError::WireLimitExceeded)?;
        expected_body_len = expected_body_len
            .checked_add(page_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    for manifest in registry.installed_apps() {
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
        let mut gen_bytes = MIN_GEN_WIRE_BYTES;
        for b in g.bindings.as_slice() {
            gen_bytes = gen_bytes
                .checked_add(4)
                .and_then(|v| v.checked_add(b.command_name.len()))
                .and_then(|v| v.checked_add(32))
                .ok_or(ProfileError::WireLimitExceeded)?;
        }
        expected_body_len = expected_body_len
            .checked_add(gen_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    for pin in log.directory_pins() {
        let pin_bytes = 4usize
            .checked_add(pin.dir.len())
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_add(pin.command_name.len()))
            .and_then(|v| v.checked_add(32))
            .ok_or(ProfileError::WireLimitExceeded)?;
        expected_body_len = expected_body_len
            .checked_add(pin_bytes)
            .ok_or(ProfileError::WireLimitExceeded)?;
    }
    if u32::try_from(expected_body_len).is_err() {
        return Err(ProfileError::WireLimitExceeded);
    }
    let total_wire_len = WIRE_HEADER_LEN
        .checked_add(expected_body_len)
        .and_then(|v| v.checked_add(WIRE_DIGEST_LEN))
        .ok_or(ProfileError::WireLimitExceeded)?;

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_wire_len)?,
        |v| v.free(alloc),
    );

    // Reserve 16-byte header slot (filled once body length is known).
    out.try_extend_from_slice(alloc, &WIRE_MAGIC)?;
    push_u16(alloc, &mut out, WIRE_VERSION)?;
    push_u16(alloc, &mut out, WIRE_FLAGS_NONE)?;
    push_u32(alloc, &mut out, 0u32)?;

    // Section 1: Deduplicated live CodeRecord pages sorted strictly ascending by CodeRecordHash.
    let mut sorted_pages = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, registry.live_page_count())?,
        |v| v.free(alloc),
    );
    for (page_id, record_hash, _) in registry.live_pages_iter() {
        sorted_pages.try_push(alloc, (record_hash, page_id))?;
    }
    sorted_pages.as_mut_slice().sort_unstable_by_key(|&(h, _)| h);

    let page_count =
        u32::try_from(sorted_pages.len()).map_err(|_| ProfileError::WireLimitExceeded)?;
    push_u32(alloc, &mut out, page_count)?;
    for &(_, page_id) in sorted_pages.as_slice() {
        let Some(page) = registry.read_verified_page(page_id) else {
            return Err(ProfileError::WireTruncated);
        };
        if page.bytes().len() > MAX_WIRE_PAYLOAD_BYTES || page.mono_args().len() > MAX_MONO_ARGS_LEN
        {
            return Err(ProfileError::WireLimitExceeded);
        }
        out.try_extend_from_slice(alloc, page.record_hash().as_bytes())?;
        out.try_extend_from_slice(alloc, page.payload_digest().as_bytes())?;
        out.try_extend_from_slice(alloc, page.def_hash().as_bytes())?;
        push_len_prefixed_bytes(alloc, &mut out, page.mono_args())?;
        push_len_prefixed_bytes(alloc, &mut out, page.target_chip().as_bytes())?;
        push_len_prefixed_bytes(alloc, &mut out, page.bytes())?;
    }

    // Section 2: Installed AppManifests sorted strictly ascending by AppHash.
    let mut sorted_apps = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, registry.app_count())?,
        |v| v.free(alloc),
    );
    for manifest in registry.installed_apps() {
        if manifest.code_records.len() > MAX_WIRE_REFS_PER_APP {
            return Err(ProfileError::WireLimitExceeded);
        }
        sorted_apps.try_push(alloc, manifest.root_hash)?;
    }
    sorted_apps.as_mut_slice().sort_unstable();

    let app_count =
        u32::try_from(sorted_apps.len()).map_err(|_| ProfileError::WireLimitExceeded)?;
    push_u32(alloc, &mut out, app_count)?;
    for &app_hash in sorted_apps.as_slice() {
        let Some(manifest) = registry.resolve_app(&app_hash) else {
            return Err(ProfileError::AppNotFound { app_hash });
        };
        out.try_extend_from_slice(alloc, manifest.root_hash.as_bytes())?;
        push_len_prefixed_bytes(alloc, &mut out, manifest.app_name.as_bytes())?;
        push_len_prefixed_bytes(alloc, &mut out, manifest.target_triple.as_bytes())?;
        let ref_count = u32::try_from(manifest.code_records.len())
            .map_err(|_| ProfileError::WireLimitExceeded)?;
        push_u32(alloc, &mut out, ref_count)?;
        for rec in manifest.code_records {
            out.try_extend_from_slice(alloc, rec.record_hash.as_bytes())?;
            out.try_extend_from_slice(alloc, rec.payload_digest.as_bytes())?;
            out.try_extend_from_slice(alloc, rec.def_hash.as_bytes())?;
            push_u32(alloc, &mut out, rec.byte_len)?;
        }
    }

    // Section 3: GenerationLog (generations are already strictly ascending by GenerationId).
    push_u64(alloc, &mut out, log.next_generation_id())?;
    push_u64(
        alloc,
        &mut out,
        log.active_generation_id().map_or(0u64, GenerationId::raw),
    )?;
    let gen_count =
        u32::try_from(log.generation_count()).map_err(|_| ProfileError::WireLimitExceeded)?;
    push_u32(alloc, &mut out, gen_count)?;
    for g in log.generations() {
        push_u64(alloc, &mut out, g.id.raw())?;
        push_u64(alloc, &mut out, g.parent.map_or(0u64, GenerationId::raw))?;
        let pinned_byte = if g.pinned { 1u8 } else { 0u8 };
        out.try_push(alloc, pinned_byte)?;
        out.try_extend_from_slice(alloc, g.root_hash.as_bytes())?;
        let bind_count = u32::try_from(g.bindings.len())
            .map_err(|_| ProfileError::WireLimitExceeded)?;
        push_u32(alloc, &mut out, bind_count)?;
        for b in g.bindings.as_slice() {
            push_len_prefixed_bytes(alloc, &mut out, b.command_name.as_bytes())?;
            out.try_extend_from_slice(alloc, b.app_hash.as_bytes())?;
        }
    }

    // Section 4: Per-directory pins (already strictly sorted by (dir, command_name)).
    let pin_count = u32::try_from(log.directory_pins().len())
        .map_err(|_| ProfileError::WireLimitExceeded)?;
    push_u32(alloc, &mut out, pin_count)?;
    for pin in log.directory_pins() {
        push_len_prefixed_bytes(alloc, &mut out, pin.dir.as_bytes())?;
        push_len_prefixed_bytes(alloc, &mut out, pin.command_name.as_bytes())?;
        out.try_extend_from_slice(alloc, pin.app_hash.as_bytes())?;
    }

    // Patch header body_len and append BLAKE3 root digest trailer.
    let body_len = out
        .len()
        .checked_sub(WIRE_HEADER_LEN)
        .ok_or(ProfileError::WireLimitExceeded)?;
    let body_len_u32 = u32::try_from(body_len).map_err(|_| ProfileError::WireLimitExceeded)?;
    out.as_mut_slice()[12..16].copy_from_slice(&body_len_u32.to_le_bytes());

    let root_digest = compute_wire_root_digest(out.as_slice());
    out.try_extend_from_slice(alloc, root_digest.as_bytes())?;

    Ok(EncodedProfile { bytes: LinearGuard::dismiss(out), root_digest })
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

    /// Ensures `count` entries of at least `min_entry_bytes` can fit in the remaining wire bytes
    /// before any allocation is attempted.
    #[inline]
    fn check_count_fits(&self, count: usize, min_entry_bytes: usize) -> Result<(), ProfileError> {
        let min_total = count
            .checked_mul(min_entry_bytes)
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

    fn read_u8(&mut self) -> Result<u8, ProfileError> {
        Ok(self.read_exact(1)?[0])
    }

    fn read_u16(&mut self) -> Result<u16, ProfileError> {
        let s = self.read_exact(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }

    fn read_u32(&mut self) -> Result<u32, ProfileError> {
        let s = self.read_exact(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    fn read_u64(&mut self) -> Result<u64, ProfileError> {
        let s = self.read_exact(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }

    fn read_hash32(&mut self) -> Result<[u8; 32], ProfileError> {
        let s = self.read_exact(32)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(s);
        Ok(arr)
    }

    fn read_len_prefixed_bytes(&mut self, max_len: usize) -> Result<&'a [u8], ProfileError> {
        let len_u32 = self.read_u32()?;
        let len = usize::try_from(len_u32).map_err(|_| ProfileError::WireLimitExceeded)?;
        if len > max_len {
            return Err(ProfileError::WireLimitExceeded);
        }
        self.read_exact(len)
    }

    fn read_str(&mut self, max_len: usize) -> Result<&'a str, ProfileError> {
        let raw = self.read_len_prefixed_bytes(max_len)?;
        core::str::from_utf8(raw).map_err(|_| ProfileError::WireInvalidUtf8)
    }
}

/// Decodes and cryptographically verifies a `BZPROF01` wire image into a [`DecodedProfile`].
///
/// Rejects any 1-bit corruption (header, body, or digest), truncated or trailing bytes,
/// forged `CodeRecordHash` keys, tampered `CodeRecord` payloads, mismatched manifest or
/// generation digests, dangling app or record references, orphan pages, cyclic/forward parent
/// links, invalid identifiers, noncanonical section ordering, or path traversal in directory pins.
pub fn decode_profile<'id, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    wire: &[u8],
) -> Result<DecodedProfile<'id>, ProfileError> {
    if wire.len() < WIRE_HEADER_LEN + WIRE_DIGEST_LEN {
        return Err(ProfileError::WireTruncated);
    }

    let mut hdr = Cursor::new(&wire[..WIRE_HEADER_LEN]);
    let magic = hdr.read_exact(8)?;
    if magic != WIRE_MAGIC {
        return Err(ProfileError::WireInvalidMagic);
    }
    let version = hdr.read_u16()?;
    if version != WIRE_VERSION {
        return Err(ProfileError::WireUnsupportedVersion { version });
    }
    let flags = hdr.read_u16()?;
    if flags != WIRE_FLAGS_NONE {
        return Err(ProfileError::WireUnsupportedFlags { flags });
    }
    let body_len =
        usize::try_from(hdr.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;

    let expected_total = WIRE_HEADER_LEN
        .checked_add(body_len)
        .and_then(|v| v.checked_add(WIRE_DIGEST_LEN))
        .ok_or(ProfileError::WireLimitExceeded)?;
    if wire.len() < expected_total {
        return Err(ProfileError::WireTruncated);
    }
    if wire.len() > expected_total {
        return Err(ProfileError::WireTrailingBytes {
            remaining: wire.len() - expected_total,
        });
    }

    // Verify 32-byte BLAKE3 root digest BEFORE allocating or decoding any body section!
    let digest_offset = WIRE_HEADER_LEN + body_len;
    let mut expected_digest_arr = [0u8; 32];
    expected_digest_arr.copy_from_slice(&wire[digest_offset..]);
    let expected_digest = ProfileDigest::from_bytes(expected_digest_arr);
    let actual_digest = compute_wire_root_digest(&wire[..digest_offset]);
    if actual_digest != expected_digest {
        return Err(ProfileError::WireChecksumMismatch {
            expected: expected_digest,
            actual: actual_digest,
        });
    }

    let mut cur = Cursor::new(&wire[WIRE_HEADER_LEN..digest_offset]);
    let mut registry = LinearGuard::new(SharedCodeRegistry::new(), |r| r.free(alloc));
    let mut log = LinearGuard::new(GenerationLog::new(), |l| l.free(alloc));

    // Section 1: Deduplicated CodeRecord pages (strictly ascending by CodeRecordHash).
    let page_count =
        usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
    if page_count > MAX_WIRE_PAGES {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(page_count, MIN_PAGE_WIRE_BYTES)?;
    let mut prev_page_hash: Option<CodeRecordHash> = None;
    for _ in 0..page_count {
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
        let payload_digest = PayloadDigest::from_bytes(cur.read_hash32()?);
        let def_hash = DefHash::from_bytes(cur.read_hash32()?);
        let mono_args = cur.read_len_prefixed_bytes(MAX_MONO_ARGS_LEN)?;
        let target_chip = cur.read_str(MAX_NAME_LEN)?;
        let payload = cur.read_len_prefixed_bytes(MAX_WIRE_PAYLOAD_BYTES)?;
        let _ = registry.insert_verified_wire_page(
            alloc,
            record_hash,
            payload_digest,
            def_hash,
            mono_args,
            target_chip,
            payload,
        )?;
    }

    // Section 2: Installed AppManifests (strictly ascending by AppHash).
    let app_count =
        usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
    if app_count > MAX_WIRE_APPS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(app_count, MIN_APP_WIRE_BYTES)?;
    let mut prev_app_hash: Option<AppHash> = None;
    for _ in 0..app_count {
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
            usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
        if ref_count > MAX_WIRE_REFS_PER_APP {
            return Err(ProfileError::WireLimitExceeded);
        }
        cur.check_count_fits(ref_count, MIN_REF_WIRE_BYTES)?;
        let mut refs = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, ref_count)?,
            |v| v.free(alloc),
        );
        for _ in 0..ref_count {
            let record_hash = CodeRecordHash::from_bytes(cur.read_hash32()?);
            let payload_digest = PayloadDigest::from_bytes(cur.read_hash32()?);
            let def_hash = DefHash::from_bytes(cur.read_hash32()?);
            let byte_len = cur.read_u32()?;
            refs.try_push(
                alloc,
                CodeRecordRef { record_hash, payload_digest, def_hash, byte_len },
            )?;
        }
        registry.insert_verified_wire_manifest(
            alloc,
            root_hash,
            app_name,
            target_triple,
            refs.as_slice(),
        )?;
    }

    // Reject unreferenced orphan pages that no installed AppManifest references.
    registry.verify_no_orphan_pages()?;

    // Section 3: GenerationLog.
    let next_gen_id = cur.read_u64()?;
    let active_gen_raw = cur.read_u64()?;
    let active_gen = GenerationId::new(active_gen_raw);
    let gen_count =
        usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
    if gen_count > MAX_WIRE_GENERATIONS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(gen_count, MIN_GEN_WIRE_BYTES)?;

    for _ in 0..gen_count {
        let id = GenerationId::new(cur.read_u64()?).ok_or(ProfileError::GenerationIdOverflow)?;
        let parent = GenerationId::new(cur.read_u64()?);
        let pinned_byte = cur.read_u8()?;
        let pinned = match pinned_byte {
            0 => false,
            1 => true,
            other => return Err(ProfileError::WireInvalidBool { byte: other }),
        };
        let root_hash = GenerationHash::from_bytes(cur.read_hash32()?);
        let bind_count =
            usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
        if bind_count > MAX_WIRE_BINDINGS_PER_GEN {
            return Err(ProfileError::WireLimitExceeded);
        }
        cur.check_count_fits(bind_count, MIN_BINDING_WIRE_BYTES)?;

        let mut bindings = LinearGuard::new(
            UnmanagedVec::<CommandBinding<'id>>::try_with_capacity_in(alloc, bind_count)?,
            |mut v| {
                while let Some(b) = v.pop() {
                    b.free(alloc);
                }
                v.free(alloc);
            },
        );
        for _ in 0..bind_count {
            let cmd = cur.read_str(MAX_NAME_LEN)?;
            validate_identifier(cmd)?;
            let app_hash = AppHash::from_bytes(cur.read_hash32()?);
            if !registry.contains_app(&app_hash) {
                return Err(ProfileError::AppNotFound { app_hash });
            }
            let cmd_str = UnmanagedString::try_from_str_in(alloc, cmd)?;
            let binding = CommandBinding { command_name: cmd_str, app_hash };
            if let Err(refused) = bindings.try_push(alloc, binding) {
                refused.value.free(alloc);
                return Err(ProfileError::AllocFailed);
            }
        }

        log.push_verified_wire_generation(
            alloc,
            id,
            parent,
            pinned,
            root_hash,
            LinearGuard::dismiss(bindings),
        )?;
    }

    log.set_wire_header_state(next_gen_id, active_gen)?;

    // Section 4: Per-directory pins.
    let pin_count =
        usize::try_from(cur.read_u32()?).map_err(|_| ProfileError::WireLimitExceeded)?;
    if pin_count > MAX_WIRE_DIR_PINS {
        return Err(ProfileError::WireLimitExceeded);
    }
    cur.check_count_fits(pin_count, MIN_PIN_WIRE_BYTES)?;
    for _ in 0..pin_count {
        let dir = cur.read_str(MAX_PATH_LEN)?;
        let cmd = cur.read_str(MAX_NAME_LEN)?;
        let app_hash = AppHash::from_bytes(cur.read_hash32()?);
        if !registry.contains_app(&app_hash) {
            return Err(ProfileError::AppNotFound { app_hash });
        }
        log.push_verified_wire_dir_pin(alloc, dir, cmd, app_hash)?;
    }

    if cur.remaining() != 0 {
        return Err(ProfileError::WireTrailingBytes { remaining: cur.remaining() });
    }

    let store = ProfileStore::from_parts(
        LinearGuard::dismiss(registry),
        LinearGuard::dismiss(log),
    );
    Ok(DecodedProfile { store, root_digest: actual_digest })
}
