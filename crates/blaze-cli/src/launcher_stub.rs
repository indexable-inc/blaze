//! Shared self-describing `blaze-launcher` binary stub patching, Mach-O ad-hoc re-signing,
//! and `mode=jit-exec` manifest codec (Rule 30: one concept, one home).
//!
//! Used by both:
//! - `test_bins.rs` (`CARGO_BIN_EXE_*` launcher stubs for `blaze test`), and
//! - `engine_export.rs` + `jit_exec.rs` (default JIT-on-call `blaze build` executables).

use core::fmt::{self, Write as _};

use blaze_own::{AString, AVec, Alloc, String};
#[cfg(test)]
use blaze_own::Vec;

/// Stub configuration slot constants shared with `blaze-launcher` (owned by `blaze_launch`).
pub(crate) use blaze_launch::{
    STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_SIZE, STUB_SLOT_UNPATCHED,
};

/// Decodes a hex-encoded UTF-8 string (either case) into an allocated `AString`.
fn decode_hex_str<'a>(hex: &str, alloc: Alloc<'a>) -> Result<AString<'a>, FieldWhy> {
    let raw = blaze_hex::decode_in(hex.as_bytes(), alloc).map_err(FieldWhy::Hex)?;
    let text = core::str::from_utf8(raw.as_slice()).map_err(|_| FieldWhy::NotUtf8)?;
    Ok(String::from_str_in(text, alloc))
}

/// Why reading a launcher or built executable file failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReadFileError {
    InvalidPath,
    Os(blaze_sys::Errno),
}

impl fmt::Display for ReadFileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReadFileError::InvalidPath => write!(f, "path is too long or contains a NUL byte"),
            ReadFileError::Os(errno) => write!(f, "{errno}"),
        }
    }
}

/// Reads an entire file at `path` via [`crate::source_io::read_host_file_bytes`] (single
/// read-only `SealedRoMap` over `blaze_sys::bulk_io` across Linux, macOS, and Windows; shared
/// by `test_bins.rs`, `build/jit.rs`, and `build/bundle.rs`, Rule 30).
pub(crate) fn read_file_bytes<'a>(path: &str, alloc: Alloc<'a>) -> Result<AVec<'a, u8>, ReadFileError> {
    crate::source_io::read_host_file_bytes(path, alloc)
}

/// Locates the unique unpatched `EMBEDDED_STUB_SLOT` inside `blaze-launcher`'s binary bytes.
pub(crate) fn find_stub_slot(bytes: &[u8]) -> Result<usize, &'static str> {
    find_slot_with_tag(bytes, STUB_SLOT_UNPATCHED)
}

/// Decodes a patched `EMBEDDED_STUB_SLOT` directly from a 16 KiB slot buffer.
pub(crate) fn decode_patched_slot(slot: &[u8]) -> Option<&[u8]> {
    if slot.len() < STUB_SLOT_HEADER {
        return None;
    }
    if slot.get(..16) != Some(STUB_SLOT_MAGIC.as_slice())
        || slot.get(16..32) != Some(STUB_SLOT_PATCHED.as_slice())
    {
        return None;
    }
    let len_bytes = slot.get(32..36)?;
    let len = usize::try_from(u32::from_le_bytes([len_bytes[0], len_bytes[1], len_bytes[2], len_bytes[3]])).ok()?;
    let end = STUB_SLOT_HEADER.checked_add(len)?;
    if end > STUB_SLOT_SIZE || end > slot.len() {
        return None;
    }
    slot.get(STUB_SLOT_HEADER..end)
}

/// Locates a unique patched `EMBEDDED_STUB_SLOT` and returns its embedded payload slice.
pub(crate) fn read_patched_slot(bytes: &[u8]) -> Option<&[u8]> {
    let off = find_slot_with_tag(bytes, STUB_SLOT_PATCHED).ok()?;
    decode_patched_slot(bytes.get(off..off.checked_add(STUB_SLOT_SIZE)?)?)
}

fn find_slot_with_tag(bytes: &[u8], tag: &[u8; 16]) -> Result<usize, &'static str> {
    let mut needle = [0u8; 32];
    needle[..16].copy_from_slice(STUB_SLOT_MAGIC);
    needle[16..32].copy_from_slice(tag);
    if bytes.len() < STUB_SLOT_SIZE {
        return Err("launcher binary is smaller than EMBEDDED_STUB_SLOT");
    }
    let last = bytes.len() - STUB_SLOT_HEADER;
    let mut found: Option<usize> = None;
    let mut i = 0usize;
    while i <= last {
        if bytes.get(i).copied() == Some(STUB_SLOT_MAGIC[0])
            && bytes.get(i..i + 32) == Some(needle.as_slice())
            && (tag != STUB_SLOT_UNPATCHED || bytes.get(i + 32..i + 36) == Some(&[0u8; 4][..]))
        {
            if found.is_some() {
                return Err("multiple EMBEDDED_STUB_SLOT markers found in launcher binary");
            }
            found = Some(i);
            i = i.saturating_add(STUB_SLOT_HEADER);
            continue;
        }
        i += 1;
    }
    let Some(off) = found else {
        return Err("EMBEDDED_STUB_SLOT marker not found in launcher binary");
    };
    let end = off.checked_add(STUB_SLOT_SIZE).ok_or("EMBEDDED_STUB_SLOT offset overflow")?;
    if end > bytes.len() {
        return Err("EMBEDDED_STUB_SLOT extends past end of launcher binary");
    }
    Ok(off)
}

/// Encodes `payload` into a standalone 16 KiB `EMBEDDED_STUB_SLOT` buffer (zeroing trailing bytes).
pub(crate) fn encode_patched_slot(slot: &mut [u8], payload: &[u8]) -> Result<(), &'static str> {
    if slot.len() != STUB_SLOT_SIZE {
        return Err("slot buffer length must equal STUB_SLOT_SIZE");
    }
    let cap = STUB_SLOT_SIZE - STUB_SLOT_HEADER;
    if payload.len() > cap {
        return Err("stub configuration exceeds 16 KiB embedded slot capacity");
    }
    let len_u32 = u32::try_from(payload.len()).map_err(|_| "stub configuration length exceeds u32")?;
    if let Some(dst) = slot.get_mut(..16) {
        dst.copy_from_slice(STUB_SLOT_MAGIC);
    }
    if let Some(dst) = slot.get_mut(16..32) {
        dst.copy_from_slice(STUB_SLOT_PATCHED);
    }
    if let Some(dst) = slot.get_mut(32..36) {
        dst.copy_from_slice(&len_u32.to_le_bytes());
    }
    let payload_end = STUB_SLOT_HEADER + payload.len();
    if let Some(dst) = slot.get_mut(STUB_SLOT_HEADER..payload_end) {
        dst.copy_from_slice(payload);
    }
    if let Some(rest) = slot.get_mut(payload_end..) {
        rest.fill(0);
    }
    Ok(())
}

/// Patches `EMBEDDED_STUB_SLOT` at `slot_offset` with the active tag, LE length, and UTF-8
/// `payload`, zeroing any remaining bytes in the 16 KiB slot.
pub(crate) fn patch_stub_slot(bytes: &mut [u8], slot_offset: usize, payload: &[u8]) -> Result<(), &'static str> {
    let end = slot_offset.checked_add(STUB_SLOT_SIZE).ok_or("slot offset overflow")?;
    let slot = bytes.get_mut(slot_offset..end).ok_or("slot slice out of bounds")?;
    encode_patched_slot(slot, payload)
}

pub(crate) fn read_le32(bytes: &[u8], off: usize) -> Option<u32> {
    let b = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_le64(bytes: &[u8], off: usize) -> Option<u64> {
    let b = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

pub(crate) fn read_be32(bytes: &[u8], off: usize) -> Option<u32> {
    let b = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_be_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_be64(bytes: &[u8], off: usize) -> Option<u64> {
    let b = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

/// Fast-path Mach-O 1-blob ad-hoc `CS_CodeDirectory` layout for in-place 4-page SHA-256 delta
/// re-hashing (`128 B` `pwrite` into `__LINKEDIT` without touching the rest of the 25 MB binary).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct MachoFastResign {
    /// File offset of `LC_CODE_SIGNATURE` (`code_limit`).
    pub codesig_off: u64,
    /// File offset of the SHA-256 code-slot hash table inside `CS_CodeDirectory`.
    pub page_hashes_off: u64,
    /// Code-signing page size in bytes (power of two in `1024..=65536`, typically 4096).
    pub page_size: u32,
}

/// Inspects a thin 64-bit Mach-O binary's load commands and `LC_CODE_SIGNATURE` superblob.
/// Returns `Ok(Some(layout))` when the binary uses a standard 1-blob ad-hoc SHA-256
/// `CS_CodeDirectory` covering `0..sig_off` (eligible for O(1) 4-page delta re-hashing), or
/// `Ok(None)` when a general full-signature rebuild is needed.
pub(crate) fn inspect_macho_fast_resign(
    bytes: &[u8],
    slot_offset: usize,
    slot_len: usize,
) -> Result<Option<MachoFastResign>, &'static str> {
    const MH_MAGIC_64: u32 = 0xFEED_FACF;
    const LC_CODE_SIGNATURE: u32 = 0x1D;
    const CS_ADHOC: u32 = 0x2;
    const CS_HASHTYPE_SHA256: u8 = 2;

    if read_le32(bytes, 0) != Some(MH_MAGIC_64) {
        return Err("launcher is not a thin 64-bit Mach-O executable");
    }
    let ncmds = read_le32(bytes, 16).ok_or("truncated Mach-O header")?;
    let sizeofcmds = read_le32(bytes, 20).ok_or("truncated Mach-O header")?;
    let cmds_end = 32usize
        .checked_add(usize::try_from(sizeofcmds).map_err(|_| "sizeofcmds overflow")?)
        .ok_or("Mach-O load commands overflow")?;
    if cmds_end > bytes.len() {
        return Err("Mach-O load commands extend past EOF");
    }

    let mut sig_cmd: Option<(usize, usize)> = None;
    let mut cursor = 32usize;
    for _ in 0..ncmds {
        let cmd = read_le32(bytes, cursor).ok_or("truncated load command")?;
        let cmdsize = read_le32(bytes, cursor + 4).ok_or("truncated load command size")?;
        let cmdsize_usize = usize::try_from(cmdsize).map_err(|_| "cmdsize overflow")?;
        if cmdsize_usize < 8 {
            return Err("Mach-O load command smaller than 8 bytes");
        }
        let next = cursor.checked_add(cmdsize_usize).ok_or("load command cursor overflow")?;
        if next > cmds_end {
            return Err("Mach-O load command extends past sizeofcmds");
        }
        if cmd == LC_CODE_SIGNATURE && cmdsize_usize >= 16 {
            let dataoff = read_le32(bytes, cursor + 8).ok_or("truncated LC_CODE_SIGNATURE")?;
            let datasize = read_le32(bytes, cursor + 12).ok_or("truncated LC_CODE_SIGNATURE")?;
            sig_cmd = Some((
                usize::try_from(dataoff).map_err(|_| "sig dataoff overflow")?,
                usize::try_from(datasize).map_err(|_| "sig datasize overflow")?,
            ));
        }
        cursor = next;
    }

    let (sig_off, sig_size) = sig_cmd.ok_or("launcher Mach-O has no LC_CODE_SIGNATURE")?;
    let sig_end = sig_off.checked_add(sig_size).ok_or("LC_CODE_SIGNATURE bounds overflow")?;
    if sig_end > bytes.len() {
        return Err("LC_CODE_SIGNATURE extends past EOF");
    }
    let patch_end = slot_offset.checked_add(slot_len).ok_or("slot end overflow")?;
    if patch_end > sig_off {
        return Err("EMBEDDED_STUB_SLOT is not inside signed code region");
    }

    let fast = (|| -> Option<MachoFastResign> {
        let super_magic = read_be32(bytes, sig_off)?;
        let count = read_be32(bytes, sig_off + 8)?;
        if super_magic != blaze_export::sign::SUPER_BLOB || count != 1 {
            return None;
        }
        let blob_type = read_be32(bytes, sig_off + 12)?;
        let blob_rel = usize::try_from(read_be32(bytes, sig_off + 16)?).ok()?;
        if blob_type != 0 {
            return None;
        }
        let cd_off = sig_off.checked_add(blob_rel)?;
        if cd_off.checked_add(44)? > sig_end {
            return None;
        }
        let cd_magic = read_be32(bytes, cd_off)?;
        let flags = read_be32(bytes, cd_off + 12)?;
        let hash_offset = usize::try_from(read_be32(bytes, cd_off + 16)?).ok()?;
        let n_code_slots = usize::try_from(read_be32(bytes, cd_off + 28)?).ok()?;
        let code_limit_32 = u64::from(read_be32(bytes, cd_off + 32)?);
        let hash_size = *bytes.get(cd_off + 36)?;
        let hash_type = *bytes.get(cd_off + 37)?;
        let page_shift = *bytes.get(cd_off + 39)?;
        if cd_magic != blaze_export::sign::CODE_DIRECTORY
            || (flags & CS_ADHOC) == 0
            || hash_type != CS_HASHTYPE_SHA256
            || usize::from(hash_size) != blaze_export::sign::HASH
            || !(10..=16).contains(&page_shift)
        {
            return None;
        }
        let code_limit = if code_limit_32 != 0 {
            usize::try_from(code_limit_32).ok()?
        } else {
            let cd_len = usize::try_from(read_be32(bytes, cd_off + 4)?).ok()?;
            if cd_len < 64 {
                return None;
            }
            usize::try_from(read_be64(bytes, cd_off + 56)?).ok()?
        };
        if code_limit != sig_off {
            return None;
        }
        let page = 1usize << usize::from(page_shift);
        if code_limit.div_ceil(page) != n_code_slots {
            return None;
        }
        let hashes_start = cd_off.checked_add(hash_offset)?;
        let hashes_end = hashes_start.checked_add(n_code_slots.checked_mul(blaze_export::sign::HASH)?)?;
        if hashes_end > sig_end {
            return None;
        }
        Some(MachoFastResign {
            codesig_off: u64::try_from(code_limit).ok()?,
            page_hashes_off: u64::try_from(hashes_start).ok()?,
            page_size: u32::try_from(page).ok()?,
        })
    })();
    Ok(fast)
}

/// Keeps a patched thin 64-bit Mach-O `blaze-launcher` validly ad-hoc code-signed on macOS:
/// - Fast path (standard 1-blob ad-hoc `LC_CODE_SIGNATURE` from Apple `ld` / `blaze_export::sign`):
///   recomputes SHA-256 only for the 4 KiB pages overlapping `[slot_offset .. slot_offset + slot_len]`
///   and writes those hashes in place (~10 µs).
/// - General path (multi-blob or CMS-signed `LC_CODE_SIGNATURE` at EOF): replaces the trailing
///   signature with a fresh canonical ad-hoc `LC_CODE_SIGNATURE` via `blaze_export::sign::sign`
///   and updates `LC_CODE_SIGNATURE.datasize`, `__LINKEDIT.filesize`, and `__LINKEDIT.vmsize`.
#[cfg_attr(not(target_os = "macos"), allow(dead_code))]
pub(crate) fn resign_macho_after_patch(
    bytes: &mut AVec<'_, u8>,
    slot_offset: usize,
    slot_len: usize,
) -> Result<(), &'static str> {
    const MH_MAGIC_64: u32 = 0xFEED_FACF;
    const LC_SEGMENT_64: u32 = 0x19;
    const LC_CODE_SIGNATURE: u32 = 0x1D;
    const ARM64_PAGE: u64 = 16 * 1024;

    if let Some(fast) = inspect_macho_fast_resign(bytes.as_slice(), slot_offset, slot_len)? {
        let hashes_start = usize::try_from(fast.page_hashes_off).map_err(|_| "hash offset overflow")?;
        let page = usize::try_from(fast.page_size).map_err(|_| "page size overflow")?;
        let code_limit = usize::try_from(fast.codesig_off).map_err(|_| "code limit overflow")?;
        let patch_end = slot_offset.checked_add(slot_len).ok_or("slot end overflow")?;
        let first_page = slot_offset / page;
        let last_page = patch_end.saturating_sub(1) / page;
        for p in first_page..=last_page {
            let from = p.checked_mul(page).ok_or("page offset overflow")?;
            let to = from.saturating_add(page).min(code_limit);
            let slice = bytes.get(from..to).ok_or("code page out of bounds")?;
            let digest = blaze_export::sign::page_digest(slice);
            let dst_off = hashes_start
                .checked_add(p.checked_mul(blaze_export::sign::HASH).ok_or("hash slot overflow")?)
                .ok_or("hash dst overflow")?;
            let dst = bytes
                .get_mut(dst_off..dst_off + blaze_export::sign::HASH)
                .ok_or("hash slot out of bounds")?;
            dst.copy_from_slice(&digest);
        }
        return Ok(());
    }

    if read_le32(bytes.as_slice(), 0) != Some(MH_MAGIC_64) {
        return Err("launcher is not a thin 64-bit Mach-O executable");
    }
    let ncmds = read_le32(bytes.as_slice(), 16).ok_or("truncated Mach-O header")?;
    let sizeofcmds = read_le32(bytes.as_slice(), 20).ok_or("truncated Mach-O header")?;
    let cmds_end = 32usize
        .checked_add(usize::try_from(sizeofcmds).map_err(|_| "sizeofcmds overflow")?)
        .ok_or("Mach-O load commands overflow")?;

    let mut text_filesize: Option<u64> = None;
    let mut linkedit: Option<(usize, u64)> = None;
    let mut sig_cmd: Option<(usize, usize, usize)> = None;
    let mut cursor = 32usize;
    for _ in 0..ncmds {
        let cmd = read_le32(bytes.as_slice(), cursor).ok_or("truncated load command")?;
        let cmdsize = read_le32(bytes.as_slice(), cursor + 4).ok_or("truncated load command size")?;
        let cmdsize_usize = usize::try_from(cmdsize).map_err(|_| "cmdsize overflow")?;
        let next = cursor.checked_add(cmdsize_usize).ok_or("load command cursor overflow")?;
        if next > cmds_end {
            return Err("Mach-O load command extends past sizeofcmds");
        }
        if cmd == LC_SEGMENT_64 && cmdsize_usize >= 72 {
            let segname = bytes.get(cursor + 8..cursor + 24).ok_or("truncated segname")?;
            if segname.starts_with(b"__TEXT\0") {
                text_filesize = read_le64(bytes.as_slice(), cursor + 48);
            } else if segname.starts_with(b"__LINKEDIT\0") {
                let fileoff = read_le64(bytes.as_slice(), cursor + 40).ok_or("truncated __LINKEDIT")?;
                linkedit = Some((cursor, fileoff));
            }
        } else if cmd == LC_CODE_SIGNATURE && cmdsize_usize >= 16 {
            let dataoff = read_le32(bytes.as_slice(), cursor + 8).ok_or("truncated LC_CODE_SIGNATURE")?;
            let datasize = read_le32(bytes.as_slice(), cursor + 12).ok_or("truncated LC_CODE_SIGNATURE")?;
            sig_cmd = Some((
                cursor,
                usize::try_from(dataoff).map_err(|_| "sig dataoff overflow")?,
                usize::try_from(datasize).map_err(|_| "sig datasize overflow")?,
            ));
        }
        cursor = next;
    }

    let (sig_cmd_off, sig_off, sig_size) = sig_cmd.ok_or("launcher Mach-O has no LC_CODE_SIGNATURE")?;
    let sig_end = sig_off.checked_add(sig_size).ok_or("LC_CODE_SIGNATURE bounds overflow")?;

    // General path: replace trailing signature blob with a fresh ad-hoc CS_CodeDirectory.
    if sig_end != bytes.len() {
        return Err("non-ad-hoc LC_CODE_SIGNATURE is not at EOF");
    }
    let text_len = text_filesize.ok_or("launcher Mach-O has no __TEXT segment")?;
    let (linkedit_off, linkedit_fileoff) = linkedit.ok_or("launcher Mach-O has no __LINKEDIT segment")?;
    let sig_off_u64 = u64::try_from(sig_off).map_err(|_| "sig_off exceeds u64")?;
    let new_sig_len_u64 = blaze_export::sign::len("blaze-launcher", sig_off_u64);
    let new_sig_u32 = u32::try_from(new_sig_len_u64).map_err(|_| "new signature size exceeds u32")?;
    let new_file_len = sig_off_u64.checked_add(new_sig_len_u64).ok_or("new file size overflow")?;
    let new_linkedit_filesize = new_file_len
        .checked_sub(linkedit_fileoff)
        .ok_or("__LINKEDIT fileoff exceeds file size")?;
    let new_linkedit_vmsize = new_linkedit_filesize.next_multiple_of(ARM64_PAGE);
    if let Some(dst) = bytes.get_mut(sig_cmd_off + 12..sig_cmd_off + 16) {
        dst.copy_from_slice(&new_sig_u32.to_le_bytes());
    }
    if let Some(dst) = bytes.get_mut(linkedit_off + 32..linkedit_off + 40) {
        dst.copy_from_slice(&new_linkedit_vmsize.to_le_bytes());
    }
    if let Some(dst) = bytes.get_mut(linkedit_off + 48..linkedit_off + 56) {
        dst.copy_from_slice(&new_linkedit_filesize.to_le_bytes());
    }
    bytes.truncate(sig_off);
    blaze_export::sign::sign(bytes, "blaze-launcher", text_len, true);
    Ok(())
}

/// Magic header for the fixed 128-byte cached launcher geometry sidecar (`BLZLG001`).
const GEOM_MAGIC: [u8; 8] = *b"BLZLG001";
/// Encoded byte length of [`LauncherGeometry`].
pub(crate) const GEOM_BYTES: usize = 128;

/// Cached geometry of a `blaze-launcher` template binary, keyed by `(mtime_ns, size)` so repeated
/// `blaze build --jit` invocations never re-read, re-hash, or re-scan the ~25 MB launcher binary.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct LauncherGeometry {
    pub mtime_ns: i128,
    pub size: u64,
    pub slot_off: u64,
    pub codesig_off: u64,
    pub page_hashes_off: u64,
    pub page_size: u32,
    pub launcher_digest: [u8; 32],
}

impl LauncherGeometry {
    /// Serializes this geometry into a fixed 128-byte buffer with a trailing BLAKE3 integrity tag.
    pub(crate) fn encode(&self) -> [u8; GEOM_BYTES] {
        let mut buf = [0u8; GEOM_BYTES];
        buf[0..8].copy_from_slice(&GEOM_MAGIC);
        buf[8..24].copy_from_slice(&self.mtime_ns.to_le_bytes());
        buf[24..32].copy_from_slice(&self.size.to_le_bytes());
        buf[32..40].copy_from_slice(&self.slot_off.to_le_bytes());
        buf[40..48].copy_from_slice(&self.codesig_off.to_le_bytes());
        buf[48..56].copy_from_slice(&self.page_hashes_off.to_le_bytes());
        buf[56..60].copy_from_slice(&self.page_size.to_le_bytes());
        // 60..64 reserved zero
        buf[64..96].copy_from_slice(&self.launcher_digest);
        let mac = blaze_blake3::hash(&buf[0..96]);
        buf[96..128].copy_from_slice(&mac);
        buf
    }

    /// Decodes and integrity-checks a 128-byte cached geometry record.
    pub(crate) fn decode(bytes: &[u8]) -> Option<LauncherGeometry> {
        if bytes.len() != GEOM_BYTES || bytes.get(0..8) != Some(GEOM_MAGIC.as_slice()) {
            return None;
        }
        let expected = blaze_blake3::hash(bytes.get(0..96)?);
        if bytes.get(96..128) != Some(expected.as_slice()) {
            return None;
        }
        let mtime_ns = i128::from_le_bytes(bytes.get(8..24)?.try_into().ok()?);
        let size = u64::from_le_bytes(bytes.get(24..32)?.try_into().ok()?);
        let slot_off = u64::from_le_bytes(bytes.get(32..40)?.try_into().ok()?);
        let codesig_off = u64::from_le_bytes(bytes.get(40..48)?.try_into().ok()?);
        let page_hashes_off = u64::from_le_bytes(bytes.get(48..56)?.try_into().ok()?);
        let page_size = u32::from_le_bytes(bytes.get(56..60)?.try_into().ok()?);
        let reserved = u32::from_le_bytes(bytes.get(60..64)?.try_into().ok()?);
        if reserved != 0 {
            return None;
        }
        let slot_end = slot_off.checked_add(STUB_SLOT_SIZE as u64)?;
        if slot_end > size {
            return None;
        }
        let mut launcher_digest = [0u8; 32];
        launcher_digest.copy_from_slice(bytes.get(64..96)?);
        Some(LauncherGeometry {
            mtime_ns,
            size,
            slot_off,
            codesig_off,
            page_hashes_off,
            page_size,
            launcher_digest,
        })
    }

    /// Returns `true` when `stat_file` metadata still matches this cached geometry.
    #[inline]
    pub(crate) fn matches(&self, mtime_ns: i128, size: u64) -> bool {
        self.mtime_ns == mtime_ns && self.size == size
    }

    /// Returns `true` when this geometry supports O(1) in-place 4-page Mach-O SHA-256 delta
    /// re-hashing on macOS (always `true` on non-macOS where Mach-O code signing does not apply).
    #[inline]
    pub(crate) fn supports_fast_resign(&self) -> bool {
        #[cfg(target_os = "macos")]
        {
            self.page_hashes_off != 0
                && self.codesig_off >= self.slot_off.saturating_add(STUB_SLOT_SIZE as u64)
                && self.page_size.is_power_of_two()
                && (1024..=65536).contains(&self.page_size)
        }
        #[cfg(not(target_os = "macos"))]
        {
            true
        }
    }
}

#[cfg(unix)]
fn with_cstr_path<R>(path: &str, f: impl FnOnce(blaze_sys::Path<'_>) -> R) -> Result<R, ReadFileError> {
    let bytes = path.as_bytes();
    let mut buf = [0u8; 4096];
    if bytes.is_empty() || bytes.len() >= buf.len() || bytes.contains(&0) {
        return Err(ReadFileError::InvalidPath);
    }
    if let Some(dst) = buf.get_mut(..bytes.len()) {
        dst.copy_from_slice(bytes);
    }
    let Some(with_nul) = buf.get(..=bytes.len()) else {
        return Err(ReadFileError::InvalidPath);
    };
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(with_nul) else {
        return Err(ReadFileError::InvalidPath);
    };
    Ok(f(blaze_sys::Path::new(cstr)))
}

/// Returns `(mtime_ns, size)` for `path` via `stat_at(CWD, path, 0)` (zero allocation).
#[cfg(unix)]
pub(crate) fn stat_file(path: &str) -> Result<(i128, u64), ReadFileError> {
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::stat_at;

    let st = with_cstr_path(path, |p| stat_at(CWD, p, 0))?.map_err(ReadFileError::Os)?;
    let size = u64::try_from(st.st_size).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Inval))?;
    let mtime_ns = i128::from(st.st_mtime)
        .saturating_mul(1_000_000_000)
        .saturating_add(i128::from(st.st_mtime_nsec));
    Ok((mtime_ns, size))
}

#[cfg(not(unix))]
pub(crate) fn stat_file(path: &str) -> Result<(i128, u64), ReadFileError> {
    if path.is_empty() || path.as_bytes().contains(&0) {
        return Err(ReadFileError::InvalidPath);
    }
    let meta = std::fs::metadata(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            ReadFileError::Os(blaze_sys::Errno::NoEnt)
        } else {
            ReadFileError::Os(blaze_sys::Errno::Io)
        }
    })?;
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map_or(0i128, |d| i128::try_from(d.as_nanos()).unwrap_or(i128::MAX));
    Ok((mtime_ns, meta.len()))
}

#[cfg(unix)]
fn pread_exact(fd: blaze_sys::Fd, mut dst: &mut [u8], mut at: u64) -> Result<(), blaze_sys::Errno> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::pread;

    while !dst.is_empty() {
        match pread(fd, dst, at) {
            Ok(0) => return Err(Errno::Io),
            Ok(n) => {
                at = at.saturating_add(n as u64);
                dst = &mut dst[n..];
            }
            Err(Errno::Intr) => continue,
            Err(errno) => return Err(errno),
        }
    }
    Ok(())
}

#[cfg(unix)]
fn pwrite_all(fd: blaze_sys::Fd, mut src: &[u8], mut at: u64) -> Result<(), blaze_sys::Errno> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::pwrite;

    while !src.is_empty() {
        match pwrite(fd, src, at) {
            Ok(0) => return Err(Errno::Io),
            Ok(n) => {
                at = at.saturating_add(n as u64);
                src = &src[n..];
            }
            Err(Errno::Intr) => continue,
            Err(errno) => return Err(errno),
        }
    }
    Ok(())
}

/// Reads ONLY the 16 KiB `EMBEDDED_STUB_SLOT` from an existing output executable at `slot_off`
/// when its size matches `expected_size`, avoiding any 25 MB full-file read on unchanged builds.
/// Returns `Ok(true)` if the slot was read into `out`, or `Ok(false)` if the file is absent or
/// has a different size.
#[cfg(unix)]
pub(crate) fn read_slot_at(
    path: &str,
    slot_off: u64,
    expected_size: u64,
    out: &mut [u8; STUB_SLOT_SIZE],
) -> Result<bool, ReadFileError> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};

    let size = match stat_file(path) {
        Ok((_, size)) => size,
        Err(ReadFileError::Os(Errno::NoEnt)) => return Ok(false),
        Err(err) => return Err(err),
    };
    if size != expected_size {
        return Ok(false);
    }
    let fd = match with_cstr_path(path, |p| openat(CWD, p, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0))? {
        Ok(fd) => fd,
        Err(Errno::NoEnt) => return Ok(false),
        Err(errno) => return Err(ReadFileError::Os(errno)),
    };
    pread_exact(fd.fd(), out, slot_off).map_err(ReadFileError::Os)?;
    Ok(true)
}

#[cfg(not(unix))]
pub(crate) fn read_slot_at(
    path: &str,
    slot_off: u64,
    expected_size: u64,
    out: &mut [u8; STUB_SLOT_SIZE],
) -> Result<bool, ReadFileError> {
    use std::io::{Read as _, Seek as _, SeekFrom};
    let size = match stat_file(path) {
        Ok((_, size)) => size,
        Err(ReadFileError::Os(blaze_sys::Errno::NoEnt)) => return Ok(false),
        Err(err) => return Err(err),
    };
    if size != expected_size {
        return Ok(false);
    }
    let mut file = match std::fs::File::open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(_) => return Err(ReadFileError::Os(blaze_sys::Errno::Io)),
    };
    file.seek(SeekFrom::Start(slot_off)).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Io))?;
    file.read_exact(out).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Io))?;
    Ok(true)
}

/// Reads a cached 128-byte [`LauncherGeometry`] sidecar file if present and valid.
#[cfg(unix)]
pub(crate) fn read_geometry_sidecar(sidecar_path: &str) -> Option<LauncherGeometry> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};

    let fd = with_cstr_path(sidecar_path, |p| openat(CWD, p, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0))
        .ok()?
        .ok()?;
    let mut buf = [0u8; GEOM_BYTES];
    pread_exact(fd.fd(), &mut buf, 0).ok()?;
    LauncherGeometry::decode(&buf)
}

#[cfg(not(unix))]
pub(crate) fn read_geometry_sidecar(sidecar_path: &str) -> Option<LauncherGeometry> {
    let bytes = std::fs::read(sidecar_path).ok()?;
    LauncherGeometry::decode(&bytes)
}

/// Atomically writes a 128-byte [`LauncherGeometry`] sidecar via sibling temp + `rename_at`.
#[cfg(unix)]
pub(crate) fn write_geometry_sidecar(
    sidecar_path: &str,
    geom: &LauncherGeometry,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<(), ReadFileError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::{Unlink, rename_at, unlink_at};

    let mut tmp = String::with_capacity_in(sidecar_path.len().saturating_add(24), alloc);
    tmp.push_str(sidecar_path);
    let _ = write!(&mut tmp, ".tmp.{pid}");
    let _ = with_cstr_path(tmp.as_str(), |p| unlink_at(CWD, p, Unlink::File));
    let flags = OpenFlags::WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::TRUNCATE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let fd = with_cstr_path(tmp.as_str(), |p| openat(CWD, p, flags, 0o644))?.map_err(ReadFileError::Os)?;
    let encoded = geom.encode();
    if let Err(errno) = pwrite_all(fd.fd(), &encoded, 0) {
        drop(fd);
        let _ = with_cstr_path(tmp.as_str(), |p| unlink_at(CWD, p, Unlink::File));
        return Err(ReadFileError::Os(errno));
    }
    drop(fd);
    match with_cstr_path(tmp.as_str(), |from| {
        with_cstr_path(sidecar_path, |to| rename_at(CWD, from, CWD, to))
    }) {
        Ok(Ok(Ok(()))) => Ok(()),
        Ok(Ok(Err(errno))) => {
            let _ = with_cstr_path(tmp.as_str(), |p| unlink_at(CWD, p, Unlink::File));
            Err(ReadFileError::Os(errno))
        }
        Ok(Err(err)) | Err(err) => {
            let _ = with_cstr_path(tmp.as_str(), |p| unlink_at(CWD, p, Unlink::File));
            Err(err)
        }
    }
}

#[cfg(not(unix))]
pub(crate) fn write_geometry_sidecar(
    sidecar_path: &str,
    geom: &LauncherGeometry,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<(), ReadFileError> {
    if sidecar_path.is_empty() || sidecar_path.as_bytes().contains(&0) {
        return Err(ReadFileError::InvalidPath);
    }
    let mut tmp = String::with_capacity_in(sidecar_path.len().saturating_add(24), alloc);
    tmp.push_str(sidecar_path);
    let _ = write!(&mut tmp, ".tmp.{pid}");
    let encoded = geom.encode();
    std::fs::write(tmp.as_str(), encoded).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Io))?;
    if std::fs::rename(tmp.as_str(), sidecar_path).is_err() {
        let _ = std::fs::remove_file(tmp.as_str());
        return Err(ReadFileError::Os(blaze_sys::Errno::Io));
    }
    Ok(())
}

/// Outcome of [`clone_and_patch_launcher`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ClonePatchOutcome {
    /// Zero-copy APFS `clonefile` (macOS) / `FICLONE` (Linux) + 16 KiB slot `pwrite` + 128 B
    /// Mach-O CodeDirectory SHA-256 delta `pwrite`.
    ClonedFast,
    /// Non-APFS / cross-volume (`EXDEV`/`ENOTSUP`) copy fallback + 16 KiB slot `pwrite` + 128 B
    /// Mach-O delta `pwrite`.
    CopiedFast,
    /// Launcher Mach-O is not a 1-blob ad-hoc signature; caller must run full `resign_macho_after_patch`.
    NeedsFullResign,
}

/// Why [`clone_and_patch_launcher`] failed (Rule 3 & Rule 19: names exact step and cause).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ClonePatchError {
    InvalidPath,
    Slot(&'static str),
    Clone(blaze_sys::Errno),
    Copy(blaze_sys::Errno),
    Open(blaze_sys::Errno),
    WriteSlot(blaze_sys::Errno),
    ReadPage(blaze_sys::Errno),
    WriteHashes(blaze_sys::Errno),
    Chmod(blaze_sys::Errno),
    Rename(blaze_sys::Errno),
    #[cfg(not(unix))]
    UnsupportedPlatform,
}

impl fmt::Display for ClonePatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ClonePatchError::InvalidPath => f.write_str("invalid launcher or output path"),
            ClonePatchError::Slot(msg) => write!(f, "patching EMBEDDED_STUB_SLOT: {msg}"),
            ClonePatchError::Clone(e) => write!(f, "cloning launcher template failed: {e}"),
            ClonePatchError::Copy(e) => write!(f, "copying launcher template on non-CoW filesystem failed: {e}"),
            ClonePatchError::Open(e) => write!(f, "opening staged launcher binary O_RDWR failed: {e}"),
            ClonePatchError::WriteSlot(e) => write!(f, "pwrite of 16 KiB EMBEDDED_STUB_SLOT failed: {e}"),
            ClonePatchError::ReadPage(e) => write!(f, "pread of boundary code page for Mach-O delta re-hash failed: {e}"),
            ClonePatchError::WriteHashes(e) => write!(f, "pwrite of Mach-O CodeDirectory SHA-256 delta hashes failed: {e}"),
            ClonePatchError::Chmod(e) => write!(f, "fchmod 0755 on staged launcher binary failed: {e}"),
            ClonePatchError::Rename(e) => write!(f, "atomic rename of staged launcher binary failed: {e}"),
            #[cfg(not(unix))]
            ClonePatchError::UnsupportedPlatform => f.write_str(
                "JIT launcher stub patching is not yet supported on Windows (experimental v0.2) — \
                 please track & report issues at https://github.com/indexable-inc/blaze/issues/1389 \
                 or https://discord.gg/KWnzdyJpZ3",
            ),
        }
    }
}

/// Copies `from_path` into a newly created `to_path` (64 KiB buffered stream, never holding 25 MB
/// in memory), used ONLY when `clonefile`/`FICLONE` returns `EXDEV` or `ENOTSUP`/`EOPNOTSUPP`.
#[cfg(unix)]
fn copy_file_streaming(from_path: &str, to_path: &str) -> Result<(), ClonePatchError> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::{CWD, OpenFlags, openat, read, write};

    let src = with_cstr_path(from_path, |p| openat(CWD, p, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0))
        .map_err(|_| ClonePatchError::InvalidPath)?
        .map_err(ClonePatchError::Copy)?;
    let dst_flags = OpenFlags::READ_WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::EXCLUSIVE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let dst = with_cstr_path(to_path, |p| openat(CWD, p, dst_flags, 0o755))
        .map_err(|_| ClonePatchError::InvalidPath)?
        .map_err(ClonePatchError::Copy)?;
    let mut buf = [0u8; 64 * 1024];
    loop {
        match read(src.fd(), &mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let mut slice = &buf[..n];
                while !slice.is_empty() {
                    match write(dst.fd(), slice) {
                        Ok(0) => return Err(ClonePatchError::Copy(Errno::Io)),
                        Ok(w) => slice = &slice[w..],
                        Err(Errno::Intr) => continue,
                        Err(e) => return Err(ClonePatchError::Copy(e)),
                    }
                }
            }
            Err(Errno::Intr) => continue,
            Err(e) => return Err(ClonePatchError::Copy(e)),
        }
    }
    Ok(())
}

/// Computes and `pwrite`s ONLY the affected Mach-O `CS_CodeDirectory` SHA-256 page hashes (typically
/// 4 pages = 128 bytes for the 4 KiB-aligned 16 KiB `EMBEDDED_STUB_SLOT`) into `__LINKEDIT`.
/// When the 16 KiB slot is page-aligned, zero `pread` syscalls are performed because `slot_buf`
/// already holds every modified page's bytes.
#[cfg(target_os = "macos")]
fn resign_macho_fd_delta(
    fd: blaze_sys::Fd,
    geom: &LauncherGeometry,
    slot_buf: &[u8; STUB_SLOT_SIZE],
) -> Result<(), ClonePatchError> {
    let page = u64::from(geom.page_size);
    let slot_start = geom.slot_off;
    let slot_end = slot_start
        .checked_add(STUB_SLOT_SIZE as u64)
        .ok_or(ClonePatchError::Slot("slot end overflow"))?;
    let first_page = slot_start / page;
    let last_page = slot_end.saturating_sub(1) / page;
    let page_count = usize::try_from(last_page.saturating_sub(first_page).saturating_add(1))
        .map_err(|_| ClonePatchError::Slot("page count overflow"))?;
    // A 16 KiB slot spans at most 17 pages even at 1 KiB page size (4 pages at 4 KiB).
    if page_count > 17 {
        return Err(ClonePatchError::Slot("unexpectedly many code-signing pages for 16 KiB slot"));
    }
    let mut digests = [0u8; 17 * blaze_export::sign::HASH];
    let mut page_scratch = [0u8; 65536];
    let mut out_at = 0usize;
    for p in first_page..=last_page {
        let from = p.checked_mul(page).ok_or(ClonePatchError::Slot("page offset overflow"))?;
        let to = from.saturating_add(page).min(geom.codesig_off);
        let len = usize::try_from(to.saturating_sub(from))
            .map_err(|_| ClonePatchError::Slot("page slice length overflow"))?;
        let digest = if from >= slot_start && to <= slot_end {
            let rel = usize::try_from(from - slot_start)
                .map_err(|_| ClonePatchError::Slot("slot relative offset overflow"))?;
            let slice = slot_buf
                .get(rel..rel + len)
                .ok_or(ClonePatchError::Slot("slot page slice out of bounds"))?;
            blaze_export::sign::page_digest(slice)
        } else {
            let buf = page_scratch
                .get_mut(..len)
                .ok_or(ClonePatchError::Slot("page size exceeds 64 KiB scratch"))?;
            pread_exact(fd, buf, from).map_err(ClonePatchError::ReadPage)?;
            blaze_export::sign::page_digest(buf)
        };
        if let Some(dst) = digests.get_mut(out_at..out_at + blaze_export::sign::HASH) {
            dst.copy_from_slice(&digest);
        }
        out_at += blaze_export::sign::HASH;
    }
    let hash_off = geom
        .page_hashes_off
        .checked_add(
            first_page
                .checked_mul(blaze_export::sign::HASH as u64)
                .ok_or(ClonePatchError::Slot("hash slot offset overflow"))?,
        )
        .ok_or(ClonePatchError::Slot("hash table write offset overflow"))?;
    pwrite_all(fd, &digests[..out_at], hash_off).map_err(ClonePatchError::WriteHashes)
}

/// Zero-copy APFS launcher creation (`< 1 ms`):
/// 1. Clones `launcher_path` to a sibling temp path beside `output_path` via
///    `blaze_sys::posix::proc::clone_file` on macOS (falling back to streaming copy ONLY on
///    `EXDEV`/`ENOTSUP`/`EOPNOTSUPP`, never swallowing real errors).
/// 2. Opens the clone `O_RDWR`, `pwrite`s ONLY the 16 KiB `EMBEDDED_STUB_SLOT` at `geom.slot_off`,
///    and applies the 4-page Mach-O `CS_CodeDirectory` SHA-256 delta re-hash (`128 B` `pwrite`
///    into `__LINKEDIT`).
/// 3. Marks `0o755` via `fchmod` and atomically publishes via `rename_at`.
#[cfg(unix)]
pub(crate) fn clone_and_patch_launcher(
    launcher_path: &str,
    output_path: &str,
    geom: &LauncherGeometry,
    payload: &[u8],
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<ClonePatchOutcome, ClonePatchError> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::{Unlink, change_mode, rename_at, unlink_at};

    if !geom.supports_fast_resign() {
        return Ok(ClonePatchOutcome::NeedsFullResign);
    }

    let mut slot_buf = [0u8; STUB_SLOT_SIZE];
    encode_patched_slot(&mut slot_buf, payload).map_err(ClonePatchError::Slot)?;

    let mut tmp = String::with_capacity_in(output_path.len().saturating_add(32), alloc);
    match output_path.rsplit_once('/') {
        Some((dir, file)) => {
            if !dir.is_empty() {
                tmp.push_str(dir);
                tmp.push('/');
            } else {
                tmp.push('/');
            }
            let _ = write!(&mut tmp, ".{file}.blaze-jit-{pid}.tmp");
        }
        None => {
            let _ = write!(&mut tmp, ".{output_path}.blaze-jit-{pid}.tmp");
        }
    }

    // Clear any stale temp file from a crashed prior run (ignore only ENOENT).
    match with_cstr_path(tmp.as_str(), |p| unlink_at(CWD, p, Unlink::File))
        .map_err(|_| ClonePatchError::InvalidPath)?
    {
        Ok(()) | Err(Errno::NoEnt) => {}
        Err(errno) => return Err(ClonePatchError::Clone(errno)),
    }

    let cleanup = |tmp_path: &str| {
        let _ = with_cstr_path(tmp_path, |p| unlink_at(CWD, p, Unlink::File));
    };

    #[cfg(target_os = "macos")]
    let cloned = {
        let res = with_cstr_path(launcher_path, |from| {
            with_cstr_path(tmp.as_str(), |to| blaze_sys::posix::proc::clone_file(from, to))
        });
        match res {
            Ok(Ok(Ok(()))) => {
                // `clonefile` preserves read-only `0o555` mode from promoted `blaze self`
                // generation binaries; make the staged clone writable before `O_RDWR`.
                match with_cstr_path(tmp.as_str(), |p| openat(CWD, p, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)) {
                    Ok(Ok(ro)) => {
                        if let Err(errno) = change_mode(ro.fd(), 0o755) {
                            drop(ro);
                            cleanup(tmp.as_str());
                            return Err(ClonePatchError::Chmod(errno));
                        }
                    }
                    Ok(Err(errno)) => {
                        cleanup(tmp.as_str());
                        return Err(ClonePatchError::Open(errno));
                    }
                    Err(_) => {
                        cleanup(tmp.as_str());
                        return Err(ClonePatchError::InvalidPath);
                    }
                }
                true
            }
            Ok(Ok(Err(Errno::XDev | Errno::NotSup | Errno::OpNotSupp))) => {
                copy_file_streaming(launcher_path, tmp.as_str())?;
                false
            }
            Ok(Ok(Err(errno))) => return Err(ClonePatchError::Clone(errno)),
            Ok(Err(_)) | Err(_) => return Err(ClonePatchError::InvalidPath),
        }
    };

    #[cfg(not(target_os = "macos"))]
    let cloned = {
        #[cfg(target_os = "linux")]
        {
            let src = with_cstr_path(launcher_path, |p| openat(CWD, p, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0))
                .map_err(|_| ClonePatchError::InvalidPath)?
                .map_err(ClonePatchError::Clone)?;
            let dst_flags = OpenFlags::READ_WRITE
                .with(OpenFlags::CREATE)
                .with(OpenFlags::EXCLUSIVE)
                .with(OpenFlags::CLOSE_ON_EXEC);
            let dst = with_cstr_path(tmp.as_str(), |p| openat(CWD, p, dst_flags, 0o755))
                .map_err(|_| ClonePatchError::InvalidPath)?
                .map_err(ClonePatchError::Clone)?;
            match blaze_sys::linux::ficlone(dst.fd(), src.fd()) {
                Ok(()) => true,
                Err(Errno::XDev | Errno::OpNotSupp | Errno::Inval) => {
                    drop(dst);
                    drop(src);
                    cleanup(tmp.as_str());
                    copy_file_streaming(launcher_path, tmp.as_str())?;
                    false
                }
                Err(errno) => {
                    drop(dst);
                    drop(src);
                    cleanup(tmp.as_str());
                    return Err(ClonePatchError::Clone(errno));
                }
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            copy_file_streaming(launcher_path, tmp.as_str())?;
            false
        }
    };

    let fd = match with_cstr_path(tmp.as_str(), |p| {
        openat(CWD, p, OpenFlags::READ_WRITE.with(OpenFlags::CLOSE_ON_EXEC), 0)
    }) {
        Ok(Ok(fd)) => fd,
        Ok(Err(errno)) => {
            cleanup(tmp.as_str());
            return Err(ClonePatchError::Open(errno));
        }
        Err(_) => {
            cleanup(tmp.as_str());
            return Err(ClonePatchError::InvalidPath);
        }
    };

    if let Err(errno) = pwrite_all(fd.fd(), &slot_buf, geom.slot_off) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(ClonePatchError::WriteSlot(errno));
    }

    #[cfg(target_os = "macos")]
    if let Err(err) = resign_macho_fd_delta(fd.fd(), geom, &slot_buf) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(err);
    }

    if let Err(errno) = change_mode(fd.fd(), 0o755) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(ClonePatchError::Chmod(errno));
    }
    drop(fd);

    let renamed = with_cstr_path(tmp.as_str(), |from| {
        with_cstr_path(output_path, |to| rename_at(CWD, from, CWD, to))
    });
    match renamed {
        Ok(Ok(Ok(()))) => Ok(if cloned { ClonePatchOutcome::ClonedFast } else { ClonePatchOutcome::CopiedFast }),
        Ok(Ok(Err(errno))) => {
            cleanup(tmp.as_str());
            Err(ClonePatchError::Rename(errno))
        }
        Ok(Err(_)) | Err(_) => {
            cleanup(tmp.as_str());
            Err(ClonePatchError::InvalidPath)
        }
    }
}

/// Refuses JIT launcher stub patching loudly on non-Unix platforms (Rule 3: no silent stub).
#[cfg(not(unix))]
pub(crate) fn clone_and_patch_launcher(
    _launcher_path: &str,
    _output_path: &str,
    _geom: &LauncherGeometry,
    _payload: &[u8],
    _pid: u32,
    _alloc: Alloc<'_>,
) -> Result<ClonePatchOutcome, ClonePatchError> {
    Err(ClonePatchError::UnsupportedPlatform)
}

/// Which `CheckScope` variant produced the pinned engine answer embedded in a JIT executable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum JitScopeKind {
    Whole,
    Bin,
}

impl JitScopeKind {
    fn as_str(self) -> &'static str {
        match self {
            JitScopeKind::Whole => "whole",
            JitScopeKind::Bin => "bin",
        }
    }

    fn parse(s: &str) -> Option<Self> {
        match s {
            "whole" => Some(JitScopeKind::Whole),
            "bin" => Some(JitScopeKind::Bin),
            _ => None,
        }
    }
}

/// Current schema version of `mode=jit-exec` manifests embedded in default `blaze build` binaries.
pub(crate) const JIT_MANIFEST_VERSION: u32 = 2;

/// Sans-IO self-describing boot manifest embedded inside `blaze-launcher`'s `EMBEDDED_STUB_SLOT`
/// for default JIT-on-call `blaze build` executables.
///
/// Covers every input needed to boot the exact checked program directly from the CAS store with
/// zero workspace re-check and zero ambient environment assumptions (Rules 14, 21, 75).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct JitBuildManifest<'a> {
    pub blaze: AString<'a>,
    pub checkout: AString<'a>,
    /// User `$HOME` (optional when only `$BLAZE_HOME` is set).
    pub store_home: Option<AString<'a>>,
    /// Explicit `$BLAZE_HOME` override when set at build time (takes precedence over `store_home`).
    pub blaze_home: Option<AString<'a>>,
    pub cargo_home: Option<AString<'a>>,
    pub sdk_root: Option<AString<'a>>,
    pub cert: [u8; 32],
    pub package: AString<'a>,
    pub bin: AString<'a>,
    pub manifest: AString<'a>,
    pub root: AString<'a>,
    pub edition: AString<'a>,
    pub scope_kind: JitScopeKind,
    pub reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    pub toolchain: [u8; 32],
    pub pgo_key: [u8; 32],
    /// Digest of the template `blaze-launcher` binary so no-op rebuild detection invalidates if
    /// `blaze-launcher` itself was rebuilt (Rule 21).
    pub launcher_digest: [u8; 32],
}

/// Why decoding a `JitBuildManifest` failed (Rule 3: explicit field/cause).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum JitManifestError {
    NotUtf8,
    BadMode,
    BadVersion,
    MissingField(&'static str),
    InvalidField { field: &'static str, why: FieldWhy },
}

/// Why one field of a `JitBuildManifest` does not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FieldWhy {
    /// The field is not hex (either case), or not the digits its fixed size takes.
    Hex(blaze_hex::DecodeError),
    /// The hex-decoded bytes are not UTF-8.
    NotUtf8,
    /// `scope_kind` is neither `whole` nor `bin`.
    NotAScope,
    NotAPatchMode,
}

impl fmt::Display for FieldWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FieldWhy::Hex(why) => why.fmt(f),
            FieldWhy::NotUtf8 => f.write_str("hex-decoded bytes are not valid UTF-8"),
            FieldWhy::NotAScope => f.write_str("expected `whole` or `bin`"),
            FieldWhy::NotAPatchMode => f.write_str("expected `on` or `off`"),
        }
    }
}

impl fmt::Display for JitManifestError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            JitManifestError::NotUtf8 => f.write_str("JIT manifest bytes are not valid UTF-8"),
            JitManifestError::BadMode => f.write_str("JIT manifest is missing `mode=jit-exec`"),
            JitManifestError::BadVersion => write!(f, "JIT manifest version is not {JIT_MANIFEST_VERSION}; rebuild with `blaze build`"),
            JitManifestError::MissingField(name) => write!(f, "JIT manifest is missing required field `{name}`"),
            JitManifestError::InvalidField { field, why } => write!(f, "JIT manifest field `{field}` is invalid: {why}"),
        }
    }
}

impl<'a> JitBuildManifest<'a> {
    /// Serializes this manifest into deterministic `key=value\n` UTF-8 text (all paths hex-encoded
    /// so arbitrary spaces/newlines never corrupt line parsing).
    pub(crate) fn encode(&self, out: &mut AString<'_>) {
        self.encode_with_blaze(self.blaze.as_str(), out);
    }

    /// Canonical `.blaze` home root recorded in this manifest (`$BLAZE_HOME` overrides `$HOME`).
    pub(crate) fn home_root(&self) -> Option<crate::store::HomeRoot<'_>> {
        crate::store::HomeRoot::resolve(
            self.blaze_home.as_ref().map(AString::as_str),
            self.store_home.as_ref().map(AString::as_str),
        )
    }

    /// Like [`Self::encode`], but resolves `self.blaze` through
    /// [`resolve_canonical_blaze_path`] so built `--jit` executables pin to an immutable CAS
    /// binary snapshot (`<blaze_home>/bins/<16-hex>/blaze`) whenever active instead of a mutable
    /// symlink or relative `target/release/blaze` path.
    #[allow(dead_code, reason = "used by write_jit_launcher and tests")]
    pub(crate) fn encode_canonical(&self, out: &mut AString<'_>, alloc: Alloc<'_>) {
        if let Some(root) = self.home_root() {
            let canonical = resolve_canonical_blaze_path(self.blaze.as_str(), root, alloc);
            self.encode_with_blaze(canonical.0.as_str(), out);
        } else {
            self.encode_with_blaze(self.blaze.as_str(), out);
        }
    }

    fn encode_with_blaze(&self, blaze_path: &str, out: &mut AString<'_>) {
        out.clear();
        let _ = writeln!(out, "mode=jit-exec");
        let _ = writeln!(out, "version={JIT_MANIFEST_VERSION}");
        out.push_str("blaze_hex=");
        blaze_hex::encode_append(blaze_path.as_bytes(), out);
        out.push('\n');
        out.push_str("checkout_hex=");
        blaze_hex::encode_append(self.checkout.as_bytes(), out);
        out.push('\n');
        if let Some(store_home) = self.store_home.as_ref() {
            out.push_str("store_home_hex=");
            blaze_hex::encode_append(store_home.as_bytes(), out);
            out.push('\n');
        }
        if let Some(blaze_home) = self.blaze_home.as_ref() {
            out.push_str("blaze_home_hex=");
            blaze_hex::encode_append(blaze_home.as_bytes(), out);
            out.push('\n');
        }
        if let Some(cargo_home) = self.cargo_home.as_ref() {
            out.push_str("cargo_home_hex=");
            blaze_hex::encode_append(cargo_home.as_bytes(), out);
            out.push('\n');
        }
        if let Some(sdk_root) = self.sdk_root.as_ref() {
            out.push_str("sdk_root_hex=");
            blaze_hex::encode_append(sdk_root.as_bytes(), out);
            out.push('\n');
        }
        out.push_str("cert=");
        blaze_hex::encode_append(&self.cert, out);
        out.push('\n');
        out.push_str("package_hex=");
        blaze_hex::encode_append(self.package.as_bytes(), out);
        out.push('\n');
        out.push_str("bin_hex=");
        blaze_hex::encode_append(self.bin.as_bytes(), out);
        out.push('\n');
        out.push_str("manifest_hex=");
        blaze_hex::encode_append(self.manifest.as_bytes(), out);
        out.push('\n');
        out.push_str("root_hex=");
        blaze_hex::encode_append(self.root.as_bytes(), out);
        out.push('\n');
        out.push_str("edition_hex=");
        blaze_hex::encode_append(self.edition.as_bytes(), out);
        out.push('\n');
        let _ = writeln!(out, "scope_kind={}", self.scope_kind.as_str());
        let patch_mode = match self.reflect_patches {
            blaze_proc_macro::hook::ComptimePatch::On => "on",
            blaze_proc_macro::hook::ComptimePatch::Off => "off",
        };
        let _ = writeln!(out, "reflect_patches={patch_mode}");
        out.push_str("toolchain=");
        blaze_hex::encode_append(&self.toolchain, out);
        out.push('\n');
        out.push_str("pgo_key=");
        blaze_hex::encode_append(&self.pgo_key, out);
        out.push('\n');
        out.push_str("launcher_digest=");
        blaze_hex::encode_append(&self.launcher_digest, out);
        out.push('\n');
    }

    /// Parses and strictly validates a `JitBuildManifest` from raw UTF-8 manifest bytes.
    pub(crate) fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<JitBuildManifest<'a>, JitManifestError> {
        let text = core::str::from_utf8(bytes).map_err(|_| JitManifestError::NotUtf8)?;
        let line = |name: &'static str| {
            text.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix('='))
        };
        let req = |name: &'static str| line(name).ok_or(JitManifestError::MissingField(name));

        if line("mode") != Some("jit-exec") {
            return Err(JitManifestError::BadMode);
        }
        let ver_raw = req("version")?;
        let ver = ver_raw.parse::<u32>().map_err(|_| JitManifestError::BadVersion)?;
        if ver != JIT_MANIFEST_VERSION {
            return Err(JitManifestError::BadVersion);
        }
        let dec_str = |field: &'static str| -> Result<AString<'a>, JitManifestError> {
            let raw = req(field)?;
            decode_hex_str(raw, alloc).map_err(|why| JitManifestError::InvalidField { field, why })
        };
        let dec_32 = |field: &'static str| -> Result<[u8; 32], JitManifestError> {
            let raw = req(field)?;
            blaze_hex::decode_array::<32>(raw.as_bytes()).map_err(|why| JitManifestError::InvalidField { field, why: FieldWhy::Hex(why) })
        };

        let blaze = dec_str("blaze_hex")?;
        let checkout = dec_str("checkout_hex")?;
        let store_home = match line("store_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, alloc).map_err(|why| JitManifestError::InvalidField { field: "store_home_hex", why })?),
            None => None,
        };
        let blaze_home = match line("blaze_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, alloc).map_err(|why| JitManifestError::InvalidField { field: "blaze_home_hex", why })?),
            None => None,
        };
        if store_home.is_none() && blaze_home.is_none() {
            return Err(JitManifestError::MissingField("store_home_hex"));
        }
        let cargo_home = match line("cargo_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, alloc).map_err(|why| JitManifestError::InvalidField { field: "cargo_home_hex", why })?),
            None => None,
        };
        let sdk_root = match line("sdk_root_hex") {
            Some(raw) => Some(decode_hex_str(raw, alloc).map_err(|why| JitManifestError::InvalidField { field: "sdk_root_hex", why })?),
            None => None,
        };
        let cert = dec_32("cert")?;
        let package = dec_str("package_hex")?;
        let bin = dec_str("bin_hex")?;
        let manifest = dec_str("manifest_hex")?;
        let root = dec_str("root_hex")?;
        let edition = dec_str("edition_hex")?;
        let scope_raw = req("scope_kind")?;
        let scope_kind = JitScopeKind::parse(scope_raw).ok_or(JitManifestError::InvalidField {
            field: "scope_kind",
            why: FieldWhy::NotAScope,
        })?;
        let toolchain = dec_32("toolchain")?;
        let reflect_patches = match req("reflect_patches")? {
            "on" => blaze_proc_macro::hook::ComptimePatch::On,
            "off" => blaze_proc_macro::hook::ComptimePatch::Off,
            _ => return Err(JitManifestError::InvalidField { field: "reflect_patches", why: FieldWhy::NotAPatchMode }),
        };
        let pgo_key = dec_32("pgo_key")?;
        let launcher_digest = dec_32("launcher_digest")?;

        Ok(JitBuildManifest {
            blaze,
            checkout,
            store_home,
            blaze_home,
            cargo_home,
            sdk_root,
            cert,
            package,
            bin,
            manifest,
            root,
            edition,
            scope_kind,
            reflect_patches,
            toolchain,
            pgo_key,
            launcher_digest,
        })
    }

    /// Decodes a hex-encoded `JitBuildManifest` (passed by `blaze-launcher` via `--manifest <hex>`).
    pub(crate) fn decode_hex(hex: &str, alloc: Alloc<'a>) -> Result<JitBuildManifest<'a>, JitManifestError> {
        let raw = blaze_hex::decode_in(hex.as_bytes(), alloc)
            .map_err(|why| JitManifestError::InvalidField { field: "manifest", why: FieldWhy::Hex(why) })?;
        Self::decode(raw.as_slice(), alloc)
    }
}

/// Resolves the host `blaze` binary path to its canonical immutable CAS shelf path
/// (`<blaze_home>/bins/<16-hex>/blaze`) whenever an active CAS snapshot matches, or its
/// canonical absolute path otherwise — never relying on a mutable `target/release/blaze` or
/// `current` symlink when an immutable CAS binary is active.
pub(crate) fn resolve_canonical_blaze_path<'a>(
    blaze_exe: &str,
    home_root: crate::store::HomeRoot<'_>,
    alloc: Alloc<'a>,
) -> crate::guarded::Guarded<'a, blaze_own::cap::String> {
    crate::bin_shelf::resolve_canonical_blaze(blaze_exe, home_root, alloc)
}

/// Writes a JIT-on-call executable at `output_path` by resolving `manifest.blaze` to its
/// canonical/immutable CAS binary path (via [`resolve_canonical_blaze_path`]) and patching
/// `launcher_path` via [`clone_and_patch_launcher`].
#[allow(dead_code, reason = "canonical JIT launcher writer pinning immutable CAS blaze path")]
pub(crate) fn write_jit_launcher(
    launcher_path: &str,
    output_path: &str,
    geom: &LauncherGeometry,
    manifest: &JitBuildManifest<'_>,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<ClonePatchOutcome, ClonePatchError> {
    let mut payload = String::new_in(alloc);
    manifest.encode_canonical(&mut payload, alloc);
    clone_and_patch_launcher(launcher_path, output_path, geom, payload.as_bytes(), pid, alloc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jit_manifest_round_trips_and_refuses_corrupt_or_wrong_version() {
        let alloc = blaze_own::testing::heap().alloc();
        let original = JitBuildManifest {
            blaze: String::from_str_in("/opt/blaze/bin/blaze", alloc),
            checkout: String::from_str_in("/Users/dev/my project/hello", alloc),
            store_home: Some(String::from_str_in("/Users/dev", alloc)),
            blaze_home: Some(String::from_str_in("/tmp/isolated-blaze-home", alloc)),
            cargo_home: Some(String::from_str_in("/Users/dev/.cargo", alloc)),
            sdk_root: Some(String::from_str_in("/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk", alloc)),
            cert: [0x11; 32],
            package: String::from_str_in("hello", alloc),
            bin: String::from_str_in("hello", alloc),
            manifest: String::from_str_in("Cargo.toml", alloc),
            root: String::from_str_in("src/main.rs", alloc),
            edition: String::from_str_in("2024", alloc),
            scope_kind: JitScopeKind::Bin,
            reflect_patches: blaze_proc_macro::hook::ComptimePatch::Off,
            toolchain: [0x22; 32],
            pgo_key: [0x33; 32],
            launcher_digest: [0x44; 32],
        };
        let mut encoded = String::new_in(alloc);
        original.encode(&mut encoded);
        assert!(encoded.len() < STUB_SLOT_SIZE - STUB_SLOT_HEADER);

        let decoded = JitBuildManifest::decode(encoded.as_bytes(), alloc).expect("round trip");
        assert_eq!(decoded, original);
        assert!(decoded.home_root() == Some(crate::store::HomeRoot::BlazeHome("/tmp/isolated-blaze-home")));

        // Manifest with only `blaze_home` (no `HOME`) also round-trips and resolves to `BlazeHome`.
        let blaze_home_only = JitBuildManifest {
            blaze: String::from_str_in("/opt/blaze/bin/blaze", alloc),
            checkout: String::from_str_in("/Users/dev/my project/hello", alloc),
            store_home: None,
            blaze_home: Some(String::from_str_in("/tmp/isolated-blaze-home", alloc)),
            cargo_home: None,
            sdk_root: None,
            cert: [0x11; 32],
            package: String::from_str_in("hello", alloc),
            bin: String::from_str_in("hello", alloc),
            manifest: String::from_str_in("Cargo.toml", alloc),
            root: String::from_str_in("src/main.rs", alloc),
            edition: String::from_str_in("2024", alloc),
            scope_kind: JitScopeKind::Bin,
            reflect_patches: blaze_proc_macro::hook::ComptimePatch::Off,
            toolchain: [0x22; 32],
            pgo_key: [0x33; 32],
            launcher_digest: [0x44; 32],
        };
        let mut only_encoded = String::new_in(alloc);
        blaze_home_only.encode(&mut only_encoded);
        let only_decoded = JitBuildManifest::decode(only_encoded.as_bytes(), alloc).expect("blaze_home only");
        assert_eq!(only_decoded, blaze_home_only);
        assert!(only_decoded.home_root() == Some(crate::store::HomeRoot::BlazeHome("/tmp/isolated-blaze-home")));

        // Hex round-trip as passed from blaze-launcher to `blaze jit-exec`.
        let mut hex = String::new_in(alloc);
        blaze_hex::encode_append(encoded.as_bytes(), &mut hex);
        let decoded_hex = JitBuildManifest::decode_hex(hex.as_str(), alloc).expect("hex round trip");
        assert_eq!(decoded_hex, original);

        // Read back through patched stub slot.
        let mut fake = Vec::new_in(alloc);
        fake.resize(STUB_SLOT_SIZE + 8192, 0u8);
        let off = 4096usize;
        fake[off..off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        fake[off + 16..off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert_eq!(find_stub_slot(fake.as_slice()), Ok(off));
        assert_eq!(read_patched_slot(fake.as_slice()), None);
        patch_stub_slot(fake.as_mut_slice(), off, encoded.as_bytes()).expect("patch");
        assert_eq!(read_patched_slot(fake.as_slice()), Some(encoded.as_bytes()));

        // Refusal checks (Rule 3).
        let bad_ver = encoded.as_str().replace(&format!("version={JIT_MANIFEST_VERSION}"), "version=99");
        assert_eq!(JitBuildManifest::decode(bad_ver.as_bytes(), alloc), Err(JitManifestError::BadVersion));
        let bad_mode = encoded.as_str().replace("mode=jit-exec", "mode=run");
        assert_eq!(JitBuildManifest::decode(bad_mode.as_bytes(), alloc), Err(JitManifestError::BadMode));
        let bad_patch_mode = encoded.as_str().replace("reflect_patches=off", "reflect_patches=invalid");
        assert_eq!(
            JitBuildManifest::decode(bad_patch_mode.as_bytes(), alloc),
            Err(JitManifestError::InvalidField { field: "reflect_patches", why: FieldWhy::NotAPatchMode })
        );
    }

    #[test]
    fn launcher_geometry_round_trips_and_rejects_corruption() {
        let geom = LauncherGeometry {
            mtime_ns: 1_700_000_000_123_456_789,
            size: 26_214_400,
            slot_off: 0x0012_4000,
            codesig_off: 0x018f_0000,
            page_hashes_off: 0x018f_0080,
            page_size: 4096,
            launcher_digest: [0x5a; 32],
        };
        assert!(geom.matches(geom.mtime_ns, geom.size));
        assert!(!geom.matches(geom.mtime_ns + 1, geom.size));
        assert!(!geom.matches(geom.mtime_ns, geom.size + 1));
        assert!(geom.supports_fast_resign());

        let encoded = geom.encode();
        assert_eq!(LauncherGeometry::decode(&encoded), Some(geom));

        // Flipping any byte in payload or digest must fail integrity check (Rule 3 / Rule 74).
        for bit_at in [0usize, 8, 24, 48, 80, 96, 127] {
            let mut tampered = encoded;
            tampered[bit_at] ^= 0x01;
            assert_eq!(LauncherGeometry::decode(&tampered), None, "tampered byte at {bit_at} must be rejected");
        }

        // Unaligned or zero-codesig geometry must report fast resign unsupported on macOS.
        let no_sig = LauncherGeometry { codesig_off: 0, page_hashes_off: 0, page_size: 0, ..geom };
        #[cfg(target_os = "macos")]
        assert!(!no_sig.supports_fast_resign());
        #[cfg(not(target_os = "macos"))]
        assert!(no_sig.supports_fast_resign());
    }

    #[test]
    fn encode_and_decode_patched_slot_round_trips() {
        let mut slot = [0u8; STUB_SLOT_SIZE];
        let payload = b"mode=jit-exec\nversion=1\n";
        encode_patched_slot(&mut slot, payload).expect("encode slot");
        assert_eq!(decode_patched_slot(&slot), Some(&payload[..]));

        // Corrupting the magic or marker invalidates decoding.
        let mut bad = slot;
        bad[0] ^= 0xff;
        assert_eq!(decode_patched_slot(&bad), None);
        let mut unpatched = slot;
        unpatched[16..32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert_eq!(decode_patched_slot(&unpatched), None);
    }
}
