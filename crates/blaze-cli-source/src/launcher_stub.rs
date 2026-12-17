//! Shared self-describing `blaze-launcher` binary stub patching, Mach-O ad-hoc re-signing,
//! and `mode=jit-exec` manifest codec (Rule 30: one concept, one home).
//!
//! Used by both:
//! - `test_bins.rs` (`CARGO_BIN_EXE_*` launcher stubs for `blaze test`), and
//! - `engine_export.rs` + `jit_exec.rs` (default JIT-on-call `blaze build` executables).

use core::fmt;

use blaze_hex::Hex;
use blaze_own::Alloc;
use blaze_own::cap::String;
use blaze_tool_rt::guarded::{Guarded, format_into, guard};
use blaze_tool_rt::home::HomeRoot;
use bstd::mem::Frame;

pub use crate::source_io::ReadFileError;
pub use crate::source_io::read_host_file_bytes as read_file_bytes;

/// Stub configuration slot constants shared with `blaze-launcher` (owned by `blaze_launch`).
pub use blaze_launch::{
    STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_SIZE, STUB_SLOT_UNPATCHED,
};

/// Decode directly into the command frame so a manifest only borrows its fields.
fn decode_hex_str<'a>(hex: &str, frame: &'a Frame) -> Result<&'a str, FieldWhy> {
    let raw = frame.alloc_slice_fill_with(hex.len() / 2, |_| 0u8);
    blaze_hex::decode_into(hex.as_bytes(), raw).map_err(FieldWhy::Hex)?;
    core::str::from_utf8(raw).map_err(|_| FieldWhy::NotUtf8)
}

/// Locates the unique unpatched `EMBEDDED_STUB_SLOT` inside `blaze-launcher`'s binary bytes.
pub fn find_stub_slot(bytes: &[u8]) -> Result<usize, &'static str> {
    find_slot_with_tag(bytes, STUB_SLOT_UNPATCHED)
}

/// Decodes a patched `EMBEDDED_STUB_SLOT` directly from a 16 KiB slot buffer.
pub fn decode_patched_slot(slot: &[u8]) -> Option<&[u8]> {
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
pub fn read_patched_slot(bytes: &[u8]) -> Option<&[u8]> {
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
pub fn encode_patched_slot(slot: &mut [u8], payload: &[u8]) -> Result<(), &'static str> {
    if slot.len() != STUB_SLOT_SIZE {
        return Err("slot buffer length must equal STUB_SLOT_SIZE");
    }
    let cap = STUB_SLOT_SIZE - STUB_SLOT_HEADER;
    if payload.len() > cap {
        return Err("stub configuration exceeds 16 KiB embedded slot capacity");
    }
    let len_u32 = u32::try_from(payload.len()).map_err(|_| "stub configuration length exceeds u32")?;
    let payload_end = STUB_SLOT_HEADER.checked_add(payload.len()).ok_or("slot payload length overflow")?;
    slot.get_mut(..16).ok_or("short slot magic")?.copy_from_slice(STUB_SLOT_MAGIC);
    slot.get_mut(16..32).ok_or("short slot tag")?.copy_from_slice(STUB_SLOT_PATCHED);
    slot.get_mut(32..36).ok_or("short slot length")?.copy_from_slice(&len_u32.to_le_bytes());
    slot.get_mut(STUB_SLOT_HEADER..payload_end).ok_or("short slot payload")?.copy_from_slice(payload);
    slot.get_mut(payload_end..).ok_or("short slot padding")?.fill(0);
    Ok(())
}

/// Patches `EMBEDDED_STUB_SLOT` at `slot_offset` with the active tag, LE length, and UTF-8
/// `payload`, zeroing any remaining bytes in the 16 KiB slot.
pub fn patch_stub_slot(bytes: &mut [u8], slot_offset: usize, payload: &[u8]) -> Result<(), &'static str> {
    let end = slot_offset.checked_add(STUB_SLOT_SIZE).ok_or("slot offset overflow")?;
    let slot = bytes.get_mut(slot_offset..end).ok_or("slot slice out of bounds")?;
    encode_patched_slot(slot, payload)
}

pub fn read_le32(bytes: &[u8], off: usize) -> Option<u32> {
    let b = bytes.get(off..off.checked_add(4)?)?;
    Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn read_le64(bytes: &[u8], off: usize) -> Option<u64> {
    let b = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
}

pub fn read_be32(bytes: &[u8], off: usize) -> Option<u32> {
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
pub struct MachoFastResign {
    /// File offset of `LC_CODE_SIGNATURE` (`code_limit`).
    pub codesig_off: u64,
    /// File offset of the SHA-256 code-slot hash table inside `CS_CodeDirectory`.
    pub page_hashes_off: u64,
    /// Code-signing page size in bytes (power of two in `1024..=65536`, typically 4096).
    pub page_size: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<MachoFastResign>() == 24);

/// Inspects a thin 64-bit Mach-O binary's load commands and `LC_CODE_SIGNATURE` superblob.
/// Returns `Ok(Some(layout))` when the binary uses a standard 1-blob ad-hoc SHA-256
/// `CS_CodeDirectory` covering `0..sig_off` (eligible for O(1) 4-page delta re-hashing), or
/// `Ok(None)` when a general full-signature rebuild is needed.
pub fn inspect_macho_fast_resign(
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
    if sig_off < cmds_end {
        return Err("LC_CODE_SIGNATURE overlaps Mach-O load commands");
    }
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
        if code_limit / page + usize::from(code_limit % page != 0) != n_code_slots {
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
pub fn resign_macho_after_patch(
    bytes: &mut blaze_own::cap::Vec<u8>,
    slot_offset: usize,
    slot_len: usize,
) -> Result<(), &'static str> using alloc: Alloc<'_> {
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
            let dst_end = dst_off.checked_add(blaze_export::sign::HASH).ok_or("hash slot overflow")?;
            let dst = bytes
                .get_mut(dst_off..dst_end)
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
    isize::try_from(new_file_len).map_err(|_| "new file size exceeds allocation limit")?;
    let new_linkedit_filesize = new_file_len
        .checked_sub(linkedit_fileoff)
        .ok_or("__LINKEDIT fileoff exceeds file size")?;
    let new_linkedit_vmsize = new_linkedit_filesize.checked_add(ARM64_PAGE - 1)
        .ok_or("__LINKEDIT page rounding overflow")? & !(ARM64_PAGE - 1);
    bytes.get_mut(sig_cmd_off + 12..sig_cmd_off + 16).ok_or("truncated LC_CODE_SIGNATURE size")?
        .copy_from_slice(&new_sig_u32.to_le_bytes());
    bytes.get_mut(linkedit_off + 32..linkedit_off + 40).ok_or("truncated __LINKEDIT vmsize")?
        .copy_from_slice(&new_linkedit_vmsize.to_le_bytes());
    bytes.get_mut(linkedit_off + 48..linkedit_off + 56).ok_or("truncated __LINKEDIT filesize")?
        .copy_from_slice(&new_linkedit_filesize.to_le_bytes());
    bytes.truncate(sig_off);
    if !blaze_export::sign::sign(bytes, "blaze-launcher", text_len, true) {
        return Err("could not append launcher Mach-O signature");
    }
    Ok(())
}

pub fn template_digest(bytes: &[u8]) -> [u8; 32] {
    blaze_ids::ContentId::of("blaze-cli jit launcher binary 1", bytes).0
}

/// Magic header for the fixed 128-byte cached launcher geometry sidecar (`BLZLG001`).
const GEOM_MAGIC: [u8; 8] = *b"BLZLG001";
/// Encoded byte length of [`LauncherGeometry`].
pub const GEOM_BYTES: usize = 128;

/// The digest covers every byte of the unpatched launcher template.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LauncherGeometry {
    pub size: u64,
    pub slot_off: u64,
    pub codesig_off: u64,
    pub page_hashes_off: u64,
    pub page_size: u32,
    pub launcher_digest: [u8; 32],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LauncherGeometry>() == 72);

impl LauncherGeometry {
    /// Serializes this geometry into a fixed 128-byte buffer with a trailing BLAKE3 integrity tag.
    pub fn encode(&self) -> [u8; GEOM_BYTES] {
        let mut buf = [0u8; GEOM_BYTES];
        buf[0..8].copy_from_slice(&GEOM_MAGIC);
        // 8..24 reserved. Ignore the timestamp stored here by older writers.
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
    pub fn decode(bytes: &[u8]) -> Option<LauncherGeometry> {
        if bytes.len() != GEOM_BYTES || bytes.get(0..8) != Some(GEOM_MAGIC.as_slice()) {
            return None;
        }
        let expected = blaze_blake3::hash(bytes.get(0..96)?);
        if bytes.get(96..128) != Some(expected.as_slice()) {
            return None;
        }
        let size = u64::from_le_bytes(bytes.get(24..32)?.try_into().ok()?);
        let slot_off = u64::from_le_bytes(bytes.get(32..40)?.try_into().ok()?);
        let codesig_off = u64::from_le_bytes(bytes.get(40..48)?.try_into().ok()?);
        let page_hashes_off = u64::from_le_bytes(bytes.get(48..56)?.try_into().ok()?);
        let page_size = u32::from_le_bytes(bytes.get(56..60)?.try_into().ok()?);
        let reserved = u32::from_le_bytes(bytes.get(60..64)?.try_into().ok()?);
        if reserved != 0 {
            return None;
        }
        let slot_end = slot_off.checked_add(bstd::int::Cast::<usize, u64>::widen(STUB_SLOT_SIZE))?;
        if slot_end > size {
            return None;
        }
        let mut launcher_digest = [0u8; 32];
        launcher_digest.copy_from_slice(bytes.get(64..96)?);
        Some(LauncherGeometry {
            size,
            slot_off,
            codesig_off,
            page_hashes_off,
            page_size,
            launcher_digest,
        })
    }

    pub fn matches(&self, digest: &[u8; 32], bytes: &[u8]) -> bool {
        if self.launcher_digest != *digest || u64::try_from(bytes.len()) != Ok(self.size) {
            return false;
        }
        let Ok(off) = usize::try_from(self.slot_off) else { return false };
        let Some(end) = off.checked_add(STUB_SLOT_SIZE) else { return false };
        let Some(slot) = bytes.get(off..end) else { return false };
        slot[..32] == blaze_launch::STUB_SLOT_UNPATCHED_HEADER && slot[32..36] == [0; 4]
    }

    /// Returns `true` when this geometry supports O(1) in-place 4-page Mach-O SHA-256 delta
    /// re-hashing on macOS (always `true` on non-macOS where Mach-O code signing does not apply).
    #[inline]
    pub fn supports_fast_resign(&self) -> bool {
        #[cfg(target_os = "macos")]
        {
            self.page_hashes_off != 0
                && self.codesig_off >= self.slot_off.saturating_add(bstd::int::Cast::<usize, u64>::widen(STUB_SLOT_SIZE))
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

#[cfg(unix)]
fn pread_exact(fd: blaze_sys::Fd, mut dst: &mut [u8], mut at: u64) -> Result<(), blaze_sys::Errno> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::pread;

    while !dst.is_empty() {
        match pread(fd, dst, at) {
            Ok(0) => return Err(Errno::Io),
            Ok(n) => {
                at = at.checked_add(u64::try_from(n).map_err(|_| Errno::Io)?).ok_or(Errno::Io)?;
                dst = dst.get_mut(n..).ok_or(Errno::Io)?;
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
                at = at.checked_add(u64::try_from(n).map_err(|_| Errno::Io)?).ok_or(Errno::Io)?;
                src = src.get(n..).ok_or(Errno::Io)?;
            }
            Err(Errno::Intr) => continue,
            Err(errno) => return Err(errno),
        }
    }
    Ok(())
}

/// The exact image after patching and signing. Both reuse and staged publication
/// must match this image, even when the template path changes after prefetch.
pub struct ExpectedLauncher<'a> {
    bytes: &'a [u8],
    digest: [u8; 32],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ExpectedLauncher<'_>>() == 48);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputProbe {
    MissingOrResized,
    NotExecutable,
    Different,
    Identical,
}

impl<'a> ExpectedLauncher<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, digest: blaze_blake3::hash(bytes) }
    }

    #[cfg(unix)]
    fn probe_fd(&self, fd: blaze_sys::Fd) -> Result<OutputProbe, blaze_sys::Errno> {
        use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};

        let st = stat_fd(fd)?;
        if st.st_mode & S_IFMT != S_IFREG || usize::try_from(st.st_size) != Ok(self.bytes.len()) {
            return Ok(OutputProbe::MissingOrResized);
        }
        // The owner cannot use group/other execute bits. For a foreign file,
        // require both possible classes without guessing supplementary groups.
        let required = if st.st_uid == blaze_sys::posix::thread::geteuid() { 0o100 } else { 0o011 };
        if st.st_mode & required != required {
            return Ok(OutputProbe::NotExecutable);
        }
        let mut hasher = blaze_blake3::Hasher::new();
        let mut scratch = [0u8; 64 * 1024];
        let mut at = 0u64;
        for chunk in self.bytes.chunks(scratch.len()) {
            let buf = &mut scratch[..chunk.len()];
            pread_exact(fd, buf, at)?;
            hasher.update(buf);
            at = at.checked_add(u64::try_from(chunk.len()).map_err(|_| blaze_sys::Errno::Io)?)
                .ok_or(blaze_sys::Errno::Io)?;
        }
        if hasher.finalize() == self.digest {
            Ok(OutputProbe::Identical)
        } else {
            Ok(OutputProbe::Different)
        }
    }

    /// Only a digest miss needs the old slot, for diagnostics.
    #[cfg(unix)]
    pub fn probe(
        &self,
        path: &str,
        slot_off: u64,
        old_slot: &mut [u8; STUB_SLOT_SIZE],
    ) -> Result<OutputProbe, ReadFileError> {
        use blaze_sys::posix::io::{CWD, OpenFlags, openat};

        let flags = OpenFlags::READ.with(OpenFlags::NONBLOCK).with(OpenFlags::CLOSE_ON_EXEC);
        let fd = match with_cstr_path(path, |p| openat(CWD, p, flags, 0))? {
            Ok(fd) => fd,
            Err(blaze_sys::Errno::NoEnt) => return Ok(OutputProbe::MissingOrResized),
            Err(errno) => return Err(ReadFileError::Os(errno)),
        };
        let probe = self.probe_fd(fd.fd()).map_err(ReadFileError::Os)?;
        if probe == OutputProbe::Different {
            pread_exact(fd.fd(), old_slot, slot_off).map_err(ReadFileError::Os)?;
        }
        Ok(probe)
    }

    #[cfg(not(unix))]
    pub fn probe(
        &self,
        path: &str,
        slot_off: u64,
        old_slot: &mut [u8; STUB_SLOT_SIZE],
    ) -> Result<OutputProbe, ReadFileError> {
        let bytes = match std::fs::read(path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(OutputProbe::MissingOrResized),
            Err(_) => return Err(ReadFileError::Os(blaze_sys::Errno::Io)),
        };
        if bytes.len() != self.bytes.len() {
            return Ok(OutputProbe::MissingOrResized);
        }
        if blaze_blake3::hash(&bytes) == self.digest {
            return Ok(OutputProbe::Identical);
        }
        let off = usize::try_from(slot_off).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Inval))?;
        let slot = bytes.get(off..off.saturating_add(STUB_SLOT_SIZE)).ok_or(ReadFileError::Os(blaze_sys::Errno::Inval))?;
        old_slot.copy_from_slice(slot);
        Ok(OutputProbe::Different)
    }
}

/// Reads a cached 128-byte [`LauncherGeometry`] sidecar file if present and valid.
#[cfg(unix)]
pub fn read_geometry_sidecar(sidecar_path: &str) -> Option<LauncherGeometry> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};

    let flags = OpenFlags::READ.with(OpenFlags::NONBLOCK).with(OpenFlags::CLOSE_ON_EXEC);
    let fd = with_cstr_path(sidecar_path, |p| openat(CWD, p, flags, 0))
        .ok()?
        .ok()?;
    let st = blaze_sys::posix::proc::stat_fd(fd.fd()).ok()?;
    if usize::try_from(st.st_size) != Ok(GEOM_BYTES) {
        return None;
    }
    let mut buf = [0u8; GEOM_BYTES];
    pread_exact(fd.fd(), &mut buf, 0).ok()?;
    LauncherGeometry::decode(&buf)
}

#[cfg(not(unix))]
pub fn read_geometry_sidecar(sidecar_path: &str) -> Option<LauncherGeometry> {
    let bytes = std::fs::read(sidecar_path).ok()?;
    LauncherGeometry::decode(&bytes)
}

fn sidecar_temp<'a>(sidecar_path: &str, pid: u32) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut tmp = guard(String::with_capacity(sidecar_path.len().saturating_add(24)), alloc);
    format_into(&mut tmp.0, format_args!("{sidecar_path}.tmp.{pid}"));
    tmp
}

#[derive(Clone, Copy)]
enum Ignore {
    CleanupAfterFailure,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        "launcher-temp-cleanup: keep the staging failure when removing the failed temporary file also fails"
    }
}

#[cfg(unix)]
fn remove_staged(path: &str) -> Result<(), ReadFileError> {
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::{Unlink, unlink_at};
    match with_cstr_path(path, |p| unlink_at(CWD, p, Unlink::File))? {
        Ok(()) | Err(blaze_sys::Errno::NoEnt) => Ok(()),
        Err(errno) => Err(ReadFileError::Os(errno)),
    }
}

#[cfg(unix)]
fn cleanup(path: &str) {
    if let Err(error) = remove_staged(path) {
        bstd::error::ignored(error, Ignore::CleanupAfterFailure);
    }
}

/// Atomically writes a 128-byte [`LauncherGeometry`] sidecar via sibling temp + `rename_at`.
#[cfg(unix)]
pub fn write_geometry_sidecar(
    sidecar_path: &str,
    geom: &LauncherGeometry,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<(), ReadFileError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::rename_at;

    let path = with alloc = alloc { sidecar_temp(sidecar_path, pid) };
    let tmp = &path.0;
    remove_staged(tmp.as_str())?;
    let flags = OpenFlags::WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::EXCLUSIVE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let fd = with_cstr_path(tmp.as_str(), |p| openat(CWD, p, flags, 0o644))?.map_err(ReadFileError::Os)?;
    let encoded = geom.encode();
    if let Err(errno) = pwrite_all(fd.fd(), &encoded, 0) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(ReadFileError::Os(errno));
    }
    drop(fd);
    match with_cstr_path(tmp.as_str(), |from| {
        with_cstr_path(sidecar_path, |to| rename_at(CWD, from, CWD, to))
    }) {
        Ok(Ok(Ok(()))) => Ok(()),
        Ok(Ok(Err(errno))) => {
            cleanup(tmp.as_str());
            Err(ReadFileError::Os(errno))
        }
        Ok(Err(err)) | Err(err) => {
            cleanup(tmp.as_str());
            Err(err)
        }
    }
}

#[cfg(not(unix))]
pub fn write_geometry_sidecar(
    sidecar_path: &str,
    geom: &LauncherGeometry,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<(), ReadFileError> {
    if sidecar_path.is_empty() || sidecar_path.as_bytes().contains(&0) {
        return Err(ReadFileError::InvalidPath);
    }
    let path = with alloc = alloc { sidecar_temp(sidecar_path, pid) };
    let tmp = &path.0;
    let encoded = geom.encode();
    std::fs::write(tmp.as_str(), encoded).map_err(|_| ReadFileError::Os(blaze_sys::Errno::Io))?;
    if std::fs::rename(tmp.as_str(), sidecar_path).is_err() {
        if let Err(error) = std::fs::remove_file(tmp.as_str()) {
            bstd::error::ignored(error, Ignore::CleanupAfterFailure);
        }
        return Err(ReadFileError::Os(blaze_sys::Errno::Io));
    }
    Ok(())
}

/// Outcome of [`clone_and_patch_launcher`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClonePatchOutcome {
    /// Zero-copy APFS `clonefile` (macOS) / `FICLONE` (Linux) + 16 KiB slot `pwrite` + 128 B
    /// Mach-O CodeDirectory SHA-256 delta `pwrite`.
    ClonedFast,
    /// Non-APFS / cross-volume (`EXDEV`/`ENOTSUP`) copy fallback + 16 KiB slot `pwrite` + 128 B
    /// Mach-O delta `pwrite`.
    CopiedFast,
    /// The signature changes the layout or the platform lacks clone support.
    NeedsFullWrite,
}

/// Why [`clone_and_patch_launcher`] failed (Rule 3 & Rule 19: names exact step and cause).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClonePatchError {
    InvalidPath,
    Slot(&'static str),
    Clone(blaze_sys::Errno),
    Copy(blaze_sys::Errno),
    Open(blaze_sys::Errno),
    WriteSlot(blaze_sys::Errno),
    Verify(blaze_sys::Errno),
    ImageMismatch,
    WriteHashes(blaze_sys::Errno),
    Chmod(blaze_sys::Errno),
    Rename(blaze_sys::Errno),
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
            ClonePatchError::Verify(e) => write!(f, "verifying staged launcher failed: {e}"),
            ClonePatchError::ImageMismatch => f.write_str("staged launcher differs from the signed image"),
            ClonePatchError::WriteHashes(e) => write!(f, "pwrite of Mach-O CodeDirectory SHA-256 delta hashes failed: {e}"),
            ClonePatchError::Chmod(e) => write!(f, "fchmod 0755 on staged launcher binary failed: {e}"),
            ClonePatchError::Rename(e) => write!(f, "atomic rename of staged launcher binary failed: {e}"),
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
                let mut slice = buf.get(..n).ok_or(ClonePatchError::Copy(Errno::Io))?;
                while !slice.is_empty() {
                    match write(dst.fd(), slice) {
                        Ok(0) => return Err(ClonePatchError::Copy(Errno::Io)),
                        Ok(w) => slice = slice.get(w..).ok_or(ClonePatchError::Copy(Errno::Io))?,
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

/// Copy the affected CodeDirectory hashes from the already signed snapshot.
#[cfg(target_os = "macos")]
fn write_macho_delta(
    fd: blaze_sys::Fd,
    geom: &LauncherGeometry,
    expected: &ExpectedLauncher<'_>,
) -> Result<(), ClonePatchError> {
    let page = u64::from(geom.page_size);
    if !page.is_power_of_two() || !(1024..=65536).contains(&page) {
        return Err(ClonePatchError::Slot("invalid Mach-O hash page size"));
    }
    let end = geom.slot_off.checked_add(bstd::int::Cast::<usize, u64>::widen(STUB_SLOT_SIZE))
        .ok_or(ClonePatchError::Slot("slot end overflow"))?;
    let hash_offset = |index: u64| {
        index.checked_mul(bstd::int::Cast::<usize, u64>::widen(blaze_export::sign::HASH))
            .and_then(|delta| geom.page_hashes_off.checked_add(delta))
            .and_then(|off| usize::try_from(off).ok())
            .ok_or(ClonePatchError::Slot("hash table offset overflow"))
    };
    let from = hash_offset(geom.slot_off / page)?;
    let to = hash_offset((end - 1) / page + 1)?;
    let hashes = expected.bytes.get(from..to).ok_or(ClonePatchError::Slot("hash table out of bounds"))?;
    let offset = u64::try_from(from).map_err(|_| ClonePatchError::Slot("hash offset exceeds u64"))?;
    pwrite_all(fd, hashes, offset).map_err(ClonePatchError::WriteHashes)
}

#[cfg(any(target_os = "linux", test))]
const fn ficlone_errno_falls_back_to_copy(errno: blaze_sys::Errno) -> bool {
    use blaze_sys::Errno;
    matches!(errno, Errno::XDev | Errno::OpNotSupp | Errno::Inval | Errno::NoTty)
}

/// Clone and patch a launcher before publishing it atomically.
/// 1. Clones `launcher_path` beside `output_path` using macOS `clonefile` or Linux `FICLONE`.
///    Streams a copy when cloning is unavailable, including `ENOTTY` for an unsupported
///    Linux ioctl. Other errors propagate.
/// 2. Opens the clone `O_RDWR`, `pwrite`s ONLY the 16 KiB `EMBEDDED_STUB_SLOT` at `geom.slot_off`,
///    and applies the 4-page Mach-O `CS_CodeDirectory` SHA-256 delta re-hash (`128 B` `pwrite`
///    into `__LINKEDIT`).
/// 3. Sets mode `0o755`, verifies the full staged digest and mode, then publishes via `rename_at`.
#[cfg(unix)]
pub fn clone_and_patch_launcher(
    launcher_path: &str,
    output_path: &str,
    geom: &LauncherGeometry,
    expected: &ExpectedLauncher<'_>,
    pid: u32,
    alloc: Alloc<'_>,
) -> Result<ClonePatchOutcome, ClonePatchError> {
    use blaze_sys::Errno;
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::{change_mode, rename_at};

    if !geom.supports_fast_resign() {
        return Ok(ClonePatchOutcome::NeedsFullWrite);
    }

    let off = usize::try_from(geom.slot_off).map_err(|_| ClonePatchError::Slot("slot offset overflow"))?;
    let slot = expected.bytes.get(off..off.saturating_add(STUB_SLOT_SIZE))
        .ok_or(ClonePatchError::Slot("slot out of bounds"))?;

    let path = with alloc = alloc {
        let mut path = guard(String::with_capacity(output_path.len().saturating_add(32)), alloc);
        match output_path.rsplit_once('/') {
            Some((dir, file)) => format_into(&mut path.0, format_args!("{dir}/.{file}.blaze-jit-{pid}.tmp")),
            None => format_into(&mut path.0, format_args!(".{output_path}.blaze-jit-{pid}.tmp")),
        }
        path
    };
    let tmp = &path.0;

    // Clear any stale temp file from a crashed prior run (ignore only ENOENT).
    let clear_staged = || remove_staged(tmp.as_str()).map_err(|error| match error {
        ReadFileError::InvalidPath => ClonePatchError::InvalidPath,
        ReadFileError::Os(errno) => ClonePatchError::Clone(errno),
    });
    clear_staged()?;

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
                Err(errno) if ficlone_errno_falls_back_to_copy(errno) => {
                    drop(dst);
                    drop(src);
                    clear_staged()?;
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

    if let Err(errno) = pwrite_all(fd.fd(), slot, geom.slot_off) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(ClonePatchError::WriteSlot(errno));
    }

    #[cfg(target_os = "macos")]
    if let Err(err) = write_macho_delta(fd.fd(), geom, expected) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(err);
    }

    if let Err(errno) = change_mode(fd.fd(), 0o755) {
        drop(fd);
        cleanup(tmp.as_str());
        return Err(ClonePatchError::Chmod(errno));
    }
    let verified = expected.probe_fd(fd.fd());
    drop(fd);
    match verified {
        Ok(OutputProbe::Identical) => {}
        Ok(OutputProbe::MissingOrResized | OutputProbe::NotExecutable | OutputProbe::Different) => {
            cleanup(tmp.as_str());
            return Err(ClonePatchError::ImageMismatch);
        }
        Err(errno) => {
            cleanup(tmp.as_str());
            return Err(ClonePatchError::Verify(errno));
        }
    }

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

/// Publish the already patched image through the portable executable writer.
#[cfg(not(unix))]
pub fn clone_and_patch_launcher(
    _launcher_path: &str,
    _output_path: &str,
    _geom: &LauncherGeometry,
    _expected: &ExpectedLauncher<'_>,
    _pid: u32,
    _alloc: Alloc<'_>,
) -> Result<ClonePatchOutcome, ClonePatchError> {
    Ok(ClonePatchOutcome::NeedsFullWrite)
}

/// Which `CheckScope` variant produced the pinned engine answer embedded in a JIT executable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitScopeKind {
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
pub const JIT_MANIFEST_VERSION: u32 = 2;

/// Sans-IO self-describing boot manifest embedded inside `blaze-launcher`'s `EMBEDDED_STUB_SLOT`
/// for default JIT-on-call `blaze build` executables.
///
/// Covers every input needed to boot the exact checked program directly from the CAS store with
/// zero workspace re-check and zero ambient environment assumptions (Rules 14, 21, 75).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct JitBuildManifest<'a> {
    pub blaze: &'a str,
    pub checkout: &'a str,
    /// User `$HOME` (optional when only `$BLAZE_HOME` is set).
    pub store_home: Option<&'a str>,
    /// Explicit `$BLAZE_HOME` override when set at build time (takes precedence over `store_home`).
    pub blaze_home: Option<&'a str>,
    pub cargo_home: Option<&'a str>,
    pub sdk_root: Option<&'a str>,
    pub cert: [u8; 32],
    pub package: &'a str,
    pub bin: &'a str,
    pub manifest: &'a str,
    pub root: &'a str,
    pub edition: &'a str,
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
pub enum JitManifestError {
    NotUtf8,
    BadMode,
    BadVersion,
    MissingField(&'static str),
    InvalidField { field: &'static str, why: FieldWhy },
}

/// Why one field of a `JitBuildManifest` does not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FieldWhy {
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
    pub fn encode<'b>(&self) -> Guarded<'b, String> using alloc: Alloc<'b> {
        let mut text = guard(String::new(), alloc);
        let out = &mut text.0;
        format_into(out, format_args!(
            "mode=jit-exec\nversion={JIT_MANIFEST_VERSION}\nblaze_hex={}\ncheckout_hex={}\n",
            Hex(self.blaze.as_bytes()), Hex(self.checkout.as_bytes()),
        ));
        for (key, value) in [
            ("store_home_hex", self.store_home),
            ("blaze_home_hex", self.blaze_home),
            ("cargo_home_hex", self.cargo_home),
            ("sdk_root_hex", self.sdk_root),
        ] {
            if let Some(path) = value {
                format_into(out, format_args!("{key}={}\n", Hex(path.as_bytes())));
            }
        }
        let patch_mode = match self.reflect_patches {
            blaze_proc_macro::hook::ComptimePatch::On => "on",
            blaze_proc_macro::hook::ComptimePatch::Off => "off",
        };
        format_into(out, format_args!(
            "cert={}\npackage_hex={}\nbin_hex={}\nmanifest_hex={}\nroot_hex={}\nedition_hex={}\n\
             scope_kind={}\nreflect_patches={patch_mode}\ntoolchain={}\npgo_key={}\nlauncher_digest={}\n",
            Hex(&self.cert), Hex(self.package.as_bytes()), Hex(self.bin.as_bytes()),
            Hex(self.manifest.as_bytes()), Hex(self.root.as_bytes()), Hex(self.edition.as_bytes()),
            self.scope_kind.as_str(), Hex(&self.toolchain), Hex(&self.pgo_key), Hex(&self.launcher_digest),
        ));
        text
    }

    /// The explicit home override takes precedence over the user home.
    pub fn home_root(&self) -> Option<HomeRoot<'a>> {
        HomeRoot::resolve(self.blaze_home, self.store_home)
    }

    /// Parses and strictly validates a `JitBuildManifest` from raw UTF-8 manifest bytes.
    pub fn decode(bytes: &[u8], frame: &'a Frame) -> Result<JitBuildManifest<'a>, JitManifestError> {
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
        let dec_str = |field: &'static str| -> Result<&'a str, JitManifestError> {
            let raw = req(field)?;
            decode_hex_str(raw, frame).map_err(|why| JitManifestError::InvalidField { field, why })
        };
        let dec_32 = |field: &'static str| -> Result<[u8; 32], JitManifestError> {
            let raw = req(field)?;
            blaze_hex::decode_array::<32>(raw.as_bytes()).map_err(|why| JitManifestError::InvalidField { field, why: FieldWhy::Hex(why) })
        };

        let blaze = dec_str("blaze_hex")?;
        let checkout = dec_str("checkout_hex")?;
        let store_home = match line("store_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, frame).map_err(|why| JitManifestError::InvalidField { field: "store_home_hex", why })?),
            None => None,
        };
        let blaze_home = match line("blaze_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, frame).map_err(|why| JitManifestError::InvalidField { field: "blaze_home_hex", why })?),
            None => None,
        };
        if store_home.is_none() && blaze_home.is_none() {
            return Err(JitManifestError::MissingField("store_home_hex"));
        }
        let cargo_home = match line("cargo_home_hex") {
            Some(raw) => Some(decode_hex_str(raw, frame).map_err(|why| JitManifestError::InvalidField { field: "cargo_home_hex", why })?),
            None => None,
        };
        let sdk_root = match line("sdk_root_hex") {
            Some(raw) => Some(decode_hex_str(raw, frame).map_err(|why| JitManifestError::InvalidField { field: "sdk_root_hex", why })?),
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
    pub fn decode_hex(hex: &str, frame: &'a Frame) -> Result<JitBuildManifest<'a>, JitManifestError> {
        let raw = frame.alloc_slice_fill_with(hex.len() / 2, |_| 0u8);
        blaze_hex::decode_into(hex.as_bytes(), raw)
            .map_err(|why| JitManifestError::InvalidField { field: "manifest", why: FieldWhy::Hex(why) })?;
        Self::decode(raw, frame)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FieldWhy, Frame, Hex, HomeRoot, JIT_MANIFEST_VERSION, JitBuildManifest, JitManifestError,
        JitScopeKind, LauncherGeometry, STUB_SLOT_HEADER, STUB_SLOT_MAGIC, STUB_SLOT_SIZE,
        STUB_SLOT_UNPATCHED, decode_patched_slot, encode_patched_slot, ficlone_errno_falls_back_to_copy,
        find_stub_slot, patch_stub_slot, read_patched_slot,
    };
    #[cfg(unix)]
    use super::{ExpectedLauncher, OutputProbe, template_digest};

    #[test]
    fn ficlone_copies_only_when_cloning_is_unavailable() {
        use blaze_sys::Errno;

        for errno in [Errno::NoTty, Errno::XDev, Errno::OpNotSupp, Errno::Inval] {
            assert!(ficlone_errno_falls_back_to_copy(errno), "{errno}");
        }
        for errno in [Errno::NoSpc, Errno::Acces, Errno::Io] {
            assert!(!ficlone_errno_falls_back_to_copy(errno), "{errno}");
        }
    }

    #[test]
    fn jit_manifest_round_trips_and_refuses_corrupt_or_wrong_version() -> Result<(), std::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other)
            .map_err(|err| std::format!("frame: {err:?}"))?;
        let original = JitBuildManifest {
            blaze: "/opt/blaze/bin/blaze",
            checkout: "/Users/dev/my project/hello",
            store_home: Some("/Users/dev"),
            blaze_home: Some("/tmp/isolated-blaze-home"),
            cargo_home: Some("/Users/dev/.cargo"),
            sdk_root: Some("/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"),
            cert: [0x11; 32],
            package: "hello",
            bin: "hello",
            manifest: "Cargo.toml",
            root: "src/main.rs",
            edition: "2024",
            scope_kind: JitScopeKind::Bin,
            reflect_patches: blaze_proc_macro::hook::ComptimePatch::Off,
            toolchain: [0x22; 32],
            pgo_key: [0x33; 32],
            launcher_digest: [0x44; 32],
        };
        let payload = with alloc = alloc { original.encode() };
        let encoded = &payload.0;
        assert!(encoded.len() < STUB_SLOT_SIZE - STUB_SLOT_HEADER);
        assert!(encoded.as_str().contains("\npackage_hex=68656c6c6f\nbin_hex=68656c6c6f\n"));

        let decoded = JitBuildManifest::decode(encoded.as_bytes(), &frame)
            .map_err(|err| err.to_string())?;
        assert_eq!(decoded, original);
        assert!(decoded.home_root() == Some(HomeRoot::BlazeHome("/tmp/isolated-blaze-home")));

        // Manifest with only `blaze_home` (no `HOME`) also round-trips and resolves to `BlazeHome`.
        let blaze_home_only = JitBuildManifest {
            store_home: None,
            cargo_home: None,
            sdk_root: None,
            ..original.clone()
        };
        let only_encoded = with alloc = alloc { blaze_home_only.encode() };
        let only_decoded = JitBuildManifest::decode(only_encoded.0.as_bytes(), &frame)
            .map_err(|err| err.to_string())?;
        assert_eq!(only_decoded, blaze_home_only);
        assert!(only_decoded.home_root() == Some(HomeRoot::BlazeHome("/tmp/isolated-blaze-home")));

        // Hex round-trip as passed from blaze-launcher to `blaze jit-exec`.
        let hex = blaze_tool_rt::guarded::format_scratch(alloc, format_args!("{}", Hex(encoded.as_bytes())));
        let decoded_hex = JitBuildManifest::decode_hex(hex.0.as_str(), &frame)
            .map_err(|err| err.to_string())?;
        assert_eq!(decoded_hex, original);

        // Read back through patched stub slot.
        let mut fake = [0u8; STUB_SLOT_SIZE + 8192];
        let off = 4096usize;
        fake[off..off + 16].copy_from_slice(STUB_SLOT_MAGIC);
        fake[off + 16..off + 32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert_eq!(find_stub_slot(fake.as_slice()), Ok(off));
        assert_eq!(read_patched_slot(fake.as_slice()), None);
        patch_stub_slot(fake.as_mut_slice(), off, encoded.as_bytes())?;
        assert_eq!(read_patched_slot(fake.as_slice()), Some(encoded.as_bytes()));

        // Refusal checks (Rule 3).
        let bad_ver = encoded.as_str().replace(&format!("version={JIT_MANIFEST_VERSION}"), "version=99");
        assert_eq!(JitBuildManifest::decode(bad_ver.as_bytes(), &frame), Err(JitManifestError::BadVersion));
        let bad_mode = encoded.as_str().replace("mode=jit-exec", "mode=run");
        assert_eq!(JitBuildManifest::decode(bad_mode.as_bytes(), &frame), Err(JitManifestError::BadMode));
        let bad_package = encoded.as_str().replace("package_hex=68656c6c6f", "package_hex=ff");
        assert_eq!(
            JitBuildManifest::decode(bad_package.as_bytes(), &frame),
            Err(JitManifestError::InvalidField { field: "package_hex", why: FieldWhy::NotUtf8 })
        );
        let bad_patch_mode = encoded.as_str().replace("reflect_patches=off", "reflect_patches=invalid");
        assert_eq!(
            JitBuildManifest::decode(bad_patch_mode.as_bytes(), &frame),
            Err(JitManifestError::InvalidField { field: "reflect_patches", why: FieldWhy::NotAPatchMode })
        );
        Ok(())
    }

    #[test]
    fn launcher_geometry_round_trips_and_rejects_corruption() {
        let geom = LauncherGeometry {
            size: 26_214_400,
            slot_off: 0x0012_4000,
            codesig_off: 0x018f_0000,
            page_hashes_off: 0x018f_0080,
            page_size: 4096,
            launcher_digest: [0x5a; 32],
        };
        let mut image = [0u8; STUB_SLOT_SIZE + 1];
        image[..16].copy_from_slice(STUB_SLOT_MAGIC);
        image[16..32].copy_from_slice(STUB_SLOT_UNPATCHED);
        let cached = LauncherGeometry { slot_off: 0, size: bstd::int::Cast::<usize, u64>::widen(image.len()), ..geom };
        assert!(cached.matches(&geom.launcher_digest, &image));
        assert!(!cached.matches(&[0x5b; 32], &image));
        assert!(!cached.matches(&geom.launcher_digest, &image[..STUB_SLOT_SIZE]));
        let shifted = LauncherGeometry { slot_off: 1, ..cached };
        assert!(!shifted.matches(&geom.launcher_digest, &image));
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

    #[cfg(unix)]
    #[test]
    fn same_size_and_mtime_do_not_mask_edits_outside_the_slot() -> std::io::Result<()> {
        use std::fs::{File, Permissions};
        use std::os::unix::fs::{FileExt, PermissionsExt};

        let path = std::env::temp_dir().join(std::format!("blaze-jit-reuse-{}", std::process::id()));
        let file = File::options().write(true).create_new(true).open(&path)?;
        let mut image = [0u8; 64 * 1024 + 1];
        image[..32].copy_from_slice(&blaze_launch::STUB_SLOT_UNPATCHED_HEADER);
        file.write_all_at(&image, 0)?;
        file.set_permissions(Permissions::from_mode(0o755))?;
        let modified = file.metadata()?.modified()?;
        let expected = ExpectedLauncher::new(&image);
        let geom = LauncherGeometry {
            size: bstd::int::Cast::<usize, u64>::widen(image.len()),
            slot_off: 0,
            codesig_off: 0,
            page_hashes_off: 0,
            page_size: 0,
            launcher_digest: template_digest(&image),
        };
        let cached = LauncherGeometry::decode(&geom.encode())
            .ok_or_else(|| std::io::Error::other("invalid cached geometry"))?;
        assert!(cached.matches(&template_digest(&image), &image));
        let path_str = path.to_str().ok_or_else(|| std::io::Error::other("non-UTF-8 temp path"))?;
        let mut slot = [0u8; STUB_SLOT_SIZE];
        assert_eq!(expected.probe(path_str, 0, &mut slot), Ok(OutputProbe::Identical));
        file.write_all_at(&[1], bstd::int::Cast::<usize, u64>::widen(image.len() - 1))?;
        file.set_modified(modified)?;
        assert_eq!(file.metadata()?.modified()?, modified);
        let edited = std::fs::read(&path)?;
        assert_eq!(edited.len(), image.len());
        assert!(!cached.matches(&template_digest(&edited), &edited));
        assert_eq!(expected.probe(path_str, 0, &mut slot), Ok(OutputProbe::Different));
        assert_eq!(&slot[..], &image[..STUB_SLOT_SIZE]);
        std::fs::remove_file(path)?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn identical_bytes_require_execute_permission() -> std::io::Result<()> {
        use std::os::unix::fs::{FileExt, PermissionsExt};

        let path = std::env::temp_dir().join(std::format!("blaze-jit-mode-{}", std::process::id()));
        let file = std::fs::File::options().write(true).create_new(true).open(&path)?;
        let image = [0u8; STUB_SLOT_SIZE];
        file.write_all_at(&image, 0)?;
        let expected = ExpectedLauncher::new(&image);
        let mut slot = [0u8; STUB_SLOT_SIZE];
        let path_str = path.to_str().ok_or_else(|| std::io::Error::other("non-UTF-8 temp path"))?;
        file.set_permissions(std::fs::Permissions::from_mode(0o644))?;
        assert_eq!(expected.probe(path_str, 0, &mut slot), Ok(OutputProbe::NotExecutable));
        file.set_permissions(std::fs::Permissions::from_mode(0o655))?;
        assert_eq!(expected.probe(path_str, 0, &mut slot), Ok(OutputProbe::NotExecutable));
        file.set_permissions(std::fs::Permissions::from_mode(0o755))?;
        assert_eq!(expected.probe(path_str, 0, &mut slot), Ok(OutputProbe::Identical));
        std::fs::remove_file(path)?;
        Ok(())
    }

    #[test]
    fn encode_and_decode_patched_slot_round_trips() -> Result<(), &'static str> {
        let mut slot = [0u8; STUB_SLOT_SIZE];
        let payload = b"mode=jit-exec\nversion=1\n";
        encode_patched_slot(&mut slot, payload)?;
        assert_eq!(decode_patched_slot(&slot), Some(&payload[..]));

        // Corrupting the magic or marker invalidates decoding.
        let mut bad = slot;
        bad[0] ^= 0xff;
        assert_eq!(decode_patched_slot(&bad), None);
        let mut unpatched = slot;
        unpatched[16..32].copy_from_slice(STUB_SLOT_UNPATCHED);
        assert_eq!(decode_patched_slot(&unpatched), None);
        Ok(())
    }
}
