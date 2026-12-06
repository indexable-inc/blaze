//! Pure `#![no_std]` Windows contract validators, error mappings, and binary record parsers.
//!
//! Compiled on every host target (macOS, Linux, Windows) so path-confinement invariants,
//! Win32-to-`Errno` conversions, `FILETIME`/QPC clock arithmetic, `ReadDirectoryChangesW`
//! (`FILE_NOTIFY_INFORMATION`) record decoding, UTF-16-to-UTF-8 buffer encoding, PE32/PE32+
//! CodeView `RSDS` / header identity parsing, and WHPX guest-RAM bounds checks are unit-tested
//! on every host (Rule 14, Rule 25, Rule 73).

use crate::fs_watch::{WatchEvent, WatchEventKind, WatchToken};
use crate::{CoreTicks, Errno, Timespec};

/// 4 KiB page size used for WHPX guest-physical address and host RAM alignment.
pub const WHPX_PAGE_SIZE: u64 = 4096;

/// Seconds between the Windows `FILETIME` epoch (1601-01-01T00:00:00Z) and the Unix epoch
/// (1970-01-01T00:00:00Z).
pub const WINDOWS_TO_UNIX_EPOCH_SECS: u64 = 11_644_473_600;

/// Number of 100-nanosecond `FILETIME` ticks per second.
pub const FILETIME_TICKS_PER_SEC: u64 = 10_000_000;

/// Why [`validate_beneath_relative_utf16`] refused a relative path before calling `NtCreateFile`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BeneathPathError {
    /// Empty relative path.
    Empty,
    /// Path exceeds `UNICODE_STRING`'s maximum UTF-16 unit length (`u16::MAX / 2`).
    TooLong,
    /// Path contains an embedded NUL (`0x0000`).
    InteriorNul,
    /// Path starts with a separator (`\` or `/`), escaping `RootDirectory`.
    Absolute,
    /// Path contains a colon (`:`), indicating a drive prefix (`C:`) or NTFS alternate data stream.
    Colon,
    /// Path contains a `..` parent traversal segment.
    ParentTraversal,
    /// Path contains a `.` current-directory segment or empty segment (`\\`).
    NonCanonicalSegment,
}

/// Validates that `rel_utf16` is a strict, canonical relative path safe to resolve beneath a
/// `RootDirectory` handle via `NtCreateFile`.
///
/// Rejects empty paths, embedded NULs, leading `\` or `/`, drive prefixes / NTFS streams (`:`),
/// `..` parent traversal components, `.` components, empty components (`a\\b` or trailing `\`),
/// and paths exceeding `UNICODE_STRING`'s `u16` byte-length limit.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn validate_beneath_relative_utf16(rel_utf16: &[u16]) -> Result<(), BeneathPathError> {
    if rel_utf16.is_empty() {
        return Err(BeneathPathError::Empty);
    }
    if rel_utf16.len() > 32_767 {
        return Err(BeneathPathError::TooLong);
    }

    const BACKSLASH: u16 = 0x005C;
    const SLASH: u16 = 0x002F;
    const COLON: u16 = 0x003A;
    const DOT: u16 = 0x002E;

    let Some((&first, _)) = rel_utf16.split_first() else {
        return Err(BeneathPathError::Empty);
    };
    if first == BACKSLASH || first == SLASH {
        return Err(BeneathPathError::Absolute);
    }

    let mut seg_len: usize = 0;
    let mut seg_dots: usize = 0;
    let mut rest = rel_utf16;
    while let Some((&unit, tail)) = rest.split_first() {
        if unit == 0 {
            return Err(BeneathPathError::InteriorNul);
        }
        if unit == COLON {
            return Err(BeneathPathError::Colon);
        }
        if unit == BACKSLASH || unit == SLASH {
            if seg_len == 0 {
                return Err(BeneathPathError::NonCanonicalSegment);
            }
            if seg_len == 2 && seg_dots == 2 {
                return Err(BeneathPathError::ParentTraversal);
            }
            if seg_len == 1 && seg_dots == 1 {
                return Err(BeneathPathError::NonCanonicalSegment);
            }
            seg_len = 0;
            seg_dots = 0;
        } else {
            if unit == DOT {
                seg_dots = seg_dots.wrapping_add(1);
            }
            seg_len = seg_len.wrapping_add(1);
        }
        rest = tail;
    }

    if seg_len == 0 {
        return Err(BeneathPathError::NonCanonicalSegment);
    }
    if seg_len == 2 && seg_dots == 2 {
        return Err(BeneathPathError::ParentTraversal);
    }
    if seg_len == 1 && seg_dots == 1 {
        return Err(BeneathPathError::NonCanonicalSegment);
    }
    Ok(())
}

/// Converts a Win32 `WIN32_ERROR` code into the closest cross-platform [`Errno`].
///
/// Unrecognized Win32 codes map to [`Errno::Unlisted`] (saturating to `u16::MAX` when above 65535)
/// so no error code is silently turned into success.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn win32_error_to_errno(code: u32) -> Errno {
    match code {
        1 => Errno::OpNotSupp,      // ERROR_INVALID_FUNCTION
        2 | 3 => Errno::NoEnt,      // ERROR_FILE_NOT_FOUND, ERROR_PATH_NOT_FOUND
        4 => Errno::MFile,          // ERROR_TOO_MANY_OPEN_FILES
        5 => Errno::Acces,          // ERROR_ACCESS_DENIED
        6 => Errno::BadF,           // ERROR_INVALID_HANDLE
        8 | 14 => Errno::NoMem,     // ERROR_NOT_ENOUGH_MEMORY, ERROR_OUTOFMEMORY
        17 => Errno::XDev,          // ERROR_NOT_SAME_DEVICE
        19 => Errno::RoFs,          // ERROR_WRITE_PROTECT
        32 | 33 => Errno::Busy,     // ERROR_SHARING_VIOLATION, ERROR_LOCK_VIOLATION
        50 => Errno::OpNotSupp,     // ERROR_NOT_SUPPORTED
        80 | 183 => Errno::Exist,   // ERROR_FILE_EXISTS, ERROR_ALREADY_EXISTS
        87 | 123 | 161 => Errno::Inval, // ERROR_INVALID_PARAMETER, ERROR_INVALID_NAME, ERROR_BAD_PATHNAME
        109 | 232 | 233 => Errno::Pipe, // ERROR_BROKEN_PIPE, ERROR_NO_DATA, ERROR_PIPE_NOT_CONNECTED
        112 => Errno::NoSpc,        // ERROR_DISK_FULL
        122 => Errno::Range,        // ERROR_INSUFFICIENT_BUFFER
        145 => Errno::NotEmpty,     // ERROR_DIR_NOT_EMPTY
        206 => Errno::NameTooLong,  // ERROR_FILENAME_EXCED_RANGE
        258 | 1460 => Errno::TimedOut, // WAIT_TIMEOUT, ERROR_TIMEOUT
        267 => Errno::NotDir,       // ERROR_DIRECTORY
        995 => Errno::Canceled,     // ERROR_OPERATION_ABORTED
        997 => Errno::InProgress,   // ERROR_IO_PENDING
        1236 => Errno::ConnAborted, // ERROR_CONNECTION_ABORTED
        1921 => Errno::Loop,        // ERROR_CANT_RESOLVE_FILENAME
        10054 => Errno::ConnReset,  // WSAECONNRESET
        10057 => Errno::NotConn,    // WSAENOTCONN
        10060 => Errno::TimedOut,   // WSAETIMEDOUT
        10061 => Errno::ConnRefused, // WSAECONNREFUSED
        10048 => Errno::AddrInUse,  // WSAEADDRINUSE
        10049 => Errno::AddrNotAvail, // WSAEADDRNOTAVAIL
        10035 => Errno::Again,      // WSAEWOULDBLOCK
        10036 => Errno::InProgress, // WSAEINPROGRESS
        _ => {
            let [b0, b1, b2, b3] = code.to_le_bytes();
            if b2 == 0 && b3 == 0 {
                Errno::Unlisted(u16::from_le_bytes([b0, b1]))
            } else {
                Errno::Unlisted(u16::MAX)
            }
        }
    }
}

/// Combines Win32 `FILETIME` halves `(dwLowDateTime, dwHighDateTime)` into a 64-bit count of
/// 100-nanosecond intervals.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn filetime_to_u64(low: u32, high: u32) -> u64 {
    let [l0, l1, l2, l3] = low.to_le_bytes();
    let [h0, h1, h2, h3] = high.to_le_bytes();
    u64::from_le_bytes([l0, l1, l2, l3, h0, h1, h2, h3])
}

/// Converts a Win32 UTC `FILETIME` (100-nanosecond intervals since 1601-01-01) into a Unix
/// [`Timespec`] (seconds and nanoseconds since 1970-01-01).
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn filetime_to_unix_timespec(low: u32, high: u32) -> Timespec {
    let ticks = filetime_to_u64(low, high);
    let secs_1601 = ticks / FILETIME_TICKS_PER_SEC;
    let rem_ticks = ticks % FILETIME_TICKS_PER_SEC;
    let nsec_u64 = rem_ticks.wrapping_mul(100);
    let sec = if secs_1601 >= WINDOWS_TO_UNIX_EPOCH_SECS {
        let delta = secs_1601.wrapping_sub(WINDOWS_TO_UNIX_EPOCH_SECS);
        if delta > i64::MAX.cast_unsigned() {
            i64::MAX
        } else {
            delta.cast_signed()
        }
    } else {
        let neg_mag = WINDOWS_TO_UNIX_EPOCH_SECS.wrapping_sub(secs_1601);
        if neg_mag > i64::MAX.cast_unsigned() {
            i64::MIN
        } else {
            0i64.wrapping_sub(neg_mag.cast_signed())
        }
    };
    Timespec { sec, nsec: nsec_u64.cast_signed() }
}

/// Converts a `QueryPerformanceCounter` `(ticks, frequency)` pair into a monotonic [`Timespec`]
/// using overflow-safe 128-bit arithmetic. Returns `None` if `ticks < 0` or `freq <= 0`.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn qpc_to_timespec(ticks: i64, freq: i64) -> Option<Timespec> {
    if ticks < 0 || freq <= 0 {
        return None;
    }
    let t = ticks.cast_unsigned();
    let f = freq.cast_unsigned();
    let Some(secs) = t.checked_div(f) else {
        return None;
    };
    let Some(rem) = t.checked_rem(f) else {
        return None;
    };
    let rem_128 = u128_from_u64(rem);
    let freq_128 = u128_from_u64(f);
    let nsec_128 = match rem_128.saturating_mul(1_000_000_000u128).checked_div(freq_128) {
        Some(v) => v,
        None => 0,
    };
    let [n0, n1, n2, n3, n4, n5, n6, n7, ..] = nsec_128.to_le_bytes();
    let nsec = i64::from_le_bytes([n0, n1, n2, n3, n4, n5, n6, n7]);
    let sec = if secs > i64::MAX.cast_unsigned() {
        i64::MAX
    } else {
        secs.cast_signed()
    };
    Some(Timespec { sec, nsec })
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn u128_from_u64(v: u64) -> u128 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    u128::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7, 0, 0, 0, 0, 0, 0, 0, 0])
}

/// Converts Win32 `GetSystemTimes` 100 ns counters into [`CoreTicks`].
///
/// On Windows, `lpKernelTime` INCLUDES `lpIdleTime` (processthreadsapi.h), so `system` is
/// `kernel_100ns.saturating_sub(idle_100ns)`.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn windows_times_to_core_ticks(
    idle_100ns: u64,
    kernel_100ns: u64,
    user_100ns: u64,
) -> CoreTicks {
    CoreTicks {
        user: user_100ns,
        system: kernel_100ns.saturating_sub(idle_100ns),
        idle: idle_100ns,
        nice: 0,
    }
}

/// Maps a Win32 `FILE_NOTIFY_INFORMATION::Action` code (`FILE_ACTION_*`) into a
/// `(WatchEventKind, needs_rearm)` pair.
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn map_windows_file_action(action: u32) -> (WatchEventKind, bool) {
    match action {
        1 => (WatchEventKind::CREATE, false),            // FILE_ACTION_ADDED
        2 => (WatchEventKind::DELETE, true),             // FILE_ACTION_REMOVED
        3 => (WatchEventKind::WRITE, false),             // FILE_ACTION_MODIFIED
        4 => (WatchEventKind::RENAME, true),             // FILE_ACTION_RENAMED_OLD_NAME
        5 => (WatchEventKind::RENAME, false),            // FILE_ACTION_RENAMED_NEW_NAME
        _ => (WatchEventKind::ATTRIB, false),
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    #[cfg(target_pointer_width = "64")]
    {
        usize::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "32")]
    {
        usize::from_le_bytes([b0, b1, b2, b3])
    }
}

/// Parses a raw `ReadDirectoryChangesW` output buffer (a linked run of `FILE_NOTIFY_INFORMATION`
/// headers) into [`WatchEvent`] entries for `token`.
///
/// Bounded by `buf.len() / 12` iterations and `out.len()` (Rule 18). Never panics on malformed or
/// truncated buffers.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_windows_notify_buffer(
    buf: &[u8],
    token: WatchToken,
    out: &mut [WatchEvent],
) -> usize {
    const HEADER_BYTES: usize = 12; // NextEntryOffset (u32) + Action (u32) + FileNameLength (u32)
    let mut offset: usize = 0;
    let mut written: usize = 0;
    let max_records = buf.len() / HEADER_BYTES;
    let mut steps: usize = 0;

    while steps < max_records && written < out.len() {
        let Some(end) = offset.checked_add(HEADER_BYTES) else {
            break;
        };
        let Some(hdr) = buf.get(offset..end) else {
            break;
        };
        let [n0, n1, n2, n3, a0, a1, a2, a3, l0, l1, l2, l3] = match hdr {
            [n0, n1, n2, n3, a0, a1, a2, a3, l0, l1, l2, l3] => {
                [*n0, *n1, *n2, *n3, *a0, *a1, *a2, *a3, *l0, *l1, *l2, *l3]
            }
            _ => break,
        };
        let next_entry_offset = u32::from_le_bytes([n0, n1, n2, n3]);
        let action = u32::from_le_bytes([a0, a1, a2, a3]);
        let name_len = u32_to_usize(u32::from_le_bytes([l0, l1, l2, l3]));

        // Validate that the advertised UTF-16 file name fits within the remaining buffer.
        if end.checked_add(name_len).is_none_or(|name_end| name_end > buf.len()) {
            break;
        }

        let (kind, needs_rearm) = map_windows_file_action(action);
        if let Some(dst) = out.get_mut(written) {
            *dst = WatchEvent { token, kind, needs_rearm };
            written = written.wrapping_add(1);
        }

        if next_entry_offset == 0 {
            break;
        }
        let step = u32_to_usize(next_entry_offset);
        if step < HEADER_BYTES {
            break;
        }
        let Some(next_off) = offset.checked_add(step) else {
            break;
        };
        if next_off >= buf.len() {
            break;
        }
        offset = next_off;
        steps = steps.wrapping_add(1);
    }

    written
}

/// Why a WHPX guest-physical memory mapping request was rejected before calling `WHvMapGpaRange`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WhvMapRangeError {
    /// Requested mapping length is zero.
    EmptyRange,
    /// `host_offset`, `guest_address`, or `size_in_bytes` is not 4 KiB page-aligned.
    Unaligned,
    /// `host_offset + size_in_bytes` overflows or exceeds the backing `AnonymousPrivateGuestRam`.
    OutOfBounds,
}

/// Validates that a guest-physical mapping lies strictly within a 4 KiB-aligned slice of an
/// `AnonymousPrivateGuestRam` allocation (Rule 73, `hvbox.md` host safety).
#[blaze::noalloc]
#[blaze::nopanic]
pub const fn whpx_validate_gpa_mapping(
    ram_len: usize,
    host_offset: usize,
    guest_address: u64,
    size_in_bytes: u64,
) -> Result<(), WhvMapRangeError> {
    if size_in_bytes == 0 {
        return Err(WhvMapRangeError::EmptyRange);
    }
    let page_mask = WHPX_PAGE_SIZE.wrapping_sub(1);
    let host_off_u64 = usize_to_u64(host_offset);
    if (host_off_u64 & page_mask) != 0
        || (guest_address & page_mask) != 0
        || (size_in_bytes & page_mask) != 0
    {
        return Err(WhvMapRangeError::Unaligned);
    }
    let ram_len_u64 = usize_to_u64(ram_len);
    let Some(end) = host_off_u64.checked_add(size_in_bytes) else {
        return Err(WhvMapRangeError::OutOfBounds);
    };
    if end > ram_len_u64 {
        return Err(WhvMapRangeError::OutOfBounds);
    }
    Ok(())
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn usize_to_u64(v: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    {
        u64::from_le_bytes(v.to_le_bytes())
    }
    #[cfg(target_pointer_width = "32")]
    {
        let [b0, b1, b2, b3] = v.to_le_bytes();
        u64::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
    }
}

// ---- UTF-16 to UTF-8 (zero-alloc, nopanic) ---------------------------------------------------

/// Why [`utf16_to_utf8`] could not encode a UTF-16 slice into the caller's UTF-8 buffer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Utf16DecodeError {
    /// Input contained an unpaired high (`0xD800..=0xDBFF`) or low (`0xDC00..=0xDFFF`) surrogate.
    InvalidSurrogate,
    /// Destination UTF-8 buffer did not have enough space for the encoded bytes.
    BufferTooSmall,
}

#[blaze::noalloc]
#[blaze::nopanic]
const fn low_u8_u32(v: u32) -> u8 {
    let [b0, _, _, _] = v.to_le_bytes();
    b0
}

#[blaze::noalloc]
#[blaze::nopanic]
fn push_utf8_byte(dst: &mut [u8], pos: &mut usize, byte: u8) -> Result<(), Utf16DecodeError> {
    let Some(slot) = dst.get_mut(*pos) else {
        return Err(Utf16DecodeError::BufferTooSmall);
    };
    *slot = byte;
    let Some(next) = pos.checked_add(1) else {
        return Err(Utf16DecodeError::BufferTooSmall);
    };
    *pos = next;
    Ok(())
}

/// Decodes a UTF-16 code-unit slice `src` directly into `dst` as UTF-8 without heap allocation.
///
/// Rejects unpaired surrogates ([`Utf16DecodeError::InvalidSurrogate`]) and undersized buffers
/// ([`Utf16DecodeError::BufferTooSmall`]) without panicking.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn utf16_to_utf8(src: &[u16], dst: &mut [u8]) -> Result<usize, Utf16DecodeError> {
    let mut pos: usize = 0;
    let mut rest = src;
    while let Some((&unit, tail)) = rest.split_first() {
        rest = tail;
        let cp: u32 = if (0xD800..=0xDBFF).contains(&unit) {
            let Some((&low, after_low)) = rest.split_first() else {
                return Err(Utf16DecodeError::InvalidSurrogate);
            };
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(Utf16DecodeError::InvalidSurrogate);
            }
            rest = after_low;
            let hi_part = u32::from(unit.wrapping_sub(0xD800)) << 10;
            let lo_part = u32::from(low.wrapping_sub(0xDC00));
            0x0001_0000u32.wrapping_add(hi_part | lo_part)
        } else if (0xDC00..=0xDFFF).contains(&unit) {
            return Err(Utf16DecodeError::InvalidSurrogate);
        } else {
            u32::from(unit)
        };

        if cp <= 0x7F {
            push_utf8_byte(dst, &mut pos, low_u8_u32(cp))?;
        } else if cp <= 0x7FF {
            push_utf8_byte(dst, &mut pos, 0xC0 | low_u8_u32(cp >> 6))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32(cp & 0x3F))?;
        } else if cp <= 0xFFFF {
            push_utf8_byte(dst, &mut pos, 0xE0 | low_u8_u32(cp >> 12))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32((cp >> 6) & 0x3F))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32(cp & 0x3F))?;
        } else {
            push_utf8_byte(dst, &mut pos, 0xF0 | low_u8_u32(cp >> 18))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32((cp >> 12) & 0x3F))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32((cp >> 6) & 0x3F))?;
            push_utf8_byte(dst, &mut pos, 0x80 | low_u8_u32(cp & 0x3F))?;
        }
    }
    Ok(pos)
}

// ---- PE32 / PE32+ Header & CodeView RSDS Build-ID Parser (sans-IO, bounds-checked) -----------

/// `IMAGE_DOS_SIGNATURE` (`"MZ"`, winnt.h).
pub const PE_DOS_SIGNATURE: u16 = 0x5A4D;
/// `IMAGE_NT_SIGNATURE` (`"PE\0\0"`, winnt.h).
pub const PE_NT_SIGNATURE: u32 = 0x0000_4550;
/// `IMAGE_NT_OPTIONAL_HDR32_MAGIC` (PE32, winnt.h).
pub const PE32_OPT_SIGNATURE: u16 = 0x010B;
/// `IMAGE_NT_OPTIONAL_HDR64_MAGIC` (PE32+, winnt.h).
pub const PE32PLUS_OPT_SIGNATURE: u16 = 0x020B;
/// `IMAGE_DIRECTORY_ENTRY_DEBUG` (6, winnt.h).
pub const IMAGE_DIRECTORY_ENTRY_DEBUG: usize = 6;
/// `IMAGE_DEBUG_TYPE_CODEVIEW` (2, winnt.h).
pub const IMAGE_DEBUG_TYPE_CODEVIEW: u32 = 2;
/// CodeView PDB 7.0 signature (`"RSDS"` in little-endian).
pub const CODEVIEW_RSDS_SIGNATURE: u32 = 0x5344_5352;
/// `IMAGE_SCN_MEM_READ` (`0x40000000`, winnt.h): section pages are mapped readable.
pub const IMAGE_SCN_MEM_READ: u32 = 0x4000_0000;

/// Size of `IMAGE_DOS_HEADER` in bytes.
pub const PE_DOS_HEADER_SIZE: usize = 64;
/// Size of `IMAGE_FILE_HEADER` (COFF header) in bytes.
pub const PE_COFF_HEADER_SIZE: usize = 20;
/// Fixed prefix of `IMAGE_OPTIONAL_HEADER32`/`64` through `CheckSum` (offset 64..68).
pub const PE_OPT_HEADER_COMMON_PREFIX: usize = 68;
/// Size of `IMAGE_SECTION_HEADER` in bytes.
pub const PE_SECTION_HEADER_SIZE: usize = 40;
/// Size of `IMAGE_DEBUG_DIRECTORY` in bytes.
pub const PE_DEBUG_DIRECTORY_SIZE: usize = 28;
/// Size of a CodeView `RSDS` prefix (`b"RSDS"` + 16-byte GUID + 4-byte Age).
pub const PE_RSDS_PREFIX_SIZE: usize = 24;
/// Byte length of the extracted CodeView `RSDS` build identity (16-byte GUID + 4-byte Age).
pub const PE_RSDS_ID_LEN: usize = 20;
/// Byte length of the deterministic stripped-PE header identity.
pub const PE_HEADER_ID_LEN: usize = 32;
/// Upper bound on `e_lfanew` accepted when probing a PE image (64 KiB).
pub const PE_MAX_HEADER_OFFSET: usize = 64 * 1024;
/// Upper bound on `SizeOfHeaders` accepted when probing a PE image (4 MiB).
pub const PE_MAX_HEADER_SIZE: u32 = 4 * 1024 * 1024;
/// Upper bound on `SizeOfImage` accepted when probing a PE image (1 GiB).
pub const PE_MAX_IMAGE_SIZE: u32 = 1024 * 1024 * 1024;
/// Bounded maximum number of `IMAGE_DEBUG_DIRECTORY` entries walked (Rule 18).
pub const PE_MAX_DEBUG_ENTRIES: usize = 1024;

/// Deterministic build identity extracted from a Windows PE32 or PE32+ image.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeBuildId {
    /// Linker CodeView `RSDS` record: 16-byte PDB GUID followed by 4-byte little-endian PDB Age.
    CodeViewRsds([u8; PE_RSDS_ID_LEN]),
    /// Deterministic COFF + Optional + Section header identity for a valid stripped PE carrying
    /// no `RSDS` CodeView debug entry.
    HeaderIdentity([u8; PE_HEADER_ID_LEN]),
}

impl PeBuildId {
    /// Raw identity bytes (20 bytes for [`PeBuildId::CodeViewRsds`], 32 bytes for
    /// [`PeBuildId::HeaderIdentity`]).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn as_bytes(&self) -> &[u8] {
        match self {
            PeBuildId::CodeViewRsds(bytes) => bytes,
            PeBuildId::HeaderIdentity(bytes) => bytes,
        }
    }
}

/// Validated PE32 / PE32+ header metadata parsed from the image headers slice (`0..SizeOfHeaders`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeHeaderInfo {
    pub size_of_image: u32,
    pub size_of_headers: u32,
    pub sections_offset: usize,
    pub num_sections: u16,
    pub debug_rva: u32,
    pub debug_size: u32,
    pub header_identity: [u8; PE_HEADER_ID_LEN],
}

/// One decoded `IMAGE_DEBUG_DIRECTORY` entry (28 bytes, `winnt.h`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeDebugEntry {
    pub kind: u32,
    pub size_of_data: u32,
    pub address_of_raw_data: u32,
    pub pointer_to_raw_data: u32,
}

#[blaze::noalloc]
#[blaze::nopanic]
fn pe_u8_at(bytes: &[u8], at: usize) -> Option<u8> {
    bytes.get(at).copied()
}

#[blaze::noalloc]
#[blaze::nopanic]
fn pe_le_u16_at(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(size_of::<u16>())?;
    let slice = bytes.get(at..end)?;
    match slice {
        [b0, b1] => Some(u16::from_le_bytes([*b0, *b1])),
        _ => None,
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn pe_le_u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(size_of::<u32>())?;
    let slice = bytes.get(at..end)?;
    match slice {
        [b0, b1, b2, b3] => Some(u32::from_le_bytes([*b0, *b1, *b2, *b3])),
        _ => None,
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn pe_le_u64_at(bytes: &[u8], at: usize) -> Option<u64> {
    let end = at.checked_add(size_of::<u64>())?;
    let slice = bytes.get(at..end)?;
    match slice {
        [b0, b1, b2, b3, b4, b5, b6, b7] => {
            Some(u64::from_le_bytes([*b0, *b1, *b2, *b3, *b4, *b5, *b6, *b7]))
        }
        _ => None,
    }
}

/// Validates the 64-byte DOS header (`MZ` magic and bounded `e_lfanew`) and returns `e_lfanew`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_dos_lfanew(dos: &[u8]) -> Option<usize> {
    if dos.len() < PE_DOS_HEADER_SIZE {
        return None;
    }
    if pe_le_u16_at(dos, 0)? != PE_DOS_SIGNATURE {
        return None;
    }
    let lfanew = u32_to_usize(pe_le_u32_at(dos, 0x3C)?);
    if lfanew < PE_DOS_HEADER_SIZE || lfanew > PE_MAX_HEADER_OFFSET {
        return None;
    }
    Some(lfanew)
}

/// Validates a PE image's DOS + COFF + Optional header common prefix and returns
/// `(e_lfanew, size_of_headers, size_of_image)` before mapping the full header region.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_header_bounds(prefix: &[u8]) -> Option<(usize, u32, u32)> {
    let pe_off = parse_pe_dos_lfanew(prefix)?;
    if pe_le_u32_at(prefix, pe_off)? != PE_NT_SIGNATURE {
        return None;
    }
    let coff_off = pe_off.checked_add(4)?;
    let num_sections = pe_le_u16_at(prefix, coff_off.checked_add(2)?)?;
    let size_of_opt = usize::from(pe_le_u16_at(prefix, coff_off.checked_add(16)?)?);
    if size_of_opt < PE_OPT_HEADER_COMMON_PREFIX {
        return None;
    }
    let opt_off = coff_off.checked_add(PE_COFF_HEADER_SIZE)?;
    let magic = pe_le_u16_at(prefix, opt_off)?;
    if magic != PE32_OPT_SIGNATURE && magic != PE32PLUS_OPT_SIGNATURE {
        return None;
    }
    let size_of_image = pe_le_u32_at(prefix, opt_off.checked_add(56)?)?;
    let size_of_headers = pe_le_u32_at(prefix, opt_off.checked_add(60)?)?;
    if size_of_image == 0 || size_of_image > PE_MAX_IMAGE_SIZE {
        return None;
    }
    if size_of_headers == 0
        || size_of_headers > PE_MAX_HEADER_SIZE
        || size_of_headers > size_of_image
    {
        return None;
    }
    let sec_bytes = usize::from(num_sections).checked_mul(PE_SECTION_HEADER_SIZE)?;
    let min_headers = opt_off.checked_add(size_of_opt)?.checked_add(sec_bytes)?;
    if u32_to_usize(size_of_headers) < min_headers {
        return None;
    }
    Some((pe_off, size_of_headers, size_of_image))
}

/// Parses and validates PE32 / PE32+ COFF, Optional, Debug DataDirectory, and Section headers
/// from `headers` (at least `SizeOfHeaders` bytes, or a full image/file slice).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_header_info(headers: &[u8]) -> Option<PeHeaderInfo> {
    let (pe_off, size_of_headers, size_of_image) = parse_pe_header_bounds(headers)?;
    if headers.len() < u32_to_usize(size_of_headers) {
        return None;
    }

    let coff_off = pe_off.checked_add(4)?;
    let machine = pe_le_u16_at(headers, coff_off)?;
    let num_sections = pe_le_u16_at(headers, coff_off.checked_add(2)?)?;
    let time_date_stamp = pe_le_u32_at(headers, coff_off.checked_add(4)?)?;
    let size_of_opt = usize::from(pe_le_u16_at(headers, coff_off.checked_add(16)?)?);
    let characteristics = pe_le_u16_at(headers, coff_off.checked_add(18)?)?;

    let opt_off = coff_off.checked_add(PE_COFF_HEADER_SIZE)?;
    let opt_end = opt_off.checked_add(size_of_opt)?;
    if opt_end > headers.len() {
        return None;
    }
    let magic = pe_le_u16_at(headers, opt_off)?;
    let (num_rva_off, data_dir_off): (usize, usize) = if magic == PE32_OPT_SIGNATURE {
        (92, 96)
    } else if magic == PE32PLUS_OPT_SIGNATURE {
        (108, 112)
    } else {
        return None;
    };

    let major_linker = pe_u8_at(headers, opt_off.checked_add(2)?)?;
    let minor_linker = pe_u8_at(headers, opt_off.checked_add(3)?)?;
    let entry_point = pe_le_u32_at(headers, opt_off.checked_add(16)?)?;
    let checksum = pe_le_u32_at(headers, opt_off.checked_add(64)?)?;

    // Extract IMAGE_DIRECTORY_ENTRY_DEBUG (index 6) when present in the optional header.
    let debug_entry_rel = data_dir_off.checked_add(IMAGE_DIRECTORY_ENTRY_DEBUG.checked_mul(8)?)?;
    let debug_entry_end = debug_entry_rel.checked_add(8)?;
    let (debug_rva, debug_size) = if size_of_opt >= debug_entry_end {
        let num_dirs = pe_le_u32_at(headers, opt_off.checked_add(num_rva_off)?)?;
        if u32_to_usize(num_dirs) > IMAGE_DIRECTORY_ENTRY_DEBUG {
            let dir_off = opt_off.checked_add(debug_entry_rel)?;
            (pe_le_u32_at(headers, dir_off)?, pe_le_u32_at(headers, dir_off.checked_add(4)?)?)
        } else {
            (0, 0)
        }
    } else {
        (0, 0)
    };

    // Fold every 40-byte IMAGE_SECTION_HEADER deterministically into an 8-byte summary.
    let sections_offset = opt_end;
    let mut fold: u64 = u64::from(magic)
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        ^ u64::from(size_of_headers).rotate_left(17);
    for idx in 0..usize::from(num_sections) {
        let sec = sections_offset.checked_add(idx.checked_mul(PE_SECTION_HEADER_SIZE)?)?;
        for word_idx in 0..5usize {
            let word = pe_le_u64_at(headers, sec.checked_add(word_idx.checked_mul(8)?)?)?;
            fold = fold
                .wrapping_add(word)
                .rotate_left(27)
                .wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
    }

    let [t0, t1, t2, t3] = time_date_stamp.to_le_bytes();
    let [s0, s1, s2, s3] = size_of_image.to_le_bytes();
    let [c0, c1, c2, c3] = checksum.to_le_bytes();
    let [e0, e1, e2, e3] = entry_point.to_le_bytes();
    let [m0, m1] = machine.to_le_bytes();
    let [n0, n1] = num_sections.to_le_bytes();
    let [ch0, ch1] = characteristics.to_le_bytes();
    let [f0, f1, f2, f3, f4, f5, f6, f7] = fold.to_le_bytes();
    let header_identity = [
        t0, t1, t2, t3, s0, s1, s2, s3, c0, c1, c2, c3, e0, e1, e2, e3, m0, m1, n0, n1,
        major_linker, minor_linker, ch0, ch1, f0, f1, f2, f3, f4, f5, f6, f7,
    ];

    Some(PeHeaderInfo {
        size_of_image,
        size_of_headers,
        sections_offset,
        num_sections,
        debug_rva,
        debug_size,
        header_identity,
    })
}

impl PeHeaderInfo {
    /// Returns `true` when `[rva .. rva + len)` lies strictly within `size_of_image` AND within
    /// either the read-only PE headers (`[0..SizeOfHeaders)`) or a section marked
    /// [`IMAGE_SCN_MEM_READ`].
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn is_readable_rva_range(&self, headers: &[u8], rva: u32, len: u32) -> bool {
        if len == 0 {
            return false;
        }
        let Some(end) = rva.checked_add(len) else {
            return false;
        };
        if end > self.size_of_image {
            return false;
        }
        if end <= self.size_of_headers {
            return true;
        }
        for idx in 0..usize::from(self.num_sections) {
            let Some(sec_mul) = idx.checked_mul(PE_SECTION_HEADER_SIZE) else {
                return false;
            };
            let Some(sec) = self.sections_offset.checked_add(sec_mul) else {
                return false;
            };
            let (Some(vsize), Some(vaddr), Some(rsize), Some(chars)) = (
                sec.checked_add(8).and_then(|o| pe_le_u32_at(headers, o)),
                sec.checked_add(12).and_then(|o| pe_le_u32_at(headers, o)),
                sec.checked_add(16).and_then(|o| pe_le_u32_at(headers, o)),
                sec.checked_add(36).and_then(|o| pe_le_u32_at(headers, o)),
            ) else {
                return false;
            };
            if (chars & IMAGE_SCN_MEM_READ) == 0 {
                continue;
            }
            let mapped_len = if vsize > rsize { vsize } else { rsize };
            let Some(sec_end) = vaddr.checked_add(mapped_len) else {
                continue;
            };
            if rva >= vaddr && end <= sec_end {
                return true;
            }
        }
        false
    }

    /// Translates an in-image RVA range `[rva .. rva + len)` into a raw file offset using the
    /// section table (`PointerToRawData` / `SizeOfRawData`).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn rva_to_file_offset(&self, headers: &[u8], rva: u32, len: u32) -> Option<usize> {
        if len == 0 {
            return None;
        }
        let end = rva.checked_add(len)?;
        if end > self.size_of_image {
            return None;
        }
        if end <= self.size_of_headers {
            return Some(u32_to_usize(rva));
        }
        for idx in 0..usize::from(self.num_sections) {
            let sec = self.sections_offset.checked_add(idx.checked_mul(PE_SECTION_HEADER_SIZE)?)?;
            let vaddr = pe_le_u32_at(headers, sec.checked_add(12)?)?;
            let rsize = pe_le_u32_at(headers, sec.checked_add(16)?)?;
            let rptr = pe_le_u32_at(headers, sec.checked_add(20)?)?;
            if rsize == 0 {
                continue;
            }
            let sec_end = vaddr.checked_add(rsize)?;
            if rva >= vaddr && end <= sec_end {
                let delta = rva.checked_sub(vaddr)?;
                return Some(u32_to_usize(rptr.checked_add(delta)?));
            }
        }
        None
    }
}

/// Decodes entry `index` from a slice of `IMAGE_DEBUG_DIRECTORY` records (28 bytes each).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_debug_entry(debug_dir: &[u8], index: usize) -> Option<PeDebugEntry> {
    let off = index.checked_mul(PE_DEBUG_DIRECTORY_SIZE)?;
    let kind = pe_le_u32_at(debug_dir, off.checked_add(12)?)?;
    let size_of_data = pe_le_u32_at(debug_dir, off.checked_add(16)?)?;
    let address_of_raw_data = pe_le_u32_at(debug_dir, off.checked_add(20)?)?;
    let pointer_to_raw_data = pe_le_u32_at(debug_dir, off.checked_add(24)?)?;
    Some(PeDebugEntry { kind, size_of_data, address_of_raw_data, pointer_to_raw_data })
}

/// Extracts the 20-byte CodeView `RSDS` identity (16-byte GUID + 4-byte Age) from the start of
/// a CodeView debug record.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_codeview_rsds(cv: &[u8]) -> Option<[u8; PE_RSDS_ID_LEN]> {
    if cv.len() < PE_RSDS_PREFIX_SIZE {
        return None;
    }
    if pe_le_u32_at(cv, 0)? != CODEVIEW_RSDS_SIGNATURE {
        return None;
    }
    let end = 4usize.checked_add(PE_RSDS_ID_LEN)?;
    let body = cv.get(4..end)?;
    let mut out = [0u8; PE_RSDS_ID_LEN];
    let mut i = 0usize;
    while i < PE_RSDS_ID_LEN {
        if let (Some(dst), Some(&src)) = (out.get_mut(i), body.get(i)) {
            *dst = src;
        }
        i = i.wrapping_add(1);
    }
    Some(out)
}

/// Parses a mapped in-memory PE32 / PE32+ image slice (where RVAs are byte offsets from 0) and
/// extracts its deterministic build identity:
/// - Prefers the 20-byte CodeView `RSDS` (GUID + Age) entry from `IMAGE_DEBUG_DIRECTORY`.
/// - Deterministically returns the 32-byte COFF + Optional + Section header identity for a valid
///   stripped PE carrying no `RSDS` entry.
/// - Returns `None` on corrupt, truncated, or out-of-bounds RVA headers/debug tables.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_build_id(image: &[u8]) -> Option<PeBuildId> {
    let info = parse_pe_header_info(image)?;
    if info.debug_size == 0 {
        return Some(PeBuildId::HeaderIdentity(info.header_identity));
    }
    if info.debug_rva == 0 {
        return None;
    }
    let debug_end_rva = info.debug_rva.checked_add(info.debug_size)?;
    if debug_end_rva > info.size_of_image {
        return None;
    }
    let debug_start = u32_to_usize(info.debug_rva);
    let debug_end = u32_to_usize(debug_end_rva);
    let debug_dir = image.get(debug_start..debug_end)?;

    let count = (debug_dir.len() / PE_DEBUG_DIRECTORY_SIZE).min(PE_MAX_DEBUG_ENTRIES);
    for idx in 0..count {
        let entry = parse_pe_debug_entry(debug_dir, idx)?;
        if entry.kind != IMAGE_DEBUG_TYPE_CODEVIEW {
            continue;
        }
        if entry.address_of_raw_data == 0 {
            continue;
        }
        let cv_end_rva = entry.address_of_raw_data.checked_add(entry.size_of_data)?;
        if cv_end_rva > info.size_of_image {
            return None;
        }
        let cv_start = u32_to_usize(entry.address_of_raw_data);
        let cv_end = u32_to_usize(cv_end_rva);
        let cv = image.get(cv_start..cv_end)?;
        if let Some(rsds) = parse_codeview_rsds(cv) {
            return Some(PeBuildId::CodeViewRsds(rsds));
        }
    }
    Some(PeBuildId::HeaderIdentity(info.header_identity))
}

/// Parses an on-disk PE32 / PE32+ file slice (translating `debug_rva` via section headers and
/// reading `PointerToRawData` for CodeView `RSDS`).
///
/// If the PE advertises a debug directory whose records lie past `file.len()` (e.g., a truncated
/// prefix), returns `None` rather than substituting a mismatched header-only identity.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn parse_pe_file_build_id(file: &[u8]) -> Option<PeBuildId> {
    let info = parse_pe_header_info(file)?;
    if info.debug_size == 0 {
        return Some(PeBuildId::HeaderIdentity(info.header_identity));
    }
    if info.debug_rva == 0 {
        return None;
    }
    let debug_file_off = info.rva_to_file_offset(file, info.debug_rva, info.debug_size)?;
    let debug_end = debug_file_off.checked_add(u32_to_usize(info.debug_size))?;
    let debug_dir = file.get(debug_file_off..debug_end)?;

    let count = (debug_dir.len() / PE_DEBUG_DIRECTORY_SIZE).min(PE_MAX_DEBUG_ENTRIES);
    for idx in 0..count {
        let entry = parse_pe_debug_entry(debug_dir, idx)?;
        if entry.kind != IMAGE_DEBUG_TYPE_CODEVIEW {
            continue;
        }
        if entry.pointer_to_raw_data == 0 {
            continue;
        }
        let cv_start = u32_to_usize(entry.pointer_to_raw_data);
        let cv_end = cv_start.checked_add(u32_to_usize(entry.size_of_data))?;
        let cv = file.get(cv_start..cv_end)?;
        if let Some(rsds) = parse_codeview_rsds(cv) {
            return Some(PeBuildId::CodeViewRsds(rsds));
        }
    }
    Some(PeBuildId::HeaderIdentity(info.header_identity))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn utf16(s: &str) -> std::vec::Vec<u16> {
        s.encode_utf16().collect()
    }

    #[test]
    fn beneath_relative_utf16_accepts_clean_paths_and_rejects_escapes() {
        assert!(validate_beneath_relative_utf16(&utf16("foo.rs")).is_ok());
        assert!(validate_beneath_relative_utf16(&utf16("src\\lib.rs")).is_ok());
        assert!(validate_beneath_relative_utf16(&utf16("a/b/c.txt")).is_ok());
        assert!(validate_beneath_relative_utf16(&utf16("..hidden")).is_ok());
        assert!(validate_beneath_relative_utf16(&utf16("a..b")).is_ok());

        assert!(validate_beneath_relative_utf16(&[]).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("\\etc\\hosts")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("/etc/hosts")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("C:\\Windows")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("foo.txt:stream")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("..")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("a\\..\\b")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("a/..")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16(".")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("a\\\\b")).is_err());
        assert!(validate_beneath_relative_utf16(&utf16("a\\")).is_err());
        let with_nul = [b'a' as u16, 0, b'b' as u16];
        assert!(validate_beneath_relative_utf16(&with_nul).is_err());
    }

    #[test]
    fn filetime_and_qpc_conversions_are_exact() {
        // Unix epoch 1970-01-01T00:00:00Z = 11_644_473_600 * 10_000_000 ticks.
        let unix_epoch_ticks = WINDOWS_TO_UNIX_EPOCH_SECS * FILETIME_TICKS_PER_SEC;
        let ts = filetime_to_unix_timespec(unix_epoch_ticks as u32, (unix_epoch_ticks >> 32) as u32);
        assert_eq!(ts, Timespec { sec: 0, nsec: 0 });

        // 1970-01-01T00:00:01.234567800Z
        let t1 = unix_epoch_ticks + FILETIME_TICKS_PER_SEC + 2_345_678;
        let ts1 = filetime_to_unix_timespec(t1 as u32, (t1 >> 32) as u32);
        assert_eq!(ts1, Timespec { sec: 1, nsec: 234_567_800 });

        // QPC: 10 MHz clock, 15_000_000 ticks = 1.5s.
        assert_eq!(qpc_to_timespec(15_000_000, 10_000_000), Some(Timespec { sec: 1, nsec: 500_000_000 }));
        assert_eq!(qpc_to_timespec(-1, 10_000_000), None);
        assert_eq!(qpc_to_timespec(10, 0), None);
    }

    #[test]
    fn windows_system_times_subtracts_idle_from_kernel() {
        // Win32 GetSystemTimes reports kernel = idle + actual_kernel.
        let ticks = windows_times_to_core_ticks(800, 1050, 250);
        assert_eq!(ticks, CoreTicks { user: 250, system: 250, idle: 800, nice: 0 });
    }

    #[test]
    fn parse_windows_notify_buffer_decodes_chain_and_bounds_malformed_input() {
        // Build two FILE_NOTIFY_INFORMATION records:
        // Record 0: NextEntryOffset=20, Action=3 (MODIFIED), FileNameLength=4 ("a.rs" -> 2 u16s)
        // Record 1: NextEntryOffset=0, Action=4 (RENAMED_OLD_NAME), FileNameLength=4
        let mut buf = [0u8; 40];
        buf[0..4].copy_from_slice(&20u32.to_le_bytes());
        buf[4..8].copy_from_slice(&3u32.to_le_bytes());
        buf[8..12].copy_from_slice(&4u32.to_le_bytes());
        buf[20..24].copy_from_slice(&0u32.to_le_bytes());
        buf[24..28].copy_from_slice(&4u32.to_le_bytes());
        buf[28..32].copy_from_slice(&4u32.to_le_bytes());

        let mut out = [WatchEvent::EMPTY; 4];
        let n = parse_windows_notify_buffer(&buf, WatchToken(42), &mut out);
        assert_eq!(n, 2);
        assert_eq!(out[0].token, WatchToken(42));
        assert_eq!(out[0].kind, WatchEventKind::WRITE);
        assert!(!out[0].needs_rearm);
        assert_eq!(out[1].token, WatchToken(42));
        assert_eq!(out[1].kind, WatchEventKind::RENAME);
        assert!(out[1].needs_rearm);

        // Malformed self-looping NextEntryOffset (< 12) must stop cleanly.
        buf[0..4].copy_from_slice(&4u32.to_le_bytes());
        let n2 = parse_windows_notify_buffer(&buf, WatchToken(1), &mut out);
        assert_eq!(n2, 1);
    }

    #[test]
    fn whpx_gpa_mapping_enforces_alignment_and_ram_bounds() {
        assert!(whpx_validate_gpa_mapping(65_536, 0, 0x1000, 4096).is_ok());
        assert!(whpx_validate_gpa_mapping(65_536, 4096, 0x2000, 61_440).is_ok());
        assert!(whpx_validate_gpa_mapping(65_536, 0, 0x1000, 0).is_err());
        assert!(whpx_validate_gpa_mapping(65_536, 1, 0x1000, 4096).is_err());
        assert!(whpx_validate_gpa_mapping(65_536, 0, 0x1001, 4096).is_err());
        assert!(whpx_validate_gpa_mapping(65_536, 0, 0x1000, 4095).is_err());
        assert!(whpx_validate_gpa_mapping(65_536, 4096, 0x1000, 65_536).is_err());
    }

    #[test]
    fn win32_error_to_errno_maps_standard_codes() {
        assert_eq!(win32_error_to_errno(2), Errno::NoEnt);
        assert_eq!(win32_error_to_errno(5), Errno::Acces);
        assert_eq!(win32_error_to_errno(6), Errno::BadF);
        assert_eq!(win32_error_to_errno(50), Errno::OpNotSupp);
        assert_eq!(win32_error_to_errno(87), Errno::Inval);
        assert_eq!(win32_error_to_errno(183), Errno::Exist);
        assert_eq!(win32_error_to_errno(258), Errno::TimedOut);
        assert_eq!(win32_error_to_errno(995), Errno::Canceled);
        assert_eq!(win32_error_to_errno(1460), Errno::TimedOut);
        assert_eq!(win32_error_to_errno(10054), Errno::ConnReset);
        assert_eq!(win32_error_to_errno(65_000), Errno::Unlisted(65_000));
    }

    fn write_u16(buf: &mut [u8], off: usize, v: u16) {
        buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
    }

    fn write_u32(buf: &mut [u8], off: usize, v: u32) {
        buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
    }

    /// Builds a valid synthetic PE32+ image in a stack buffer (`SizeOfHeaders = 512`,
    /// one readable `.rdata` section at RVA `0x200` / file offset `0x200` / size `0x200`,
    /// `SizeOfImage = 0x400`). Optionally populates `IMAGE_DEBUG_DIRECTORY` + `RSDS`.
    fn build_synthetic_pe64(rsds_guid_age: Option<&[u8; 20]>, timestamp: u32, size_of_image: u32) -> [u8; 1024] {
        let mut img = [0u8; 1024];
        // DOS header: MZ + e_lfanew = 64
        write_u16(&mut img, 0, PE_DOS_SIGNATURE);
        write_u32(&mut img, 0x3C, 64);

        // NT signature: PE\0\0 at 64
        write_u32(&mut img, 64, PE_NT_SIGNATURE);

        // COFF header at 68..88 (Machine=AMD64, NumberOfSections=1, SizeOfOptionalHeader=240)
        write_u16(&mut img, 68, 0x8664);
        write_u16(&mut img, 70, 1);
        write_u32(&mut img, 72, timestamp);
        write_u16(&mut img, 84, 240);
        write_u16(&mut img, 86, 0x0022); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE

        // Optional header PE32+ at 88..328
        write_u16(&mut img, 88, PE32PLUS_OPT_SIGNATURE);
        img[90] = 14; // MajorLinkerVersion
        img[91] = 40; // MinorLinkerVersion
        write_u32(&mut img, 88 + 16, 0x1000); // AddressOfEntryPoint
        write_u32(&mut img, 88 + 56, size_of_image); // SizeOfImage
        write_u32(&mut img, 88 + 60, 512); // SizeOfHeaders
        write_u32(&mut img, 88 + 64, 0x1234_5678); // CheckSum
        write_u32(&mut img, 88 + 108, 16); // NumberOfRvaAndSizes

        // Section 0 (".rdata") at 328..368: VirtualSize=512, VirtualAddress=512, RawSize=512, RawPtr=512
        img[328..334].copy_from_slice(b".rdata");
        write_u32(&mut img, 328 + 8, 512);
        write_u32(&mut img, 328 + 12, 512);
        write_u32(&mut img, 328 + 16, 512);
        write_u32(&mut img, 328 + 20, 512);
        write_u32(&mut img, 328 + 36, IMAGE_SCN_MEM_READ | 0x0000_0040);

        if let Some(id) = rsds_guid_age {
            // DataDirectory[6] (Debug) at opt_off + 112 + 48 = 88 + 160 = 248
            // Place two entries (REPRO then CODEVIEW) at RVA 512 (size 56), RSDS record at RVA 600.
            write_u32(&mut img, 88 + 160, 512);
            write_u32(&mut img, 88 + 164, 56);

            // Entry 0 at 512: Type = 16 (REPRO, non-CodeView)
            write_u32(&mut img, 512 + 12, 16);
            write_u32(&mut img, 512 + 16, 4);
            write_u32(&mut img, 512 + 20, 580);
            write_u32(&mut img, 512 + 24, 580);

            // Entry 1 at 540: Type = 2 (CODEVIEW), SizeOfData = 32, RVA = 600, RawPtr = 600
            write_u32(&mut img, 540 + 12, IMAGE_DEBUG_TYPE_CODEVIEW);
            write_u32(&mut img, 540 + 16, 32);
            write_u32(&mut img, 540 + 20, 600);
            write_u32(&mut img, 540 + 24, 600);

            // CodeView RSDS record at 600: "RSDS" + 16-byte GUID + 4-byte Age + "a.pdb\0"
            write_u32(&mut img, 600, CODEVIEW_RSDS_SIGNATURE);
            img[604..624].copy_from_slice(id);
            img[624..630].copy_from_slice(b"a.pdb\0");
        }
        img
    }

    #[test]
    fn pe64_rsds_extracts_exact_20_byte_id_in_memory_and_on_disk() {
        let want: [u8; 20] = [
            0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE,
            0xFF, 0x10, 0x03, 0x00, 0x00, 0x00,
        ];
        let img = build_synthetic_pe64(Some(&want), 0x6700_0001, 1024);
        assert!(parse_pe_build_id(&img) == Some(PeBuildId::CodeViewRsds(want)));
        assert!(parse_pe_file_build_id(&img) == Some(PeBuildId::CodeViewRsds(want)));

        // Verify RVA != file offset translation on disk (section at VA 0x2000, RawPtr 512).
        let mut disk = img;
        write_u32(&mut disk, 88 + 56, 0x3000); // SizeOfImage
        write_u32(&mut disk, 328 + 12, 0x2000); // .rdata VirtualAddress = 0x2000
        write_u32(&mut disk, 88 + 160, 0x2000); // Debug RVA = 0x2000
        write_u32(&mut disk, 540 + 20, 0x2058); // RSDS RVA = 0x2058 (file offset stays 600)
        assert!(parse_pe_file_build_id(&disk) == Some(PeBuildId::CodeViewRsds(want)));

        // Verify section readability check accepts .rdata and rejects unreadable section.
        let info = parse_pe_header_info(&disk).expect("valid PE headers");
        assert!(info.is_readable_rva_range(&disk, 0x2000, 56));
        let mut no_read = disk;
        write_u32(&mut no_read, 328 + 36, 0x0000_0040); // drop IMAGE_SCN_MEM_READ
        let info_nr = parse_pe_header_info(&no_read).expect("valid PE headers");
        assert!(!info_nr.is_readable_rva_range(&no_read, 0x2000, 56));
    }

    #[test]
    fn pe32_rsds_extracts_exact_20_byte_id() {
        let mut img = [0u8; 1024];
        write_u16(&mut img, 0, PE_DOS_SIGNATURE);
        write_u32(&mut img, 0x3C, 64);
        write_u32(&mut img, 64, PE_NT_SIGNATURE);
        write_u16(&mut img, 68, 0x014C); // i386
        write_u16(&mut img, 70, 1);
        write_u32(&mut img, 72, 0x6700_0002);
        write_u16(&mut img, 84, 224); // PE32 optional header size

        write_u16(&mut img, 88, PE32_OPT_SIGNATURE);
        write_u32(&mut img, 88 + 56, 1024); // SizeOfImage
        write_u32(&mut img, 88 + 60, 512); // SizeOfHeaders
        write_u32(&mut img, 88 + 92, 16); // NumberOfRvaAndSizes (PE32 offset 92)
        // Debug DataDirectory[6] for PE32 is at opt_off + 96 + 48 = 88 + 144
        write_u32(&mut img, 88 + 144, 512);
        write_u32(&mut img, 88 + 148, 28);

        // Section at 88 + 224 = 312
        img[312..318].copy_from_slice(b".rdata");
        write_u32(&mut img, 312 + 8, 512);
        write_u32(&mut img, 312 + 12, 512);
        write_u32(&mut img, 312 + 16, 512);
        write_u32(&mut img, 312 + 20, 512);
        write_u32(&mut img, 312 + 36, IMAGE_SCN_MEM_READ);

        let want = [0xABu8; 20];
        write_u32(&mut img, 512 + 12, IMAGE_DEBUG_TYPE_CODEVIEW);
        write_u32(&mut img, 512 + 16, 24);
        write_u32(&mut img, 512 + 20, 560);
        write_u32(&mut img, 512 + 24, 560);
        write_u32(&mut img, 560, CODEVIEW_RSDS_SIGNATURE);
        img[564..584].copy_from_slice(&want);

        assert!(parse_pe_build_id(&img) == Some(PeBuildId::CodeViewRsds(want)));
        assert!(parse_pe_file_build_id(&img) == Some(PeBuildId::CodeViewRsds(want)));
    }

    #[test]
    fn stripped_pe64_returns_deterministic_header_identity_sensitive_to_header_changes() {
        let base = build_synthetic_pe64(None, 0x6700_0010, 1024);
        let id_mem = parse_pe_build_id(&base).expect("stripped PE must still yield deterministic id");
        let id_disk = parse_pe_file_build_id(&base).expect("disk stripped PE must yield same id");
        assert!(matches!(id_mem, PeBuildId::HeaderIdentity(_)));
        assert!(id_mem == id_disk);
        assert_eq!(id_mem.as_bytes().len(), PE_HEADER_ID_LEN);

        // Changing TimeDateStamp must change the identity.
        let diff_ts = build_synthetic_pe64(None, 0x6700_0011, 1024);
        let id_ts = parse_pe_build_id(&diff_ts).expect("valid stripped PE");
        assert!(id_mem != id_ts);

        // Changing SizeOfImage must change the identity.
        let diff_sz = build_synthetic_pe64(None, 0x6700_0010, 2048);
        let id_sz = parse_pe_build_id(&diff_sz).expect("valid stripped PE");
        assert!(id_mem != id_sz);

        // Changing section header must change the identity.
        let mut diff_sec = base;
        diff_sec[328..334].copy_from_slice(b".text\0");
        let id_sec = parse_pe_build_id(&diff_sec).expect("valid stripped PE");
        assert!(id_mem != id_sec);
    }

    #[test]
    fn corrupt_truncated_and_oob_rva_pe_images_return_none_without_panicking() {
        assert!(parse_pe_build_id(&[]).is_none());
        assert!(parse_pe_build_id(&[0u8; 32]).is_none());

        let valid = build_synthetic_pe64(Some(&[0x42u8; 20]), 0x6700_0020, 1024);

        // Bad DOS magic
        let mut bad_mz = valid;
        write_u16(&mut bad_mz, 0, 0x4D5A);
        assert!(parse_pe_build_id(&bad_mz).is_none());

        // e_lfanew out of bounds / too small / huge
        let mut bad_lfanew = valid;
        write_u32(&mut bad_lfanew, 0x3C, 16);
        assert!(parse_pe_build_id(&bad_lfanew).is_none());
        write_u32(&mut bad_lfanew, 0x3C, 0xFFFF_FFF0);
        assert!(parse_pe_build_id(&bad_lfanew).is_none());

        // Bad PE\0\0 signature
        let mut bad_pe = valid;
        write_u32(&mut bad_pe, 64, 0xDEAD_BEEF);
        assert!(parse_pe_build_id(&bad_pe).is_none());

        // Bad Optional magic
        let mut bad_opt = valid;
        write_u16(&mut bad_opt, 88, 0x9999);
        assert!(parse_pe_build_id(&bad_opt).is_none());

        // Truncated before SizeOfHeaders
        assert!(parse_pe_build_id(&valid[..400]).is_none());

        // Truncated before debug directory / RSDS payload
        assert!(parse_pe_build_id(&valid[..520]).is_none());
        assert!(parse_pe_file_build_id(&valid[..520]).is_none());

        // OOB Debug directory RVA (overflow and past SizeOfImage)
        let mut oob_dir = valid;
        write_u32(&mut oob_dir, 88 + 160, 0xFFFF_FFF0);
        assert!(parse_pe_build_id(&oob_dir).is_none());
        write_u32(&mut oob_dir, 88 + 160, 2000);
        assert!(parse_pe_build_id(&oob_dir).is_none());

        // OOB CodeView AddressOfRawData (overflow and past SizeOfImage)
        let mut oob_cv = valid;
        write_u32(&mut oob_cv, 540 + 20, 0xFFFF_FFF0);
        assert!(parse_pe_build_id(&oob_cv).is_none());
        write_u32(&mut oob_cv, 540 + 20, 1010);
        assert!(parse_pe_build_id(&oob_cv).is_none());
    }

    #[test]
    fn utf16_to_utf8_encodes_ascii_unicode_surrogates_and_rejects_invalid_inputs() {
        // ASCII Windows path
        let ascii_u16 = [u16::from(b'C'), u16::from(b':'), u16::from(b'\\'), u16::from(b'a')];
        let mut out = [0u8; 32];
        let Ok(n) = utf16_to_utf8(&ascii_u16, &mut out) else {
            panic!("ASCII encodes");
        };
        assert_eq!(&out[..n], b"C:\\a");

        // 2-byte ('é' U+00E9), 3-byte ('中' U+4E2D), 4-byte surrogate pair ('🦀' U+1F980 = D83E DD80)
        let uni_u16 = [0x00E9u16, 0x4E2Du16, 0xD83Eu16, 0xDD80u16];
        let Ok(n2) = utf16_to_utf8(&uni_u16, &mut out) else {
            panic!("Unicode encodes");
        };
        assert_eq!(core::str::from_utf8(&out[..n2]), Ok("é中🦀"));

        // Exact-fit buffer succeeds; 1 byte short fails with BufferTooSmall.
        let mut exact = [0u8; 9];
        assert!(utf16_to_utf8(&uni_u16, &mut exact) == Ok(9));
        let mut short = [0u8; 8];
        assert!(utf16_to_utf8(&uni_u16, &mut short) == Err(Utf16DecodeError::BufferTooSmall));

        // Unpaired high surrogate and unpaired low surrogate fail cleanly.
        assert!(utf16_to_utf8(&[0xD83Eu16], &mut out) == Err(Utf16DecodeError::InvalidSurrogate));
        assert!(
            utf16_to_utf8(&[0xD83Eu16, u16::from(b'x')], &mut out)
                == Err(Utf16DecodeError::InvalidSurrogate)
        );
        assert!(utf16_to_utf8(&[0xDD80u16], &mut out) == Err(Utf16DecodeError::InvalidSurrogate));
    }
}
