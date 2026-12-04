//! Pure `#![no_std]` Windows contract validators, error mappings, and binary record parsers.
//!
//! Compiled on every host target (macOS, Linux, Windows) so path-confinement invariants,
//! Win32-to-`Errno` conversions, `FILETIME`/QPC clock arithmetic, `ReadDirectoryChangesW`
//! (`FILE_NOTIFY_INFORMATION`) record decoding, and WHPX guest-RAM bounds checks are unit-tested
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
}
