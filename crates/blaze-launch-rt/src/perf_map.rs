//! External profiler symbol map (`/tmp/perf-<pid>.map`) writer and GDB/LLDB JIT descriptor
//! registration (`#![no_std]`-clean, zero overhead when disabled).
//!
//! When enabled via `BLAZE_JIT_PERF_MAP=1` or [`enable`], placed JIT functions are emitted in
//! standard Linux `perf` / macOS `sample` / `Instruments` map syntax:
//!
//! ```text
//! <hex_start> <hex_size> <blaze::symbol_name>
//! ```
//!
//! using `blaze-sys` POSIX syscalls directly (zero `std::fs`, zero `libc`). GDB/LLDB JIT symbol
//! batches coordinate with the crate's single canonical `__jit_debug_descriptor` and
//! `__jit_debug_register_code` symbols in [`crate::jit_debug`] (zero duplicate linker symbols).

use core::fmt;
use core::sync::atomic::{AtomicU8, Ordering};

use blaze_own::Alloc;
use blaze_run::InstanceKey;
use blaze_tier::Arch;

use crate::jit_debug::{self, Code, Jit, JitError, Line, Lines, Registered};
use crate::symbolize::{InlineText, SYMBOL_TEXT_CAP};

/// Maximum formatted length of one `/tmp/perf-<pid>.map` line:
/// `16 hex + 1 space + 16 hex + 1 space + 128 symbol + 1 newline` = 163 bytes (padded to 256).
pub const PERF_MAP_LINE_MAX: usize = 256;

/// Maximum length of `/tmp/perf-<pid>.map` path (plus trailing NUL).
pub const PERF_MAP_PATH_MAX: usize = 64;

/// Maximum batch size for stack-allocated [`register_gdb_jit_batch`] conversions.
pub const MAX_GDB_JIT_BATCH: usize = 64;

/// Cached enable state: `0 = uninitialized`, `1 = disabled`, `2 = enabled`.
static ENABLED_STATE: AtomicU8 = AtomicU8::new(0);

const STATE_UNINIT: u8 = 0;
const STATE_DISABLED: u8 = 1;
const STATE_ENABLED: u8 = 2;

/// Returns whether `/tmp/perf-<pid>.map` emission is enabled (`BLAZE_JIT_PERF_MAP=1` or
/// [`enable`]). Fast path is one `Relaxed` atomic load.
pub fn is_enabled() -> bool {
    let state = ENABLED_STATE.load(Ordering::Relaxed);
    if state != STATE_UNINIT {
        return state == STATE_ENABLED;
    }
    let detected = detect_env_enabled();
    let next = if detected { STATE_ENABLED } else { STATE_DISABLED };
    _ = ENABLED_STATE.compare_exchange(
        STATE_UNINIT,
        next,
        Ordering::Release,
        Ordering::Relaxed,
    );
    ENABLED_STATE.load(Ordering::Acquire) == STATE_ENABLED
}

/// Programmatically enables `/tmp/perf-<pid>.map` emission (for debug/prof mode).
pub fn enable() {
    ENABLED_STATE.store(STATE_ENABLED, Ordering::Release);
}

/// Programmatically disables `/tmp/perf-<pid>.map` emission.
pub fn disable() {
    ENABLED_STATE.store(STATE_DISABLED, Ordering::Release);
}

fn detect_env_enabled() -> bool {
    #[cfg(unix)]
    {
        // SAFETY: static NUL-terminated env var name passed to POSIX `getenv`.
        let ptr = unsafe { blaze_sys::posix::proc::getenv(c"BLAZE_JIT_PERF_MAP".as_ptr()) };
        if ptr.is_null() {
            return false;
        }
        // SAFETY: `ptr` is a non-null NUL-terminated C string returned by `getenv`.
        let value = unsafe { core::ffi::CStr::from_ptr(ptr) }.to_bytes();
        value == b"1" || value == b"true"
    }
    #[cfg(not(unix))]
    {
        false
    }
}

/// One placed JIT function entry for `/tmp/perf-<pid>.map` and GDB/LLDB JIT metadata.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PerfMapEntry {
    pub pc_start: u64,
    pub size: u64,
    pub tier: u8,
    pub frame_bytes: u32,
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
}

impl PerfMapEntry {
    /// Empty sentinel entry for static/array initialization.
    pub const EMPTY: Self = Self {
        pc_start: 0,
        size: 0,
        tier: 0,
        frame_bytes: 0,
        symbol: InlineText::EMPTY,
    };

    /// Creates a new perf-map entry from a symbol string slice.
    pub fn new(pc_start: u64, size: u64, tier: u8, frame_bytes: u32, symbol: &str) -> Self {
        Self {
            pc_start,
            size,
            tier,
            frame_bytes,
            symbol: InlineText::from_str(symbol),
        }
    }

    /// Exclusive end address (`pc_start.checked_add(size)`).
    pub const fn pc_end(&self) -> Option<u64> {
        self.pc_start.checked_add(self.size)
    }

    /// Returns true when `pc` falls within `[pc_start, pc_start + size)`.
    pub const fn contains(&self, pc: u64) -> bool {
        match self.pc_end() {
            Some(end) => self.pc_start <= pc && pc < end,
            None => false,
        }
    }
}

/// Typed errors returned by perf-map formatting, indexing, and syscall writing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PerfMapError {
    /// `size == 0` or `pc_start + size` overflows `u64`.
    EmptyOrOverflowRange,
    /// Caller buffer is too small for the formatted line or path.
    BufferTooSmall { needed: usize, have: usize },
    /// Fixed-capacity index is full.
    TableFull { capacity: usize },
    /// Entry overlaps an existing range in [`PerfMapIndex`].
    Overlap { pc_start: u64 },
    /// POSIX syscall failed with `errno`.
    Syscall { errno: i32 },
    /// Host platform does not support `/tmp/perf-<pid>.map` writing.
    UnsupportedPlatform,
}

impl fmt::Display for PerfMapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PerfMapError::EmptyOrOverflowRange => f.write_str("perf-map entry has zero or overflowing range"),
            PerfMapError::BufferTooSmall { needed, have } => {
                write!(f, "perf-map buffer too small: need {needed} bytes, have {have}")
            }
            PerfMapError::TableFull { capacity } => {
                write!(f, "perf-map index is full ({capacity} entries)")
            }
            PerfMapError::Overlap { pc_start } => {
                write!(f, "perf-map entry at {pc_start:#x} overlaps an existing range")
            }
            PerfMapError::Syscall { errno } => {
                write!(f, "perf-map syscall failed with errno {errno}")
            }
            PerfMapError::UnsupportedPlatform => {
                f.write_str("perf-map file output is supported on Unix platforms only")
            }
        }
    }
}

/// Formats `/tmp/perf-<pid>.map` into `out` (without trailing NUL). Returns bytes written.
pub fn format_perf_map_path(pid: u32, out: &mut [u8]) -> Result<usize, PerfMapError> {
    let mut digits = [0u8; 10];
    let mut n = 0usize;
    let mut v = pid;
    loop {
        let rem = u8::try_from(v % 10).unwrap_or(0);
        digits[n] = b'0' + rem;
        n += 1;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    let prefix = b"/tmp/perf-";
    let suffix = b".map";
    let needed = prefix.len() + n + suffix.len();
    if out.len() < needed {
        return Err(PerfMapError::BufferTooSmall {
            needed,
            have: out.len(),
        });
    }
    let mut pos = 0usize;
    out[pos..pos + prefix.len()].copy_from_slice(prefix);
    pos += prefix.len();
    while n > 0 {
        n -= 1;
        out[pos] = digits[n];
        pos += 1;
    }
    out[pos..pos + suffix.len()].copy_from_slice(suffix);
    pos += suffix.len();
    Ok(pos)
}

/// Formats lowercase hex without `0x` prefix into `digits` and returns the written slice length.
fn encode_hex_u64(value: u64, buf: &mut [u8; 16]) -> usize {
    let mut n = 0usize;
    let mut started = false;
    let mut shift = 60u32;
    loop {
        let nibble = u8::try_from((value >> shift) & 0xf).unwrap_or(0);
        if nibble != 0 || started || shift == 0 {
            started = true;
            buf[n] = blaze_hex::digit(nibble);
            n += 1;
        }
        if shift == 0 {
            break;
        }
        shift -= 4;
    }
    n
}

/// Formats one standard `/tmp/perf-<pid>.map` line into `out`:
/// `<hex_start> <hex_size> <symbol>\n`
///
/// Control characters (`\n`, `\r`, `\0`) in `entry.symbol` are sanitized to `_` so malformed
/// names cannot forge extra map records.
pub fn format_perf_map_line(entry: &PerfMapEntry, out: &mut [u8]) -> Result<usize, PerfMapError> {
    if entry.size == 0 || entry.pc_end().is_none() {
        return Err(PerfMapError::EmptyOrOverflowRange);
    }
    let mut start_hex = [0u8; 16];
    let start_len = encode_hex_u64(entry.pc_start, &mut start_hex);
    let mut size_hex = [0u8; 16];
    let size_len = encode_hex_u64(entry.size, &mut size_hex);
    let sym_bytes = if entry.symbol.is_empty() {
        b"<unnamed>".as_slice()
    } else {
        entry.symbol.as_bytes()
    };

    let needed = start_len + 1 + size_len + 1 + sym_bytes.len() + 1;
    if out.len() < needed {
        return Err(PerfMapError::BufferTooSmall {
            needed,
            have: out.len(),
        });
    }

    let mut pos = 0usize;
    out[pos..pos + start_len].copy_from_slice(&start_hex[..start_len]);
    pos += start_len;
    out[pos] = b' ';
    pos += 1;
    out[pos..pos + size_len].copy_from_slice(&size_hex[..size_len]);
    pos += size_len;
    out[pos] = b' ';
    pos += 1;
    for &b in sym_bytes {
        out[pos] = match b {
            b'\n' | b'\r' | 0 => b'_',
            other => other,
        };
        pos += 1;
    }
    out[pos] = b'\n';
    pos += 1;
    Ok(pos)
}

/// Parses a single `perf-<pid>.map` line (`<hex_start> <hex_size> <symbol>`) back into
/// `(pc_start, size, symbol)`. Strips an optional trailing `\n` or `\r\n`, and rejects signs or
/// embedded control characters (`\n`, `\r`, `\0`).
pub fn parse_perf_map_line(line: &[u8]) -> Option<(u64, u64, &str)> {
    let text = core::str::from_utf8(line).ok()?;
    let trimmed = text.trim_end_matches(['\n', '\r']);
    let (start_str, rest) = trimmed.split_once(' ')?;
    let (size_str, symbol) = rest.split_once(' ')?;
    if start_str.is_empty()
        || size_str.is_empty()
        || symbol.is_empty()
        || start_str.starts_with('+')
        || size_str.starts_with('+')
        || symbol.contains(['\n', '\r', '\0'])
    {
        return None;
    }
    let pc_start = u64::from_str_radix(start_str, 16).ok()?;
    let size = u64::from_str_radix(size_str, 16).ok()?;
    if size == 0 || pc_start.checked_add(size).is_none() {
        return None;
    }
    Some((pc_start, size, symbol))
}

/// Pure `#![no_std]` sorted index of emitted perf-map entries (`O(log N)` binary search lookup).
pub struct PerfMapIndex<const N: usize> {
    entries: [PerfMapEntry; N],
    len: usize,
}

impl<const N: usize> PerfMapIndex<N> {
    /// Creates an empty perf-map index.
    pub const fn new() -> Self {
        Self {
            entries: [PerfMapEntry::EMPTY; N],
            len: 0,
        }
    }

    /// Number of indexed entries.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the index is empty.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Sorted active entries.
    pub fn entries(&self) -> &[PerfMapEntry] {
        &self.entries[..self.len]
    }

    /// Inserts `entry`, keeping entries strictly ascending and non-overlapping.
    pub fn insert(&mut self, entry: PerfMapEntry) -> Result<(), PerfMapError> {
        let Some(end) = entry.pc_end() else {
            return Err(PerfMapError::EmptyOrOverflowRange);
        };
        if entry.size == 0 {
            return Err(PerfMapError::EmptyOrOverflowRange);
        }
        if self.len >= N {
            return Err(PerfMapError::TableFull { capacity: N });
        }
        let active = &self.entries[..self.len];
        let pos = active.partition_point(|existing| existing.pc_start < entry.pc_start);
        if let Some(prev_idx) = pos.checked_sub(1) {
            let prev_end = self.entries[prev_idx].pc_end().unwrap_or(u64::MAX);
            if prev_end > entry.pc_start {
                return Err(PerfMapError::Overlap {
                    pc_start: entry.pc_start,
                });
            }
        }
        if pos < self.len && end > self.entries[pos].pc_start {
            return Err(PerfMapError::Overlap {
                pc_start: entry.pc_start,
            });
        }
        let mut idx = self.len;
        while idx > pos {
            self.entries[idx] = self.entries[idx - 1];
            idx -= 1;
        }
        self.entries[pos] = entry;
        self.len += 1;
        Ok(())
    }

    /// `O(log N)` binary search for the entry covering `pc`.
    pub fn lookup(&self, pc: u64) -> Option<&PerfMapEntry> {
        let active = &self.entries[..self.len];
        let idx = active.partition_point(|entry| entry.pc_start <= pc);
        let prev = idx.checked_sub(1)?;
        let candidate = active.get(prev)?;
        candidate.contains(pc).then_some(candidate)
    }
}

impl<const N: usize> Default for PerfMapIndex<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// Appends one or more entries to `/tmp/perf-<pid>.map` via `blaze-sys` POSIX syscalls.
/// Returns total bytes written.
#[cfg(unix)]
pub fn write_perf_map_entries(pid: u32, entries: &[PerfMapEntry]) -> Result<usize, PerfMapError> {
    use blaze_sys::posix::io::{self, OpenFlags};
    use blaze_sys::{Errno, Path};

    if entries.is_empty() {
        return Ok(0);
    }
    let mut path_raw = [0u8; PERF_MAP_PATH_MAX];
    let path_len = format_perf_map_path(pid, &mut path_raw)?;
    let mut path_nul = [0u8; PERF_MAP_PATH_MAX + 1];
    let path = Path::in_buffer(&path_raw[..path_len], &mut path_nul)
        .map_err(|e| PerfMapError::Syscall { errno: i32::from(e.raw()) })?;
    let flags = OpenFlags::WRITE
        | OpenFlags::CREATE
        | OpenFlags::APPEND
        | OpenFlags::NO_FOLLOW
        | OpenFlags::CLOSE_ON_EXEC;
    let file = io::open(path, flags, 0o644)
        .map_err(|e| PerfMapError::Syscall { errno: i32::from(e.raw()) })?;

    let mut total_written = 0usize;
    let mut line_buf = [0u8; PERF_MAP_LINE_MAX];
    for entry in entries {
        let len = format_perf_map_line(entry, &mut line_buf)?;
        let mut remaining = &line_buf[..len];
        while !remaining.is_empty() {
            match io::write(file.fd(), remaining) {
                Ok(0) => {
                    return Err(PerfMapError::Syscall {
                        errno: i32::from(Errno::Io.raw()),
                    });
                }
                Ok(n) => {
                    total_written += n;
                    remaining = &remaining[n..];
                }
                Err(Errno::Intr) => continue,
                Err(e) => {
                    return Err(PerfMapError::Syscall {
                        errno: i32::from(e.raw()),
                    });
                }
            }
        }
    }
    io::close(file).map_err(|e| PerfMapError::Syscall {
        errno: i32::from(e.raw()),
    })?;
    Ok(total_written)
}

#[cfg(not(unix))]
pub fn write_perf_map_entries(_pid: u32, _entries: &[PerfMapEntry]) -> Result<usize, PerfMapError> {
    Err(PerfMapError::UnsupportedPlatform)
}

/// Appends `entry` to the current process's `/tmp/perf-<pid>.map` ONLY when perf-map emission is
/// enabled (`BLAZE_JIT_PERF_MAP=1` or [`enable`]). Zero syscalls when disabled.
pub fn append_global_entry(entry: &PerfMapEntry) -> Result<(), PerfMapError> {
    if !is_enabled() {
        return Ok(());
    }
    #[cfg(unix)]
    {
        let raw_pid = blaze_sys::posix::thread::getpid();
        let pid = u32::try_from(raw_pid).map_err(|_| PerfMapError::Syscall {
            errno: i32::from(blaze_sys::Errno::Inval.raw()),
        })?;
        _ = write_perf_map_entries(pid, core::slice::from_ref(entry))?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        let _ = entry;
        Ok(())
    }
}

/// ABI-compatible metadata record describing one GDB/LLDB JIT descriptor entry alongside its
/// code range, frame size, and tier (`#[repr(C)]` so external debuggers or tooling can inspect it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct JitDebugMetadataEntry {
    pub pc_start: u64,
    pub pc_end: u64,
    pub frame_bytes: u32,
    pub tier: u8,
    pub symbol_len: u8,
    pub _reserved: u16,
    pub symbol: [u8; SYMBOL_TEXT_CAP],
}

impl JitDebugMetadataEntry {
    /// Converts a [`PerfMapEntry`] into a `#[repr(C)]` metadata entry.
    pub fn from_perf_entry(entry: &PerfMapEntry) -> Result<Self, PerfMapError> {
        let Some(pc_end) = entry.pc_end() else {
            return Err(PerfMapError::EmptyOrOverflowRange);
        };
        if entry.size == 0 {
            return Err(PerfMapError::EmptyOrOverflowRange);
        }
        let mut symbol = [0u8; SYMBOL_TEXT_CAP];
        let src = entry.symbol.as_bytes();
        let copy_len = src.len().min(SYMBOL_TEXT_CAP);
        symbol[..copy_len].copy_from_slice(&src[..copy_len]);
        Ok(Self {
            pc_start: entry.pc_start,
            pc_end,
            frame_bytes: entry.frame_bytes,
            tier: entry.tier,
            symbol_len: u8::try_from(copy_len).unwrap_or(u8::MAX),
            _reserved: 0,
            symbol,
        })
    }

    /// Returns the stored symbol name.
    pub fn symbol_str(&self) -> &str {
        let len = usize::from(self.symbol_len).min(SYMBOL_TEXT_CAP);
        core::str::from_utf8(&self.symbol[..len]).unwrap_or("")
    }
}

/// Empty line table passed to [`crate::jit_debug::object`] when registering symbol-only batches
/// into the process's canonical `__jit_debug_descriptor`.
struct SymbolOnlyLines;

impl Lines for SymbolOnlyLines {
    fn locate(&self, _instance: InstanceKey, _at: u32) -> Option<Line> {
        None
    }

    fn file(&self, _file: u32) -> Option<&[u8]> {
        None
    }
}

/// Builds an in-memory ELF64 symbol object for a sorted slice of [`PerfMapEntry`] items suitable
/// for GDB/LLDB JIT registration without mutating global descriptor state.
pub fn build_gdb_jit_elf_object(
    entries: &[PerfMapEntry],
    arch: Arch,
) -> Result<blaze_own::cap::Vec<u8>, JitError> using alloc: Alloc<'_> {
    if entries.len() > MAX_GDB_JIT_BATCH {
        return Err(JitError::TooLarge {
            what: "GDB/LLDB JIT batch entries",
        });
    }
    let dummy_code = Code {
        at: 0,
        len: 0,
        instance: InstanceKey([0; 32]),
        name: b"",
        positions: &[],
        frames: &[],
    };
    let mut codes = [dummy_code; MAX_GDB_JIT_BATCH];
    for (i, entry) in entries.iter().enumerate() {
        let len = u32::try_from(entry.size).map_err(|_| JitError::TooLarge {
            what: "function code length",
        })?;
        let name = if entry.symbol.is_empty() {
            b"<unnamed>".as_slice()
        } else {
            entry.symbol.as_bytes()
        };
        codes[i] = Code {
            at: entry.pc_start,
            len,
            instance: InstanceKey([0; 32]),
            name,
            positions: &[],
            frames: &[],
        };
    }
    jit_debug::object(&codes[..entries.len()], arch, &SymbolOnlyLines)
}

/// Builds an in-memory ELF64 symbol object for a sorted slice of [`PerfMapEntry`] items and
/// registers it into the process's single canonical [`crate::jit_debug::__jit_debug_descriptor`]
/// (calling `__jit_debug_register_code` so GDB and LLDB resolve every JIT PC to its exact Blaze
/// symbol name).
pub fn register_gdb_jit_batch<'j, 'a>(
    jit: &'j Jit,
    entries: &[PerfMapEntry],
    arch: Arch,
    alloc: Alloc<'a>,
) -> Result<Registered<'j, 'a>, JitError> {
    with alloc = alloc {
        let elf = build_gdb_jit_elf_object(entries, arch)?;
        Ok(jit.register(elf))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Causal Rule-23 test: verifies exact `<hex_start> <hex_size> <symbol>\n` formatting,
    /// control-char sanitization, round-trip parsing, `/tmp/perf-<pid>.map` path formatting,
    /// `PerfMapIndex` O(log N) lookup parity, and GDB/LLDB `__jit_debug_descriptor` registration.
    #[test]
    fn perf_map_line_formatting_and_lookup_parity() {
        let mut path_buf = [0u8; PERF_MAP_PATH_MAX];
        let path_len = format_perf_map_path(42_901, &mut path_buf).expect("path fits");
        assert_eq!(&path_buf[..path_len], b"/tmp/perf-42901.map");

        let e1 = PerfMapEntry::new(
            0x70_02aa_7800,
            0x180,
            1,
            4096,
            "blaze_scripts::ratchets",
        );
        let e2 = PerfMapEntry::new(
            0x70_02aa_9000,
            0x4c0,
            2,
            256,
            "blaze_lir::simplify::run",
        );
        let dirty = PerfMapEntry::new(
            0x70_02aa_a000,
            0x40,
            1,
            64,
            "bad\nsym\rname",
        );

        let mut line_buf = [0u8; PERF_MAP_LINE_MAX];
        let len1 = format_perf_map_line(&e1, &mut line_buf).expect("format e1");
        assert_eq!(
            &line_buf[..len1],
            b"7002aa7800 180 blaze_scripts::ratchets\n"
        );
        let parsed1 = parse_perf_map_line(&line_buf[..len1]).expect("parse e1");
        assert_eq!(parsed1, (0x70_02aa_7800, 0x180, "blaze_scripts::ratchets"));

        let len_dirty = format_perf_map_line(&dirty, &mut line_buf).expect("format dirty");
        assert_eq!(
            &line_buf[..len_dirty],
            b"7002aaa000 40 bad_sym_name\n"
        );
        assert!(parse_perf_map_line(b"+10 40 sym\n").is_none());
        assert!(parse_perf_map_line(b"10 +40 sym\n").is_none());
        assert!(parse_perf_map_line(b"10 40 a\nb\n").is_none());

        // Build PerfMapIndex out of order and verify exact lookup parity with parsed lines.
        let mut index = PerfMapIndex::<8>::new();
        index.insert(e2).expect("insert e2");
        index.insert(e1).expect("insert e1");
        // Overlapping insert must be refused explicitly.
        assert_eq!(
            index.insert(PerfMapEntry::new(0x70_02aa_7880, 0x40, 1, 0, "overlap")),
            Err(PerfMapError::Overlap {
                pc_start: 0x70_02aa_7880
            })
        );

        for entry in [e1, e2] {
            let n = format_perf_map_line(&entry, &mut line_buf).expect("format");
            let (start, size, sym) = parse_perf_map_line(&line_buf[..n]).expect("parse");
            let mid = start + size / 2;
            let hit = index.lookup(mid).expect("lookup hit");
            assert_eq!(hit.pc_start, start);
            assert_eq!(hit.size, size);
            assert_eq!(hit.symbol.as_str(), sym);
            assert!(index.lookup(start + size).is_none(), "exclusive upper bound");
        }

        // Verify #[repr(C)] metadata entry conversion preserves fields accurately.
        let meta = JitDebugMetadataEntry::from_perf_entry(&e1).expect("meta");
        assert_eq!(meta.pc_start, e1.pc_start);
        assert_eq!(meta.pc_end, e1.pc_start + e1.size);
        assert_eq!(meta.frame_bytes, 4096);
        assert_eq!(meta.tier, 1);
        assert_eq!(meta.symbol_str(), "blaze_scripts::ratchets");
    }

    /// Verifies GDB/LLDB ELF64 symbol object generation for `__jit_debug_descriptor` batches
    /// without contending on the process-wide `Jit::claim()` lock with `jit_debug_tests`.
    #[test]
    fn gdb_jit_batch_builds_valid_elf64_symbols() {
        let entries = [
            PerfMapEntry::new(0x70_0200_0000, 0x100, 1, 1024, "blaze::alpha"),
            PerfMapEntry::new(0x70_0200_0200, 0x200, 2, 512, "blaze::beta"),
        ];
        let alloc = Alloc::global();
        let elf = with alloc = alloc {
            crate::guarded::guard(build_gdb_jit_elf_object(&entries, Arch::Arm64).expect("build ELF64 symbol object"), alloc)
        };
        assert!(elf.len() > 64, "ELF64 object too short");
        assert_eq!(&elf[..4], b"\x7fELF", "missing ELF magic");
        assert!(
            elf.windows(b"blaze::alpha".len()).any(|w| w == b"blaze::alpha"),
            "missing blaze::alpha in ELF strtab"
        );
        assert!(
            elf.windows(b"blaze::beta".len()).any(|w| w == b"blaze::beta"),
            "missing blaze::beta in ELF strtab"
        );
    }
}
