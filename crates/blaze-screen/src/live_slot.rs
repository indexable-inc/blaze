//! Stateless fixed-size binary live-slot record (`#![no_std]`, zero alloc, `#![forbid(unsafe_code)]`).
//!
//! Each running Blaze command (`check`, `build`, `run`, `test`, `top`) publishes one 512-byte
//! little-endian [`LiveSlot`] record at `<blaze_home>/v2/live/<pid>.slot` and unlinks it on exit.
//! `blaze top` scans the directory, validates liveness + OS `start_time_ns` (preventing PID-reuse
//! collisions), reaps dead stale `.slot` files, and enriches every live slot with fresh OS
//! footprint/RSS/CPU/IO counters — zero daemon, zero persistent state.

use core::fmt;

/// Magic header identifying a Blaze live-slot record (`"BLZV"`).
pub const LIVE_SLOT_MAGIC: [u8; 4] = *b"BLZV";
/// Current little-endian wire schema version.
pub const LIVE_SLOT_VERSION: u16 = 1;
/// Exact fixed wire size of one encoded [`LiveSlot`] record in bytes.
pub const SLOT_BYTES: usize = 512;

/// Maximum UTF-8 payload bytes stored inline for [`LiveSlot::phase`].
pub const SLOT_PHASE_BYTES: usize = 32;
/// Maximum UTF-8 payload bytes stored inline for [`LiveSlot::target`].
pub const SLOT_TARGET_BYTES: usize = 96;
/// Maximum UTF-8 payload bytes stored inline for [`LiveSlot::workspace`].
pub const SLOT_WORKSPACE_BYTES: usize = 256;

/// Bitflag indicating JIT-on-call execution/build mode.
pub const LIVE_FLAG_JIT: u8 = 1 << 0;
/// Bitflag indicating AOT native export mode.
pub const LIVE_FLAG_AOT: u8 = 1 << 1;
/// Bitflag indicating live hot-reload mode (`blaze run --live`).
pub const LIVE_FLAG_LIVE_RELOAD: u8 = 1 << 2;

/// Command kind recorded in a [`LiveSlot`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
#[repr(u8)]
pub enum LiveKind {
    #[default]
    Unknown = 0,
    Check = 1,
    Build = 2,
    Run = 3,
    Test = 4,
    Top = 5,
}

impl LiveKind {
    /// Decodes a wire `u8` tag into a [`LiveKind`].
    pub const fn from_u8(raw: u8) -> LiveKind {
        match raw {
            1 => LiveKind::Check,
            2 => LiveKind::Build,
            3 => LiveKind::Run,
            4 => LiveKind::Test,
            5 => LiveKind::Top,
            _ => LiveKind::Unknown,
        }
    }

    /// Wire `u8` tag for this command kind.
    pub const fn as_u8(self) -> u8 {
        match self {
            LiveKind::Unknown => 0,
            LiveKind::Check => 1,
            LiveKind::Build => 2,
            LiveKind::Run => 3,
            LiveKind::Test => 4,
            LiveKind::Top => 5,
        }
    }

    /// Short canonical display label for tables and structured output.
    pub const fn label(self) -> &'static str {
        match self {
            LiveKind::Unknown => "unknown",
            LiveKind::Check => "check",
            LiveKind::Build => "build",
            LiveKind::Run => "run",
            LiveKind::Test => "test",
            LiveKind::Top => "top",
        }
    }
}

impl fmt::Display for LiveKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Inline zero-padded UTF-8 string of up to `N` bytes (`N <= 65535`), zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotStr<const N: usize> {
    bytes: [u8; N],
    len: u16,
}

impl<const N: usize> SlotStr<N> {
    /// Empty inline string.
    pub const EMPTY: Self = Self { bytes: [0u8; N], len: 0 };

    /// Copies the longest valid UTF-8 prefix of `src` fitting in `N` bytes.
    pub fn from_prefix(src: &str) -> Self {
        let mut out = Self::EMPTY;
        let max = N.min(usize::from(u16::MAX));
        let mut take = src.len().min(max);
        while take > 0 && !src.is_char_boundary(take) {
            take -= 1;
        }
        if let (Some(dst), Some(input)) = (out.bytes.get_mut(..take), src.as_bytes().get(..take)) {
            dst.copy_from_slice(input);
            out.len = u16::try_from(take).unwrap_or(0);
        }
        out
    }

    /// Copies the longest valid UTF-8 suffix (tail) of `src` fitting in `N` bytes — ideal for
    /// long workspace paths so the repository leaf name stays visible.
    pub fn from_tail(src: &str) -> Self {
        let max = N.min(usize::from(u16::MAX));
        if src.len() <= max {
            return Self::from_prefix(src);
        }
        let mut from = src.len().saturating_sub(max);
        while from < src.len() && !src.is_char_boundary(from) {
            from += 1;
        }
        Self::from_prefix(src.get(from..).unwrap_or(""))
    }

    /// Borrows the stored UTF-8 string.
    pub fn as_str(&self) -> &str {
        self.bytes
            .get(..usize::from(self.len))
            .and_then(|s| core::str::from_utf8(s).ok())
            .unwrap_or("")
    }

    /// Stored byte length (`<= N`).
    pub const fn len(&self) -> usize {
        crate::u16_to_usize(self.len)
    }

    /// Whether zero bytes are stored.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Writes `u16` little-endian length followed by `N` zero-padded payload bytes into `dst`.
    fn write_wire(&self, dst: &mut [u8]) {
        let (len_slot, payload_slot) = dst.split_at_mut(2);
        len_slot.copy_from_slice(&self.len.to_le_bytes());
        if let Some(target) = payload_slot.get_mut(..N) {
            target.copy_from_slice(&self.bytes);
        }
    }

    /// Decodes a `u16` little-endian length + `N` bytes, rejecting lengths `> N` or invalid UTF-8.
    fn read_wire(src: &[u8]) -> Option<Self> {
        let (len_bytes, rest) = src.split_at_checked(2)?;
        let len_arr: [u8; 2] = len_bytes.try_into().ok()?;
        let len = u16::from_le_bytes(len_arr);
        let len_usize = usize::from(len);
        if len_usize > N {
            return None;
        }
        let payload = rest.get(..N)?;
        let valid_slice = payload.get(..len_usize)?;
        core::str::from_utf8(valid_slice).ok()?;
        let mut bytes = [0u8; N];
        if let Some(dst) = bytes.get_mut(..len_usize) {
            dst.copy_from_slice(valid_slice);
        }
        Some(Self { bytes, len })
    }
}

impl<const N: usize> Default for SlotStr<N> {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl<const N: usize> fmt::Display for SlotStr<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Fixed-size stateless process status record persisted at `<blaze_home>/v2/live/<pid>.slot`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LiveSlot {
    pub pid: u32,
    pub ppid: u32,
    /// OS-reported process start time in nanoseconds to guard against PID-reuse collisions.
    pub start_time_ns: u64,
    /// Unix wall-clock milliseconds when the command started.
    pub started_ms: u64,
    /// Unix wall-clock milliseconds when this slot was last updated.
    pub updated_ms: u64,
    /// Command kind (`Check`, `Build`, `Run`, `Test`, `Top`, `Unknown`).
    pub kind: LiveKind,
    /// Execution/mode bitflags (`LIVE_FLAG_JIT`, `LIVE_FLAG_AOT`, `LIVE_FLAG_LIVE_RELOAD`).
    pub flags: u8,
    /// Process aggregate CPU% scaled by 10 (`1425` = `142.5%`).
    pub cpu_pct_x10: u32,
    /// Live OS thread count (0 if not yet sampled).
    pub threads: u32,
    /// Physical memory footprint in bytes (Rule 50).
    pub footprint_bytes: u64,
    /// Resident set size (RSS) in bytes.
    pub rss_bytes: u64,
    /// Cumulative disk read bytes.
    pub read_bytes: u64,
    /// Cumulative disk write bytes.
    pub write_bytes: u64,
    /// Completed engine tasks (0 when not applicable).
    pub tasks_done: u32,
    /// Total planned engine tasks (0 when not applicable).
    pub tasks_total: u32,
    /// Current build/execution phase (up to 32 UTF-8 bytes).
    pub phase: SlotStr<SLOT_PHASE_BYTES>,
    /// Package/binary/test target name (up to 96 UTF-8 bytes).
    pub target: SlotStr<SLOT_TARGET_BYTES>,
    /// Workspace directory path (up to 256 UTF-8 bytes).
    pub workspace: SlotStr<SLOT_WORKSPACE_BYTES>,
}

// Wire layout verification:
//   Header fields: 4 (magic) + 2 (version) + 1 (kind) + 1 (flags)
//                + 4 (pid) + 4 (ppid) + 8 (start_time_ns) + 8 (started_ms) + 8 (updated_ms)
//                + 4 (cpu_pct_x10) + 4 (tasks_done) + 4 (tasks_total) + 4 (threads)
//                + 8 (footprint_bytes) + 8 (rss_bytes) + 8 (read_bytes) + 8 (write_bytes)
//                = 88 bytes
//   Strings:       (2 + 32) + (2 + 96) + (2 + 256) = 390 bytes
//   Total used:    88 + 390 = 478 bytes; bytes 478..512 (34 B) reserved zero.
const HEADER_WIRE_BYTES: usize = 88;
const PHASE_WIRE_BYTES: usize = 2 + SLOT_PHASE_BYTES;
const TARGET_WIRE_BYTES: usize = 2 + SLOT_TARGET_BYTES;
const WORKSPACE_WIRE_BYTES: usize = 2 + SLOT_WORKSPACE_BYTES;
const USED_WIRE_BYTES: usize =
    HEADER_WIRE_BYTES + PHASE_WIRE_BYTES + TARGET_WIRE_BYTES + WORKSPACE_WIRE_BYTES;
const _: () = assert!(USED_WIRE_BYTES <= SLOT_BYTES);

impl LiveSlot {
    /// Zeroed slot with `pid = 0` (set `pid` before encoding).
    pub const EMPTY: LiveSlot = LiveSlot {
        pid: 0,
        ppid: 0,
        start_time_ns: 0,
        started_ms: 0,
        updated_ms: 0,
        kind: LiveKind::Unknown,
        flags: 0,
        cpu_pct_x10: 0,
        threads: 0,
        footprint_bytes: 0,
        rss_bytes: 0,
        read_bytes: 0,
        write_bytes: 0,
        tasks_done: 0,
        tasks_total: 0,
        phase: SlotStr::EMPTY,
        target: SlotStr::EMPTY,
        workspace: SlotStr::EMPTY,
    };

    /// Sets [`Self::phase`] (prefix-truncated at UTF-8 boundary to 32 bytes).
    pub fn set_phase(&mut self, s: &str) {
        self.phase = SlotStr::from_prefix(s);
    }

    /// Sets [`Self::target`] (prefix-truncated at UTF-8 boundary to 96 bytes).
    pub fn set_target(&mut self, s: &str) {
        self.target = SlotStr::from_prefix(s);
    }

    /// Sets [`Self::workspace`] (tail-preserving at UTF-8 boundary to 256 bytes).
    pub fn set_workspace(&mut self, s: &str) {
        self.workspace = SlotStr::from_tail(s);
    }

    /// Current phase text.
    pub fn phase_str(&self) -> &str {
        self.phase.as_str()
    }

    /// Target label text.
    pub fn target_str(&self) -> &str {
        self.target.as_str()
    }

    /// Workspace path text.
    pub fn workspace_str(&self) -> &str {
        self.workspace.as_str()
    }

    /// Encodes this [`LiveSlot`] into an exact 512-byte little-endian binary record.
    pub fn encode(&self, out: &mut [u8; SLOT_BYTES]) {
        out.fill(0);
        let mut rest: &mut [u8] = out;

        let write_slice = |cursor: &mut &mut [u8], src: &[u8]| {
            let cur = core::mem::take(cursor);
            let (head, tail) = cur.split_at_mut(src.len());
            head.copy_from_slice(src);
            *cursor = tail;
        };

        write_slice(&mut rest, &LIVE_SLOT_MAGIC);
        write_slice(&mut rest, &LIVE_SLOT_VERSION.to_le_bytes());
        write_slice(&mut rest, &[self.kind.as_u8(), self.flags]);
        write_slice(&mut rest, &self.pid.to_le_bytes());
        write_slice(&mut rest, &self.ppid.to_le_bytes());
        write_slice(&mut rest, &self.start_time_ns.to_le_bytes());
        write_slice(&mut rest, &self.started_ms.to_le_bytes());
        write_slice(&mut rest, &self.updated_ms.to_le_bytes());
        write_slice(&mut rest, &self.cpu_pct_x10.to_le_bytes());
        write_slice(&mut rest, &self.tasks_done.to_le_bytes());
        write_slice(&mut rest, &self.tasks_total.to_le_bytes());
        write_slice(&mut rest, &self.threads.to_le_bytes());
        write_slice(&mut rest, &self.footprint_bytes.to_le_bytes());
        write_slice(&mut rest, &self.rss_bytes.to_le_bytes());
        write_slice(&mut rest, &self.read_bytes.to_le_bytes());
        write_slice(&mut rest, &self.write_bytes.to_le_bytes());

        let (phase_buf, rest) = rest.split_at_mut(PHASE_WIRE_BYTES);
        self.phase.write_wire(phase_buf);
        let (target_buf, rest) = rest.split_at_mut(TARGET_WIRE_BYTES);
        self.target.write_wire(target_buf);
        let (ws_buf, _reserved) = rest.split_at_mut(WORKSPACE_WIRE_BYTES);
        self.workspace.write_wire(ws_buf);
    }

    /// Decodes a 512-byte little-endian binary record, returning `None` on wrong length, bad
    /// magic/version, zero PID, out-of-range string length, or invalid UTF-8.
    pub fn decode(bytes: &[u8]) -> Option<LiveSlot> {
        if bytes.len() != SLOT_BYTES {
            return None;
        }
        let mut cur = bytes;

        let magic = take_slice(&mut cur, 4)?;
        if magic != LIVE_SLOT_MAGIC {
            return None;
        }
        let version = take_u16(&mut cur)?;
        if version != LIVE_SLOT_VERSION {
            return None;
        }
        let kind_flags = take_slice(&mut cur, 2)?;
        let kind = LiveKind::from_u8(*kind_flags.first()?);
        let flags = *kind_flags.get(1)?;
        let pid = take_u32(&mut cur)?;
        if pid == 0 {
            return None;
        }
        let ppid = take_u32(&mut cur)?;
        let start_time_ns = take_u64(&mut cur)?;
        let started_ms = take_u64(&mut cur)?;
        let updated_ms = take_u64(&mut cur)?;
        let cpu_pct_x10 = take_u32(&mut cur)?;
        let tasks_done = take_u32(&mut cur)?;
        let tasks_total = take_u32(&mut cur)?;
        let threads = take_u32(&mut cur)?;
        let footprint_bytes = take_u64(&mut cur)?;
        let rss_bytes = take_u64(&mut cur)?;
        let read_bytes = take_u64(&mut cur)?;
        let write_bytes = take_u64(&mut cur)?;

        let phase = SlotStr::<SLOT_PHASE_BYTES>::read_wire(take_slice(&mut cur, PHASE_WIRE_BYTES)?)?;
        let target = SlotStr::<SLOT_TARGET_BYTES>::read_wire(take_slice(&mut cur, TARGET_WIRE_BYTES)?)?;
        let workspace =
            SlotStr::<SLOT_WORKSPACE_BYTES>::read_wire(take_slice(&mut cur, WORKSPACE_WIRE_BYTES)?)?;

        Some(LiveSlot {
            pid,
            ppid,
            start_time_ns,
            started_ms,
            updated_ms,
            kind,
            flags,
            cpu_pct_x10,
            threads,
            footprint_bytes,
            rss_bytes,
            read_bytes,
            write_bytes,
            tasks_done,
            tasks_total,
            phase,
            target,
            workspace,
        })
    }
}

fn take_slice<'a>(cursor: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, tail) = cursor.split_at_checked(n)?;
    *cursor = tail;
    Some(head)
}

fn take_u16(cursor: &mut &[u8]) -> Option<u16> {
    let arr: [u8; 2] = take_slice(cursor, 2)?.try_into().ok()?;
    Some(u16::from_le_bytes(arr))
}

fn take_u32(cursor: &mut &[u8]) -> Option<u32> {
    let arr: [u8; 4] = take_slice(cursor, 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

fn take_u64(cursor: &mut &[u8]) -> Option<u64> {
    let arr: [u8; 8] = take_slice(cursor, 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(arr))
}

impl Default for LiveSlot {
    fn default() -> Self {
        Self::EMPTY
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_slot_round_trips_all_fields_exactly() {
        let mut slot = LiveSlot {
            pid: 42190,
            ppid: 1234,
            start_time_ns: 1_764_800_123_456_789_000,
            started_ms: 1_764_800_123_456,
            updated_ms: 1_764_800_128_901,
            kind: LiveKind::Build,
            flags: LIVE_FLAG_JIT | LIVE_FLAG_LIVE_RELOAD,
            cpu_pct_x10: 1425,
            threads: 18,
            footprint_bytes: 512 * 1024 * 1024,
            rss_bytes: 640 * 1024 * 1024,
            read_bytes: 120_000_000,
            write_bytes: 45_000_000,
            tasks_done: 142,
            tasks_total: 256,
            ..LiveSlot::EMPTY
        };
        slot.set_phase("bodies");
        slot.set_target("blaze-cli");
        slot.set_workspace("/Volumes/Projects/blaze");

        let mut raw = [0xAAu8; SLOT_BYTES];
        slot.encode(&mut raw);
        assert_eq!(&raw[..4], &LIVE_SLOT_MAGIC);
        assert_eq!(u16::from_le_bytes([raw[4], raw[5]]), LIVE_SLOT_VERSION);

        let decoded = LiveSlot::decode(&raw).expect("valid slot decodes");
        assert_eq!(decoded, slot);
        assert_eq!(decoded.phase_str(), "bodies");
        assert_eq!(decoded.target_str(), "blaze-cli");
        assert_eq!(decoded.workspace_str(), "/Volumes/Projects/blaze");
    }

    #[test]
    fn live_slot_truncates_utf8_cleanly_and_handles_max_lengths() {
        // 32-byte UTF-8 boundary test with 4-byte emoji ('🔥' = 4 bytes).
        let emoji_phase = "🔥🔥🔥🔥🔥🔥🔥🔥🔥"; // 36 bytes -> truncates cleanly to 32 bytes (8 emojis).
        let mut slot = LiveSlot { pid: 7, kind: LiveKind::Run, ..LiveSlot::EMPTY };
        slot.set_phase(emoji_phase);
        assert_eq!(slot.phase.len(), 32);
        assert_eq!(slot.phase_str(), "🔥🔥🔥🔥🔥🔥🔥🔥");

        // Workspace longer than 256 bytes keeps the tail cleanly at a UTF-8 boundary.
        let mut long_ws = [b'a'; 300];
        long_ws[295..300].copy_from_slice(b"/repo");
        let ws_str = core::str::from_utf8(&long_ws).unwrap();
        slot.set_workspace(ws_str);
        assert_eq!(slot.workspace.len(), 256);
        assert!(slot.workspace_str().ends_with("/repo"));

        let mut raw = [0u8; SLOT_BYTES];
        slot.encode(&mut raw);
        assert_eq!(LiveSlot::decode(&raw), Some(slot));
    }

    #[test]
    fn live_slot_rejects_corrupt_magic_version_length_pid_and_utf8() {
        let mut valid = LiveSlot { pid: 99, kind: LiveKind::Test, ..LiveSlot::EMPTY };
        valid.set_phase("running");
        let mut raw = [0u8; SLOT_BYTES];
        valid.encode(&mut raw);

        // Wrong length
        assert_eq!(LiveSlot::decode(&raw[..SLOT_BYTES - 1]), None);
        assert_eq!(LiveSlot::decode(&[]), None);

        // Bad magic
        let mut bad_magic = raw;
        bad_magic[0] = b'X';
        assert_eq!(LiveSlot::decode(&bad_magic), None);

        // Bad version
        let mut bad_ver = raw;
        bad_ver[4] = 99;
        assert_eq!(LiveSlot::decode(&bad_ver), None);

        // Zero PID
        let mut zero_pid = raw;
        zero_pid[8..12].copy_from_slice(&0u32.to_le_bytes());
        assert_eq!(LiveSlot::decode(&zero_pid), None);

        // Out-of-bounds string length prefix for phase (> 32)
        let mut bad_len = raw;
        bad_len[HEADER_WIRE_BYTES..HEADER_WIRE_BYTES + 2].copy_from_slice(&33u16.to_le_bytes());
        assert_eq!(LiveSlot::decode(&bad_len), None);

        // Invalid UTF-8 bytes in phase
        let mut bad_utf8 = raw;
        bad_utf8[HEADER_WIRE_BYTES..HEADER_WIRE_BYTES + 2].copy_from_slice(&2u16.to_le_bytes());
        bad_utf8[HEADER_WIRE_BYTES + 2] = 0xFF;
        bad_utf8[HEADER_WIRE_BYTES + 3] = 0xFE;
        assert_eq!(LiveSlot::decode(&bad_utf8), None);
    }
}
