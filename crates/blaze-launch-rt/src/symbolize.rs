//! Signal-safe JIT code symbolization, bounded frame-pointer walking, stack-overflow root-cause
//! blame, and actionable fault classification (`#![no_std]`-clean, zero heap allocations).
//!
//! Two complementary tables share the [`CodeLookup`] interface:
//! - [`JitCodeTable`]: pure sans-IO sorted table (`O(log N)` binary search via `partition_point`,
//!   `O(1)` ascending append) for deterministic unit tests and local callers.
//! - [`GlobalJitCodeTable`]: wait-free, async-signal-safe process-wide table backed by
//!   demand-paged `mmap` memory on Unix (`GLOBAL_LANES` monotonically-sorted append-only lanes
//!   + bounded overflow and evicted-range lanes). Every slot lives in `UnsafeCell`; readers take
//!   only `&GlobalStorage` with `Acquire` loads and `O(log N)` binary search — zero locks, zero
//!   spinning, zero allocations, and zero `&mut`/`&` aliasing.

use core::cell::UnsafeCell;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};

/// Maximum number of frames walked by [`walk_jit_frames`].
pub const MAX_WALK_FRAMES: usize = 128;

/// Maximum UTF-8 byte capacity for an inline function symbol name.
pub const SYMBOL_TEXT_CAP: usize = 128;

/// Maximum UTF-8 byte capacity for an inline source file path.
pub const FILE_TEXT_CAP: usize = 128;

/// Guard-page proximity window below `stack_low` used to classify stack-guard overflows
/// (covers large single-frame stack probes / `sub sp, sp, #imm` prologues up to 256 KiB).
pub const STACK_GUARD_ZONE_BYTES: usize = 256 * 1024;

/// Maximum distinct symbols aggregated during signal-safe stack-overflow blame analysis.
/// Each compact [`BlameSlot`] is 40 bytes, so 32 slots consume only 1.25 KiB on the signal stack.
const MAX_BLAME_BUCKETS: usize = 32;

/// Fixed-capacity UTF-8 text stored inline so every metadata row is `Copy`, signal-safe, and
/// requires zero heap allocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct InlineText<const CAP: usize> {
    bytes: [u8; CAP],
    len: u16,
}

impl<const CAP: usize> InlineText<CAP> {
    /// Empty inline text.
    pub const EMPTY: Self = Self { bytes: [0; CAP], len: 0 };

    /// Copies `text`, truncating cleanly at a UTF-8 character boundary if longer than `CAP`
    /// (clamped to `u16::MAX` so the stored length is always exact).
    pub fn from_str(text: &str) -> Self {
        let max_len = CAP.min(usize::from(u16::MAX));
        let mut len = text.len().min(max_len);
        while len > 0 && !text.is_char_boundary(len) {
            len -= 1;
        }
        let mut bytes = [0u8; CAP];
        bytes[..len].copy_from_slice(&text.as_bytes()[..len]);
        Self {
            bytes,
            len: u16::try_from(len).unwrap_or(u16::MAX),
        }
    }

    /// Returns the stored UTF-8 slice.
    pub fn as_str(&self) -> &str {
        let len = usize::from(self.len).min(CAP);
        core::str::from_utf8(&self.bytes[..len]).unwrap_or("")
    }

    /// Returns the raw UTF-8 bytes.
    pub fn as_bytes(&self) -> &[u8] {
        self.as_str().as_bytes()
    }

    /// Returns true when no bytes are stored.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl<const CAP: usize> Default for InlineText<CAP> {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl<const CAP: usize> fmt::Debug for InlineText<CAP> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<const CAP: usize> fmt::Display for InlineText<CAP> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Execution tier tag for a placed JIT code range.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum JitCodeTier {
    Interp = 0,
    Tier1 = 1,
    Tier2 = 2,
}

impl JitCodeTier {
    /// Encodes the tier as its `u8` representation.
    pub const fn to_u8(self) -> u8 {
        match self {
            JitCodeTier::Interp => 0,
            JitCodeTier::Tier1 => 1,
            JitCodeTier::Tier2 => 2,
        }
    }

    /// Decodes a raw `u8` tier tag.
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(JitCodeTier::Interp),
            1 => Some(JitCodeTier::Tier1),
            2 => Some(JitCodeTier::Tier2),
            _ => None,
        }
    }

    /// Short human-readable label used in symbolized crash traces.
    pub const fn label(self) -> &'static str {
        match self {
            JitCodeTier::Interp => "Interp",
            JitCodeTier::Tier1 => "Tier1",
            JitCodeTier::Tier2 => "Tier2",
        }
    }
}

/// One placed JIT function entry in the signal-safe code symbol table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JitCodeEntry {
    pub pc_start: usize,
    pub pc_end: usize,
    pub frame_bytes: u32,
    pub tier: u8,
    pub item_key: [u8; 16],
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
    pub file: InlineText<FILE_TEXT_CAP>,
    pub line: u32,
}

impl JitCodeEntry {
    /// Empty sentinel entry for static/array initialization.
    pub const EMPTY: Self = Self {
        pc_start: 0,
        pc_end: 0,
        frame_bytes: 0,
        tier: 0,
        item_key: [0; 16],
        symbol: InlineText::EMPTY,
        file: InlineText::EMPTY,
        line: 0,
    };

    /// Constructs a new code entry from string slices.
    pub fn new(
        pc_start: usize,
        pc_end: usize,
        frame_bytes: u32,
        tier: JitCodeTier,
        item_key: [u8; 16],
        symbol: &str,
        file: &str,
        line: u32,
    ) -> Self {
        Self {
            pc_start,
            pc_end,
            frame_bytes,
            tier: tier.to_u8(),
            item_key,
            symbol: InlineText::from_str(symbol),
            file: InlineText::from_str(file),
            line,
        }
    }

    /// Returns true when `pc` lies inside `[pc_start, pc_end)`.
    pub const fn contains(&self, pc: usize) -> bool {
        self.pc_start <= pc && pc < self.pc_end
    }

    /// Human-readable tier name for this entry.
    pub const fn tier_label(&self) -> &'static str {
        match JitCodeTier::from_u8(self.tier) {
            Some(tier) => tier.label(),
            None => "UnknownTier",
        }
    }
}

/// Why inserting into [`JitCodeTable`] was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CodeTableError {
    /// `pc_start >= pc_end`.
    EmptyRange,
    /// Table has reached its fixed capacity.
    Full { capacity: usize },
    /// Range overlaps an existing entry.
    Overlap { pc_start: usize, pc_end: usize },
}

impl fmt::Display for CodeTableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            CodeTableError::EmptyRange => {
                f.write_str("JIT code entry has empty range (pc_start >= pc_end)")
            }
            CodeTableError::Full { capacity } => {
                write!(f, "JIT code table is full ({capacity} entries)")
            }
            CodeTableError::Overlap { pc_start, pc_end } => {
                write!(
                    f,
                    "JIT code entry [{pc_start:#x}, {pc_end:#x}) overlaps an existing entry"
                )
            }
        }
    }
}

/// Read-only symbol lookup interface implemented by both [`JitCodeTable`] and [`GlobalJitCodeTable`].
pub trait CodeLookup {
    /// Looks up the placed JIT code entry covering `pc` (`pc_start <= pc < pc_end`).
    fn lookup_code(&self, pc: usize) -> Option<JitCodeEntry>;
}

/// Pure `#![no_std]` sorted JIT code table supporting `O(1)` ascending appends and `O(log N)`
/// binary search lookup without heap allocation.
pub struct JitCodeTable<const N: usize> {
    entries: [JitCodeEntry; N],
    len: usize,
}

impl<const N: usize> JitCodeTable<N> {
    /// Creates an empty code table.
    pub const fn new() -> Self {
        Self {
            entries: [JitCodeEntry::EMPTY; N],
            len: 0,
        }
    }

    /// Number of registered entries.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether no entries are registered.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Active sorted slice of entries.
    pub fn entries(&self) -> &[JitCodeEntry] {
        &self.entries[..self.len]
    }

    /// Inserts `entry`, maintaining strict ascending non-overlapping order by `pc_start`.
    pub fn insert(&mut self, entry: &JitCodeEntry) -> Result<(), CodeTableError> {
        if entry.pc_start >= entry.pc_end {
            return Err(CodeTableError::EmptyRange);
        }
        if self.len >= N {
            return Err(CodeTableError::Full { capacity: N });
        }
        // Fast path: monotonic ascending append (common case for bump-allocated code arenas).
        if self.len == 0 || self.entries[self.len - 1].pc_end <= entry.pc_start {
            self.entries[self.len] = *entry;
            self.len += 1;
            return Ok(());
        }
        let active = &self.entries[..self.len];
        let pos = active.partition_point(|existing| existing.pc_start < entry.pc_start);
        if let Some(prev_idx) = pos.checked_sub(1)
            && self.entries[prev_idx].pc_end > entry.pc_start
        {
            return Err(CodeTableError::Overlap {
                pc_start: entry.pc_start,
                pc_end: entry.pc_end,
            });
        }
        if pos < self.len && entry.pc_end > self.entries[pos].pc_start {
            return Err(CodeTableError::Overlap {
                pc_start: entry.pc_start,
                pc_end: entry.pc_end,
            });
        }
        let mut idx = self.len;
        while idx > pos {
            self.entries[idx] = self.entries[idx - 1];
            idx -= 1;
        }
        self.entries[pos] = *entry;
        self.len += 1;
        Ok(())
    }

    /// `O(log N)` binary search for the entry covering `pc`.
    pub fn lookup(&self, pc: usize) -> Option<&JitCodeEntry> {
        binary_search_sorted(&self.entries[..self.len], pc)
    }
}

impl<const N: usize> Default for JitCodeTable<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> CodeLookup for JitCodeTable<N> {
    fn lookup_code(&self, pc: usize) -> Option<JitCodeEntry> {
        self.lookup(pc).copied()
    }
}

/// Binary searches a slice sorted ascending by `pc_start` for the entry covering `pc`.
fn binary_search_sorted(entries: &[JitCodeEntry], pc: usize) -> Option<&JitCodeEntry> {
    let idx = entries.partition_point(|entry| entry.pc_start <= pc);
    let candidate_idx = idx.checked_sub(1)?;
    let candidate = entries.get(candidate_idx)?;
    candidate.contains(pc).then_some(candidate)
}

/// Number of wait-free monotone sorted lanes in [`GlobalJitCodeTable`] (covers Area, Hot, OSR,
/// and patch arenas simultaneously with `O(log N)` binary search per lane).
const GLOBAL_LANES: usize = 4;

/// Entries per monotone lane when backed by demand-paged `mmap` on Unix.
#[cfg(unix)]
const GLOBAL_LANE_CAP: usize = 4096;
/// Smaller inline lane capacity on non-Unix targets without POSIX `mmap`.
#[cfg(not(unix))]
const GLOBAL_LANE_CAP: usize = 256;

/// Bounded wait-free overflow lane for out-of-order entries when all monotone lanes are behind.
const GLOBAL_OVERFLOW_CAP: usize = 256;

/// Bounded wait-free table of evicted/retired JIT code ranges (`(pc_start, pc_end)`).
const GLOBAL_EVICTED_CAP: usize = 256;

struct GlobalStorage {
    lanes: [[UnsafeCell<JitCodeEntry>; GLOBAL_LANE_CAP]; GLOBAL_LANES],
    lane_lens: [AtomicUsize; GLOBAL_LANES],
    lane_max_end: [AtomicUsize; GLOBAL_LANES],
    overflow: [UnsafeCell<JitCodeEntry>; GLOBAL_OVERFLOW_CAP],
    overflow_len: AtomicUsize,
    evicted: [UnsafeCell<(usize, usize)>; GLOBAL_EVICTED_CAP],
    evicted_len: AtomicUsize,
}

// SAFETY: Every mutable slot lives inside `UnsafeCell` and is written exclusively to indices
// `>= published_len` under `writer_busy`, then published via a `Release` store to the matching
// `AtomicUsize` length. Readers acquire the length and read only immutable published slots
// `< published_len` through shared `&GlobalStorage` references — never aliasing `&mut`.
unsafe impl Sync for GlobalStorage {}

#[cfg(not(unix))]
static INLINE_GLOBAL_STORAGE: GlobalStorage = GlobalStorage {
    lanes: [const { [const { UnsafeCell::new(JitCodeEntry::EMPTY) }; GLOBAL_LANE_CAP] }; GLOBAL_LANES],
    lane_lens: [const { AtomicUsize::new(0) }; GLOBAL_LANES],
    lane_max_end: [const { AtomicUsize::new(0) }; GLOBAL_LANES],
    overflow: [const { UnsafeCell::new(JitCodeEntry::EMPTY) }; GLOBAL_OVERFLOW_CAP],
    overflow_len: AtomicUsize::new(0),
    evicted: [const { UnsafeCell::new((0, 0)) }; GLOBAL_EVICTED_CAP],
    evicted_len: AtomicUsize::new(0),
};

/// Process-wide, wait-free, async-signal-safe JIT code table.
///
/// Writers acquire a non-signal-path spin flag to append into an unpublished slot (`>= len`),
/// write via `UnsafeCell::get().write(...)`, and publish via `Release` store to `lane_lens[lane]`.
/// Signal-handler readers never take any lock and never construct `&mut`: they `Acquire`-load
/// the storage pointer and each lane length, then run `O(log N)` binary search over the immutable
/// published prefix.
pub struct GlobalJitCodeTable {
    storage: AtomicPtr<GlobalStorage>,
    writer_busy: AtomicBool,
    dropped: AtomicUsize,
}

static GLOBAL_JIT_CODE_TABLE: GlobalJitCodeTable = GlobalJitCodeTable {
    storage: AtomicPtr::new(core::ptr::null_mut()),
    writer_busy: AtomicBool::new(false),
    dropped: AtomicUsize::new(0),
};

/// Returns the process-wide signal-safe JIT code table.
pub fn global_code_table() -> &'static GlobalJitCodeTable {
    &GLOBAL_JIT_CODE_TABLE
}

/// Registers a placed JIT code entry in the process-wide signal-safe table.
/// Returns `false` if the entry is invalid, backing storage could not be mapped, or all lanes
/// are full.
pub fn global_register_code(entry: &JitCodeEntry) -> bool {
    GLOBAL_JIT_CODE_TABLE.register(entry)
}

/// Records an evicted/retired JIT code range `[pc_start, pc_end)` so crash classification reports
/// [`FaultClass::EvictedCodeRecord`] if stale code jumps into it.
pub fn global_mark_evicted(pc_start: usize, pc_end: usize) -> bool {
    GLOBAL_JIT_CODE_TABLE.mark_evicted(pc_start, pc_end)
}

impl GlobalJitCodeTable {
    fn ensure_storage(&self) -> Option<&'static GlobalStorage> {
        let existing = self.storage.load(Ordering::Acquire);
        if !existing.is_null() {
            // SAFETY: `existing` points to an initialized `GlobalStorage` live for `'static`.
            return Some(unsafe { &*existing });
        }
        #[cfg(unix)]
        {
            use blaze_sys::posix::io;
            let bytes = core::mem::size_of::<GlobalStorage>();
            // SAFETY: anonymous private zero-initialized mapping; all-zero bytes are valid for
            // `GlobalStorage` (`JitCodeEntry::EMPTY`, `(0, 0)`, and `AtomicUsize::new(0)`).
            let mapped = unsafe {
                io::mmap(
                    None,
                    bytes,
                    io::Prot::READ | io::Prot::WRITE,
                    io::MapFlags::PRIVATE | io::MapFlags::ANONYMOUS,
                    None,
                    0,
                )
            }
            .ok()?;
            let ptr = mapped.as_ptr().cast::<GlobalStorage>();
            match self.storage.compare_exchange(
                core::ptr::null_mut(),
                ptr,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    // SAFETY: `ptr` was mapped and published for the lifetime of the process.
                    Some(unsafe { &*ptr })
                }
                Err(winner) => {
                    // SAFETY: `mapped` was freshly allocated by this call and never published.
                    _ = unsafe { io::munmap(mapped, bytes) };
                    // SAFETY: `winner` is a non-null `GlobalStorage` published by another thread.
                    Some(unsafe { &*winner })
                }
            }
        }
        #[cfg(not(unix))]
        {
            let ptr = core::ptr::addr_of!(INLINE_GLOBAL_STORAGE).cast_mut();
            _ = self.storage.compare_exchange(
                core::ptr::null_mut(),
                ptr,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            Some(&INLINE_GLOBAL_STORAGE)
        }
    }

    fn acquire_writer(&self) -> bool {
        for _ in 0..10_000u32 {
            if self
                .writer_busy
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                return true;
            }
            core::hint::spin_loop();
        }
        false
    }

    /// Registers `entry` into the process-wide table. Not intended to be called from inside a
    /// signal handler; readers in signal handlers remain completely lock-free and wait-free.
    pub fn register(&self, entry: &JitCodeEntry) -> bool {
        if entry.pc_start >= entry.pc_end {
            return false;
        }
        let Some(storage) = self.ensure_storage() else {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return false;
        };
        if !self.acquire_writer() {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return false;
        }

        let mut stored = false;
        let mut chosen_lane: Option<usize> = None;
        for lane in 0..GLOBAL_LANES {
            let len = storage.lane_lens[lane].load(Ordering::Relaxed);
            if len >= GLOBAL_LANE_CAP {
                continue;
            }
            if len == 0 {
                if chosen_lane.is_none() {
                    chosen_lane = Some(lane);
                }
                continue;
            }
            let max_end = storage.lane_max_end[lane].load(Ordering::Relaxed);
            if max_end <= entry.pc_start {
                chosen_lane = Some(lane);
                break;
            }
        }

        if let Some(lane) = chosen_lane {
            let len = storage.lane_lens[lane].load(Ordering::Relaxed);
            let slot_ptr = storage.lanes[lane][len].get();
            // SAFETY: `writer_busy` serializes all writes; `len` is at or above `lane_lens[lane]`,
            // so no concurrent reader observes this slot until the `Release` store below.
            unsafe { slot_ptr.write(*entry) };
            storage.lane_max_end[lane].store(entry.pc_end, Ordering::Relaxed);
            storage.lane_lens[lane].store(len + 1, Ordering::Release);
            stored = true;
        } else {
            let ov_len = storage.overflow_len.load(Ordering::Relaxed);
            if ov_len < GLOBAL_OVERFLOW_CAP {
                let slot_ptr = storage.overflow[ov_len].get();
                // SAFETY: `writer_busy` serializes all writes; `ov_len` is unpublished until
                // the `Release` store below.
                unsafe { slot_ptr.write(*entry) };
                storage.overflow_len.store(ov_len + 1, Ordering::Release);
                stored = true;
            }
        }

        self.writer_busy.store(false, Ordering::Release);
        if !stored {
            self.dropped.fetch_add(1, Ordering::Relaxed);
        }
        stored
    }

    /// Appends an evicted code range `[pc_start, pc_end)` wait-freely for signal-safe lookup.
    pub fn mark_evicted(&self, pc_start: usize, pc_end: usize) -> bool {
        if pc_start >= pc_end {
            return false;
        }
        let Some(storage) = self.ensure_storage() else {
            return false;
        };
        if !self.acquire_writer() {
            return false;
        }
        let len = storage.evicted_len.load(Ordering::Relaxed);
        let stored = if len < GLOBAL_EVICTED_CAP {
            let slot_ptr = storage.evicted[len].get();
            // SAFETY: `writer_busy` serializes all writes; slot `len` is unpublished until the
            // `Release` store below.
            unsafe { slot_ptr.write((pc_start, pc_end)) };
            storage.evicted_len.store(len + 1, Ordering::Release);
            true
        } else {
            false
        };
        self.writer_busy.store(false, Ordering::Release);
        stored
    }

    /// Wait-free, async-signal-safe check for whether `addr` falls inside a retired/evicted JIT
    /// `CodeRecord`.
    pub fn is_evicted(&self, addr: usize) -> bool {
        let storage_ptr = self.storage.load(Ordering::Acquire);
        if storage_ptr.is_null() {
            return false;
        }
        // SAFETY: `storage_ptr` is initialized and lives for `'static`; we only read slots
        // strictly below the `Acquire`-loaded `evicted_len`.
        let storage = unsafe { &*storage_ptr };
        let len = storage
            .evicted_len
            .load(Ordering::Acquire)
            .min(GLOBAL_EVICTED_CAP);
        for slot in &storage.evicted[..len] {
            // SAFETY: slot index `< len` was written before `evicted_len` Release-published it
            // and is never modified again.
            let (lo, hi) = unsafe { *slot.get() };
            if (lo..hi).contains(&addr) {
                return true;
            }
        }
        false
    }

    /// Wait-free, async-signal-safe `O(log N)` lookup of `pc`.
    /// Checks the overflow lane (newest first) and monotone lanes in reverse order so newer
    /// re-registrations shadow any stale range.
    pub fn lookup(&self, pc: usize) -> Option<JitCodeEntry> {
        let storage_ptr = self.storage.load(Ordering::Acquire);
        if storage_ptr.is_null() {
            return None;
        }
        // SAFETY: `storage_ptr` is initialized and lives for `'static`; we only read slots
        // strictly below each `Acquire`-loaded length, which are immutable once published.
        let storage = unsafe { &*storage_ptr };
        let ov_len = storage
            .overflow_len
            .load(Ordering::Acquire)
            .min(GLOBAL_OVERFLOW_CAP);
        for slot in storage.overflow[..ov_len].iter().rev() {
            // SAFETY: published slot `< ov_len` is immutable.
            let entry = unsafe { &*slot.get() };
            if entry.contains(pc) {
                return Some(*entry);
            }
        }
        for lane in (0..GLOBAL_LANES).rev() {
            let len = storage.lane_lens[lane]
                .load(Ordering::Acquire)
                .min(GLOBAL_LANE_CAP);
            if len == 0 {
                continue;
            }
            let base = storage.lanes[lane][..len]
                .as_ptr()
                .cast::<JitCodeEntry>();
            // SAFETY: `UnsafeCell<JitCodeEntry>` is `#[repr(transparent)]` over `JitCodeEntry`,
            // `base` carries provenance over all `len` elements of `lanes[lane][..len]`, and
            // slots `0..len` were fully written before `lane_lens[lane]` Release-published them
            // and are never written again.
            let slice = unsafe { core::slice::from_raw_parts(base, len) };
            if let Some(found) = binary_search_sorted(slice, pc) {
                return Some(*found);
            }
        }
        None
    }

    /// Number of registrations dropped due to capacity or writer contention.
    pub fn dropped_count(&self) -> usize {
        self.dropped.load(Ordering::Relaxed)
    }
}

impl CodeLookup for GlobalJitCodeTable {
    fn lookup_code(&self, pc: usize) -> Option<JitCodeEntry> {
        self.lookup(pc)
    }
}

/// CPU frame-pointer chain convention used by [`walk_jit_frames`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameArch {
    /// AArch64 (`x29` frame pointer, 16-byte aligned: `[fp] = prev_fp`, `[fp + 8] = lr`).
    Aarch64,
    /// x86-64 (`rbp` frame pointer, 8-byte aligned: `[rbp] = prev_rbp`, `[rbp + 8] = rip`).
    X86_64,
}

impl FrameArch {
    #[cfg(all(unix, target_arch = "aarch64"))]
    pub(crate) const NATIVE: Self = Self::Aarch64;
    #[cfg(all(unix, target_arch = "x86_64"))]
    pub(crate) const NATIVE: Self = Self::X86_64;

    pub(crate) const fn fp_align_mask(self) -> usize {
        match self {
            FrameArch::Aarch64 => 15,
            FrameArch::X86_64 => 7,
        }
    }
}

/// Reason [`walk_jit_frames`] stopped walking the frame-pointer chain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrameWalkStop {
    /// Reached a null frame pointer or null return address (clean top of stack).
    Top,
    /// Hit the caller's slice limit or [`MAX_WALK_FRAMES`] (128 frames).
    FrameCap,
    /// Encountered a frame pointer outside `[stack_low, stack_high)`.
    OutOfBounds,
    /// Encountered a frame pointer below or overlapping the previous frame record.
    NonMonotonic,
    /// Encountered a misaligned frame pointer.
    Unaligned,
    /// Memory reader refused to read the frame record.
    Unreadable,
    /// Thread stack bounds were unavailable.
    NoBounds,
}

impl FrameWalkStop {
    /// Short human-readable explanation of why the walk stopped.
    pub const fn reason(self) -> &'static str {
        match self {
            FrameWalkStop::Top => "top of stack",
            FrameWalkStop::FrameCap => "frame limit (128 frames)",
            FrameWalkStop::OutOfBounds => "frame pointer outside stack bounds",
            FrameWalkStop::NonMonotonic => "corrupt non-monotonic frame pointer",
            FrameWalkStop::Unaligned => "misaligned frame pointer",
            FrameWalkStop::Unreadable => "unreadable stack word",
            FrameWalkStop::NoBounds => "stack bounds unavailable",
        }
    }
}

/// Compact raw frame captured by [`walk_jit_frames`] (24 bytes per frame, keeping 128 frames at
/// only 3 KiB so signal-stack footprints stay well inside Linux AArch64's 16 KiB `SIGSTKSZ`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WalkedFrame {
    pub pc: usize,
    pub fp: usize,
    pub observed_frame_bytes: u32,
    pub is_fault_pc: bool,
}

impl WalkedFrame {
    /// Empty frame sentinel for array initialization.
    pub const EMPTY: Self = Self {
        pc: 0,
        fp: 0,
        observed_frame_bytes: 0,
        is_fault_pc: false,
    };

    /// PC adjusted for symbol lookup: return addresses point one instruction after the call, so
    /// subtracting 1 resolves a call at the final byte of a function back to the caller.
    pub const fn lookup_pc(&self) -> usize {
        if self.is_fault_pc {
            self.pc
        } else {
            self.pc.saturating_sub(1)
        }
    }
}

/// Output of [`walk_jit_frames`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WalkResult {
    pub len: usize,
    pub stop: FrameWalkStop,
}

/// Walks an AArch64 (`x29`) or x86-64 (`rbp`) frame-pointer chain signal-safely into `out`.
///
/// Enforces:
/// - hard cap at `out.len().min(MAX_WALK_FRAMES)` (128 frames),
/// - architecture FP alignment (`16` on AArch64, `8` on x86-64),
/// - strict `[stack_low, stack_high)` bounds for the full 16-byte frame record `[fp, fp + 16)`,
/// - nonoverlapping frame records (`next_fp >= fp + 16`), preventing cycles.
pub fn walk_jit_frames(
    arch: FrameArch,
    fault_pc: Option<usize>,
    initial_fp: usize,
    stack_bounds: Option<(usize, usize)>,
    out: &mut [WalkedFrame],
    read_word: &mut dyn FnMut(usize) -> Option<usize>,
) -> WalkResult {
    let limit = out.len().min(MAX_WALK_FRAMES);
    if limit == 0 {
        return WalkResult {
            len: 0,
            stop: FrameWalkStop::FrameCap,
        };
    }

    let mut n = 0usize;
    if let Some(pc) = fault_pc
        && pc != 0
    {
        out[n] = WalkedFrame {
            pc,
            fp: initial_fp,
            observed_frame_bytes: 0,
            is_fault_pc: true,
        };
        n += 1;
    }

    let Some((lo, hi)) = stack_bounds else {
        return WalkResult {
            len: n,
            stop: FrameWalkStop::NoBounds,
        };
    };
    if lo >= hi {
        return WalkResult {
            len: n,
            stop: FrameWalkStop::NoBounds,
        };
    }

    let align_mask = arch.fp_align_mask();
    let mut fp = initial_fp;
    let mut next_min = lo;

    let stop = loop {
        if fp == 0 {
            break FrameWalkStop::Top;
        }
        if n >= limit {
            break FrameWalkStop::FrameCap;
        }
        if (fp & align_mask) != 0 {
            break FrameWalkStop::Unaligned;
        }
        let Some(record_end) = fp.checked_add(16) else {
            break FrameWalkStop::OutOfBounds;
        };
        if fp < lo || record_end > hi {
            break FrameWalkStop::OutOfBounds;
        }
        if fp < next_min {
            break FrameWalkStop::NonMonotonic;
        }

        let Some(next_fp) = read_word(fp) else {
            break FrameWalkStop::Unreadable;
        };
        let Some(ret_pc) = read_word(fp + 8) else {
            break FrameWalkStop::Unreadable;
        };

        // Attribute the distance `[fp, next_fp)` to the frame currently executing at `fp`.
        let observed_delta = if next_fp >= record_end && next_fp <= hi {
            u32::try_from(next_fp - fp).unwrap_or(u32::MAX)
        } else {
            0
        };
        if n > 0 && out[n - 1].observed_frame_bytes == 0 {
            out[n - 1].observed_frame_bytes = observed_delta;
        }

        if ret_pc == 0 {
            break FrameWalkStop::Top;
        }

        out[n] = WalkedFrame {
            pc: ret_pc,
            fp: next_fp,
            observed_frame_bytes: 0,
            is_fault_pc: false,
        };
        n += 1;
        next_min = record_end;
        fp = next_fp;
    };

    WalkResult { len: n, stop }
}

/// Actionable crash classification reported in symbolized crash dumps.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FaultClass {
    /// Dereference of null or near-null page (`fault_addr < 0x1000`).
    NullDeref,
    /// Fault in the stack guard zone below `stack_low` or with `sp` below `stack_low`.
    StackGuardPage,
    /// Jump or read into a retired/evicted JIT `CodeRecord` mapping.
    EvictedCodeRecord,
    /// Unmapped or wild memory access outside stack guard and null page.
    WildAccess,
    /// Explicit trap (`brk` / `ud2` / `SIGTRAP`) or illegal instruction (`SIGILL`).
    TrapOrAssert,
}

impl FaultClass {
    /// Short canonical identifier.
    pub const fn label(self) -> &'static str {
        match self {
            FaultClass::NullDeref => "NullDeref",
            FaultClass::StackGuardPage => "StackGuardPage",
            FaultClass::EvictedCodeRecord => "EvictedCodeRecord",
            FaultClass::WildAccess => "WildAccess",
            FaultClass::TrapOrAssert => "TrapOrAssert",
        }
    }

    /// Actionable one-line diagnosis hint.
    pub const fn hint(self) -> &'static str {
        match self {
            FaultClass::NullDeref => "null or near-null pointer dereference",
            FaultClass::StackGuardPage => "stack overflow into guard page",
            FaultClass::EvictedCodeRecord => "jump or access into evicted JIT CodeRecord",
            FaultClass::WildAccess => "unmapped or wild memory access",
            FaultClass::TrapOrAssert => "trap, assertion failure, or illegal instruction",
        }
    }
}

/// Pure inputs to [`classify_fault`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FaultClassifyInput {
    pub is_trap_or_ill: bool,
    pub is_evicted_code: bool,
    pub fault_addr: usize,
    pub fault_sp: Option<usize>,
    pub stack_bounds: Option<(usize, usize)>,
}

/// Classifies a fault into an actionable [`FaultClass`].
pub fn classify_fault(input: FaultClassifyInput) -> FaultClass {
    if input.is_trap_or_ill {
        return FaultClass::TrapOrAssert;
    }
    if input.is_evicted_code {
        return FaultClass::EvictedCodeRecord;
    }
    if let Some((stack_low, _stack_high)) = input.stack_bounds {
        let guard_lo = stack_low.saturating_sub(STACK_GUARD_ZONE_BYTES);
        let addr_in_guard = (guard_lo..stack_low).contains(&input.fault_addr);
        let sp_below_stack = input.fault_sp.is_some_and(|sp| sp < stack_low);
        if addr_in_guard || sp_below_stack {
            return FaultClass::StackGuardPage;
        }
    }
    if input.fault_addr < 0x1000 {
        return FaultClass::NullDeref;
    }
    FaultClass::WildAccess
}

/// Aggregated stack-frame blame for a single symbol across a crash backtrace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FrameBlame {
    pub symbol: InlineText<SYMBOL_TEXT_CAP>,
    pub file: InlineText<FILE_TEXT_CAP>,
    pub line: u32,
    pub item_key: [u8; 16],
    pub per_frame_bytes: u32,
    pub frame_count: u32,
    pub total_bytes: u64,
}

/// Complete crash analysis produced by [`analyze_crash_frames`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrashAnalysis {
    pub fault_class: FaultClass,
    pub total_frame_bytes: u64,
    pub stack_used_bytes: u64,
    pub top_offender: Option<FrameBlame>,
    pub resolved_frames: usize,
    pub total_frames: usize,
    pub stop: FrameWalkStop,
}

/// Compact 40-byte stack-aggregation bucket keeping total `analyze_crash_frames` stack usage
/// under 1.5 KiB on Linux AArch64's 16 KiB `SIGSTKSZ` alternate signal stack.
#[derive(Clone, Copy)]
struct BlameSlot {
    item_key: [u8; 16],
    sym_hash: u64,
    total_bytes: u64,
    frame_count: u32,
    first_frame_idx: u16,
    occupied: bool,
}

impl BlameSlot {
    const EMPTY: Self = Self {
        item_key: [0; 16],
        sym_hash: 0,
        total_bytes: 0,
        frame_count: 0,
        first_frame_idx: 0,
        occupied: false,
    };
}

/// Deterministic FNV-1a 64-bit hash used to group zero-key symbol names compactly without storing
/// 128-byte strings inside every blame bucket on the signal stack.
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// Resolves every frame via `table`, classifies the fault, and aggregates per-symbol frame bytes
/// to pinpoint the `#1` stack-bloat offender using `< 1.5 KiB` of stack and zero heap allocations.
pub fn analyze_crash_frames(
    frames: &[WalkedFrame],
    stop: FrameWalkStop,
    table: &impl CodeLookup,
    classify: FaultClassifyInput,
) -> CrashAnalysis {
    let fault_class = classify_fault(classify);
    let mut buckets = [BlameSlot::EMPTY; MAX_BLAME_BUCKETS];
    let mut bucket_len = 0usize;
    let mut total_frame_bytes = 0u64;
    let mut resolved_frames = 0usize;

    for (frame_idx, frame) in frames.iter().enumerate() {
        let entry = table.lookup_code(frame.lookup_pc());
        let (eff_bytes, key, sym_hash) = match entry {
            Some(ref info) => {
                resolved_frames += 1;
                let fb = if info.frame_bytes > 0 {
                    info.frame_bytes
                } else {
                    frame.observed_frame_bytes
                };
                let sym_bytes = if info.symbol.is_empty() {
                    b"<unnamed>".as_slice()
                } else {
                    info.symbol.as_bytes()
                };
                (fb, info.item_key, fnv1a_64(sym_bytes))
            }
            None => (
                frame.observed_frame_bytes,
                [0; 16],
                fnv1a_64(b"<unknown>"),
            ),
        };
        total_frame_bytes = total_frame_bytes.saturating_add(u64::from(eff_bytes));

        let mut matched = false;
        for slot in &mut buckets[..bucket_len] {
            let same_key = key != [0; 16] && slot.item_key == key;
            let same_zero_key_sym =
                key == [0; 16] && slot.item_key == [0; 16] && slot.sym_hash == sym_hash;
            if same_key || same_zero_key_sym {
                slot.frame_count = slot.frame_count.saturating_add(1);
                slot.total_bytes = slot.total_bytes.saturating_add(u64::from(eff_bytes));
                matched = true;
                break;
            }
        }
        if !matched && bucket_len < MAX_BLAME_BUCKETS {
            buckets[bucket_len] = BlameSlot {
                item_key: key,
                sym_hash,
                total_bytes: u64::from(eff_bytes),
                frame_count: 1,
                first_frame_idx: u16::try_from(frame_idx).unwrap_or(u16::MAX),
                occupied: true,
            };
            bucket_len += 1;
        }
    }

    let mut winner: Option<&BlameSlot> = None;
    for slot in &buckets[..bucket_len] {
        if !slot.occupied || slot.total_bytes == 0 {
            continue;
        }
        let better = match winner {
            None => true,
            Some(best) => {
                slot.total_bytes > best.total_bytes
                    || (slot.total_bytes == best.total_bytes && slot.frame_count > best.frame_count)
            }
        };
        if better {
            winner = Some(slot);
        }
    }

    let top_offender = winner.map(|slot| {
        let idx = usize::from(slot.first_frame_idx);
        let (symbol, file, line) = frames
            .get(idx)
            .and_then(|f| table.lookup_code(f.lookup_pc()))
            .map_or_else(
                || (InlineText::from_str("<unknown>"), InlineText::EMPTY, 0),
                |info| {
                    let sym = if info.symbol.is_empty() {
                        InlineText::from_str("<unnamed>")
                    } else {
                        info.symbol
                    };
                    (sym, info.file, info.line)
                },
            );
        let count_u64 = u64::from(slot.frame_count.max(1));
        let avg_frame = slot.total_bytes.saturating_add(count_u64 / 2) / count_u64;
        FrameBlame {
            symbol,
            file,
            line,
            item_key: slot.item_key,
            per_frame_bytes: u32::try_from(avg_frame).unwrap_or(u32::MAX),
            frame_count: slot.frame_count,
            total_bytes: slot.total_bytes,
        }
    });

    let stack_used_bytes = match (classify.stack_bounds, classify.fault_sp) {
        (Some((lo, hi)), Some(sp)) if hi > lo => {
            if sp <= lo {
                u64::try_from(hi - lo).unwrap_or(u64::MAX)
            } else if sp <= hi {
                u64::try_from(hi - sp)
                    .unwrap_or(u64::MAX)
                    .max(total_frame_bytes)
            } else {
                total_frame_bytes
            }
        }
        (Some((lo, hi)), None) if fault_class == FaultClass::StackGuardPage && hi > lo => {
            u64::try_from(hi - lo).unwrap_or(u64::MAX)
        }
        _ => total_frame_bytes,
    };

    CrashAnalysis {
        fault_class,
        total_frame_bytes,
        stack_used_bytes,
        top_offender,
        resolved_frames,
        total_frames: frames.len(),
        stop,
    }
}

/// Signal-safe byte buffer writer (truncates cleanly without panicking when full).
struct BufWriter<'a> {
    out: &'a mut [u8],
    pos: usize,
}

impl<'a> BufWriter<'a> {
    fn new(out: &'a mut [u8]) -> Self {
        Self { out, pos: 0 }
    }

    fn bytes(&mut self, src: &[u8]) {
        for &b in src {
            if let Some(dst) = self.out.get_mut(self.pos) {
                *dst = b;
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn str(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }

    fn dec(&mut self, mut value: u64) {
        let mut digits = [0u8; 20];
        let mut n = 0usize;
        loop {
            let rem = u8::try_from(value % 10).unwrap_or(0);
            digits[n] = b'0' + rem;
            n += 1;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        while n > 0 {
            n -= 1;
            self.bytes(&[digits[n]]);
        }
    }

    fn hex_usize(&mut self, value: usize) {
        self.bytes(b"0x");
        let v = u64::try_from(value).unwrap_or(u64::MAX);
        let mut started = false;
        let mut shift = 60u32;
        loop {
            let nibble = u8::try_from((v >> shift) & 0xf).unwrap_or(0);
            if nibble != 0 || started || shift == 0 {
                started = true;
                self.bytes(&[blaze_hex::digit(nibble)]);
            }
            if shift == 0 {
                break;
            }
            shift -= 4;
        }
    }

    fn human_bytes(&mut self, bytes: u64) {
        const KIB: u64 = 1024;
        const MIB: u64 = 1024 * 1024;
        if bytes >= MIB {
            let tenths = bytes
                .saturating_mul(10)
                .saturating_add(MIB / 2)
                / MIB;
            self.dec(tenths / 10);
            self.bytes(b".");
            self.dec(tenths % 10);
            self.bytes(b" MiB");
        } else if bytes >= KIB {
            let tenths = bytes
                .saturating_mul(10)
                .saturating_add(KIB / 2)
                / KIB;
            self.dec(tenths / 10);
            self.bytes(b".");
            self.dec(tenths % 10);
            self.bytes(b" KiB");
        } else {
            self.dec(bytes);
            self.bytes(b" B");
        }
    }
}

/// Formats `bytes` into `out` as a human-readable byte size (`B`, `KiB`, `MiB`) using pure
/// integer arithmetic. Returns the number of bytes written.
pub fn format_bytes_human(bytes: u64, out: &mut [u8]) -> usize {
    let mut w = BufWriter::new(out);
    w.human_bytes(bytes);
    w.pos
}

/// Formats a complete, signal-safe symbolized crash report into `out` (fault class, stack-overflow
/// root-cause blame when applicable, and full symbolized stack trace). Returns bytes written.
pub fn format_crash_report(
    frames: &[WalkedFrame],
    analysis: &CrashAnalysis,
    table: &impl CodeLookup,
    out: &mut [u8],
) -> usize {
    let mut w = BufWriter::new(out);
    w.str("blaze jit fault: ");
    w.str(analysis.fault_class.label());
    w.str(" (");
    w.str(analysis.fault_class.hint());
    w.str(")\n");

    if analysis.fault_class == FaultClass::StackGuardPage
        && let Some(ref offender) = analysis.top_offender
    {
        w.str("stack overflow: ");
        w.human_bytes(analysis.stack_used_bytes);
        w.str(" used; top offender: ");
        w.str(offender.symbol.as_str());
        w.str(" (");
        w.human_bytes(u64::from(offender.per_frame_bytes));
        w.str(" \u{00d7} ");
        w.dec(u64::from(offender.frame_count));
        w.str(" frames = ");
        w.human_bytes(offender.total_bytes);
        w.str(")\n");
    }

    for (idx, frame) in frames.iter().enumerate() {
        w.str("  #");
        w.dec(u64::try_from(idx).unwrap_or(0));
        w.str(" ");
        w.hex_usize(frame.pc);
        w.str(" ");
        match table.lookup_code(frame.lookup_pc()) {
            Some(info) => {
                if info.symbol.is_empty() {
                    w.str("<unnamed>");
                } else {
                    w.str(info.symbol.as_str());
                }
                let fb = if info.frame_bytes > 0 {
                    info.frame_bytes
                } else {
                    frame.observed_frame_bytes
                };
                w.str(" [frame=");
                w.human_bytes(u64::from(fb));
                w.str(", ");
                w.str(info.tier_label());
                w.str("]");
                if !info.file.is_empty() {
                    w.str(" at ");
                    w.str(info.file.as_str());
                    if info.line > 0 {
                        w.str(":");
                        w.dec(u64::from(info.line));
                    }
                }
            }
            None => {
                w.str("<unknown>");
                if frame.observed_frame_bytes > 0 {
                    w.str(" [frame=");
                    w.human_bytes(u64::from(frame.observed_frame_bytes));
                    w.str("]");
                }
            }
        }
        w.str("\n");
    }

    if analysis.stop != FrameWalkStop::Top {
        w.str("  backtrace stopped: ");
        w.str(analysis.stop.reason());
        w.str("\n");
    }

    w.pos
}

/// Formats a compact fallback symbol name `fn_<16 hex chars>` for runtime rows that only carry a
/// 32-byte symbol hash.
pub fn fallback_symbol_name(symbol_hash: &[u8; 32]) -> InlineText<SYMBOL_TEXT_CAP> {
    let mut buf = [0u8; 3 + 16];
    buf[0] = b'f';
    buf[1] = b'n';
    buf[2] = b'_';
    for (i, &byte) in symbol_hash[..8].iter().enumerate() {
        let pair = blaze_hex::byte(byte);
        buf[3 + i * 2] = pair[0];
        buf[3 + i * 2 + 1] = pair[1];
    }
    let text = core::str::from_utf8(&buf).unwrap_or("fn_unknown");
    InlineText::from_str(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Causal Rule-23 test: builds a synthetic AArch64 FP chain across 6 recursive frames of
    /// `blaze_scripts::ratchets` (1.4 MiB/frame) hitting an 8.0 MiB stack guard page, plus a
    /// separate corrupt-FP monotonic guard test verifying zero out-of-bounds reads and zero loops.
    #[test]
    fn synthetic_aarch64_recursive_stack_overflow_attributes_top_offender_and_guards_corrupt_fp() {
        const CODE_BASE: usize = 0x70_0010_0000;
        const RATCHET_FRAME: u32 = 1_468_006; // 1.4 MiB (1.4 * 1024 * 1024)
        const MAIN_FRAME: u32 = 4096;
        const STACK_SIZE: usize = 8 * 1024 * 1024; // 8.0 MiB
        const STACK_LO: usize = 0x1_6f00_0000;
        const STACK_HI: usize = STACK_LO + STACK_SIZE;

        let mut table = JitCodeTable::<16>::new();
        // Insert out-of-order to also prove sorted insertion + binary search.
        let main_entry = JitCodeEntry::new(
            CODE_BASE + 0x2000,
            CODE_BASE + 0x2800,
            MAIN_FRAME,
            JitCodeTier::Tier2,
            [0x22; 16],
            "blaze_scripts::main",
            "scripts/src/bin/ratchets.rs",
            12,
        );
        table.insert(&main_entry).expect("insert main");
        let ratchet_entry = JitCodeEntry::new(
            CODE_BASE + 0x1000,
            CODE_BASE + 0x1400,
            RATCHET_FRAME,
            JitCodeTier::Tier1,
            [0x11; 16],
            "blaze_scripts::ratchets",
            "scripts/src/bin/ratchets.rs",
            142,
        );
        table.insert(&ratchet_entry).expect("insert ratchets");

        // Binary search boundary checks (exact start, inside, exclusive end).
        assert_eq!(
            table.lookup(CODE_BASE + 0x1000).map(|e| e.symbol.as_str()),
            Some("blaze_scripts::ratchets")
        );
        assert_eq!(
            table.lookup(CODE_BASE + 0x13ff).map(|e| e.symbol.as_str()),
            Some("blaze_scripts::ratchets")
        );
        assert!(table.lookup(CODE_BASE + 0x1400).is_none());

        // Plant 6 recursive frames of `blaze_scripts::ratchets` + 1 caller frame of `main`.
        let frame_fps: [usize; 7] = [
            STACK_LO + 0x0010_0000, // fp0 (innermost ratchets)
            STACK_LO + 0x0024_0000, // fp1
            STACK_LO + 0x0038_0000, // fp2
            STACK_LO + 0x004c_0000, // fp3
            STACK_LO + 0x0060_0000, // fp4
            STACK_LO + 0x0074_0000, // fp5
            STACK_LO + 0x007f_0000, // fp6 (main)
        ];
        let records: [(usize, usize, usize); 7] = [
            (frame_fps[0], frame_fps[1], CODE_BASE + 0x1120),
            (frame_fps[1], frame_fps[2], CODE_BASE + 0x1120),
            (frame_fps[2], frame_fps[3], CODE_BASE + 0x1120),
            (frame_fps[3], frame_fps[4], CODE_BASE + 0x1120),
            (frame_fps[4], frame_fps[5], CODE_BASE + 0x1120),
            (frame_fps[5], frame_fps[6], CODE_BASE + 0x2080),
            (frame_fps[6], 0, 0),
        ];

        let mut reader = |addr: usize| -> Option<usize> {
            assert!(
                (STACK_LO..STACK_HI).contains(&addr),
                "wild stack read at {addr:#x} outside [{STACK_LO:#x}, {STACK_HI:#x})"
            );
            assert_eq!(addr & 7, 0, "unaligned stack read at {addr:#x}");
            for &(fp, next_fp, ret_pc) in &records {
                if addr == fp {
                    return Some(next_fp);
                }
                if addr == fp + 8 {
                    return Some(ret_pc);
                }
            }
            None
        };

        let mut frames = [WalkedFrame::EMPTY; MAX_WALK_FRAMES];
        let walked = walk_jit_frames(
            FrameArch::Aarch64,
            Some(CODE_BASE + 0x1040),
            frame_fps[0],
            Some((STACK_LO, STACK_HI)),
            &mut frames,
            &mut reader,
        );
        assert_eq!(walked.stop, FrameWalkStop::Top);
        assert_eq!(walked.len, 7, "1 fault frame + 5 ratchets callers + 1 main caller");

        let classify = FaultClassifyInput {
            is_trap_or_ill: false,
            is_evicted_code: false,
            fault_addr: STACK_LO - 0x1000, // stack guard page directly below STACK_LO
            fault_sp: Some(STACK_LO - 0x40),
            stack_bounds: Some((STACK_LO, STACK_HI)),
        };
        let analysis = analyze_crash_frames(&frames[..walked.len], walked.stop, &table, classify);
        assert_eq!(analysis.fault_class, FaultClass::StackGuardPage);
        assert_eq!(analysis.resolved_frames, 7);
        let offender = analysis.top_offender.expect("top stack offender");
        assert_eq!(offender.symbol.as_str(), "blaze_scripts::ratchets");
        assert_eq!(offender.frame_count, 6);
        assert_eq!(offender.per_frame_bytes, RATCHET_FRAME);
        assert_eq!(offender.total_bytes, u64::from(RATCHET_FRAME) * 6);

        let mut report_buf = [0u8; 4096];
        let written = format_crash_report(&frames[..walked.len], &analysis, &table, &mut report_buf);
        let text = core::str::from_utf8(&report_buf[..written]).expect("valid utf8");
        assert!(
            text.contains(
                "stack overflow: 8.0 MiB used; top offender: blaze_scripts::ratchets (1.4 MiB \u{00d7} 6 frames = 8.4 MiB)"
            ),
            "missing blame summary:\n{text}"
        );
        assert!(
            text.contains(
                "#0 0x7000101040 blaze_scripts::ratchets [frame=1.4 MiB, Tier1] at scripts/src/bin/ratchets.rs:142"
            ),
            "missing frame #0 line:\n{text}"
        );
        assert!(
            text.contains("#6 0x7000102080 blaze_scripts::main [frame=4.0 KiB, Tier2] at scripts/src/bin/ratchets.rs:12"),
            "missing main caller line:\n{text}"
        );

        // Corrupt self-referential / backward FP chain must stop cleanly with NonMonotonic and
        // never loop or read outside bounds.
        let corrupt_fp0 = STACK_LO + 0x2000;
        let corrupt_fp1 = STACK_LO + 0x3000;
        let mut reads = 0usize;
        let mut corrupt_reader = |addr: usize| -> Option<usize> {
            reads += 1;
            assert!(reads <= 8, "corrupt FP chain looped past bounded reads");
            if addr == corrupt_fp0 {
                Some(corrupt_fp1)
            } else if addr == corrupt_fp0 + 8 {
                Some(CODE_BASE + 0x1120)
            } else if addr == corrupt_fp1 {
                Some(corrupt_fp0) // cycle back to lower address!
            } else if addr == corrupt_fp1 + 8 {
                Some(CODE_BASE + 0x1120)
            } else {
                panic!("unexpected read at {addr:#x}");
            }
        };
        let corrupt_walk = walk_jit_frames(
            FrameArch::Aarch64,
            None,
            corrupt_fp0,
            Some((STACK_LO, STACK_HI)),
            &mut frames,
            &mut corrupt_reader,
        );
        assert_eq!(corrupt_walk.stop, FrameWalkStop::NonMonotonic);
        assert_eq!(corrupt_walk.len, 2);

        // Empty output slice must perform zero reads.
        let mut empty_frames: [WalkedFrame; 0] = [];
        let mut never = |addr: usize| -> Option<usize> {
            panic!("empty output slice must not read {addr:#x}")
        };
        let empty_walk = walk_jit_frames(
            FrameArch::Aarch64,
            Some(CODE_BASE + 0x1040),
            frame_fps[0],
            Some((STACK_LO, STACK_HI)),
            &mut empty_frames,
            &mut never,
        );
        assert_eq!(empty_walk.len, 0);
        assert_eq!(empty_walk.stop, FrameWalkStop::FrameCap);

        // Verify all 5 actionable FaultClass variants classify distinctly.
        assert_eq!(
            classify_fault(FaultClassifyInput {
                is_trap_or_ill: true,
                is_evicted_code: false,
                fault_addr: 0,
                fault_sp: None,
                stack_bounds: None,
            }),
            FaultClass::TrapOrAssert
        );
        assert_eq!(
            classify_fault(FaultClassifyInput {
                is_trap_or_ill: false,
                is_evicted_code: true,
                fault_addr: CODE_BASE + 0x10,
                fault_sp: None,
                stack_bounds: None,
            }),
            FaultClass::EvictedCodeRecord
        );
        assert_eq!(
            classify_fault(FaultClassifyInput {
                is_trap_or_ill: false,
                is_evicted_code: false,
                fault_addr: 0x18,
                fault_sp: Some(STACK_LO + 0x4000),
                stack_bounds: Some((STACK_LO, STACK_HI)),
            }),
            FaultClass::NullDeref
        );
        assert_eq!(
            classify_fault(FaultClassifyInput {
                is_trap_or_ill: false,
                is_evicted_code: false,
                fault_addr: 0xdead_beef,
                fault_sp: Some(STACK_LO + 0x4000),
                stack_bounds: Some((STACK_LO, STACK_HI)),
            }),
            FaultClass::WildAccess
        );
    }

    /// Verifies x86-64 `rbp` frame-pointer walking with 8-byte alignment and 128-frame cap.
    #[test]
    fn x86_64_rbp_walk_respects_alignment_and_128_frame_cap() {
        const STACK_LO: usize = 0x7fff_0000_0000;
        const STACK_HI: usize = STACK_LO + 0x4000;
        const CODE_BASE: usize = 0x5555_0000_1000;

        let mut frames = [WalkedFrame::EMPTY; MAX_WALK_FRAMES];
        let res = walk_jit_frames(
            FrameArch::X86_64,
            None,
            STACK_LO + 8, // 8-byte aligned rbp (would be Unaligned on AArch64)
            Some((STACK_LO, STACK_HI)),
            &mut frames,
            &mut |addr| {
                if addr == STACK_LO + 8 {
                    Some(STACK_LO + 24)
                } else if addr == STACK_LO + 16 {
                    Some(CODE_BASE + 0x20)
                } else if addr == STACK_LO + 24 {
                    Some(0)
                } else if addr == STACK_LO + 32 {
                    Some(CODE_BASE + 0x80)
                } else {
                    None
                }
            },
        );
        assert_eq!(res.len, 2);
        assert_eq!(res.stop, FrameWalkStop::Top);
        assert_eq!(frames[0].pc, CODE_BASE + 0x20);
        assert_eq!(frames[1].pc, CODE_BASE + 0x80);

        // Now verify the 128-frame hard cap stops cleanly without reading past the cap.
        let mut reads = 0usize;
        let mut reader = |addr: usize| -> Option<usize> {
            reads += 1;
            let off = addr.checked_sub(STACK_LO)?;
            if off % 16 == 0 {
                Some(addr + 16)
            } else {
                Some(CODE_BASE + 0x40)
            }
        };
        let cap_res = walk_jit_frames(
            FrameArch::X86_64,
            None,
            STACK_LO,
            Some((STACK_LO, STACK_HI)),
            &mut frames,
            &mut reader,
        );
        assert_eq!(cap_res.len, MAX_WALK_FRAMES);
        assert_eq!(cap_res.stop, FrameWalkStop::FrameCap);
        assert_eq!(reads, 2 * MAX_WALK_FRAMES);
    }
}
