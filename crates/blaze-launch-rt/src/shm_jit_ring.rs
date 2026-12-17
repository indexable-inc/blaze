//! Lock-free, cache-line-padded shared-memory JIT promotion ring (`ShmPromoteRing`).
//!
//! Replaces synchronous blocking 2-process `Up::Need` IPC for cold functions with a zero-wait
//! shared-memory transport between Tier-0 mutator threads and the background native compiler:
//!
//! 1. **Request ring (MPSC, Vyukov sequence cells):** any mutator thread whose Tier-0 call count
//!    or loop backedge crosses the hotness threshold calls [`ShmPromoteRing::try_enqueue_nonblocking`].
//!    It deduplicates per-slot via an atomic pending bitset and pushes [`PromoteReq`] with zero
//!    locks, zero allocations, and **zero blocking** (`RingFullDropped` if full).
//! 2. **Completion ring (MPMC/SPSC, Vyukov sequence cells):** background compiler workers check
//!    `~/.blaze/store`, compile on cache misses, commit the `CodeRecord` once, flush icache, and
//!    post [`PromoteDone`] via [`ShmPromoteRing::try_push_done`].
//! 3. **Atomic OSR slot swap (`Release`/`Acquire`):** foreground threads call
//!    [`ShmPromoteRing::drain_ready_slots`] (or [`ShmPromoteRing::drain_ready_slots_with_hooks`])
//!    to pop completed promotions and store `native_addr` into the slot table with
//!    `Ordering::Release`, pairing with callers' `Ordering::Acquire` loads on AArch64 and x86-64.
//!
//! ## AArch64 Weak-Memory Ordering Invariants
//!
//! - **Request publish (`try_enqueue_nonblocking` -> `try_pop_request`):**
//!   - Producer acquires `cell.seq` (`LDAR`) to synchronize after any prior consumer's reads of the
//!     previous lap, claims `req_producer.tail` via `Relaxed` CAS, writes payload fields with
//!     `Relaxed` stores, and publishes `cell.seq = pos + 1` with `Ordering::Release` (`STLR`).
//!   - Consumer loads `cell.seq` with `Ordering::Acquire` (`LDAR`), reads payload fields with
//!     `Relaxed` loads, and frees the cell with `cell.seq = pos + cap` (`Ordering::Release`, `STLR`).
//! - **Completion publish + OSR slot swap (`try_push_done` -> `drain_ready_slots` -> caller):**
//!   - Compiler worker flushes instruction cache for the native body, writes `DoneCell` fields,
//!     and publishes `done_cell.seq = pos + 1` with `Ordering::Release` (`STLR`).
//!   - Drainer loads `done_cell.seq` with `Ordering::Acquire` (`LDAR`), reads the completion,
//!     and patches `slot_table[slot_idx].store(native_addr, Ordering::Release)` (`STLR`).
//!   - Any mutator thread loading `slot_table[slot_idx].load(Ordering::Acquire)` (`LDAR`) observes
//!     a non-zero `native_addr` only after all machine-code writes and icache maintenance have
//!     happened-before it.

use core::fmt;
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

#[cfg(unix)]
use blaze_sys::Fd;
#[cfg(unix)]
use blaze_sys::posix::io::{MapFlags, Prot, mmap, munmap};

use crate::sys::SysError;

/// Magic tag identifying a Blaze v1 shared-memory JIT promotion ring (`BZSHMJ01`).
pub const SHM_RING_MAGIC: [u8; 8] = *b"BZSHMJ01";

const SHM_RING_MAGIC_U64: u64 = u64::from_le_bytes(SHM_RING_MAGIC);

/// Wire layout version stored in [`ShmPromoteRingHeader`].
pub const SHM_RING_VERSION: u32 = 1;

/// Cache-line stride (bytes) isolating hot atomic cursors and Vyukov cells from false sharing.
pub const CACHE_LINE_BYTES: usize = 64;

/// Hard upper bound on CAS retry iterations per non-blocking push or pop (Rule 18).
pub const CAS_RACE_BOUND: u32 = 1 << 16;

/// Why a function slot was nominated for background native promotion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum PromoteKind {
    /// Function call counter crossed `HOT_PROMOTE_THRESHOLD`.
    HotCall = 0,
    /// Loop backedge counter crossed `OSR_BACKEDGE_THRESHOLD`.
    LoopBackedgeOsr = 1,
    /// Speculative callee warmup triggered alongside a hot caller.
    SpeculativeWarmup = 2,
}

impl PromoteKind {
    /// Encodes the kind into its stable 1-byte shared-memory tag.
    #[inline]
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            PromoteKind::HotCall => 0,
            PromoteKind::LoopBackedgeOsr => 1,
            PromoteKind::SpeculativeWarmup => 2,
        }
    }

    /// Decodes a shared-memory tag back into a [`PromoteKind`].
    #[inline]
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(PromoteKind::HotCall),
            1 => Some(PromoteKind::LoopBackedgeOsr),
            2 => Some(PromoteKind::SpeculativeWarmup),
            3..=u8::MAX => None,
        }
    }
}

/// One non-blocking background native promotion request pushed by a Tier-0 mutator thread.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PromoteReq {
    /// Dense slot index in the launcher's slot word table.
    pub slot_idx: u32,
    /// 128-bit content-addressed `ItemKey` used to query/commit `~/.blaze/store`.
    pub item_key: [u8; 16],
    /// Observed call or loop-backedge hit count at promotion time.
    pub priority_hits: u32,
    /// Promotion trigger kind.
    pub kind: PromoteKind,
}

/// One completed native promotion posted by a background compiler worker.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PromoteDone {
    /// Dense slot index whose word should be atomically updated.
    pub slot_idx: u32,
    /// Byte offset of the compiled native entry relative to the executable slab base.
    pub native_offset: u64,
    /// Byte length of the compiled native machine-code body.
    pub code_len: u32,
    /// Monotonic publication epoch for OSR / retirement tracking.
    pub epoch: u32,
}

/// Non-blocking outcome returned by [`ShmPromoteRing::try_enqueue_nonblocking`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub enum EnqueueStatus {
    /// Enqueued lock-free into the shared-memory request ring.
    Queued,
    /// A promotion is already claimed or, for a conditional enqueue, installed.
    AlreadyPending,
    /// Request ring was full (or CAS race budget exhausted); dropped without blocking so the
    /// caller continues executing immediately in Tier-0.
    RingFullDropped,
    /// `slot_idx` was out of range for the ring's configured `slot_count`.
    SlotOutOfRange { slot_idx: u32, slot_count: u32 },
}

/// Non-blocking outcome returned by [`ShmPromoteRing::try_push_done`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub enum DonePushStatus {
    /// Published lock-free into the shared-memory completion ring.
    Pushed,
    /// Completion ring was full (or CAS race budget exhausted); caller did not block.
    RingFull,
}

/// Causal summary returned by [`ShmPromoteRing::drain_ready_slots`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DrainReport {
    /// Number of completed native slots atomically swapped via `Release`.
    pub swapped: u32,
    /// Number of malformed or out-of-range completions rejected without patching.
    pub rejected: u32,
}

/// Cumulative lock-free telemetry snapshot read from [`ShmPromoteRingHeader`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ShmRingStats {
    pub req_enqueued_total: u64,
    pub req_dropped_full_total: u64,
    pub req_deduped_total: u64,
    pub req_popped_total: u64,
    pub req_corrupt_total: u64,
    pub done_pushed_total: u64,
    pub done_dropped_full_total: u64,
    pub done_drained_total: u64,
    pub slot_swaps_total: u64,
    pub done_rejected_total: u64,
}

/// Configuration for creating a [`ShmPromoteRing`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ShmRingConfig {
    /// Request ring cell count (must be a power of two >= 2).
    pub req_capacity: u32,
    /// Completion ring cell count (must be a power of two >= 2).
    pub done_capacity: u32,
    /// Number of function slots tracked in the atomic pending bitset (1 to MOST_SLOTS).
    pub slot_count: u32,
}

impl ShmRingConfig {
    /// Balanced default capacities for a 1-process Blaze JIT runtime.
    pub const DEFAULT: Self = Self {
        req_capacity: 256,
        done_capacity: 256,
        slot_count: 16_384,
    };
}

/// Typed failure returned when creating, validating, or attaching a [`ShmPromoteRing`] (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShmRingError {
    /// Capacity exceeds the launcher slot limit or a ring length is not a power of two >= 2.
    InvalidCapacity { what: &'static str, value: u32 },
    /// `slot_count` must be >= 1.
    ZeroSlots,
    /// Byte size exceeds the bounds for pointer offsets in one mapping.
    LayoutOverflow,
    /// OS mapping syscall (`mmap` / `VirtualAlloc`) failed.
    OsMap(SysError),
    /// Backing file or mapped region was smaller than required.
    MappingTooSmall { mapped_len: usize, required_bytes: usize },
    /// Attached region base pointer was not 64-byte aligned.
    MisalignedBase { addr: usize },
    /// Creation requires fresh backing so it cannot reset a live ring.
    BackingNotFresh { magic: u64 },
    /// Attached shared-memory magic header did not match [`SHM_RING_MAGIC`].
    BadMagic { found: [u8; 8] },
    /// Attached shared-memory version did not match [`SHM_RING_VERSION`].
    UnsupportedVersion { found: u32, expected: u32 },
    /// Attached shared-memory offsets or counts failed structural consistency checks.
    CorruptHeader { what: &'static str },
}

impl fmt::Display for ShmRingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ShmRingError::InvalidCapacity { what, value } => {
                if value > crate::run_mode::MOST_SLOTS {
                    write!(f, "shm_jit_ring: {what} ({value}) exceeds {} launcher slots", crate::run_mode::MOST_SLOTS)
                } else {
                    write!(f, "shm_jit_ring: {what} ({value}) must be a power of two >= 2")
                }
            }
            ShmRingError::ZeroSlots => {
                write!(f, "shm_jit_ring: slot_count must be >= 1")
            }
            ShmRingError::LayoutOverflow => {
                write!(f, "shm_jit_ring: shared-memory layout exceeds addressable size")
            }
            ShmRingError::OsMap(err) => {
                write!(f, "shm_jit_ring: {err}")
            }
            ShmRingError::MappingTooSmall { mapped_len, required_bytes } => write!(
                f,
                "shm_jit_ring: available region ({mapped_len} bytes) is smaller than required {required_bytes} bytes"
            ),
            ShmRingError::MisalignedBase { addr } => {
                write!(f, "shm_jit_ring: mapping base {addr:#x} is not 64-byte aligned")
            }
            ShmRingError::BackingNotFresh { magic } => {
                write!(f, "shm_jit_ring: creation requires zero magic, found {magic:#x}")
            }
            ShmRingError::BadMagic { found } => {
                write!(f, "shm_jit_ring: bad header magic {found:?} (expected {SHM_RING_MAGIC:?})")
            }
            ShmRingError::UnsupportedVersion { found, expected } => {
                write!(f, "shm_jit_ring: unsupported header version {found} (expected {expected})")
            }
            ShmRingError::CorruptHeader { what } => {
                write!(f, "shm_jit_ring: corrupt header field `{what}`")
            }
        }
    }
}

impl core::error::Error for ShmRingError {}

#[repr(C, align(64))]
struct RingMetaLine {
    /// Atomic magic word written last with `Ordering::Release` during initialization so concurrent
    /// attachers synchronize via `Ordering::Acquire` before reading immutable layout metadata.
    magic: AtomicU64,
    version: u32,
    req_capacity: u32,
    done_capacity: u32,
    slot_count: u32,
    pending_word_count: u32,
    _pad0: u32,
    total_bytes: u64,
    req_cells_offset: u64,
    done_cells_offset: u64,
    pending_bits_offset: u64,
}

#[repr(C, align(64))]
struct ReqProducerLine {
    tail: AtomicU64,
    enqueued_total: AtomicU64,
    dropped_full: AtomicU64,
    deduped_total: AtomicU64,
    _pad: [u64; 4],
}

#[repr(C, align(64))]
struct ReqConsumerLine {
    head: AtomicU64,
    popped_total: AtomicU64,
    corrupt_total: AtomicU64,
    _pad: [u64; 5],
}

#[repr(C, align(64))]
struct DoneProducerLine {
    tail: AtomicU64,
    pushed_total: AtomicU64,
    dropped_full: AtomicU64,
    _pad: [u64; 5],
}

#[repr(C, align(64))]
struct DoneConsumerLine {
    head: AtomicU64,
    drained_total: AtomicU64,
    swapped_total: AtomicU64,
    rejected_total: AtomicU64,
    _pad: [u64; 4],
}

/// Cache-line-padded shared-memory header placed at byte offset 0 of a [`ShmPromoteRing`] mapping.
///
/// Every frequently written atomic cursor sits on its own 64-byte cache line so mutator threads,
/// background compiler workers, and OSR completion drainers never false-share coherent lines.
#[repr(C, align(64))]
pub struct ShmPromoteRingHeader {
    meta: RingMetaLine,
    req_producer: ReqProducerLine,
    req_consumer: ReqConsumerLine,
    done_producer: DoneProducerLine,
    done_consumer: DoneConsumerLine,
}

impl ShmPromoteRingHeader {
    /// Declared request ring capacity (power of two >= 2).
    #[inline]
    #[must_use]
    pub fn req_capacity(&self) -> u32 {
        self.meta.req_capacity
    }

    /// Declared completion ring capacity (power of two >= 2).
    #[inline]
    #[must_use]
    pub fn done_capacity(&self) -> u32 {
        self.meta.done_capacity
    }

    /// Declared number of function slots tracked in the pending bitset.
    #[inline]
    #[must_use]
    pub fn slot_count(&self) -> u32 {
        self.meta.slot_count
    }

    /// Exact byte length of the shared-memory region.
    #[inline]
    #[must_use]
    pub fn total_bytes(&self) -> u64 {
        self.meta.total_bytes
    }
}

/// One cache-line-isolated Vyukov sequence cell in the request ring.
#[repr(C, align(64))]
struct ReqCell {
    seq: AtomicU64,
    slot_and_kind: AtomicU64,
    key_lo: AtomicU64,
    key_hi: AtomicU64,
    priority_hits: AtomicU32,
    _pad0: u32,
    _pad1: [u64; 3],
}

impl ReqCell {
    const fn empty(initial_seq: u64) -> Self {
        Self {
            seq: AtomicU64::new(initial_seq),
            slot_and_kind: AtomicU64::new(0),
            key_lo: AtomicU64::new(0),
            key_hi: AtomicU64::new(0),
            priority_hits: AtomicU32::new(0),
            _pad0: 0,
            _pad1: [0; 3],
        }
    }
}

struct ReqFields<'a> {
    seq: &'a AtomicU64,
    slot_and_kind: &'a AtomicU64,
    key_lo: &'a AtomicU64,
    key_hi: &'a AtomicU64,
    priority_hits: &'a AtomicU32,
}

impl ReqFields<'_> {
    #[inline]
    fn write_req(&self, req: PromoteReq) {
        let slot_and_kind = u64::from(req.slot_idx) | (u64::from(req.kind.to_u8()) << 32);
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = req.item_key;
        let key_lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
        let key_hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
        self.slot_and_kind.store(slot_and_kind, Ordering::Relaxed);
        self.key_lo.store(key_lo, Ordering::Relaxed);
        self.key_hi.store(key_hi, Ordering::Relaxed);
        self.priority_hits.store(req.priority_hits, Ordering::Relaxed);
    }

    #[inline]
    fn read_req(&self) -> Option<PromoteReq> {
        let [s0, s1, s2, s3, tag, ..] = self.slot_and_kind.load(Ordering::Relaxed).to_le_bytes();
        let slot_idx = u32::from_le_bytes([s0, s1, s2, s3]);
        let kind = PromoteKind::from_u8(tag)?;
        let lo = u128::from(self.key_lo.load(Ordering::Relaxed));
        let hi = u128::from(self.key_hi.load(Ordering::Relaxed));
        let item_key = (lo | (hi << 64)).to_le_bytes();
        let priority_hits = self.priority_hits.load(Ordering::Relaxed);
        Some(PromoteReq { slot_idx, item_key, priority_hits, kind })
    }
}

/// One cache-line-isolated Vyukov sequence cell in the completion ring.
#[repr(C, align(64))]
struct DoneCell {
    seq: AtomicU64,
    slot_and_len: AtomicU64,
    native_offset: AtomicU64,
    epoch: AtomicU32,
    _pad0: u32,
    _pad1: [u64; 4],
}

impl DoneCell {
    const fn empty(initial_seq: u64) -> Self {
        Self {
            seq: AtomicU64::new(initial_seq),
            slot_and_len: AtomicU64::new(0),
            native_offset: AtomicU64::new(0),
            epoch: AtomicU32::new(0),
            _pad0: 0,
            _pad1: [0; 4],
        }
    }
}

struct DoneFields<'a> {
    seq: &'a AtomicU64,
    slot_and_len: &'a AtomicU64,
    native_offset: &'a AtomicU64,
    epoch: &'a AtomicU32,
}

impl DoneFields<'_> {
    #[inline]
    fn write_done(&self, done: PromoteDone) {
        let slot_and_len = u64::from(done.slot_idx) | (u64::from(done.code_len) << 32);
        self.slot_and_len.store(slot_and_len, Ordering::Relaxed);
        self.native_offset.store(done.native_offset, Ordering::Relaxed);
        self.epoch.store(done.epoch, Ordering::Relaxed);
    }

    #[inline]
    fn read_done(&self) -> PromoteDone {
        let [a, b, c, d, e, f, g, h] = self.slot_and_len.load(Ordering::Relaxed).to_le_bytes();
        let slot_idx = u32::from_le_bytes([a, b, c, d]);
        let code_len = u32::from_le_bytes([e, f, g, h]);
        let native_offset = self.native_offset.load(Ordering::Relaxed);
        let epoch = self.epoch.load(Ordering::Relaxed);
        PromoteDone { slot_idx, native_offset, code_len, epoch }
    }
}

const _: () = {
    assert!(size_of::<RingMetaLine>() == CACHE_LINE_BYTES);
    assert!(align_of::<RingMetaLine>() == CACHE_LINE_BYTES);
    assert!(size_of::<ReqProducerLine>() == CACHE_LINE_BYTES);
    assert!(align_of::<ReqProducerLine>() == CACHE_LINE_BYTES);
    assert!(size_of::<ReqConsumerLine>() == CACHE_LINE_BYTES);
    assert!(align_of::<ReqConsumerLine>() == CACHE_LINE_BYTES);
    assert!(size_of::<DoneProducerLine>() == CACHE_LINE_BYTES);
    assert!(align_of::<DoneProducerLine>() == CACHE_LINE_BYTES);
    assert!(size_of::<DoneConsumerLine>() == CACHE_LINE_BYTES);
    assert!(align_of::<DoneConsumerLine>() == CACHE_LINE_BYTES);
    assert!(size_of::<ShmPromoteRingHeader>() == 5 * CACHE_LINE_BYTES);
    assert!(align_of::<ShmPromoteRingHeader>() == CACHE_LINE_BYTES);
    assert!(size_of::<ReqCell>() == CACHE_LINE_BYTES);
    assert!(align_of::<ReqCell>() == CACHE_LINE_BYTES);
    assert!(size_of::<DoneCell>() == CACHE_LINE_BYTES);
    assert!(align_of::<DoneCell>() == CACHE_LINE_BYTES);
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ShmRingLayout {
    req_capacity: u32,
    done_capacity: u32,
    slot_count: u32,
    pending_word_count: u32,
    req_cells_offset: usize,
    done_cells_offset: usize,
    pending_bits_offset: usize,
    total_bytes: usize,
}

#[inline]
fn align_up_64(value: usize) -> Option<usize> {
    let rem = value % CACHE_LINE_BYTES;
    if rem == 0 { Some(value) } else { value.checked_add(CACHE_LINE_BYTES - rem) }
}

impl ShmRingLayout {
    fn compute(config: ShmRingConfig) -> Result<Self, ShmRingError> {
        // There can be only one pending promotion per launcher slot. Bound both
        // cell arrays and any dispatch tables derived from attached metadata.
        for (what, value) in [
            ("req_capacity", config.req_capacity),
            ("done_capacity", config.done_capacity),
            ("slot_count", config.slot_count),
        ] {
            if value > crate::run_mode::MOST_SLOTS {
                return Err(ShmRingError::InvalidCapacity { what, value });
            }
        }
        if config.req_capacity < 2 || !config.req_capacity.is_power_of_two() {
            return Err(ShmRingError::InvalidCapacity {
                what: "req_capacity",
                value: config.req_capacity,
            });
        }
        if config.done_capacity < 2 || !config.done_capacity.is_power_of_two() {
            return Err(ShmRingError::InvalidCapacity {
                what: "done_capacity",
                value: config.done_capacity,
            });
        }
        if config.slot_count == 0 {
            return Err(ShmRingError::ZeroSlots);
        }
        let pending_word_count = config.slot_count.div_ceil(64);
        let req_cells_offset = align_up_64(size_of::<ShmPromoteRingHeader>())
            .ok_or(ShmRingError::LayoutOverflow)?;
        let req_cap_usize = usize::try_from(config.req_capacity)
            .map_err(|_| ShmRingError::LayoutOverflow)?;
        let req_bytes = req_cap_usize
            .checked_mul(size_of::<ReqCell>())
            .ok_or(ShmRingError::LayoutOverflow)?;
        let done_cells_offset = req_cells_offset
            .checked_add(req_bytes)
            .and_then(align_up_64)
            .ok_or(ShmRingError::LayoutOverflow)?;
        let done_cap_usize = usize::try_from(config.done_capacity)
            .map_err(|_| ShmRingError::LayoutOverflow)?;
        let done_bytes = done_cap_usize
            .checked_mul(size_of::<DoneCell>())
            .ok_or(ShmRingError::LayoutOverflow)?;
        let pending_bits_offset = done_cells_offset
            .checked_add(done_bytes)
            .and_then(align_up_64)
            .ok_or(ShmRingError::LayoutOverflow)?;
        let pending_words_usize = usize::try_from(pending_word_count)
            .map_err(|_| ShmRingError::LayoutOverflow)?;
        let pending_bytes = pending_words_usize
            .checked_mul(size_of::<AtomicU64>())
            .ok_or(ShmRingError::LayoutOverflow)?;
        let total_bytes = pending_bits_offset
            .checked_add(pending_bytes)
            .and_then(align_up_64)
            .filter(|bytes| isize::try_from(*bytes).is_ok())
            .ok_or(ShmRingError::LayoutOverflow)?;

        Ok(Self {
            req_capacity: config.req_capacity,
            done_capacity: config.done_capacity,
            slot_count: config.slot_count,
            pending_word_count,
            req_cells_offset,
            done_cells_offset,
            pending_bits_offset,
            total_bytes,
        })
    }
}

#[inline]
fn publish_req_cell(cell: ReqFields<'_>, pos: u64, req: PromoteReq) {
    cell.write_req(req);
    // Release (`STLR` on AArch64): publishes every payload store above before `cell.seq` becomes
    // observable to the consumer's `Acquire` (`LDAR`) load.
    cell.seq.store(pos.wrapping_add(1), Ordering::Release);
}

/// Lock-free shared-memory promotion ring mapped over an anonymous or file-backed shared `mmap`.
///
/// Safe to share across threads (`Send + Sync`) and across processes sharing the same backing
/// descriptor (`create_on_shared_fd` + `attach_shared_fd`). Unmaps its own virtual mapping on drop.
pub struct ShmPromoteRing {
    base: NonNull<u8>,
    mapped_len: usize,
    layout: ShmRingLayout,
}

// SAFETY: The ring owns its mapping, which can be accessed and unmapped on any thread.
// Moving the owner leaves its address and the backing guarantees unchanged.
unsafe impl Send for ShmPromoteRing {}
// SAFETY: Concurrent producers and consumers synchronize solely through lock-free atomics in the
// shared mapping; no unsynchronized interior mutability exists.
unsafe impl Sync for ShmPromoteRing {}

impl ShmPromoteRing {
    /// Returns the exact shared-memory byte length required for `config` (for sizing a shared fd).
    pub fn required_bytes(config: ShmRingConfig) -> Result<usize, ShmRingError> {
        Ok(ShmRingLayout::compute(config)?.total_bytes)
    }

    /// Creates and initializes a new shared-memory promotion ring in an anonymous shared mapping
    /// (`MAP_SHARED | MAP_ANONYMOUS` on Unix, `VirtualAlloc` on Windows).
    pub fn create_anonymous(config: ShmRingConfig) -> Result<Self, ShmRingError> {
        let layout = ShmRingLayout::compute(config)?;
        let base = map_anonymous(layout.total_bytes)?;
        Ok(init_mapped_region(base, layout.total_bytes, layout))
    }

    /// Creates and initializes a new shared-memory promotion ring over a caller-sized Unix file
    /// descriptor (`MAP_SHARED`).
    ///
    /// Size `fd` to at least [`ShmPromoteRing::required_bytes`] with a zero first word.
    /// Use `attach_shared_fd` for an existing ring.
    ///
    /// # Safety
    /// Keep `fd` open and bound to the same ordinary shared memory or file during this call.
    /// Throughout the call and while any mapping survives (including leaked views), keep
    /// the backing extent intact. All aliases in every process must exclusively follow this
    /// ring protocol, including the atomic claim of the first word before initialization.
    #[cfg(unix)]
    // SAFETY: Only the caller can exclude truncation and conflicting access through other aliases.
    pub unsafe fn create_on_shared_fd(fd: Fd, config: ShmRingConfig) -> Result<Self, ShmRingError> {
        let layout = ShmRingLayout::compute(config)?;
        let base = map_shared_fd(fd, layout.total_bytes)?;
        // SAFETY: the mapping starts with an aligned atomic magic word. Claim it
        // before touching any cells so another creator cannot reset a live queue.
        let magic = unsafe { &*base.as_ptr().cast::<AtomicU64>() };
        if let Err(found) = magic.compare_exchange(0, u64::MAX, Ordering::AcqRel, Ordering::Acquire) {
            unmap_region(base, layout.total_bytes);
            return Err(ShmRingError::BackingNotFresh { magic: found });
        }
        Ok(init_mapped_region(base, layout.total_bytes, layout))
    }

    /// Attaches a second view (in the same process or a background compiler daemon) to an already
    /// initialized shared-memory promotion ring over a Unix file descriptor (`MAP_SHARED`).
    ///
    /// Validates alignment, magic bytes, version, capacities, and sub-region bounds once up front
    /// and unmaps on any validation failure.
    ///
    /// # Safety
    /// Uphold [`Self::create_on_shared_fd`]'s descriptor, backing and alias requirements.
    /// After publication all peers must leave metadata and padding immutable and use only
    /// the specified atomic accesses to the remaining fields while any view exists.
    #[cfg(unix)]
    // SAFETY: Structural validation cannot enforce the backing lifetime or peer access protocol.
    pub unsafe fn attach_shared_fd(fd: Fd, mapped_len: usize) -> Result<Self, ShmRingError> {
        let min_len = size_of::<ShmPromoteRingHeader>();
        if mapped_len < min_len {
            return Err(ShmRingError::MappingTooSmall { mapped_len, required_bytes: min_len });
        }
        let base = map_shared_fd(fd, mapped_len)?;
        match validate_attached_region(base, mapped_len) {
            Ok(layout) => Ok(Self { base, mapped_len, layout }),
            Err(err) => {
                unmap_region(base, mapped_len);
                Err(err)
            }
        }
    }

    /// Returns a shared reference to the cache-line-padded header at byte offset 0.
    #[inline]
    #[must_use]
    pub fn header(&self) -> &ShmPromoteRingHeader {
        let ptr = self.base.as_ptr().cast::<ShmPromoteRingHeader>();
        // SAFETY: `self.base` is page-aligned (>= 64B) and initialized for `ShmPromoteRingHeader`,
        // which stays mapped for the entire lifetime of `&self`.
        unsafe { &*ptr }
    }

    /// Configured request ring cell capacity (power of two >= 2).
    #[inline]
    #[must_use]
    pub const fn req_capacity(&self) -> u32 {
        self.layout.req_capacity
    }

    /// Configured completion ring cell capacity (power of two >= 2).
    #[inline]
    #[must_use]
    pub const fn done_capacity(&self) -> u32 {
        self.layout.done_capacity
    }

    /// Configured function slot count tracked by the pending deduplication bitset.
    #[inline]
    #[must_use]
    pub const fn slot_count(&self) -> u32 {
        self.layout.slot_count
    }

    /// Exact byte length of the underlying shared-memory mapping.
    #[inline]
    #[must_use]
    pub const fn mapped_len(&self) -> usize {
        self.mapped_len
    }

    #[inline]
    fn req_fields(&self, pos: u64) -> ReqFields<'_> {
        let index = usize::from_ne_bytes((pos & u64::from(self.req_capacity() - 1)).to_ne_bytes());
        // SAFETY: The mask bounds index below the checked capacity. The aligned
        // array fits the live mapping, and publication initialized each atomic.
        // Project directly from the raw pointer to borrow only individual atomics.
        unsafe {
            let start = self.base.as_ptr().add(self.layout.req_cells_offset);
            let cell = start.cast::<ReqCell>().add(index);
            ReqFields {
                seq: &(*cell).seq,
                slot_and_kind: &(*cell).slot_and_kind,
                key_lo: &(*cell).key_lo,
                key_hi: &(*cell).key_hi,
                priority_hits: &(*cell).priority_hits,
            }
        }
    }

    #[inline]
    fn done_fields(&self, pos: u64) -> DoneFields<'_> {
        let index = usize::from_ne_bytes((pos & u64::from(self.done_capacity() - 1)).to_ne_bytes());
        // SAFETY: The mask bounds index below the checked capacity. The aligned
        // array fits the live mapping, and publication initialized each atomic.
        // Project directly from the raw pointer to borrow only individual atomics.
        unsafe {
            let start = self.base.as_ptr().add(self.layout.done_cells_offset);
            let cell = start.cast::<DoneCell>().add(index);
            DoneFields {
                seq: &(*cell).seq,
                slot_and_len: &(*cell).slot_and_len,
                native_offset: &(*cell).native_offset,
                epoch: &(*cell).epoch,
            }
        }
    }

    #[inline]
    fn pending_words(&self) -> &[AtomicU64] {
        // SAFETY: `self.layout.pending_bits_offset` is 64-byte aligned and strictly within `0..self.mapped_len`.
        let ptr = unsafe { self.base.as_ptr().add(self.layout.pending_bits_offset) }.cast::<AtomicU64>();
        let len = usize::try_from(self.layout.pending_word_count).unwrap_or(0);
        // SAFETY: `len` initialized `AtomicU64` words live at `ptr` for the entire lifetime of `&self`.
        unsafe { core::slice::from_raw_parts(ptr.cast_const(), len) }
    }

    /// Returns `true` if `slot_idx` currently has its atomic pending-promotion bit set.
    #[inline]
    #[must_use]
    pub fn is_slot_pending(&self, slot_idx: u32) -> bool {
        if slot_idx >= self.layout.slot_count {
            return false;
        }
        let word_idx = usize::try_from(slot_idx >> 6).unwrap_or(usize::MAX);
        let bit = 1u64 << (slot_idx & 63);
        let Some(word) = self.pending_words().get(word_idx) else {
            return false;
        };
        (word.load(Ordering::Acquire) & bit) != 0
    }

    /// Clears the pending-promotion bit for `slot_idx` (`Ordering::Release`).
    ///
    /// Called automatically when [`ShmPromoteRing::drain_ready_slots`] consumes a completion, or
    /// by a background compiler worker if compilation fails so the slot is never wedged.
    #[inline]
    pub fn clear_pending(&self, slot_idx: u32) {
        if slot_idx >= self.layout.slot_count {
            return;
        }
        let word_idx = usize::try_from(slot_idx >> 6).unwrap_or(usize::MAX);
        let bit = 1u64 << (slot_idx & 63);
        if let Some(word) = self.pending_words().get(word_idx) {
            word.fetch_and(!bit, Ordering::Release);
        }
    }

    /// Enqueues `req` lock-free into the shared-memory request ring.
    ///
    /// **NEVER blocks the caller:**
    /// - Returns [`EnqueueStatus::AlreadyPending`] if `req.slot_idx` is already queued or in-flight.
    /// - Returns [`EnqueueStatus::RingFullDropped`] immediately if the request ring is full (and
    ///   rolls back the pending bit so a future hot check can retry).
    /// - Returns [`EnqueueStatus::SlotOutOfRange`] if `req.slot_idx >= slot_count`.
    #[inline]
    pub fn try_enqueue_nonblocking(&self, req: PromoteReq) -> EnqueueStatus {
        self.try_enqueue_with_publisher(req, None, publish_req_cell)
    }

    /// A prior promotion may have finished since the dispatcher's cold-path load.
    pub(crate) fn try_enqueue_if_cold(
        &self,
        req: PromoteReq,
        slot_word: &AtomicUsize,
    ) -> EnqueueStatus {
        self.try_enqueue_with_publisher(req, Some(slot_word), publish_req_cell)
    }

    fn try_enqueue_with_publisher(
        &self,
        req: PromoteReq,
        slot_word: Option<&AtomicUsize>,
        publish: impl FnOnce(ReqFields<'_>, u64, PromoteReq),
    ) -> EnqueueStatus {
        if req.slot_idx >= self.layout.slot_count {
            return EnqueueStatus::SlotOutOfRange {
                slot_idx: req.slot_idx,
                slot_count: self.layout.slot_count,
            };
        }

        let header = self.header();
        let word_idx = usize::try_from(req.slot_idx >> 6).unwrap_or(usize::MAX);
        let bit = 1u64 << (req.slot_idx & 63);
        let Some(pending_word) = self.pending_words().get(word_idx) else {
            return EnqueueStatus::SlotOutOfRange {
                slot_idx: req.slot_idx,
                slot_count: self.layout.slot_count,
            };
        };

        // AcqRel: synchronizes with any prior `Release` clear of `bit` and claims exclusive
        // in-flight promotion ownership for `req.slot_idx`.
        if (pending_word.fetch_or(bit, Ordering::AcqRel) & bit) != 0 {
            header.req_producer.deduped_total.fetch_add(1, Ordering::Relaxed);
            return EnqueueStatus::AlreadyPending;
        }

        // The drainer publishes the native word before releasing this bit. Recheck
        // under the claim, before reserving a cell that would have to be published.
        if slot_word.is_some_and(|word| word.load(Ordering::Acquire) != 0) {
            pending_word.fetch_and(!bit, Ordering::Release);
            header.req_producer.deduped_total.fetch_add(1, Ordering::Relaxed);
            return EnqueueStatus::AlreadyPending;
        }

        let mut pos = header.req_producer.tail.load(Ordering::Relaxed);

        for _ in 0..CAS_RACE_BOUND {
            let cell = self.req_fields(pos);
            // Acquire (`LDAR` on AArch64): orders our upcoming payload stores after the consumer's
            // reads of this cell from the previous wraparound lap.
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos).cast_signed();
            if diff == 0 {
                match header.req_producer.tail.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        publish(cell, pos, req);
                        header.req_producer.enqueued_total.fetch_add(1, Ordering::Relaxed);
                        return EnqueueStatus::Queued;
                    }
                    Err(observed) => pos = observed,
                }
            } else if diff < 0 {
                // Cell still holds an unpopped entry from the previous lap: ring is full.
                pending_word.fetch_and(!bit, Ordering::Release);
                header.req_producer.dropped_full.fetch_add(1, Ordering::Relaxed);
                return EnqueueStatus::RingFullDropped;
            } else {
                // Another concurrent producer claimed `pos`; reload tail and continue.
                pos = header.req_producer.tail.load(Ordering::Relaxed);
            }
        }

        // Bounded CAS race exhaustion: roll back pending bit and drop non-blockingly.
        pending_word.fetch_and(!bit, Ordering::Release);
        header.req_producer.dropped_full.fetch_add(1, Ordering::Relaxed);
        EnqueueStatus::RingFullDropped
    }

    /// Probe the same publication sequence as the pop, including at cursor wrap.
    /// A reserved but unpublished head cannot yet wake a reader.
    pub(crate) fn has_ready_request(&self) -> bool {
        let head = self.header().req_consumer.head.load(Ordering::Relaxed);
        self.req_fields(head).seq.load(Ordering::Acquire) == head.wrapping_add(1)
    }

    /// Pops the oldest pending [`PromoteReq`] in FIFO order, or `None` if empty / in-flight.
    ///
    /// Safe for single or multiple concurrent background compiler workers (MPMC Vyukov sequence
    /// cells, strictly non-blocking).
    #[must_use]
    pub fn try_pop_request(&self) -> Option<PromoteReq> {
        let header = self.header();
        let cap = u64::from(self.layout.req_capacity);
        let mut pos = header.req_consumer.head.load(Ordering::Relaxed);

        for _ in 0..CAS_RACE_BOUND {
            let cell = self.req_fields(pos);
            // Acquire (`LDAR` on AArch64): pairs with producer's `Release` (`STLR`) store of
            // `pos + 1` so all payload fields written by the producer are visible here.
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos.wrapping_add(1)).cast_signed();
            if diff == 0 {
                match header.req_consumer.head.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        let req = cell.read_req();
                        // Release (`STLR` on AArch64): guarantees our payload reads complete
                        // before the cell is freed for the producer on the next lap (`pos + cap`).
                        cell.seq.store(pos.wrapping_add(cap), Ordering::Release);
                        match req {
                            Some(valid) => {
                                header.req_consumer.popped_total.fetch_add(1, Ordering::Relaxed);
                                return Some(valid);
                            }
                            None => {
                                header.req_consumer.corrupt_total.fetch_add(1, Ordering::Relaxed);
                                return None;
                            }
                        }
                    }
                    Err(observed) => pos = observed,
                }
            } else if diff < 0 {
                // Queue is empty, or producer at `pos` has not yet finished publishing `seq`.
                return None;
            } else {
                // Another consumer claimed `pos`; reload head.
                pos = header.req_consumer.head.load(Ordering::Relaxed);
            }
        }
        None
    }

    /// Publishes a completed native promotion into the shared-memory completion ring without
    /// blocking.
    ///
    /// Callers must have finished writing native machine code and flushing instruction caches
    /// before calling this method; the `Release` store on `DoneCell::seq` publishes those writes
    /// to [`ShmPromoteRing::drain_ready_slots`].
    pub fn try_push_done(&self, done: PromoteDone) -> DonePushStatus {
        let header = self.header();
        let mut pos = header.done_producer.tail.load(Ordering::Relaxed);

        for _ in 0..CAS_RACE_BOUND {
            let cell = self.done_fields(pos);
            // Acquire (`LDAR` on AArch64): orders our payload stores after the previous lap's drain.
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos).cast_signed();
            if diff == 0 {
                match header.done_producer.tail.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        cell.write_done(done);
                        // Release (`STLR` on AArch64): publishes machine-code writes and completion
                        // payload to the foreground drainer's `Acquire` load.
                        cell.seq.store(pos.wrapping_add(1), Ordering::Release);
                        header.done_producer.pushed_total.fetch_add(1, Ordering::Relaxed);
                        return DonePushStatus::Pushed;
                    }
                    Err(observed) => pos = observed,
                }
            } else if diff < 0 {
                header.done_producer.dropped_full.fetch_add(1, Ordering::Relaxed);
                return DonePushStatus::RingFull;
            } else {
                pos = header.done_producer.tail.load(Ordering::Relaxed);
            }
        }

        header.done_producer.dropped_full.fetch_add(1, Ordering::Relaxed);
        DonePushStatus::RingFull
    }

    /// Pops one completed [`PromoteDone`] entry in FIFO order without blocking.
    #[must_use]
    pub fn try_pop_done(&self) -> Option<PromoteDone> {
        let header = self.header();
        let cap = u64::from(self.layout.done_capacity);
        let mut pos = header.done_consumer.head.load(Ordering::Relaxed);

        for _ in 0..CAS_RACE_BOUND {
            let cell = self.done_fields(pos);
            // Acquire (`LDAR` on AArch64): pairs with compiler worker's `Release` store on `seq`.
            let seq = cell.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos.wrapping_add(1)).cast_signed();
            if diff == 0 {
                match header.done_consumer.head.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        let done = cell.read_done();
                        // Release (`STLR` on AArch64): frees cell for the next lap after reads.
                        cell.seq.store(pos.wrapping_add(cap), Ordering::Release);
                        header.done_consumer.drained_total.fetch_add(1, Ordering::Relaxed);
                        return Some(done);
                    }
                    Err(observed) => pos = observed,
                }
            } else if diff < 0 {
                return None;
            } else {
                pos = header.done_consumer.head.load(Ordering::Relaxed);
            }
        }
        None
    }

    /// Probe the head's publication sequence. Reserving a tail position alone cannot
    /// make the payload readable. A concurrent drainer may still win the next pop.
    #[inline]
    #[must_use]
    pub fn has_ready_completions(&self) -> bool {
        let head = self.header().done_consumer.head.load(Ordering::Relaxed);
        self.done_fields(head).seq.load(Ordering::Acquire) == head.wrapping_add(1)
    }

    /// Drains up to `max_drain` completed native promotions and atomically patches `slot_table`.
    ///
    /// For each valid [`PromoteDone`], computes `native_addr = native_base + done.native_offset`,
    /// stores `native_addr` into `slot_table[done.slot_idx]` with `Ordering::Release` (`STLR`),
    /// and clears the slot's pending bit so subsequent calls jump directly to native code.
    #[must_use]
    pub fn drain_ready_slots(
        &self,
        slot_table: &[AtomicUsize],
        native_base: usize,
        max_drain: usize,
    ) -> DrainReport {
        self.drain_ready_slots_with_hooks(slot_table, native_base, max_drain, |_, _| {}, |_, _| {})
    }

    /// Same as [`ShmPromoteRing::drain_ready_slots`], invoking `before_swap(done, native_addr)`
    /// immediately before the atomic `Release` store to `slot_table[slot_idx]` and
    /// `after_swap(done, native_addr)` immediately after (before clearing the pending bit).
    ///
    /// Ordering guarantee on AArch64:
    /// - Any writes in `before_swap` (e.g., `epoch`) happen-before `slot_word.store(addr, Release)`.
    /// - `slot_word.store(addr, Release)` happens-before any `Release` writes in `after_swap`
    ///   which in turn happen-before `clear_pending(slot_idx)`.
    #[must_use]
    pub fn drain_ready_slots_with_hooks(
        &self,
        slot_table: &[AtomicUsize],
        native_base: usize,
        max_drain: usize,
        mut before_swap: impl FnMut(PromoteDone, usize),
        after_swap: impl FnMut(PromoteDone, usize),
    ) -> DrainReport {
        self.drain_checked(slot_table, native_base, max_drain, |done, addr| {
            before_swap(done, addr);
            true
        }, after_swap)
    }

    /// Reject completions without publishing an address if metadata cannot be installed.
    pub(crate) fn drain_checked(
        &self,
        slot_table: &[AtomicUsize],
        native_base: usize,
        max_drain: usize,
        mut before_swap: impl FnMut(PromoteDone, usize) -> bool,
        mut after_swap: impl FnMut(PromoteDone, usize),
    ) -> DrainReport {
        let header = self.header();
        let mut report = DrainReport::default();

        for _ in 0..max_drain {
            let Some(done) = self.try_pop_done() else {
                break;
            };
            let slot = usize::try_from(done.slot_idx).ok().and_then(|idx| slot_table.get(idx));
            let native_addr = usize::try_from(done.native_offset).ok().and_then(|off| {
                let addr = native_base.checked_add(off)?;
                addr.checked_add(usize::try_from(done.code_len).ok()?)?;
                Some(addr)
            });

            match (slot, native_addr) {
                (Some(slot_word), Some(addr)) if done.slot_idx < self.slot_count()
                    && addr != 0 && done.code_len > 0 && before_swap(done, addr) => {
                    // Release (`STLR` on AArch64): publishes the compiled native machine code
                    // (synchronized via `Acquire` on `DoneCell::seq`) and `before_swap` metadata
                    // before any mutator thread's `Acquire` load of `slot_word` observes `addr`.
                    slot_word.store(addr, Ordering::Release);
                    after_swap(done, addr);
                    self.clear_pending(done.slot_idx);
                    header.done_consumer.swapped_total.fetch_add(1, Ordering::Relaxed);
                    report.swapped = report.swapped.saturating_add(1);
                }
                (Some(_), _) | (None, _) => {
                    self.clear_pending(done.slot_idx);
                    header.done_consumer.rejected_total.fetch_add(1, Ordering::Relaxed);
                    report.rejected = report.rejected.saturating_add(1);
                }
            }
        }

        report
    }

    /// Returns a lock-free snapshot of cumulative ring statistics.
    #[must_use]
    pub fn stats(&self) -> ShmRingStats {
        let header = self.header();
        ShmRingStats {
            req_enqueued_total: header.req_producer.enqueued_total.load(Ordering::Relaxed),
            req_dropped_full_total: header.req_producer.dropped_full.load(Ordering::Relaxed),
            req_deduped_total: header.req_producer.deduped_total.load(Ordering::Relaxed),
            req_popped_total: header.req_consumer.popped_total.load(Ordering::Relaxed),
            req_corrupt_total: header.req_consumer.corrupt_total.load(Ordering::Relaxed),
            done_pushed_total: header.done_producer.pushed_total.load(Ordering::Relaxed),
            done_dropped_full_total: header.done_producer.dropped_full.load(Ordering::Relaxed),
            done_drained_total: header.done_consumer.drained_total.load(Ordering::Relaxed),
            slot_swaps_total: header.done_consumer.swapped_total.load(Ordering::Relaxed),
            done_rejected_total: header.done_consumer.rejected_total.load(Ordering::Relaxed),
        }
    }
}

impl Drop for ShmPromoteRing {
    fn drop(&mut self) {
        unmap_region(self.base, self.mapped_len);
    }
}

#[cfg(unix)]
fn map_shared_fd(fd: Fd, len: usize) -> Result<NonNull<u8>, ShmRingError> {
    if isize::try_from(len).is_err() {
        return Err(ShmRingError::LayoutOverflow);
    }
    // mmap can succeed past EOF and fault on the first access, even to the magic word.
    let stat = blaze_sys::posix::proc::stat_fd(fd).map_err(|err| {
        ShmRingError::OsMap(SysError {
            call: "fstat (shm_jit_ring shared fd)",
            errno: i32::from(err.raw()),
            at: 0,
            len,
        })
    })?;
    let available = usize::try_from(stat.st_size).map_err(|_| ShmRingError::LayoutOverflow)?;
    if available < len {
        return Err(ShmRingError::MappingTooSmall { mapped_len: available, required_bytes: len });
    }
    // SAFETY: The file covers the requested extent, which the caller keeps backed.
    // The kernel chooses the mapping address. Callers initialize or validate before use.
    unsafe { mmap(None, len, Prot::READ | Prot::WRITE, MapFlags::SHARED, Some(fd), 0) }
        .map_err(|err| ShmRingError::OsMap(SysError {
            call: "mmap (shm_jit_ring shared fd)",
            errno: i32::from(err.raw()),
            at: 0,
            len,
        }))
}

fn map_anonymous(len: usize) -> Result<NonNull<u8>, ShmRingError> {
    #[cfg(unix)]
    {
        // SAFETY: anonymous `MAP_SHARED` mapping of `len` zero-initialized bytes at a kernel-chosen
        // page-aligned address; no existing mapping is replaced.
        unsafe {
            mmap(
                None,
                len,
                Prot::READ | Prot::WRITE,
                MapFlags::SHARED | MapFlags::ANONYMOUS,
                None,
                0,
            )
        }
        .map_err(|err| {
            ShmRingError::OsMap(SysError {
                call: "mmap (shm_jit_ring anonymous)",
                errno: i32::from(err.raw()),
                at: 0,
                len,
            })
        })
    }
    #[cfg(windows)]
    {
        use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
        // SAFETY: null base allocates a fresh committed RW page-aligned region of `len` bytes.
        let raw = unsafe {
            virtual_alloc(
                ptr::null_mut(),
                len,
                Allocation::RESERVE | Allocation::COMMIT,
                Protect::ReadWrite,
            )
        }
        .map_err(|err| {
            ShmRingError::OsMap(SysError {
                call: "VirtualAlloc (shm_jit_ring)",
                errno: err.code().cast_signed(),
                at: 0,
                len,
            })
        })?;
        Ok(raw.cast::<u8>())
    }
}

#[cfg(unix)]
fn unmap_region(base: NonNull<u8>, len: usize) {
    // SAFETY: `base..base + len` is the exact mapping created by `mmap` in this struct and no
    // references into it remain (`Drop` takes `&mut self`).
    if unsafe { munmap(base, len) }.is_err() {
        // Best-effort teardown in `Drop`: nothing remains to undo if unmapping fails.
    }
}

#[cfg(windows)]
fn unmap_region(base: NonNull<u8>, _len: usize) {
    use blaze_sys::windows::memory::{MemFree, virtual_free};
    // SAFETY: `base` is the exact reservation returned by `virtual_alloc` and no references
    // into it remain (`Drop` takes `&mut self`).
    if unsafe { virtual_free(base.cast(), MemFree::Release) }.is_err() {
        // Best-effort teardown in `Drop`: nothing remains to undo if freeing fails.
    }
}

fn init_mapped_region(
    base: NonNull<u8>,
    mapped_len: usize,
    layout: ShmRingLayout,
) -> ShmPromoteRing {
    // Initialize request cells first (`seq = index`).
    let req_cap = usize::try_from(layout.req_capacity).unwrap_or(0);
    // SAFETY: `layout.req_cells_offset` is 64-byte aligned and within `0..mapped_len`.
    let req_ptr = unsafe { base.as_ptr().add(layout.req_cells_offset) }.cast::<ReqCell>();
    for idx in 0..req_cap {
        let seq = u64::try_from(idx).unwrap_or(0);
        // SAFETY: `idx < req_cap`; `req_ptr.add(idx)` points to uninitialized cell memory within
        // the freshly mapped region.
        let cell_ptr = unsafe { req_ptr.add(idx) };
        // SAFETY: `cell_ptr` is valid, 64-byte aligned, and exclusively owned during init.
        unsafe { ptr::write(cell_ptr, ReqCell::empty(seq)) };
    }

    // Initialize completion cells (`seq = index`).
    let done_cap = usize::try_from(layout.done_capacity).unwrap_or(0);
    // SAFETY: `layout.done_cells_offset` is 64-byte aligned and within `0..mapped_len`.
    let done_ptr = unsafe { base.as_ptr().add(layout.done_cells_offset) }.cast::<DoneCell>();
    for idx in 0..done_cap {
        let seq = u64::try_from(idx).unwrap_or(0);
        // SAFETY: `idx < done_cap`; `done_ptr.add(idx)` is within the freshly mapped region.
        let cell_ptr = unsafe { done_ptr.add(idx) };
        // SAFETY: `cell_ptr` is valid, 64-byte aligned, and exclusively owned during init.
        unsafe { ptr::write(cell_ptr, DoneCell::empty(seq)) };
    }

    // Initialize atomic pending bitset words to 0.
    let pending_words = usize::try_from(layout.pending_word_count).unwrap_or(0);
    // SAFETY: `layout.pending_bits_offset` is 64-byte aligned and within `0..mapped_len`.
    let bits_ptr = unsafe { base.as_ptr().add(layout.pending_bits_offset) }.cast::<AtomicU64>();
    for idx in 0..pending_words {
        // SAFETY: `idx < pending_words`; `bits_ptr.add(idx)` is within the freshly mapped region.
        let word_ptr = unsafe { bits_ptr.add(idx) };
        // SAFETY: `word_ptr` is valid, 8-byte aligned, and exclusively owned during init.
        unsafe { ptr::write(word_ptr, AtomicU64::new(0)) };
    }

    // Concurrent attachers can already load magic. Never overwrite it non-atomically.
    let header_value = ShmPromoteRingHeader {
        meta: RingMetaLine {
            magic: AtomicU64::new(0),
            version: SHM_RING_VERSION,
            req_capacity: layout.req_capacity,
            done_capacity: layout.done_capacity,
            slot_count: layout.slot_count,
            pending_word_count: layout.pending_word_count,
            _pad0: 0,
            total_bytes: u64::try_from(layout.total_bytes).unwrap_or(0),
            req_cells_offset: u64::try_from(layout.req_cells_offset).unwrap_or(0),
            done_cells_offset: u64::try_from(layout.done_cells_offset).unwrap_or(0),
            pending_bits_offset: u64::try_from(layout.pending_bits_offset).unwrap_or(0),
        },
        req_producer: ReqProducerLine {
            tail: AtomicU64::new(0),
            enqueued_total: AtomicU64::new(0),
            dropped_full: AtomicU64::new(0),
            deduped_total: AtomicU64::new(0),
            _pad: [0; 4],
        },
        req_consumer: ReqConsumerLine {
            head: AtomicU64::new(0),
            popped_total: AtomicU64::new(0),
            corrupt_total: AtomicU64::new(0),
            _pad: [0; 5],
        },
        done_producer: DoneProducerLine {
            tail: AtomicU64::new(0),
            pushed_total: AtomicU64::new(0),
            dropped_full: AtomicU64::new(0),
            _pad: [0; 5],
        },
        done_consumer: DoneConsumerLine {
            head: AtomicU64::new(0),
            drained_total: AtomicU64::new(0),
            swapped_total: AtomicU64::new(0),
            rejected_total: AtomicU64::new(0),
            _pad: [0; 4],
        },
    };
    let prefix = size_of::<AtomicU64>();
    // SAFETY: both repr(C) headers start with magic. The remaining bytes are
    // disjoint and exclusively owned until publication, including any padding.
    unsafe {
        ptr::copy_nonoverlapping(
            ptr::addr_of!(header_value).cast::<u8>().add(prefix),
            base.as_ptr().add(prefix),
            size_of::<ShmPromoteRingHeader>() - prefix,
        );
    }

    let magic_ptr = base.as_ptr().cast::<AtomicU64>();
    // SAFETY: `magic` sits at byte offset 0 of `ShmPromoteRingHeader` (64-byte aligned) and was
    // either zero from anonymous mapping or claimed by the shared creator.
    let magic_atomic = unsafe { &*magic_ptr };
    // Release (`STLR` on AArch64): publishes every cell and header metadata write above before
    // any concurrent attacher's `Acquire` load can observe `SHM_RING_MAGIC`.
    magic_atomic.store(SHM_RING_MAGIC_U64, Ordering::Release);

    ShmPromoteRing { base, mapped_len, layout }
}

#[cfg(any(unix, test))]
fn validate_attached_region(
    base: NonNull<u8>,
    mapped_len: usize,
) -> Result<ShmRingLayout, ShmRingError> {
    let addr = base.as_ptr().addr();
    if addr % CACHE_LINE_BYTES != 0 {
        return Err(ShmRingError::MisalignedBase { addr });
    }
    let min_header = size_of::<ShmPromoteRingHeader>();
    if mapped_len < min_header {
        return Err(ShmRingError::MappingTooSmall { mapped_len, required_bytes: min_header });
    }

    // Synchronize ONLY on the atomic `magic` word at offset 0 first so we never form a reference
    // to immutable header fields before observing the initializer's `Release` publication.
    let magic_ptr = base.as_ptr().cast::<AtomicU64>();
    // SAFETY: `base` is 64-byte aligned and `mapped_len >= size_of::<ShmPromoteRingHeader>() >= 8`,
    // and offset 0 holds `RingMetaLine::magic: AtomicU64`.
    let magic_atomic = unsafe { &*magic_ptr };
    let found_magic = magic_atomic.load(Ordering::Acquire).to_le_bytes();
    if found_magic != SHM_RING_MAGIC {
        return Err(ShmRingError::BadMagic { found: found_magic });
    }

    let header_ptr = base.as_ptr().cast::<ShmPromoteRingHeader>();
    // SAFETY: `Acquire` on `magic` paired with `init_mapped_region`'s `Release`, so all immutable
    // `meta` fields are fully initialized and frozen for the lifetime of the shared region.
    let header = unsafe { &*header_ptr };
    let meta = &header.meta;

    if meta.version != SHM_RING_VERSION {
        return Err(ShmRingError::UnsupportedVersion {
            found: meta.version,
            expected: SHM_RING_VERSION,
        });
    }

    let expected = ShmRingLayout::compute(ShmRingConfig {
        req_capacity: meta.req_capacity,
        done_capacity: meta.done_capacity,
        slot_count: meta.slot_count,
    })?;

    if meta.pending_word_count != expected.pending_word_count {
        return Err(ShmRingError::CorruptHeader { what: "pending_word_count" });
    }
    let declared_total = usize::try_from(meta.total_bytes)
        .map_err(|_| ShmRingError::CorruptHeader { what: "total_bytes" })?;
    if declared_total != expected.total_bytes {
        return Err(ShmRingError::CorruptHeader { what: "total_bytes" });
    }
    if mapped_len < expected.total_bytes {
        return Err(ShmRingError::MappingTooSmall {
            mapped_len,
            required_bytes: expected.total_bytes,
        });
    }
    if usize::try_from(meta.req_cells_offset).ok() != Some(expected.req_cells_offset) {
        return Err(ShmRingError::CorruptHeader { what: "req_cells_offset" });
    }
    if usize::try_from(meta.done_cells_offset).ok() != Some(expected.done_cells_offset) {
        return Err(ShmRingError::CorruptHeader { what: "done_cells_offset" });
    }
    if usize::try_from(meta.pending_bits_offset).ok() != Some(expected.pending_bits_offset) {
        return Err(ShmRingError::CorruptHeader { what: "pending_bits_offset" });
    }

    Ok(expected)
}

#[cfg(test)]
mod tests {
    use core::ptr::NonNull;
    use core::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
    use core::time::Duration;

    use blaze_core::wait::{Clock, Deadline, Monotonic};

    use super::{
        CACHE_LINE_BYTES, DonePushStatus, EnqueueStatus, PromoteDone, PromoteKind, PromoteReq,
        ReqCell, ShmPromoteRing, ShmPromoteRingHeader, ShmRingConfig, ShmRingError,
        validate_attached_region,
    };

    const TEST_DEADLINE: Duration = Duration::from_secs(10);

    fn make_key(tag: u32, seq: u32) -> [u8; 16] {
        let mut key = [0u8; 16];
        let a = tag.to_le_bytes();
        let b = seq.to_le_bytes();
        let c = tag.wrapping_mul(0x9E37_79B9).to_le_bytes();
        let d = seq.wrapping_add(0x517C_C1B7).to_le_bytes();
        key[0..4].copy_from_slice(&a);
        key[4..8].copy_from_slice(&b);
        key[8..12].copy_from_slice(&c);
        key[12..16].copy_from_slice(&d);
        key
    }

    #[cfg(unix)]
    #[test]
    fn shared_ring_requires_backing_for_the_entire_mapping() {
        use std::os::fd::AsRawFd;

        let path = std::env::temp_dir().join(format!("blaze-shm-ring-{}", std::process::id()));
        let file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(&path)
            .expect("create shared ring backing");
        std::fs::remove_file(&path).expect("unlink open ring backing");
        let fd = blaze_sys::Fd::new(file.as_raw_fd());
        let config = ShmRingConfig { req_capacity: 2, done_capacity: 2, slot_count: 1 };
        let required_bytes = ShmPromoteRing::required_bytes(config).expect("tiny ring layout");
        for mapped_len in [0, required_bytes - 1] {
            file.set_len(mapped_len as u64).expect("size short backing");
            let short = ShmRingError::MappingTooSmall { mapped_len, required_bytes };
            // SAFETY: The unlinked file is private and stable during both calls.
            // Any unexpected successful mapping drops before resizing.
            unsafe {
                assert_eq!(ShmPromoteRing::create_on_shared_fd(fd, config).err(), Some(short));
                assert_eq!(ShmPromoteRing::attach_shared_fd(fd, required_bytes).err(), Some(short));
            }
        }
        file.set_len(required_bytes as u64).expect("size exact backing");
        // SAFETY: The unlinked file remains open and unchanged except through
        // these ring APIs until both views have been dropped.
        unsafe {
            let ring = ShmPromoteRing::create_on_shared_fd(fd, config).expect("initialize exact fit");
            assert_eq!(
                ShmPromoteRing::create_on_shared_fd(fd, config).err(),
                Some(ShmRingError::BackingNotFresh { magic: super::SHM_RING_MAGIC_U64 })
            );
            let view = ShmPromoteRing::attach_shared_fd(fd, required_bytes).expect("attach exact fit");
            assert_eq!(view.mapped_len(), ring.mapped_len());
        }
    }

    #[test]
    fn malformed_completions_cannot_publish_entry_points() {
        let ring = ShmPromoteRing::create_anonymous(ShmRingConfig {
            req_capacity: 2, done_capacity: 4, slot_count: 1,
        }).expect("tiny ring");
        let slots = [AtomicUsize::new(7), AtomicUsize::new(8)];
        for (slot_idx, native_offset, code_len) in [(1, 1, 4), (0, u64::MAX - 2, 4), (0, 0, 4), (0, 1, 0)] {
            let done = PromoteDone { slot_idx, native_offset, code_len, epoch: 1 };
            assert_eq!(ring.try_push_done(done), DonePushStatus::Pushed);
        }
        let report = ring.drain_ready_slots_with_hooks(
            &slots, 0, 4, |_, _| panic!("before invalid swap"), |_, _| panic!("after invalid swap"),
        );
        assert_eq!(report.rejected, 4);
        assert_eq!(report.swapped, 0);
        assert_eq!(slots.map(AtomicUsize::into_inner), [7, 8]);
    }

    #[test]
    fn shm_ring_layout_invariants_and_cache_line_alignment() {
        assert_eq!(align_of::<ShmPromoteRingHeader>(), CACHE_LINE_BYTES);
        assert_eq!(size_of::<ShmPromoteRingHeader>(), 5 * CACHE_LINE_BYTES);
        assert_eq!(align_of::<ReqCell>(), CACHE_LINE_BYTES);
        assert_eq!(size_of::<ReqCell>(), CACHE_LINE_BYTES);

        assert_eq!(
            ShmPromoteRing::required_bytes(ShmRingConfig {
                req_capacity: 0,
                done_capacity: 4,
                slot_count: 8,
            }),
            Err(ShmRingError::InvalidCapacity { what: "req_capacity", value: 0 })
        );
        assert_eq!(
            ShmPromoteRing::required_bytes(ShmRingConfig {
                req_capacity: 3,
                done_capacity: 4,
                slot_count: 8,
            }),
            Err(ShmRingError::InvalidCapacity { what: "req_capacity", value: 3 })
        );
        assert_eq!(
            ShmPromoteRing::required_bytes(ShmRingConfig {
                req_capacity: 4,
                done_capacity: 4,
                slot_count: 0,
            }),
            Err(ShmRingError::ZeroSlots)
        );

        let ring = ShmPromoteRing::create_anonymous(ShmRingConfig {
            req_capacity: 4,
            done_capacity: 4,
            slot_count: 8,
        })
        .expect("anonymous shm ring creation");
        assert_eq!(
            ring.try_enqueue_nonblocking(PromoteReq {
                slot_idx: 8,
                item_key: make_key(1, 8),
                priority_hits: 64,
                kind: PromoteKind::HotCall,
            }),
            EnqueueStatus::SlotOutOfRange { slot_idx: 8, slot_count: 8 }
        );

        // Verify attach-time header validation on valid, truncated, misaligned, and zeroed regions.
        let validated = validate_attached_region(ring.base, ring.mapped_len())
            .expect("valid initialized ring must pass attach validation");
        assert_eq!(validated.req_capacity, 4);
        assert_eq!(validated.done_capacity, 4);
        assert_eq!(validated.slot_count, 8);

        assert_eq!(
            validate_attached_region(ring.base, size_of::<ShmPromoteRingHeader>() - 1),
            Err(ShmRingError::MappingTooSmall {
                mapped_len: size_of::<ShmPromoteRingHeader>() - 1,
                required_bytes: size_of::<ShmPromoteRingHeader>(),
            })
        );

        // SAFETY: `ring.base` has length >= 320 bytes, so `add(1)` stays strictly in bounds.
        let unaligned_ptr = unsafe { ring.base.as_ptr().add(1) };
        let unaligned = NonNull::new(unaligned_ptr).expect("non-null misaligned probe");
        assert_eq!(
            validate_attached_region(unaligned, ring.mapped_len() - 1),
            Err(ShmRingError::MisalignedBase { addr: unaligned_ptr.addr() })
        );

        #[repr(C, align(64))]
        struct ZeroedHeader([u8; size_of::<ShmPromoteRingHeader>()]);
        let mut zeroed = ZeroedHeader([0u8; size_of::<ShmPromoteRingHeader>()]);
        let zeroed_ptr =
            NonNull::new(zeroed.0.as_mut_ptr()).expect("non-null aligned zeroed header");
        assert_eq!(
            validate_attached_region(zeroed_ptr, size_of::<ZeroedHeader>()),
            Err(ShmRingError::BadMagic { found: [0u8; 8] })
        );
    }

    #[test]
    fn bridge_observes_published_head_across_u64_wrap() {
        let bridge = crate::run_mode::in_process::InProcessBridge::with_ring_config(ShmRingConfig {
            req_capacity: 2,
            done_capacity: 2,
            slot_count: 2,
        }).expect("bridge");
        let ring = bridge.promote_ring();
        let header = ring.header();
        // Empty at MAX. Cell 1 is next, then cell 0 at position zero.
        header.req_producer.tail.store(u64::MAX, Ordering::Relaxed);
        header.req_consumer.head.store(u64::MAX, Ordering::Relaxed);
        header.req_producer.enqueued_total.store(u64::MAX, Ordering::Relaxed);
        header.req_consumer.popped_total.store(u64::MAX, Ordering::Relaxed);
        ring.req_fields(u64::MAX).seq.store(u64::MAX, Ordering::Relaxed);
        for slot_idx in 0..2 {
            let req = PromoteReq {
                slot_idx,
                item_key: make_key(1, slot_idx),
                priority_hits: 64,
                kind: PromoteKind::HotCall,
            };
            let status = ring.try_enqueue_with_publisher(req, None, |cell, pos, request| {
                assert!(!bridge.has_parent_readable());
                super::publish_req_cell(cell, pos, request);
                assert!(bridge.has_parent_readable());
            });
            assert_eq!(status, EnqueueStatus::Queued);
            assert!(bridge.wait_parent_readable(Duration::ZERO));
            assert_eq!(ring.try_pop_request(), Some(req));
            ring.clear_pending(slot_idx);
            assert!(!bridge.has_parent_readable());
        }
    }

    #[test]
    fn shm_promote_ring_full_never_blocks_and_preserves_fifo_under_wraparound() {
        // Hostile tiny ring cap = 4 (Rule 43) to force continuous wraparound and ring-full drops.
        const CAP: u32 = 4;
        const SLOTS: u32 = 256;
        let ring = ShmPromoteRing::create_anonymous(ShmRingConfig {
            req_capacity: CAP,
            done_capacity: CAP,
            slot_count: SLOTS,
        })
        .expect("tiny cap shm ring");

        // Part 1: Deterministic fill, dedup, non-blocking full drop, and 32-lap FIFO wraparound.
        for slot in 0..CAP {
            let status = ring.try_enqueue_nonblocking(PromoteReq {
                slot_idx: slot,
                item_key: make_key(1, slot),
                priority_hits: 64 + slot,
                kind: PromoteKind::HotCall,
            });
            assert_eq!(status, EnqueueStatus::Queued, "slot {slot} should enqueue into free cell");
        }

        // Duplicate slot must deduplicate cleanly without consuming a ring cell.
        assert_eq!(
            ring.try_enqueue_nonblocking(PromoteReq {
                slot_idx: 1,
                item_key: make_key(1, 1),
                priority_hits: 99,
                kind: PromoteKind::HotCall,
            }),
            EnqueueStatus::AlreadyPending
        );

        // 5th distinct slot into a full cap=4 ring MUST return RingFullDropped immediately and
        // roll back its pending bit so it can enqueue once space frees up.
        assert_eq!(
            ring.try_enqueue_nonblocking(PromoteReq {
                slot_idx: CAP,
                item_key: make_key(1, CAP),
                priority_hits: 128,
                kind: PromoteKind::LoopBackedgeOsr,
            }),
            EnqueueStatus::RingFullDropped
        );
        assert!(
            !ring.is_slot_pending(CAP),
            "ring-full drop must roll back pending bit so slot is never wedged"
        );

        // Drain the initial 4 items in strict FIFO order.
        for slot in 0..CAP {
            let popped = ring.try_pop_request().expect("queued request must pop in FIFO order");
            assert_eq!(popped.slot_idx, slot);
            assert_eq!(popped.item_key, make_key(1, slot));
            assert_eq!(popped.priority_hits, 64 + slot);
            assert_eq!(popped.kind, PromoteKind::HotCall);
            ring.clear_pending(slot);
        }
        assert_eq!(ring.try_pop_request(), None, "ring must be empty after popping all 4");

        // Now push and pop across 32 full wraparound laps (128 items) checking strict FIFO order.
        for lap in 0u32..32 {
            for offset in 0..CAP {
                let seq = lap * CAP + offset;
                let slot_idx = seq % SLOTS;
                let kind = match seq % 3 {
                    0 => PromoteKind::HotCall,
                    1 => PromoteKind::LoopBackedgeOsr,
                    _ => PromoteKind::SpeculativeWarmup,
                };
                let status = ring.try_enqueue_nonblocking(PromoteReq {
                    slot_idx,
                    item_key: make_key(2, seq),
                    priority_hits: 100 + seq,
                    kind,
                });
                assert_eq!(status, EnqueueStatus::Queued, "lap {lap} offset {offset}");
            }
            for offset in 0..CAP {
                let seq = lap * CAP + offset;
                let expected_slot = seq % SLOTS;
                let expected_kind = match seq % 3 {
                    0 => PromoteKind::HotCall,
                    1 => PromoteKind::LoopBackedgeOsr,
                    _ => PromoteKind::SpeculativeWarmup,
                };
                let popped = ring.try_pop_request().expect("wraparound FIFO pop");
                assert_eq!(popped.slot_idx, expected_slot);
                assert_eq!(popped.item_key, make_key(2, seq));
                assert_eq!(popped.priority_hits, 100 + seq);
                assert_eq!(popped.kind, expected_kind);
                ring.clear_pending(expected_slot);
            }
        }

        // Part 2: Concurrent multi-producer + consumer + OSR drainer under tiny cap = 4.
        const PRODUCERS: u32 = 4;
        const ITEMS_PER_PRODUCER: u32 = 32;
        const TOTAL_ITEMS: u32 = PRODUCERS * ITEMS_PER_PRODUCER;
        const NATIVE_BASE: usize = 0x1000_0000;

        let slot_table: Vec<AtomicUsize> = (0..SLOTS).map(|_| AtomicUsize::new(0)).collect();
        let producers_done = AtomicBool::new(false);
        let enqueued_count = AtomicU32::new(0);
        let dropped_full_count = AtomicU32::new(0);
        let consumed_count = AtomicU32::new(0);
        let swapped_count = AtomicU32::new(0);

        std::thread::scope(|scope| {
            // Spawn 4 concurrent producer threads sharing disjoint slot ranges.
            for producer_id in 0..PRODUCERS {
                let ring_ref = &ring;
                let enqueued_ref = &enqueued_count;
                let dropped_ref = &dropped_full_count;
                scope.spawn(move || {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                    for local_i in 0..ITEMS_PER_PRODUCER {
                        let slot_idx = producer_id * ITEMS_PER_PRODUCER + local_i;
                        let req = PromoteReq {
                            slot_idx,
                            item_key: make_key(producer_id + 10, slot_idx),
                            priority_hits: 64 + local_i,
                            kind: PromoteKind::HotCall,
                        };
                        loop {
                            match ring_ref.try_enqueue_nonblocking(req) {
                                EnqueueStatus::Queued => {
                                    enqueued_ref.fetch_add(1, Ordering::Relaxed);
                                    break;
                                }
                                EnqueueStatus::RingFullDropped => {
                                    dropped_ref.fetch_add(1, Ordering::Relaxed);
                                    assert!(
                                        !deadline.passed(clock.now()),
                                        "producer {producer_id} exceeded bounded deadline"
                                    );
                                    std::thread::yield_now();
                                }
                                EnqueueStatus::AlreadyPending => {
                                    panic!("disjoint slot {slot_idx} reported AlreadyPending");
                                }
                                EnqueueStatus::SlotOutOfRange { .. } => {
                                    panic!("valid slot {slot_idx} reported SlotOutOfRange");
                                }
                            }
                        }
                    }
                });
            }

            // Spawn background compiler consumer thread popping requests and posting PromoteDone.
            let compiler_handle = {
                let ring_ref = &ring;
                let done_flag = &producers_done;
                let consumed_ref = &consumed_count;
                scope.spawn(move || {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                    while consumed_ref.load(Ordering::Acquire) < TOTAL_ITEMS {
                        if let Some(req) = ring_ref.try_pop_request() {
                            let producer_id = req.slot_idx / ITEMS_PER_PRODUCER;
                            let expected_key = make_key(producer_id + 10, req.slot_idx);
                            assert_eq!(
                                req.item_key, expected_key,
                                "torn or corrupted item_key for slot {}",
                                req.slot_idx
                            );
                            let done = PromoteDone {
                                slot_idx: req.slot_idx,
                                native_offset: u64::from(req.slot_idx + 1) * 0x100,
                                code_len: 128,
                                epoch: 1,
                            };
                            loop {
                                match ring_ref.try_push_done(done) {
                                    DonePushStatus::Pushed => break,
                                    DonePushStatus::RingFull => {
                                        assert!(
                                            !deadline.passed(clock.now()),
                                            "compiler push_done exceeded bounded deadline"
                                        );
                                        std::thread::yield_now();
                                    }
                                }
                            }
                            consumed_ref.fetch_add(1, Ordering::Release);
                        } else {
                            assert!(
                                !deadline.passed(clock.now()),
                                "compiler consumer exceeded bounded deadline (done={})",
                                done_flag.load(Ordering::Acquire)
                            );
                            std::thread::yield_now();
                        }
                    }
                })
            };

            // Foreground drainer thread atomically patching slot_table via Release/Acquire.
            let drainer_handle = {
                let ring_ref = &ring;
                let table_ref = &slot_table;
                let swapped_ref = &swapped_count;
                scope.spawn(move || {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                    while swapped_ref.load(Ordering::Acquire) < TOTAL_ITEMS {
                        let report = ring_ref.drain_ready_slots(table_ref, NATIVE_BASE, 8);
                        assert_eq!(report.rejected, 0, "valid completions must not be rejected");
                        if report.swapped > 0 {
                            swapped_ref.fetch_add(report.swapped, Ordering::Release);
                        } else {
                            assert!(
                                !deadline.passed(clock.now()),
                                "drainer exceeded bounded deadline"
                            );
                            std::thread::yield_now();
                        }
                    }
                })
            };

            compiler_handle.join().expect("compiler thread");
            producers_done.store(true, Ordering::Release);
            drainer_handle.join().expect("drainer thread");
        });

        assert_eq!(enqueued_count.load(Ordering::Acquire), TOTAL_ITEMS);
        assert_eq!(consumed_count.load(Ordering::Acquire), TOTAL_ITEMS);
        assert_eq!(swapped_count.load(Ordering::Acquire), TOTAL_ITEMS);

        let stats = ring.stats();
        let expected_total_reqs = u64::from(CAP + 32 * CAP + TOTAL_ITEMS);
        assert_eq!(stats.req_enqueued_total, expected_total_reqs);
        assert_eq!(stats.req_popped_total, expected_total_reqs);
        assert_eq!(stats.req_deduped_total, 1);
        assert_eq!(stats.req_corrupt_total, 0);
        assert_eq!(
            stats.req_dropped_full_total,
            1 + u64::from(dropped_full_count.load(Ordering::Relaxed))
        );
        assert_eq!(stats.done_pushed_total, u64::from(TOTAL_ITEMS));
        assert_eq!(stats.done_drained_total, u64::from(TOTAL_ITEMS));
        assert_eq!(stats.slot_swaps_total, u64::from(TOTAL_ITEMS));
        assert_eq!(stats.done_rejected_total, 0);

        for slot_idx in 0..TOTAL_ITEMS {
            let expected_addr = NATIVE_BASE + usize::try_from(u64::from(slot_idx + 1) * 0x100).unwrap();
            assert_eq!(
                slot_table[usize::try_from(slot_idx).unwrap()].load(Ordering::Acquire),
                expected_addr,
                "slot {slot_idx} was not atomically patched to expected native address"
            );
            assert!(
                !ring.is_slot_pending(slot_idx),
                "slot {slot_idx} pending bit must be cleared after drain"
            );
        }
    }

    /// Planted-bug control (Rule 43 & 53): publishing `cell.seq` BEFORE writing payload fields
    /// must be caught deterministically by the consumer oracle as a torn/stale read.
    #[test]
    fn shm_ring_planted_publish_before_write_caught_by_oracle() {
        let ring = ShmPromoteRing::create_anonymous(ShmRingConfig {
            req_capacity: 4,
            done_capacity: 4,
            slot_count: 16,
        })
        .expect("planted-bug shm ring");

        let expected = PromoteReq {
            slot_idx: 7,
            item_key: make_key(0xDEAD, 0xBEEF),
            priority_hits: 77,
            kind: PromoteKind::LoopBackedgeOsr,
        };
        let published_early = AtomicBool::new(false);
        let consumer_observed = AtomicBool::new(false);

        let observed = std::thread::scope(|scope| {
            let producer = scope.spawn(|| {
                let clock = Monotonic::new();
                let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                let status = ring.try_enqueue_with_publisher(expected, None, |cell, pos, req| {
                    // PLANTED BUG: publish `seq` BEFORE writing payload fields!
                    cell.seq.store(pos.wrapping_add(1), Ordering::Release);
                    published_early.store(true, Ordering::Release);
                    while !consumer_observed.load(Ordering::Acquire) {
                        assert!(!deadline.passed(clock.now()), "planted producer deadline");
                        std::thread::yield_now();
                    }
                    cell.write_req(req);
                });
                assert_eq!(status, EnqueueStatus::Queued);
            });

            let clock = Monotonic::new();
            let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
            while !published_early.load(Ordering::Acquire) {
                assert!(!deadline.passed(clock.now()), "planted consumer wait deadline");
                std::thread::yield_now();
            }
            let popped = ring.try_pop_request().expect("consumer pops early-published cell");
            consumer_observed.store(true, Ordering::Release);
            producer.join().expect("planted producer join");
            popped
        });

        assert_ne!(
            observed, expected,
            "oracle must detect torn/zeroed payload when seq is published before payload write"
        );
    }
}
