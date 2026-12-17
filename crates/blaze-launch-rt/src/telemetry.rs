//! Multi-producer multi-consumer (MPMC) shared-memory telemetry ring
//! (bounded Vyukov ring, zero allocations, zero locks, O(1) non-blocking drop when full).
//!
//! Program threads push fixed 64-byte [`Event`]s from observe stubs (`observe.rs`),
//! intercepted C/OS calls (`run_mode/bind.rs`), and thread lifecycle hooks (`threads.rs`)
//! without ever touching the fd 3 CBOR control channel. The parent process or local viewer
//! attaches to the same shared-memory mapping out-of-band via [`Telemetry::attach`] and
//! drains events with [`Telemetry::pop`] / [`Telemetry::drain`].
//!
//! # Ordering & safety
//!
//! Each ring cell carries a lap-relative turn counter `seq: AtomicU64` (`turn = pos - idx`),
//! initialized to `0` (so zero-filled OS pages after exclusive creation + `ftruncate` are already valid
//! lap-0 slots without touching or allocating pages past the header):
//!
//! - **Producer (`try_push`)**: claims ticket `pos` via CAS on `tail` (bounded to
//!   [`MAX_CAS_TRIES`] attempts per rule 18; full or contended increments `dropped` and
//!   returns `false`), verifies `cell.seq.load(Acquire) == pos - idx`, writes `cell.event`, and
//!   publishes `cell.seq.store((pos - idx) + 1, Release)`.
//! - **Consumer (`pop`)**: checks `cell.seq.load(Acquire) == (head - idx) + 1`, claims
//!   `head` by CAS, reads `cell.event`, then publishes `cell.seq.store((head - idx) + cap, Release)`.
//!
//! The turn handoffs order the relaxed event words for cooperating peers. Atomic
//! words also keep accesses race-free if a damaged file violates the turn protocol.
//! Like any file mapping, the backing file must remain sized while mapped.

use core::fmt;
use core::marker::PhantomData;
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering};

pub use blaze_launch::telemetry::{
    AllocOp, Event, EventKind, IoOp, MAGIC, SHADOW_DEPTH, SpanId, VAR, VERSION,
};

/// Default ring capacity when creating a per-run telemetry file (2,048 events = 256 KiB;
/// APFS materializes `MAP_SHARED` mappings up to EOF on first dirty page, so sizing at 256 KiB
/// keeps per-run disk & RAM 8x smaller than 2 MiB while still buffering >100k events/s at a
/// 16 ms viewer poll; Linux stays sparse past the header via [`Telemetry::init_zeroed`]).
pub const DEFAULT_CAP: u32 = 1 << 11;

/// Maximum CAS attempts per `try_push` before counting a contention drop (rule 18).
pub const MAX_CAS_TRIES: u32 = 64;

/// Minimum supported ring capacity (power of two).
pub const MIN_CAP: u32 = 16;

/// Why a telemetry ring could not be initialized, attached, or mapped.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TelemetryError {
    /// `cap` is not a power of two or is below [`MIN_CAP`].
    BadCap { cap: u32 },
    /// Base pointer is not aligned to `align`.
    Unaligned { addr: usize, align: usize },
    /// Buffer has `have` bytes where `need` are required.
    TooSmall { have: usize, need: usize },
    /// Shared header does not begin with [`MAGIC`].
    BadMagic { got: [u8; 8] },
    /// Shared header version does not match [`VERSION`].
    BadVersion { got: u32 },
    /// Header `mask` does not equal `cap - 1`.
    BadMask { cap: u32, mask: u64 },
    /// OS call failed while opening, sizing, or mapping the shared file.
    Os { call: &'static str, errno: i32 },
    /// [`MappedRing::attach_file`] found no file at the path (`ENOENT`): the one refusal a
    /// caller may answer by creating the ring.
    Absent,
}

impl fmt::Display for TelemetryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TelemetryError::BadCap { cap } => {
                write!(f, "telemetry ring capacity {cap} must be a power of two >= {MIN_CAP}")
            }
            TelemetryError::Unaligned { addr, align } => {
                write!(f, "telemetry ring base {addr:#x} is not {align}-byte aligned")
            }
            TelemetryError::TooSmall { have, need } => {
                write!(f, "telemetry ring region is {have} bytes, needs at least {need}")
            }
            TelemetryError::BadMagic { got } => {
                write!(f, "telemetry ring header magic {got:02x?} is not {MAGIC:02x?}")
            }
            TelemetryError::BadVersion { got } => {
                write!(f, "telemetry ring version {got} != expected {VERSION}")
            }
            TelemetryError::BadMask { cap, mask } => {
                write!(f, "telemetry ring mask {mask:#x} does not match capacity {cap}")
            }
            TelemetryError::Os { call, errno } => {
                write!(f, "telemetry ring `{call}` failed with errno {errno}")
            }
            TelemetryError::Absent => f.write_str("no telemetry ring file is there"),
        }
    }
}

impl core::error::Error for TelemetryError {}

/// Planted bugs for the ring concurrency test (rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RingPlant {
    None,
    /// Skips the turn-counter check on push, overwriting unread slots under wraparound.
    SkipTurnCheck,
}

/// Shared-memory ring header (cache-line aligned).
#[repr(C, align(64))]
pub struct Header {
    magic: AtomicU64,
    version: AtomicU32,
    cap: AtomicU32,
    mask: AtomicU64,
    tail: AtomicU64,
    head: AtomicU64,
    dropped: AtomicU64,
    shadow_overflows: AtomicU64,
    unwound_spans: AtomicU64,
}

const _: () = assert!(core::mem::align_of::<Header>() == 64);

/// One ring slot: turn counter + 64-byte event, padded to 128 bytes to avoid false sharing
/// between adjacent producers on Apple Silicon (128-byte cache lines).
#[repr(C, align(128))]
struct Cell {
    seq: AtomicU64,
    event: [AtomicU64; 8],
}

const _: () = assert!(core::mem::size_of::<Cell>() == 128);
const _: () = assert!(core::mem::align_of::<Cell>() == 128);
const _: () = assert!(core::mem::size_of::<Header>() <= core::mem::align_of::<Cell>());

/// Snapshot of ring counters for diagnostics and viewers.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Stats {
    pub cap: u32,
    pub pushed: u64,
    pub popped: u64,
    pub dropped: u64,
    pub shadow_overflows: u64,
    pub unwound_spans: u64,
}

/// A live view of a shared-memory telemetry ring valid for `'r`.
pub struct Telemetry<'r> {
    header: NonNull<Header>,
    cells: NonNull<Cell>,
    cap: u32,
    mask: u64,
    _region: PhantomData<&'r ()>,
}

// SAFETY: the mapping is live for 'r and has no thread affinity.
unsafe impl Send for Telemetry<'_> {}
// SAFETY: all shared words are atomic and dimensions are checked local copies.
unsafe impl Sync for Telemetry<'_> {}

impl<'r> Telemetry<'r> {
    /// Byte length required for a ring of `cap` events (`cap` power of two >= [`MIN_CAP`]).
    pub const fn bytes_for(cap: u32) -> Result<usize, TelemetryError> {
        if cap < MIN_CAP || !cap.is_power_of_two() {
            return Err(TelemetryError::BadCap { cap });
        }
        let header_off = Self::cells_offset();
        let Some(cells_bytes) = blaze_own::blaze_int::idx(cap).checked_mul(core::mem::size_of::<Cell>()) else {
            return Err(TelemetryError::BadCap { cap });
        };
        match header_off.checked_add(cells_bytes) {
            Some(total) if total <= isize::MAX.cast_unsigned() => Ok(total),
            Some(_) | None => Err(TelemetryError::BadCap { cap }),
        }
    }

    const fn cells_offset() -> usize {
        // The header fits entirely before the first aligned cell (asserted above).
        core::mem::align_of::<Cell>()
    }

    fn check_region(base: NonNull<u8>, bytes: usize, cap: u32) -> Result<(), TelemetryError> {
        let need = Self::bytes_for(cap)?;
        let addr = base.as_ptr().addr();
        let align = core::mem::align_of::<Cell>();
        if addr % align != 0 {
            return Err(TelemetryError::Unaligned { addr, align });
        }
        if bytes < need {
            return Err(TelemetryError::TooSmall { have: bytes, need });
        }
        Ok(())
    }

    /// Initializes a fresh ring in `base..base + bytes` before any producer or consumer
    /// attaches.
    ///
    /// # Safety
    ///
    /// Supply a single live read/write region for `'r`, exclusive until
    /// initialization completes. Afterwards use only the ring's atomic protocol.
    // SAFETY: only the caller can guarantee exclusive initialization and region lifetime.
    pub unsafe fn init(base: NonNull<u8>, bytes: usize, cap: u32) -> Result<Telemetry<'r>, TelemetryError> {
        Self::check_region(base, bytes, cap)?;
        // SAFETY: the checked region contains at least MIN_CAP aligned cells after the header.
        let cells = unsafe { NonNull::new_unchecked(base.as_ptr().add(Self::cells_offset()).cast::<Cell>()) };
        for i in 0..cap {
            // SAFETY: the checked exclusive region covers all cap slots, even if uninitialized.
            unsafe {
                cells.as_ptr().add(blaze_own::blaze_int::idx(i)).write(Cell {
                    seq: AtomicU64::new(0),
                    event: [const { AtomicU64::new(0) }; 8],
                });
            }
        }
        // SAFETY: the first header word is aligned and exclusively owned until publication.
        unsafe { base.cast::<AtomicU64>().as_ptr().write(AtomicU64::new(0)) };
        // SAFETY: magic is zero and all cells are ready for lap 0.
        unsafe { Self::init_zeroed(base, bytes, cap) }
    }

    /// Initializes a ring over a memory region whose cell bytes are ALREADY zeroed (such as a
    /// newly created sparse file mapping after `ftruncate`). Writes only the
    /// header page so untouched slots stay sparse on disk and uncommitted in RAM.
    ///
    /// # Safety
    ///
    /// Supply a single live read/write region for `'r`, with one initializer.
    /// After publication, use only the ring's atomic protocol.
    /// The atomic magic word must already be initialized to zero and every cell
    /// must have a zero sequence and a valid event (zero-filled cells suffice).
    /// For a fresh zero-filled mapping, concurrent attachers may poll the magic word.
    // SAFETY: the caller provides initialized cells, zero magic and exclusive header
    // initialization except for synchronized publication through magic.
    pub unsafe fn init_zeroed(base: NonNull<u8>, bytes: usize, cap: u32) -> Result<Telemetry<'r>, TelemetryError> {
        Self::check_region(base, bytes, cap)?;
        let header = base.cast::<Header>();
        // SAFETY: `base` is aligned to `Cell` (128 >= 64) and `bytes >= need` covers both the
        // header and all `cap` cells in this mapping.
        let cells = unsafe { NonNull::new_unchecked(base.as_ptr().add(Self::cells_offset()).cast::<Cell>()) };
        let mask = u64::from(cap - 1);
        // SAFETY: a fresh file can already be mapped elsewhere. Write only the
        // unpublished fields, leaving the atomic magic word untouched until release.
        unsafe {
            let h = header.as_ptr();
            ptr::addr_of_mut!((*h).version).write(AtomicU32::new(VERSION));
            ptr::addr_of_mut!((*h).cap).write(AtomicU32::new(cap));
            ptr::addr_of_mut!((*h).mask).write(AtomicU64::new(mask));
            ptr::addr_of_mut!((*h).tail).write(AtomicU64::new(0));
            ptr::addr_of_mut!((*h).head).write(AtomicU64::new(0));
            ptr::addr_of_mut!((*h).dropped).write(AtomicU64::new(0));
            ptr::addr_of_mut!((*h).shadow_overflows).write(AtomicU64::new(0));
            ptr::addr_of_mut!((*h).unwound_spans).write(AtomicU64::new(0));
            (*h).magic.store(u64::from_ne_bytes(MAGIC), Ordering::Release);
        }
        Ok(Telemetry { header, cells, cap, mask, _region: PhantomData })
    }

    /// Attaches to an already-initialized shared-memory ring (e.g. from the parent process or
    /// local viewer).
    ///
    /// # Safety
    ///
    /// Supply a single initialized read/write region live for `'r`.
    /// Concurrent access must use the ring's atomic layout. A fresh zeroed mapping may still
    /// be initializing via [`Telemetry::init_zeroed`], in which case attach can return BadMagic.
    // SAFETY: the caller guarantees live backing storage and compatible atomic accesses.
    pub unsafe fn attach(base: NonNull<u8>, bytes: usize) -> Result<Telemetry<'r>, TelemetryError> {
        let addr = base.as_ptr().addr();
        let align = core::mem::align_of::<Cell>();
        if addr % align != 0 {
            return Err(TelemetryError::Unaligned { addr, align });
        }
        let min = Self::cells_offset();
        if bytes < min {
            return Err(TelemetryError::TooSmall { have: bytes, need: min });
        }
        let header = base.cast::<Header>();
        // SAFETY: only the aligned magic word may be accessed before publication.
        let magic = unsafe { (*header.as_ptr()).magic.load(Ordering::Acquire) }.to_ne_bytes();
        if magic != MAGIC {
            return Err(TelemetryError::BadMagic { got: magic });
        }
        // SAFETY: the acquire observed the release publishing all immutable fields.
        let h = unsafe { header.as_ref() };
        let version = h.version.load(Ordering::Relaxed);
        let cap = h.cap.load(Ordering::Relaxed);
        let mask = h.mask.load(Ordering::Relaxed);
        if version != VERSION {
            return Err(TelemetryError::BadVersion { got: version });
        }
        let need = Self::bytes_for(cap)?;
        if mask != u64::from(cap - 1) {
            return Err(TelemetryError::BadMask { cap, mask });
        }
        if bytes < need {
            return Err(TelemetryError::TooSmall { have: bytes, need });
        }
        // SAFETY: `bytes >= need` covers header + `cap` cells.
        let cells = unsafe { NonNull::new_unchecked(base.as_ptr().add(Self::cells_offset()).cast::<Cell>()) };
        Ok(Telemetry { header, cells, cap, mask, _region: PhantomData })
    }

    fn header(&self) -> &Header {
        // SAFETY: constructors validate alignment and size, and the region is live
        // for 'r. All fields have interior mutability and are accessed atomically.
        unsafe { self.header.as_ref() }
    }

    fn cell(&self, pos: u64) -> (&AtomicU64, &[AtomicU64; 8]) {
        // Both constructors validate the local mask as cap - 1 for a power-of-two cap.
        let index = usize::from_ne_bytes((pos & self.mask).to_ne_bytes());
        // SAFETY: the checked region covers cap aligned cells for 'r. Project
        // only initialized atomic fields, without borrowing the enclosing slot.
        unsafe {
            let slot = self.cells.as_ptr().add(index);
            (&*ptr::addr_of!((*slot).seq), &*ptr::addr_of!((*slot).event))
        }
    }

    /// Non-blocking multi-producer push. Never allocates or locks; bounded to
    /// [`MAX_CAS_TRIES`] attempts. Returns `false` and increments `dropped` if full or heavily
    /// contended.
    pub fn try_push(&self, event: Event) -> bool {
        self.try_push_with(event, RingPlant::None)
    }

    fn try_push_with(&self, event: Event, plant: RingPlant) -> bool {
        let h = self.header();
        let mut pos = h.tail.load(Ordering::Relaxed);
        for _ in 0..MAX_CAS_TRIES {
            let idx = pos & self.mask;
            let expected = pos.wrapping_sub(idx);
            let (seq, payload) = self.cell(pos);
            let turn = seq.load(Ordering::Acquire);
            let diff = turn.wrapping_sub(expected).cast_signed();
            if diff == 0 || matches!(plant, RingPlant::SkipTurnCheck) {
                match h.tail.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        // SAFETY: Event is repr(C), 64 bytes of integer fields
                        // with explicit padding. The conversion is local and native-endian.
                        let words = unsafe { core::mem::transmute::<Event, [u64; 8]>(event) };
                        for (dest, word) in payload.iter().zip(words) {
                            dest.store(word, Ordering::Relaxed);
                        }
                        seq.store(expected.wrapping_add(1), Ordering::Release);
                        return true;
                    }
                    Err(actual) => pos = actual,
                }
            } else if diff < 0 {
                // Ring is full.
                h.dropped.fetch_add(1, Ordering::Relaxed);
                return false;
            } else {
                // Another producer advanced `tail`; reload and retry within bound.
                pos = h.tail.load(Ordering::Relaxed);
            }
        }
        h.dropped.fetch_add(1, Ordering::Relaxed);
        false
    }

    /// Returns `None` if empty, the next producer is mid-write, or another reader won the slot.
    pub fn pop(&self) -> Option<Event> {
        let h = self.header();
        let pos = h.head.load(Ordering::Relaxed);
        let idx = pos & self.mask;
        let expected = pos.wrapping_sub(idx);
        let (seq, payload) = self.cell(pos);
        let turn = seq.load(Ordering::Acquire);
        let diff = turn.wrapping_sub(expected.wrapping_add(1)).cast_signed();
        if diff != 0 {
            return None;
        }
        // Independent viewers may attach to the same mapping. Claim the ticket before
        // reading so no other reader can release the cell under us. The turn, not head,
        // synchronizes the payload with the producer.
        if h.head.compare_exchange(pos, pos.wrapping_add(1), Ordering::Relaxed, Ordering::Relaxed).is_err() {
            return None;
        }
        let mut words = [0u64; 8];
        for (word, source) in words.iter_mut().zip(payload) {
            *word = source.load(Ordering::Relaxed);
        }
        // SAFETY: every bit pattern is valid for Event's integer fields. The
        // snapshot is local and has exactly the native 64-byte wire layout.
        let event = unsafe { core::mem::transmute::<[u64; 8], Event>(words) };
        seq.store(expected.wrapping_add(u64::from(self.cap)), Ordering::Release);
        Some(event)
    }

    /// Drains up to `limit` available events (rule 18: bounded drain). Returns how many were read.
    pub fn drain(&self, limit: usize, mut each: impl FnMut(Event)) -> usize {
        let mut count = 0;
        while count < limit {
            let Some(ev) = self.pop() else { break };
            each(ev);
            count += 1;
        }
        count
    }

    pub fn record_shadow_overflow(&self) {
        self.header().shadow_overflows.fetch_add(1, Ordering::Relaxed);
    }

    pub fn record_unwound_span(&self) {
        self.header().unwound_spans.fetch_add(1, Ordering::Relaxed);
    }

    pub fn stats(&self) -> Stats {
        let h = self.header();
        Stats {
            cap: self.cap,
            pushed: h.tail.load(Ordering::Relaxed),
            popped: h.head.load(Ordering::Relaxed),
            dropped: h.dropped.load(Ordering::Relaxed),
            shadow_overflows: h.shadow_overflows.load(Ordering::Relaxed),
            unwound_spans: h.unwound_spans.load(Ordering::Relaxed),
        }
    }
}

/// An owned `MAP_SHARED` file-backed telemetry mapping (used by `blaze-launcher` and by
/// parents/viewers attaching out-of-process).
pub struct MappedRing {
    base: NonNull<u8>,
    bytes: usize,
    ring: Telemetry<'static>,
}

// SAFETY: owns a `MAP_SHARED` mapping and its `Telemetry` view; unmapped on `Drop`.
unsafe impl Send for MappedRing {}
// SAFETY: the only exposed view borrows the owner and is itself Sync.
unsafe impl Sync for MappedRing {}

impl MappedRing {
    /// Creates a new file at `path`, sizes it for `cap` events, mmaps it `MAP_SHARED`, and
    /// initializes the ring header.
    pub fn create(path: &core::ffi::CStr, cap: u32) -> Result<MappedRing, TelemetryError> {
        use blaze_sys::posix::io;
        let bytes = Telemetry::bytes_for(cap)?;
        // Truncating an existing inode could invalidate another live mapping.
        let flags = io::OpenFlags::READ_WRITE | io::OpenFlags::CREATE
            | io::OpenFlags::EXCLUSIVE | io::OpenFlags::CLOSE_ON_EXEC;
        let fd = io::open(blaze_sys::Path::new(path), flags, 0o600)
            .map_err(|err| TelemetryError::Os { call: "open(create)", errno: i32::from(err.raw()) })?;
        io::ftruncate(fd.fd(), crate::wide(bytes))
            .map_err(|err| TelemetryError::Os { call: "ftruncate", errno: i32::from(err.raw()) })?;
        let base = map_fd(fd.fd(), bytes)?;
        // SAFETY: exclusive creation and extension yield fresh zeroed pages.
        // Attachers can poll magic. The owner retains this mapping until Drop.
        let ring = match unsafe { Telemetry::init_zeroed(base, bytes, cap) } {
            Ok(ring) => ring,
            Err(err) => {
                // Preserve the ring error if cleanup also fails. The mapping has no remaining users.
                // SAFETY: map_fd just mapped this range and no view escaped.
                let _ = unsafe { io::munmap(base, bytes) };
                return Err(err);
            }
        };
        Ok(MappedRing { base, bytes, ring })
    }

    /// Opens an existing telemetry ring file at `path` and attaches to it.
    pub fn attach_file(path: &core::ffi::CStr) -> Result<MappedRing, TelemetryError> {
        use blaze_sys::posix::{io, proc};
        let flags = io::OpenFlags::READ_WRITE | io::OpenFlags::CLOSE_ON_EXEC;
        let fd = io::open(blaze_sys::Path::new(path), flags, 0).map_err(|err| {
            if err == blaze_sys::Errno::NoEnt {
                TelemetryError::Absent
            } else {
                TelemetryError::Os { call: "open(attach)", errno: i32::from(err.raw()) }
            }
        })?;
        let st = proc::stat_fd(fd.fd())
            .map_err(|err| TelemetryError::Os { call: "fstat", errno: i32::from(err.raw()) })?;
        let Ok(bytes) = usize::try_from(st.st_size) else {
            return Err(TelemetryError::TooSmall { have: 0, need: Telemetry::cells_offset() });
        };
        let base = map_fd(fd.fd(), bytes)?;
        drop(fd);
        // SAFETY: mmap supplies initialized read/write bytes through Drop. Even a
        // malformed file contains valid atomic bit patterns. Attach validates
        // every dimension against the actual mapping before computing cells.
        let ring = match unsafe { Telemetry::attach(base, bytes) } {
            Ok(ring) => ring,
            Err(err) => {
                // Preserve the ring error if cleanup also fails. The mapping has no remaining users.
                // SAFETY: `base..base + bytes` was mapped by `map_fd` above and is not aliased.
                let _ = unsafe { io::munmap(base, bytes) };
                return Err(err);
            }
        };
        Ok(MappedRing { base, bytes, ring })
    }

    pub fn ring(&self) -> &Telemetry<'static> {
        &self.ring
    }

    /// Leaks the mapping for the lifetime of the launcher process and installs it as the
    /// active global telemetry sink. Errs (and installs nothing) when the mapping does not
    /// attach as a ring; the mapping stays leaked either way, as the process is about to stop.
    pub fn install_forever(self) -> Result<&'static Telemetry<'static>, TelemetryError> {
        let leaked = std::boxed::Box::leak(std::boxed::Box::new(self));
        // SAFETY: the owner retains this read/write mapping until process exit.
        leaked.ring = unsafe { Telemetry::attach(leaked.base, leaked.bytes) }?;
        ACTIVE_RING.store(ptr::from_ref(&leaked.ring).cast_mut(), Ordering::SeqCst);
        Ok(&leaked.ring)
    }
}

impl Drop for MappedRing {
    fn drop(&mut self) {
        // Drop cannot report a failed unmap. Retrying could unmap a reused address.
        // SAFETY: this owner holds the exact mmap range, all borrowed views have
        // expired, and install_forever leaks the owner so it cannot run Drop.
        let _ = unsafe { blaze_sys::posix::io::munmap(self.base, self.bytes) };
    }
}

fn map_fd(fd: blaze_sys::Fd, bytes: usize) -> Result<NonNull<u8>, TelemetryError> {
    use blaze_sys::posix::io;
    if bytes == 0 {
        return Err(TelemetryError::TooSmall { have: 0, need: Telemetry::cells_offset() });
    }
    // SAFETY: `fd` is an open file descriptor of at least `bytes` bytes; no fixed address.
    unsafe { io::mmap(None, bytes, io::Prot::READ | io::Prot::WRITE, io::MapFlags::SHARED, Some(fd), 0) }
        .map_err(|err| TelemetryError::Os { call: "mmap", errno: i32::from(err.raw()) })
}

// --- Process-global active telemetry sink (single Acquire load when disabled) ---

// Publish the validated local descriptor. Never re-read dimensions from the file.
static ACTIVE_RING: AtomicPtr<Telemetry<'static>> = AtomicPtr::new(ptr::null_mut());
#[cfg(test)]
static READERS: AtomicU64 = AtomicU64::new(0);
#[cfg(test)]
static BORROWED: std::sync::Mutex<blaze_own::cap::Vec<std::sync::Arc<Telemetry<'static>>>> =
    std::sync::Mutex::new(blaze_own::cap::Vec::new());

/// Serializes unit tests that install the process-global telemetry ring.
#[cfg(test)]
pub(crate) static TEST_GLOBAL_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Unit-test fixture only. Tests hold TEST_GLOBAL_LOCK and retain all initialized
/// regions through clear_global, including any replaced by another fixture.
#[cfg(test)]
pub(crate) fn install_global(base: NonNull<u8>, bytes: usize) -> Result<(), TelemetryError> {
    let mut owners = BORROWED.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: these tests supply initialized read/write regions and deallocate
    // only after clear_global has drained readers and dropped the descriptors.
    let ring = std::sync::Arc::new(unsafe { Telemetry::attach(base, bytes) }?);
    let raw = std::sync::Arc::as_ptr(&ring).cast_mut();
    with alloc = blaze_own::testing::heap().alloc() { owners.push(ring); }
    ACTIVE_RING.store(raw, Ordering::SeqCst);
    Ok(())
}

/// Detach before waiting so new emitters cannot extend the borrowed mapping's lifetime.
/// The mapping owner serializes install and clear and never clears from an emit hook.
pub fn clear_global() {
    #[cfg(test)]
    let mut owners = BORROWED.lock().unwrap_or_else(|e| e.into_inner());
    ACTIVE_RING.store(ptr::null_mut(), Ordering::SeqCst);
    #[cfg(test)]
    while READERS.load(Ordering::SeqCst) != 0 {
        core::hint::spin_loop();
    }
    #[cfg(test)]
    with alloc = blaze_own::testing::heap().alloc() { owners.clear_and_free(); }
}

#[cfg(test)]
struct Reader;

#[cfg(test)]
impl Drop for Reader {
    fn drop(&mut self) {
        READERS.fetch_sub(1, Ordering::SeqCst);
    }
}

#[inline]
fn with_active_ring<R>(use_ring: impl FnOnce(&Telemetry<'_>) -> R) -> Option<R> {
    #[cfg(test)]
    let _reader = {
        // In the SC order either clear sees the pin or our load sees detachment.
        READERS.fetch_add(1, Ordering::SeqCst);
        Reader
    };
    let raw = ACTIVE_RING.load(if cfg!(test) { Ordering::SeqCst } else { Ordering::Acquire });
    // SAFETY: every non-null descriptor is immutable and leaked, or retained
    // with its test region until the reader guard drops after this callback.
    Some(use_ring(unsafe { raw.as_ref() }?))
}

/// Returns whether a global telemetry ring is currently installed (one Acquire load).
#[inline]
pub fn is_active() -> bool {
    !ACTIVE_RING.load(Ordering::Acquire).is_null()
}

/// Reads the current hardware CPU core ID and NUMA/cluster flags in userspace (zero allocation).
#[inline]
pub fn current_cpu_and_node() -> (u16, u8) {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: pthread.h declares int pthread_cpu_number_np(size_t *).
        unsafe extern "C" {
            fn pthread_cpu_number_np(cpu_number_out: *mut usize) -> core::ffi::c_int;
        }
        let mut cpu: usize = 0;
        // SAFETY: `cpu` is valid writable stack memory; `pthread_cpu_number_np` reads the userspace commpage.
        if unsafe { pthread_cpu_number_np(&mut cpu) } == 0 {
            let core = u16::try_from(cpu).unwrap_or(blaze_launch::telemetry::CPU_UNKNOWN);
            (core, 0)
        } else {
            (blaze_launch::telemetry::CPU_UNKNOWN, 0)
        }
    }
    #[cfg(target_os = "linux")]
    {
        match blaze_sys::linux::host::getcpu() {
            Ok((cpu, node)) => (
                u16::try_from(cpu).unwrap_or(blaze_launch::telemetry::CPU_UNKNOWN),
                u8::try_from(node).unwrap_or(0),
            ),
            Err(_) => (blaze_launch::telemetry::CPU_UNKNOWN, 0),
        }
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        (blaze_launch::telemetry::CPU_UNKNOWN, 0)
    }
}

/// Emits `event` into the active global telemetry ring, stamping its hardware CPU core + NUMA
/// node automatically when unset. `false`: no ring is installed, or the ring was full or
/// contended (counted in its header's `dropped`). Hooks that cannot act on that use
/// [`emit_lossy`].
#[must_use = "a dropped event must be decided on; hooks that cannot act on it call `emit_lossy`"]
#[inline]
pub fn emit(mut event: Event) -> bool {
    with_active_ring(|ring| {
        if event.cpu == blaze_launch::telemetry::CPU_UNKNOWN {
            let (cpu, node) = current_cpu_and_node();
            event.cpu = cpu;
            event.flags = node;
        }
        ring.try_push(event)
    }).unwrap_or(false)
}

/// The one home for best-effort emits from hooks on the program's hot path (alloc, IO, sync,
/// spans), which have no caller to hand an error to and must not change what the program does.
#[inline]
pub fn emit_lossy(event: Event) {
    // Lossy by design: a full or contended ring already counted this drop in `Header::dropped`
    // (shown in `Stats::dropped`), and with no ring installed telemetry is off for this run.
    let _ = emit(event);
}

/// Increments the global ring's `shadow_overflows` counter, if installed.
pub fn record_shadow_overflow() {
    let _ = with_active_ring(|ring| ring.record_shadow_overflow());
}

/// Increments the global ring's `unwound_spans` counter, if installed.
pub fn record_unwound_span() {
    let _ = with_active_ring(|ring| ring.record_unwound_span());
}

#[cfg(target_arch = "aarch64")]
static CNTFRQ_HZ: AtomicU64 = AtomicU64::new(0);

/// Monotonic timestamp in nanoseconds (zero allocation).
/// On AArch64 reads the 1-cycle userspace hardware counter `cntvct_el0` scaled by cached
/// `cntfrq_el0`, avoiding `clock_gettime` syscall/vDSO overhead on every telemetry event.
#[inline]
pub fn now_ns() -> u64 {
    #[cfg(target_arch = "aarch64")]
    {
        let ticks: u64;
        // SAFETY: `cntvct_el0` is an unprivileged read-only architectural counter on AArch64.
        unsafe { core::arch::asm!("mrs {}, cntvct_el0", out(reg) ticks, options(nomem, nostack, preserves_flags)) };
        let mut freq = CNTFRQ_HZ.load(Ordering::Relaxed);
        if freq == 0 {
            let f: u64;
            // SAFETY: `cntfrq_el0` is an unprivileged read-only architectural register on AArch64.
            unsafe { core::arch::asm!("mrs {}, cntfrq_el0", out(reg) f, options(nomem, nostack, preserves_flags)) };
            freq = if f == 0 { 1 } else { f };
            CNTFRQ_HZ.store(freq, Ordering::Relaxed);
        }
        let ns = (u128::from(ticks) * 1_000_000_000u128) / u128::from(freq);
        u64::try_from(ns).unwrap_or(u64::MAX)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        match blaze_sys::posix::io::clock_gettime(blaze_sys::posix::io::ClockId::Monotonic) {
            Ok(ts) => match ts.to_duration() {
                Some(time) => u64::try_from(time.as_nanos()).unwrap_or(u64::MAX),
                None => 0,
            },
            Err(_) => 0,
        }
    }
}

/// Compact per-thread identifier for telemetry events (zero allocations, cached in TLS after
/// first call, safe to call inside `malloc`/`free` wrappers).
#[inline]
pub fn current_thread_id() -> u32 {
    // The launcher's own thread-local (the language's, as `std::thread_local!` with a const
    // initializer and no destructor is): one word in the thread's static TLS block.
    #[thread_local]
    static CACHED_TID: core::cell::Cell<u32> = core::cell::Cell::new(0);
    let cell = &CACHED_TID;
    let cached = cell.get();
    if cached != 0 {
        return cached;
    }
    #[cfg(target_os = "macos")]
    let raw = crate::wide(blaze_sys::posix::thread::pthread_self().addr());
    #[cfg(target_os = "linux")]
    let raw = blaze_sys::posix::thread::pthread_self();
    let mixed = ((raw >> 32) ^ raw).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let [_, _, _, _, a, b, c, d] = mixed.to_le_bytes();
    let id = u32::from_le_bytes([a, b, c, d]) | 1;
    cell.set(id);
    id
}

/// Default Go/YourKit-style allocation byte-sampling stride (64 KiB). Set to `0` for exact
/// 100% live-heap tracking (every alloc/free recorded).
pub const DEFAULT_ALLOC_SAMPLE_BYTES: u64 = 64 * 1024;

static ALLOC_SAMPLE_BYTES: AtomicU64 = AtomicU64::new(DEFAULT_ALLOC_SAMPLE_BYTES);

/// Configures allocation sampling stride in bytes (`0` = exact tracking of every allocation).
pub fn set_alloc_sample_bytes(stride: u64) {
    ALLOC_SAMPLE_BYTES.store(stride, Ordering::Relaxed);
}

/// Current allocation sampling stride in bytes.
#[inline]
pub fn alloc_sample_bytes() -> u64 {
    ALLOC_SAMPLE_BYTES.load(Ordering::Relaxed)
}

/// Shared per-thread re-entrancy guard across both Rust `__rust_alloc*` slot hooks and
/// `ObservedBind` C `malloc`/`free` wrappers so Rust -> `System` -> `malloc` is counted
/// once (never double-counted) and internal hook code never recurses. The language's
/// thread-local (no destructor, so reachable to the thread's last instruction).
#[thread_local]
static IN_ALLOC_HOOK: core::cell::Cell<bool> = core::cell::Cell::new(false);
#[thread_local]
static ALLOC_SAMPLE_BUDGET: core::cell::Cell<u64> = core::cell::Cell::new(0);

/// RAII re-entrancy guard for allocation hooks (returns `None` when already inside an alloc hook).
pub struct AllocHookGuard {
    _private: PhantomData<*mut ()>,
}

impl Drop for AllocHookGuard {
    #[inline]
    fn drop(&mut self) {
        IN_ALLOC_HOOK.set(false);
    }
}

/// Enters an allocation hook on this thread. Returns `None` if already inside a hook (e.g.
/// `__rust_alloc` calling `std::alloc::System` → libc `malloc`, preventing double-counting).
#[inline]
pub fn try_enter_alloc_hook() -> Option<AllocHookGuard> {
    if IN_ALLOC_HOOK.get() {
        None
    } else {
        IN_ALLOC_HOOK.set(true);
        Some(AllocHookGuard { _private: PhantomData })
    }
}

/// Byte-budget sampling decision shared by `__rust_alloc*` slot hooks and `ObservedBind`.
/// Always returns `true` when `alloc_sample_bytes() == 0` (exact mode).
#[inline]
pub fn should_sample_alloc(bytes: usize) -> bool {
    let stride = ALLOC_SAMPLE_BYTES.load(Ordering::Relaxed);
    if stride == 0 {
        return true;
    }
    let budget = &ALLOC_SAMPLE_BUDGET;
    let acc = budget.get().saturating_add(crate::wide(bytes));
    if acc >= stride {
        budget.set(acc % stride);
        true
    } else {
        budget.set(acc);
        false
    }
}

/// Captures up to three return addresses within this thread's stack bounds. Both AArch64
/// (`x29`) and x86-64 (`rbp`) store the previous frame pointer followed by the return address.
/// Skips `skip` immediate frames (e.g. wrapper + trampoline).
#[inline(never)]
pub fn capture_caller_frames(skip: usize) -> [u64; 3] {
    let mut out = [0u64; 3];
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    {
        let Ok((low, high)) = crate::sys::stack() else {
            return out;
        };
        const FP_MASK: usize = crate::symbolize::FrameArch::NATIVE.fp_align_mask();
        // A reserved stack can extend below its mapped pages. Only follow live frames
        // above the current stack pointer, and only on the reported stack.
        let sp: usize;
        #[cfg(target_arch = "aarch64")]
        // SAFETY: copy the stack pointer without touching memory, flags or the stack.
        unsafe {
            core::arch::asm!("mov {}, sp", out(reg) sp, options(nomem, nostack, preserves_flags))
        };
        #[cfg(target_arch = "x86_64")]
        // SAFETY: copy the stack pointer without touching memory, flags or the stack.
        unsafe {
            core::arch::asm!("mov {}, rsp", out(reg) sp, options(nomem, nostack, preserves_flags))
        };
        if sp < low || sp >= high {
            return out;
        }
        let mut fp = crate::sys::frame_pointer();
        for depth in 0..skip.saturating_add(out.len()) {
            let Some(end) = fp.checked_add(16) else { break };
            if fp == 0 || fp < sp || end > high || (fp & FP_MASK) != 0 {
                break;
            }
            // A frame pointer may be a general-purpose register. Let the kernel
            // copy a complete record without claiming provenance over caller data.
            let Some(record) = crate::sample::read_word::<16>(crate::wide(fp)) else { break };
            let [next, ret] = record.as_chunks::<8>().0 else { break };
            let next_fp = usize::from_ne_bytes(*next);
            let ret = u64::from_ne_bytes(*ret);
            if ret == 0 {
                break;
            }
            if depth >= skip {
                let Some(slot) = out.get_mut(depth - skip) else { break };
                *slot = ret;
            }
            if next_fp < end {
                break;
            }
            fp = next_fp;
        }
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let _ = skip;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_launch::Slot;

    /// Multi-producer single-consumer concurrency proof: 4 producers push 4,000 events each
    /// into a small 64-slot ring while a consumer drains concurrently. Verifies:
    /// - zero torn or invalid events (every popped event's checksum `b == a ^ (thread << 32)`)
    /// - exact accounting: `received + dropped == total_sent`
    /// - planted bug `SkipTurnCheck` is caught!
    fn run_mpsc(plant: RingPlant) -> Result<(u64, u64), String> {
        const CAP: u32 = 64;
        const PRODUCERS: u32 = 4;
        const PER_PRODUCER: u64 = 4_000;
        let bytes = Telemetry::bytes_for(CAP).map_err(|e| e.to_string())?;
        let layout = core::alloc::Layout::from_size_align(bytes, 128).map_err(|e| e.to_string())?;
        // SAFETY: non-zero layout, freed after scope ends.
        let raw = unsafe { std::alloc::alloc_zeroed(layout) };
        let base = NonNull::new(raw).ok_or_else(|| String::from("alloc failed"))?;
        // SAFETY: fresh exclusive storage with the requested alignment and size,
        // retained through every worker join.
        let ring = unsafe { Telemetry::init(base, bytes, CAP) }.map_err(|e| e.to_string())?;
        // Plant only during a serial prefill. Overwriting unread slots concurrently
        // with producers or a consumer would make the oracle itself data-racy.
        let prefill = u64::from(CAP) + 1;
        for seq in 1..=prefill {
            let mut event = Event::hook_hit(0, Slot(0), seq, seq);
            event.b = seq;
            let _ = ring.try_push_with(event, plant);
        }
        let ring_ref = &ring;
        let done = core::sync::atomic::AtomicBool::new(false);
        let received = core::sync::atomic::AtomicU64::new(0);
        let bad = core::sync::atomic::AtomicU64::new(0);

        let start_consumer = core::sync::atomic::AtomicBool::new(false);
        let start_consumer_ref = &start_consumer;
        std::thread::scope(|s| {
            let consumer = s.spawn(|| {
                while !start_consumer_ref.load(Ordering::Acquire) {
                    core::hint::spin_loop();
                }
                let mut per_thread_last = [0u64; blaze_own::blaze_int::idx(PRODUCERS)];
                loop {
                    let n = ring_ref.drain(256, |ev| {
                        let ok_kind = ev.event_kind() == Some(EventKind::HookHit);
                        let t = ev.thread;
                        let seq = ev.a;
                        let tag = ev.b;
                        let expect_tag = seq ^ (u64::from(t) << 32);
                        match per_thread_last.get_mut(blaze_own::blaze_int::idx(t)) {
                            Some(last) if ok_kind && tag == expect_tag && seq > *last => *last = seq,
                            Some(_) | None => { bad.fetch_add(1, Ordering::Relaxed); }
                        }
                        received.fetch_add(1, Ordering::Relaxed);
                    });
                    if n == 0 && done.load(Ordering::Acquire) {
                        // One final drain after producers finished.
                        ring_ref.drain(256, |ev| {
                            let t = ev.thread;
                            let seq = ev.a;
                            let expect_tag = seq ^ (u64::from(t) << 32);
                            if ev.event_kind() != Some(EventKind::HookHit) || ev.b != expect_tag {
                                bad.fetch_add(1, Ordering::Relaxed);
                            }
                            received.fetch_add(1, Ordering::Relaxed);
                        });
                        break;
                    }
                    if n == 0 {
                        std::thread::yield_now();
                    }
                }
            });

            let handles: [_; blaze_own::blaze_int::idx(PRODUCERS)] = core::array::from_fn(|index| {
                let tid = u32::try_from(index).expect("producer index fits");
                s.spawn(move || {
                    for seq in prefill + 1..=prefill + PER_PRODUCER {
                        let mut ev = Event::hook_hit(tid, Slot(tid), seq, seq);
                        ev.b = seq ^ (u64::from(tid) << 32);
                        let _ = ring_ref.try_push(ev);
                        if tid == 0 && seq == u64::from(CAP) * 2 {
                            start_consumer_ref.store(true, Ordering::Release);
                        }
                    }
                })
            });
            for h in handles {
                h.join().expect("producer thread");
            }
            start_consumer.store(true, Ordering::Release);
            done.store(true, Ordering::Release);
            consumer.join().expect("consumer thread");
        });

        let stats = ring.stats();
        let rec = received.load(Ordering::Relaxed);
        let errs = bad.load(Ordering::Relaxed);
        // SAFETY: all workers joined, ring use ended, and layout matches allocation.
        unsafe { std::alloc::dealloc(raw, layout) };

        if errs > 0 {
            return Err(format!("saw {errs} torn/corrupted/reordered events"));
        }
        let total_sent = prefill + u64::from(PRODUCERS) * PER_PRODUCER;
        if rec + stats.dropped != total_sent {
            return Err(format!(
                "accounting mismatch: received({rec}) + dropped({}) != sent({total_sent})",
                stats.dropped
            ));
        }
        Ok((rec, stats.dropped))
    }

    /// The invariant: the MPMC telemetry ring delivers whole events without tearing or out-of-turn reads and accounts for every dropped event exactly.
    #[test]
    fn mpsc_ring_delivers_whole_events_with_exact_drop_accounting() {
        let (received, dropped) = run_mpsc(RingPlant::None).expect("clean ring must pass");
        assert!(received > 0, "consumer drained events (received={received}, dropped={dropped})");
    }

    #[test]
    fn the_oracle_catches_skip_turn_check() {
        assert!(
            run_mpsc(RingPlant::SkipTurnCheck).is_err(),
            "skipping the turn check must break integrity or accounting under wraparound"
        );
    }

    fn temp_ring_path<'a>(name_prefix: &[u8], buf: &'a mut [u8; 256]) -> &'a core::ffi::CStr {
        // Respect `$TMPDIR` (the writable bind-mount inside `blaze test`'s Linux sandbox) and fall
        // back to `/tmp` when unset, without pulling `std::env` into the test ratchet.
        // SAFETY: `c"TMPDIR"` is NUL-terminated; when non-null, `getenv` returns a NUL-terminated
        // process env string that is not mutated by these tests.
        let dir: &[u8] = unsafe {
            let ptr = blaze_sys::posix::proc::getenv(c"TMPDIR".as_ptr());
            if ptr.is_null() {
                b"/tmp"
            } else {
                let bytes = core::ffi::CStr::from_ptr(ptr).to_bytes();
                if bytes.is_empty() { b"/tmp" } else { bytes }
            }
        };
        let dir = dir.strip_suffix(b"/").unwrap_or(dir);
        let mut len = dir.len();
        buf[..len].copy_from_slice(dir);
        buf[len] = b'/';
        len += 1;
        buf[len..len + name_prefix.len()].copy_from_slice(name_prefix);
        len += name_prefix.len();
        let mut pid = blaze_sys::posix::thread::getpid().cast_unsigned();
        let mut digits = [0u8; 16];
        let mut n = 0;
        loop {
            digits[n] = b'0' + u8::try_from(pid % 10).unwrap_or(0);
            n += 1;
            pid /= 10;
            if pid == 0 {
                break;
            }
        }
        while n > 0 {
            n -= 1;
            buf[len] = digits[n];
            len += 1;
        }
        let suffix = b".ring\0";
        buf[len..len + suffix.len()].copy_from_slice(suffix);
        core::ffi::CStr::from_bytes_with_nul(&buf[..len + suffix.len()]).expect("cstr")
    }

    fn unlink_ring(cpath: &core::ffi::CStr) {
        let _ = blaze_sys::posix::proc::unlink_at(
            blaze_sys::posix::io::CWD,
            blaze_sys::Path::new(cpath),
            blaze_sys::posix::proc::Unlink::File,
        );
    }

    #[test]
    fn borrowed_ring_stays_pinned_through_replacement_and_clear() {
        struct ClearGlobal;
        impl Drop for ClearGlobal {
            fn drop(&mut self) {
                clear_global();
            }
        }

        let _lock = TEST_GLOBAL_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut a = [0; 256];
        let mut b = [0; 256];
        let first_path = temp_ring_path(b"blaze-telem-first-", &mut a);
        let next_path = temp_ring_path(b"blaze-telem-next-", &mut b);
        let first = MappedRing::create(first_path, 64).expect("first");
        let next = MappedRing::create(next_path, 16).expect("next");
        // Declared last so even unwinding drains readers before either unmap.
        let _clear = ClearGlobal;
        install_global(first.base, first.bytes).expect("install");
        // A peer changing dimensions after validation must not resize the local view.
        first.ring.header().mask.store(u64::MAX, Ordering::Relaxed);
        first.ring.header().cap.store(0, Ordering::Relaxed);
        std::thread::scope(|scope| {
            with_active_ring(|old| {
                install_global(next.base, next.bytes).expect("replace");
                assert_eq!(with_active_ring(|new| (new.cells, new.mask)), Some((next.ring.cells, 15)));
                scope.spawn(clear_global);
                while is_active() {
                    std::thread::yield_now();
                }
                assert_ne!(READERS.load(Ordering::SeqCst), 0);
                assert_eq!((old.cells, old.mask), (first.ring.cells, 63));
            }).expect("borrowed ring");
        });
        assert!(!is_active());
        unlink_ring(first_path);
        unlink_ring(next_path);
    }

    #[test]
    fn concurrent_viewers_claim_each_ticket_once() {
        let mut buf = [0; 256];
        let path = temp_ring_path(b"blaze-telem-viewers-", &mut buf);
        let writer = MappedRing::create(path, 64).expect("create");
        let reader = MappedRing::attach_file(path).expect("attach");
        for i in 0..64 {
            assert!(writer.ring().try_push(Event::hook_hit(0, Slot(0), i, i)));
        }
        let seen = AtomicU64::new(0);
        std::thread::scope(|scope| {
            for ring in [writer.ring(), reader.ring()] {
                let seen = &seen;
                scope.spawn(move || {
                    ring.drain(64, |event| {
                        let bit = 1u64 << event.a;
                        assert_eq!(seen.fetch_or(bit, Ordering::Relaxed) & bit, 0);
                    });
                });
            }
        });
        assert_eq!(seen.load(Ordering::Relaxed), u64::MAX);
        unlink_ring(path);
    }

    #[test]
    fn attach_sees_unpublished_magic_or_the_complete_header() {
        let bytes = Telemetry::bytes_for(64).expect("ring size");
        let layout = core::alloc::Layout::from_size_align(bytes, 128).expect("aligned ring");
        // SAFETY: zeroed storage lives through both threads.
        let base = NonNull::new(unsafe { std::alloc::alloc_zeroed(layout) }).expect("ring");
        let shared = AtomicPtr::new(base.as_ptr());
        // SAFETY: the fresh mapping has an unpublished zero magic word.
        assert_eq!(unsafe { Telemetry::attach(base, bytes) }.err(), Some(TelemetryError::BadMagic { got: [0; 8] }));
        std::thread::scope(|scope| {
            scope.spawn(|| {
                let ptr = NonNull::new(shared.load(Ordering::Relaxed)).expect("ring");
                // SAFETY: sole initializer of the fresh mapping.
                unsafe { Telemetry::init_zeroed(ptr, bytes, 64) }.expect("initialize");
            });
            // SAFETY: only magic is accessed until initialization completes.
            match unsafe { Telemetry::attach(base, bytes) } {
                Ok(ring) => assert_eq!(ring.stats(), Stats { cap: 64, ..Stats::default() }),
                Err(TelemetryError::BadMagic { got }) => assert_eq!(got, [0; 8]),
                Err(err) => panic!("partially published header: {err}"),
            }
        });
        // SAFETY: the initializer joined and the storage is still live.
        let stats = unsafe { Telemetry::attach(base, bytes) }.expect("published").stats();
        assert_eq!(stats, Stats { cap: 64, ..Stats::default() });
        // SAFETY: all users have finished.
        unsafe { std::alloc::dealloc(base.as_ptr(), layout) };
    }

    #[test]
    fn mapped_ring_file_round_trips_across_independent_attach() {
        let mut buf = [0u8; 256];
        let cpath = temp_ring_path(b"blaze-telem-test-", &mut buf);
        let writer = MappedRing::create(cpath, 64).expect("create mapped ring");
        assert!(MappedRing::create(cpath, 16).is_err(), "must not truncate a live ring");
        let reader = MappedRing::attach_file(cpath).expect("attach mapped ring");
        let ev1 = Event::span_enter(1, Slot(7), 100, 0x1234, SpanId(1), SpanId::NONE);
        let ev2 = Event::span_exit(1, Slot(7), 250, 150, SpanId(1), SpanId::NONE);
        assert!(writer.ring().try_push(ev1));
        assert!(writer.ring().try_push(ev2));
        assert_eq!(reader.ring().pop(), Some(ev1));
        assert_eq!(reader.ring().pop(), Some(ev2));
        assert_eq!(reader.ring().pop(), None);
        drop(reader);
        drop(writer);
        unlink_ring(cpath);
    }

    /// The launcher creates a ring only where none is (`Absent`): a file that is there but is
    /// not a ring is refused by what is wrong with it and left as it was. Fails if
    /// `attach_file`'s `ENOENT => Absent` arm is removed (the missing file is then `Os`), or if
    /// a corrupt file maps to `Absent` (the launcher would then truncate the evidence).
    #[test]
    fn attach_says_absent_only_for_a_missing_file_and_keeps_a_corrupt_one() {
        use blaze_sys::posix::io;

        let mut missing_buf = [0u8; 256];
        let missing_c = temp_ring_path(b"blaze-telem-absent-", &mut missing_buf);
        unlink_ring(missing_c);
        assert_eq!(MappedRing::attach_file(missing_c).err(), Some(TelemetryError::Absent));

        let mut corrupt_buf = [0u8; 256];
        let corrupt_c = temp_ring_path(b"blaze-telem-corrupt-", &mut corrupt_buf);
        let junk = [0xa5u8; 4096];
        {
            let flags = io::OpenFlags::READ_WRITE | io::OpenFlags::CREATE
                | io::OpenFlags::TRUNCATE | io::OpenFlags::CLOSE_ON_EXEC;
            let fd = io::open(blaze_sys::Path::new(corrupt_c), flags, 0o600).expect("create corrupt ring");
            let mut written = 0usize;
            while written < junk.len() {
                written += io::write(fd.fd(), &junk[written..]).expect("write corrupt ring");
            }
        }
        let got = MappedRing::attach_file(corrupt_c).err();
        assert!(matches!(got, Some(TelemetryError::BadMagic { .. })), "{got:?}");
        let mut read_back = [0u8; 4096];
        {
            let flags = io::OpenFlags::READ | io::OpenFlags::CLOSE_ON_EXEC;
            let fd = io::open(blaze_sys::Path::new(corrupt_c), flags, 0).expect("open corrupt ring");
            let mut got_len = 0usize;
            while got_len < read_back.len() {
                let n = io::read(fd.fd(), &mut read_back[got_len..]).expect("read corrupt ring");
                assert!(n > 0, "corrupt ring truncated");
                got_len += n;
            }
        }
        assert_eq!(read_back, junk, "the corrupt ring is still there");
        unlink_ring(corrupt_c);
    }

    #[test]
    fn mapped_ring_create_bounds_disk_and_round_trips_zeroed_init() {
        let mut buf = [0u8; 256];
        let cpath = temp_ring_path(b"blaze-telem-sparse-", &mut buf);

        let writer = MappedRing::create(cpath, DEFAULT_CAP).expect("create default telemetry ring");
        let ev = Event::span_enter(1, Slot(3), 42, 0x99, SpanId(1), SpanId::NONE);
        assert!(writer.ring().try_push(ev));
        let reader = MappedRing::attach_file(cpath).expect("attach telemetry ring");
        assert_eq!(reader.ring().pop(), Some(ev));
        assert_eq!(reader.ring().pop(), None);
        drop(reader);
        drop(writer);
        let st = blaze_sys::posix::proc::stat_at(blaze_sys::posix::io::CWD, blaze_sys::Path::new(cpath), 0);
        let _ = blaze_sys::posix::proc::unlink_at(
            blaze_sys::posix::io::CWD,
            blaze_sys::Path::new(cpath),
            blaze_sys::posix::proc::Unlink::File,
        );
        let st = st.expect("stat telemetry ring");
        let allocated = u64::try_from(st.st_blocks).unwrap_or(u64::MAX).saturating_mul(512);
        // Linux keeps untouched pages sparse (<= 64 KiB); macOS APFS materializes the full
        // MAP_SHARED file on first dirty page, bounded by DEFAULT_CAP (256 KiB + header).
        let cap_bytes = if cfg!(target_os = "macos") { 320 * 1024 } else { 64 * 1024 };
        assert!(
            allocated <= cap_bytes,
            "telemetry ring allocated {allocated} bytes on disk (limit {cap_bytes})"
        );
    }
}
