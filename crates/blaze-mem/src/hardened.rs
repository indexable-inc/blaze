//! Opt-in memory-hardening profile for allocations holding sensitive or untrusted data.
//!
//! Pure `#![no_std]` (`core` only, zero external dependencies):
//! - [`HardenedConfig`]: zero-overhead default [`HardenedConfig::OFF`] and full
//!   [`HardenedConfig::STRICT`] preset (volatile zero-on-free, freed-memory poisoning,
//!   hardware `PROT_NONE` guard pages / software redzone canaries, and bounded FIFO quarantine).
//! - [`zeroize_bytes`] / [`poison_bytes`] / [`scrub_on_free`]: volatile byte stores paired with
//!   a `SeqCst` compiler fence so dead-store elimination can never elide secret wiping.
//! - [`GuardedSpan`] & [`protect_guard_pages`] / [`unprotect_guard_pages`]: hardware `PROT_NONE`
//!   / `PAGE_NOACCESS` guard pages through [`crate::os`] (never introducing raw syscalls outside
//!   `os.rs`/`blaze-sys`), plus [`RedzoneLayout`] / [`write_redzones`] / [`check_redzones`] for
//!   sub-page allocations.
//! - [`QuarantineRing`]: fixed-capacity inline FIFO quarantine ring holding recently freed
//!   `(ptr, len, tag)` entries, wiping immediately on free and verifying redzone + poison/zero
//!   integrity on eviction to catch buffer overflows and use-after-free writes before returning
//!   memory to the backing allocator.

use core::{
    fmt,
    ptr::NonNull,
    sync::atomic::{Ordering, compiler_fence},
};

#[cfg(any(unix, windows))]
use crate::align::checked_align_up;
use crate::{
    Tag,
    align::is_aligned,
    error::OsError,
    os::{self, Reservation},
};

/// Default non-zero poison byte written to freed payloads when poisoning is enabled (`0xFE`).
/// Distinct from zeroed memory (`0x00`) and typical uninitialized fills (`0xA5`/`0xCD`), so
/// accidental use-after-free reads observe an invalid sentinel and use-after-free writes are
/// detected on quarantine eviction.
pub const DEFAULT_POISON_BYTE: u8 = 0xFE;

/// Default bounded quarantine ring depth in [`HardenedConfig::STRICT`].
pub const DEFAULT_QUARANTINE_CAP: usize = 64;

/// Default software redzone size (in bytes) placed before and after a sub-page allocation.
/// 16 bytes preserves maximum scalar/SIMD alignment (`align_of::<u128>() == 16`) for the payload.
pub const REDZONE_BYTES: usize = 16;

/// Opt-in memory-hardening profile controlling secret wiping, poisoning, guard pages/redzones,
/// and delayed reuse via bounded FIFO quarantine.
///
/// Defaults to [`HardenedConfig::OFF`] (zero runtime overhead).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HardenedConfig {
    /// Overwrite freed payloads with `0x00` via volatile stores + `SeqCst` compiler fence.
    pub zero_on_free: bool,
    /// Optional non-zero poison byte written after zeroization (and checked unchanged on
    /// quarantine eviction to detect use-after-free writes).
    pub poison_byte: Option<u8>,
    /// Protect page-backed allocations with leading and trailing `PROT_NONE` / `PAGE_NOACCESS`
    /// guard pages and enforce software redzone canaries on sub-page allocations.
    pub guard_pages: bool,
    /// Maximum number of recently freed allocations delayed in a [`QuarantineRing`] before
    /// returning memory to the backing allocator (`0` disables quarantine).
    pub quarantine_cap: usize,
}

impl HardenedConfig {
    /// Zero-runtime-overhead default: no zeroing, no poisoning, no guard pages/redzones, and
    /// no quarantine delay.
    pub const OFF: Self = Self {
        zero_on_free: false,
        poison_byte: None,
        guard_pages: false,
        quarantine_cap: 0,
    };

    /// Maximum-hardening profile: volatile zero-on-free, `0xFE` freed-memory poisoning,
    /// `PROT_NONE` guard pages / 16-byte software redzones, and a 64-slot FIFO quarantine ring.
    pub const STRICT: Self = Self {
        zero_on_free: true,
        poison_byte: Some(DEFAULT_POISON_BYTE),
        guard_pages: true,
        quarantine_cap: DEFAULT_QUARANTINE_CAP,
    };

    /// Returns `true` when every hardening mechanism is disabled (zero-cost passthrough).
    #[inline]
    #[must_use]
    pub const fn is_off(self) -> bool {
        !self.zero_on_free
            && self.poison_byte.is_none()
            && !self.guard_pages
            && self.quarantine_cap == 0
    }

    /// Byte value expected throughout a quarantined payload after [`scrub_on_free`] ran:
    /// `poison_byte` if set, otherwise `0x00` if `zero_on_free` is enabled, otherwise `None`.
    #[inline]
    #[must_use]
    pub const fn expected_freed_byte(self) -> Option<u8> {
        match self.poison_byte {
            Some(byte) => Some(byte),
            None if self.zero_on_free => Some(0),
            None => None,
        }
    }
}

impl Default for HardenedConfig {
    #[inline]
    fn default() -> Self {
        Self::OFF
    }
}

/// Typed errors from hardened allocator operations (guard-page allocation, page protection,
/// and redzone layout arithmetic).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HardenedError {
    /// Requested a zero-byte guarded mapping or zero-byte page-protection range.
    ZeroSize,
    /// The padded allocation would exceed the maximum pointer offset.
    Overflow { bytes: usize },
    /// Pointer address or byte length was not a multiple of [`crate::page_size`].
    UnalignedRange { addr: usize, bytes: usize, page_size: usize },
    /// Underlying virtual-memory operation in [`crate::os`] failed.
    Os(OsError),
}

impl fmt::Display for HardenedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ZeroSize => f.write_str("hardened allocator: zero-byte range is not valid"),
            Self::Overflow { bytes } => {
                write!(f, "hardened allocator: size {bytes} overflows address space with guards")
            }
            Self::UnalignedRange { addr, bytes, page_size } => write!(
                f,
                "hardened allocator: range 0x{addr:x}..+0x{bytes:x} is not aligned to {page_size}-byte pages"
            ),
            Self::Os(os) => write!(f, "hardened allocator: OS virtual-memory call failed: {os}"),
        }
    }
}

impl core::error::Error for HardenedError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Os(os) => Some(os),
            Self::ZeroSize | Self::Overflow { .. } | Self::UnalignedRange { .. } => None,
        }
    }
}

/// Which hardened memory invariant was violated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CorruptionKind {
    /// Leading software redzone canary was modified (buffer underflow).
    HeadRedzone,
    /// Trailing software redzone canary was modified (buffer overflow).
    TailRedzone,
    /// Quarantined freed payload was modified after free (use-after-free write).
    UseAfterFree,
}

/// Exact byte-level diagnostic for a detected memory corruption event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Corruption {
    /// Category of memory safety violation detected.
    pub kind: CorruptionKind,
    /// Zero-based byte offset within the checked region (head redzone, tail redzone, or payload).
    pub offset: usize,
    /// Expected canary, poison, or zero byte.
    pub expected: u8,
    /// Actual corrupted byte observed in memory.
    pub found: u8,
}

impl fmt::Display for Corruption {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let what = match self.kind {
            CorruptionKind::HeadRedzone => "head redzone (buffer underflow)",
            CorruptionKind::TailRedzone => "tail redzone (buffer overflow)",
            CorruptionKind::UseAfterFree => "quarantined payload (use-after-free write)",
        };
        write!(
            f,
            "hardened allocator corruption in {what} at offset {}: expected 0x{:02x}, found 0x{:02x}",
            self.offset, self.expected, self.found
        )
    }
}

impl core::error::Error for Corruption {}

// ---------------------------------------------------------------------------
// Volatile Secret Wiping & Freed-Memory Poisoning
// ---------------------------------------------------------------------------

/// Overwrites `[ptr, ptr + len)` with `0x00` using volatile byte stores followed by a
/// [`Ordering::SeqCst`] compiler fence so dead-store elimination can never remove secret wiping.
///
/// # Safety
///
/// Either `len == 0`, or `[ptr, ptr + len)` must be valid for writes and exclusively owned by
/// the caller for the duration of this call.
#[inline(never)]
pub unsafe fn zeroize_bytes(ptr: *mut u8, len: usize) {
    // SAFETY: caller guarantees `[ptr, ptr + len)` is exclusively writable (or `len == 0`).
    unsafe { volatile_fill(ptr, len, 0) };
}

/// Overwrites `[ptr, ptr + len)` with `byte` using volatile byte stores followed by a
/// [`Ordering::SeqCst`] compiler fence so the optimizer cannot elide the fill.
///
/// # Safety
///
/// Either `len == 0`, or `[ptr, ptr + len)` must be valid for writes and exclusively owned by
/// the caller for the duration of this call.
#[inline(never)]
pub unsafe fn poison_bytes(ptr: *mut u8, len: usize, byte: u8) {
    // SAFETY: caller guarantees `[ptr, ptr + len)` is exclusively writable (or `len == 0`).
    unsafe { volatile_fill(ptr, len, byte) };
}

/// Safe slice wrapper around [`zeroize_bytes`].
#[inline]
pub fn zeroize_slice(buf: &mut [u8]) {
    // SAFETY: `buf` is a live, exclusively borrowed writable byte slice of length `buf.len()`.
    unsafe { zeroize_bytes(buf.as_mut_ptr(), buf.len()) };
}

/// Applies `config`'s on-free scrubbing to `[ptr, ptr + len)`:
/// 1. If `config.zero_on_free` is set, wipes secrets immediately with [`zeroize_bytes`].
/// 2. If `config.poison_byte` is `Some(byte)`, fills with `byte` via [`poison_bytes`].
///
/// When both are disabled (such as [`HardenedConfig::OFF`]), this is a zero-cost no-op.
///
/// # Safety
///
/// Either `len == 0`, or `[ptr, ptr + len)` must be valid for writes and exclusively owned by
/// the caller for the duration of this call.
#[inline]
pub unsafe fn scrub_on_free(ptr: *mut u8, len: usize, config: HardenedConfig) {
    if config.zero_on_free {
        // SAFETY: caller guarantees `[ptr, ptr + len)` is exclusively writable (or `len == 0`).
        unsafe { zeroize_bytes(ptr, len) };
    }
    if let Some(poison) = config.poison_byte {
        // SAFETY: caller guarantees `[ptr, ptr + len)` is exclusively writable (or `len == 0`).
        unsafe { poison_bytes(ptr, len, poison) };
    }
}

/// Verifies every byte in `[ptr, ptr + len)` equals `expected` using volatile reads.
///
/// # Safety
///
/// Either `len == 0`, or `[ptr, ptr + len)` must be valid for reads and initialized for the
/// duration of this call.
pub unsafe fn verify_fill(ptr: *const u8, len: usize, expected: u8) -> Result<(), Corruption> {
    let mut i = 0usize;
    while i < len {
        // SAFETY: `i < len`, and caller guarantees `[ptr, ptr + len)` is readable.
        let src = unsafe { ptr.add(i) };
        // SAFETY: `src` points to a readable initialized byte within `[ptr, ptr + len)`.
        let found = unsafe { core::ptr::read_volatile(src) };
        if found != expected {
            return Err(Corruption {
                kind: CorruptionKind::UseAfterFree,
                offset: i,
                expected,
                found,
            });
        }
        i += 1;
    }
    Ok(())
}

/// Internal volatile fill shared by [`zeroize_bytes`] and [`poison_bytes`].
///
/// # Safety
///
/// Same contract as [`zeroize_bytes`].
#[inline]
unsafe fn volatile_fill(ptr: *mut u8, len: usize, byte: u8) {
    let mut i = 0usize;
    while i < len {
        // SAFETY: `i < len`, and caller guarantees `[ptr, ptr + len)` is valid for writes.
        let dst = unsafe { ptr.add(i) };
        // SAFETY: `dst` points to an exclusively writable byte within `[ptr, ptr + len)`.
        unsafe { core::ptr::write_volatile(dst, byte) };
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
}

// ---------------------------------------------------------------------------
// Hardware Guard Pages (via `crate::os`)
// ---------------------------------------------------------------------------

/// Validates that `[ptr, ptr + bytes)` is non-empty and page-aligned at both ends.
fn validate_page_range(ptr: NonNull<u8>, bytes: usize) -> Result<(), HardenedError> {
    if bytes == 0 {
        return Err(HardenedError::ZeroSize);
    }
    let page = os::page_size();
    let addr = ptr.as_ptr().addr();
    if !is_aligned(addr, page) || !is_aligned(bytes, page) {
        return Err(HardenedError::UnalignedRange { addr, bytes, page_size: page });
    }
    Ok(())
}

/// Marks a page-aligned range `[ptr, ptr + bytes)` inaccessible (`PROT_NONE` on Unix,
/// `PAGE_NOACCESS` on Windows) through [`crate::os::protect_none`].
///
/// # Safety
///
/// `[ptr, ptr + bytes)` must lie inside a live OS mapping (committed on Windows) owned by the
/// caller, and no live references may read or write any byte in it once protected.
pub unsafe fn protect_guard_pages(ptr: NonNull<u8>, bytes: usize) -> Result<(), HardenedError> {
    validate_page_range(ptr, bytes)?;
    // SAFETY: range is validated non-empty and page-aligned; caller guarantees ownership and
    // absence of live references.
    unsafe { os::protect_none(ptr, bytes) }.map_err(HardenedError::Os)
}

/// Restores a page-aligned range `[ptr, ptr + bytes)` to readable and writable
/// (`PROT_READ | PROT_WRITE` on Unix, `PAGE_READWRITE` on Windows) through
/// [`crate::os::protect_read_write`].
///
/// # Safety
///
/// `[ptr, ptr + bytes)` must lie inside a live OS mapping (committed on Windows) owned by the
/// caller.
pub unsafe fn unprotect_guard_pages(ptr: NonNull<u8>, bytes: usize) -> Result<(), HardenedError> {
    validate_page_range(ptr, bytes)?;
    // SAFETY: range is validated non-empty and page-aligned; caller guarantees ownership.
    unsafe { os::protect_read_write(ptr, bytes) }.map_err(HardenedError::Os)
}

/// An OS-backed allocation bracketed by inaccessible hardware guard pages:
/// `[head guard page (PROT_NONE)] [usable RW pages] [tail guard page (PROT_NONE)]`.
///
/// Any out-of-bounds read or write immediately preceding or following the usable span traps in
/// hardware (`SIGSEGV`/`SIGBUS` on Unix, `STATUS_ACCESS_VIOLATION` on Windows). When dropped
/// with `zero_on_free` enabled, the usable pages are wiped with [`zeroize_bytes`] before release.
pub struct GuardedSpan {
    res: Reservation,
    usable: NonNull<u8>,
    usable_len: usize,
    requested_len: usize,
    guard_size: usize,
    zero_on_free: bool,
}

// SAFETY: `GuardedSpan` uniquely owns its OS mapping; transferring ownership across threads
// transfers exclusive access to the mapping.
unsafe impl Send for GuardedSpan {}
// SAFETY: `&GuardedSpan` only exposes shared `&[u8]` access to its committed usable pages.
unsafe impl Sync for GuardedSpan {}

impl GuardedSpan {
    /// Reserves and commits `usable_bytes` (rounded up to whole host pages) bracketed by a
    /// leading and trailing hardware guard page.
    ///
    /// Fails loudly with [`HardenedError::Os(OsError::ProtectUnsupported)`] on targets without
    /// virtual-memory page protection (never silently falling back to unguarded memory).
    pub fn allocate(usable_bytes: usize, config: HardenedConfig) -> Result<Self, HardenedError> {
        if usable_bytes == 0 {
            return Err(HardenedError::ZeroSize);
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = config;
            Err(HardenedError::Os(OsError::ProtectUnsupported))
        }
        #[cfg(any(unix, windows))]
        {
            let page = os::page_size();
            let usable_len = checked_align_up(usable_bytes, page)
                .ok_or(HardenedError::Overflow { bytes: usable_bytes })?;
            let total = usable_len
                .checked_add(page)
                .and_then(|n| n.checked_add(page))
                .filter(|&n| n <= isize::MAX as usize)
                .ok_or(HardenedError::Overflow { bytes: usable_bytes })?;

            let res = os::reserve(total, false).map_err(HardenedError::Os)?;

            // SAFETY: `page < total`, so `res.base + page` stays within the fresh reservation.
            let usable_raw = unsafe { res.base.as_ptr().add(page) };
            // SAFETY: `usable_raw` is offset within a non-null OS mapping.
            let usable = unsafe { NonNull::new_unchecked(usable_raw) };

            // Commit only the middle usable pages. On Windows `os::reserve` creates `MEM_RESERVE |
            // PAGE_NOACCESS`, so committing `[usable, usable + usable_len)` leaves both head and
            // tail guard pages inaccessible (`PAGE_NOACCESS`) without wasting commit charge.
            // SAFETY: `[usable, usable + usable_len)` is page-aligned inside the fresh reservation.
            if let Err(err) = unsafe { os::commit(usable, usable_len) } {
                // SAFETY: `res` is the fresh reservation just made and unused on error.
                unsafe { os::release(res) };
                return Err(HardenedError::Os(err));
            }

            // On Unix, `os::reserve` maps Linux/macOS reservations RW (`MAP_NORESERVE`), so mark
            // the leading and trailing guard pages explicitly `PROT_NONE`.
            #[cfg(unix)]
            {
                // SAFETY: `page + usable_len < total`, so `tail_raw` is inside the fresh
                // reservation.
                let tail_raw = unsafe { res.base.as_ptr().add(page + usable_len) };
                // SAFETY: `tail_raw` is offset within a non-null OS mapping.
                let tail_guard = unsafe { NonNull::new_unchecked(tail_raw) };

                // SAFETY: `[res.base, res.base + page)` is the page-aligned head guard of our
                // fresh mapping and nothing references it.
                if let Err(err) = unsafe { os::protect_none(res.base, page) } {
                    // SAFETY: releasing the fresh mapping on setup failure.
                    unsafe { os::release(res) };
                    return Err(HardenedError::Os(err));
                }
                // SAFETY: `[tail_guard, tail_guard + page)` is the page-aligned tail guard of our
                // fresh mapping and nothing references it.
                if let Err(err) = unsafe { os::protect_none(tail_guard, page) } {
                    // SAFETY: releasing the fresh mapping on setup failure.
                    unsafe { os::release(res) };
                    return Err(HardenedError::Os(err));
                }
            }

            Ok(Self {
                res,
                usable,
                usable_len,
                requested_len: usable_bytes,
                guard_size: page,
                zero_on_free: config.zero_on_free,
            })
        }
    }

    /// Start pointer of the usable read/write pages.
    #[inline]
    #[must_use]
    pub const fn as_ptr(&self) -> *mut u8 {
        self.usable.as_ptr()
    }

    /// Originally requested byte length (always `<= usable_len()`).
    #[inline]
    #[must_use]
    pub const fn requested_len(&self) -> usize {
        self.requested_len
    }

    /// Page-rounded usable read/write byte length between the head and tail guard pages.
    #[inline]
    #[must_use]
    pub const fn usable_len(&self) -> usize {
        self.usable_len
    }

    /// Size in bytes of each guard page (head and tail).
    #[inline]
    #[must_use]
    pub const fn guard_page_size(&self) -> usize {
        self.guard_size
    }

    /// Start address of the leading `PROT_NONE` / `PAGE_NOACCESS` guard page.
    #[inline]
    #[must_use]
    pub const fn head_guard(&self) -> NonNull<u8> {
        self.res.base
    }

    /// Start address of the trailing `PROT_NONE` / `PAGE_NOACCESS` guard page.
    #[inline]
    #[must_use]
    pub fn tail_guard(&self) -> NonNull<u8> {
        // SAFETY: `guard_size + usable_len < res.raw_len` within the live mapping owned by `self`.
        let ptr = unsafe { self.res.base.as_ptr().add(self.guard_size + self.usable_len) };
        // SAFETY: `ptr` is inside a live non-null OS mapping.
        unsafe { NonNull::new_unchecked(ptr) }
    }

    /// Shared view of the usable read/write span.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        // SAFETY: `[self.usable, self.usable + self.usable_len)` is committed, zero-initialized by
        // the kernel on first touch, readable, and uniquely owned by `self`.
        unsafe { core::slice::from_raw_parts(self.usable.as_ptr(), self.usable_len) }
    }

    /// Exclusive mutable view of the usable read/write span.
    #[inline]
    #[must_use]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: `[self.usable, self.usable + self.usable_len)` is committed, writable, and
        // exclusively borrowed via `&mut self`.
        unsafe { core::slice::from_raw_parts_mut(self.usable.as_ptr(), self.usable_len) }
    }
}

impl Drop for GuardedSpan {
    fn drop(&mut self) {
        if self.zero_on_free {
            // SAFETY: `[self.usable, self.usable + self.usable_len)` is committed, writable, and
            // exclusively owned by `self` during `Drop`.
            unsafe { zeroize_bytes(self.usable.as_ptr(), self.usable_len) };
        }
        // SAFETY: `self.res` is the exact reservation created by `os::reserve` in `allocate` and
        // will never be accessed again after `Drop`.
        unsafe { os::release(self.res) };
    }
}

// ---------------------------------------------------------------------------
// Software Redzones / Canaries for Sub-Page Allocations
// ---------------------------------------------------------------------------

/// Byte layout of a sub-page allocation optionally bracketed by software redzone canaries:
/// `[head redzone: redzone_len] [payload: payload_len] [tail redzone: redzone_len]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RedzoneLayout {
    /// Total backing allocation size (`2 * redzone_len + payload_len`).
    pub total_size: usize,
    /// Byte offset of the usable payload from the allocation base (`== redzone_len`).
    pub payload_offset: usize,
    /// Usable payload length in bytes.
    pub payload_len: usize,
    /// Byte offset of the trailing redzone (`payload_offset + payload_len`).
    pub tail_offset: usize,
    /// Byte length of each redzone (`0` when disabled, [`REDZONE_BYTES`] when enabled).
    pub redzone_len: usize,
}

impl RedzoneLayout {
    /// Computes the redzone layout for a sub-page payload of `payload_len` bytes under `config`.
    ///
    /// When `config.guard_pages` is `false` (including [`HardenedConfig::OFF`]), produces a
    /// zero-overhead passthrough layout with `redzone_len == 0` and `total_size == payload_len`.
    pub const fn for_payload(
        payload_len: usize,
        config: HardenedConfig,
    ) -> Result<Self, HardenedError> {
        let redzone_len = if config.guard_pages { REDZONE_BYTES } else { 0 };
        Self::with_redzone_len(payload_len, redzone_len)
    }

    /// Computes a redzone layout with an explicit per-side `redzone_len`.
    pub const fn with_redzone_len(
        payload_len: usize,
        redzone_len: usize,
    ) -> Result<Self, HardenedError> {
        let Some(tail_offset) = redzone_len.checked_add(payload_len) else {
            return Err(HardenedError::Overflow { bytes: payload_len });
        };
        let Some(total_size) = tail_offset.checked_add(redzone_len) else {
            return Err(HardenedError::Overflow { bytes: payload_len });
        };
        if total_size > isize::MAX as usize {
            return Err(HardenedError::Overflow { bytes: payload_len });
        }
        Ok(Self {
            total_size,
            payload_offset: redzone_len,
            payload_len,
            tail_offset,
            redzone_len,
        })
    }

    // The fields are public, so the caller's promise of total_size backing bytes
    // alone cannot establish that both redzones are inside that allocation.
    fn assert_valid(self) {
        assert_eq!(Self::with_redzone_len(self.payload_len, self.redzone_len), Ok(self));
    }
}

/// Computes a deterministic, non-zero canary byte for a redzone position, keyed by subsystem
/// `tag`, `payload_len`, side (`is_tail`), and byte `offset` within that redzone.
///
/// Keying on `(tag, payload_len, is_tail, offset)` ensures head and tail canaries are distinct,
/// accidental zero-overwrites always fail, and length/tag confusion is immediately caught.
#[inline]
#[must_use]
pub const fn redzone_canary_byte(
    tag: Tag,
    payload_len: usize,
    is_tail: bool,
    offset: usize,
) -> u8 {
    let side: u64 = if is_tail { 0xD6E8_FEB8_6659_FD93 } else { 0x9E37_79B9_7F4A_7C15 };
    let mut x = side
        ^ ((tag as u8 as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9))
        ^ ((payload_len as u64).wrapping_mul(0x94D0_49BB_1331_11EB))
        ^ (offset as u64);
    x ^= x >> 30;
    x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^= x >> 31;
    let byte = (x & 0xFF) as u8;
    if byte == 0 { 0xA5 } else { byte }
}

/// Writes deterministic head and tail redzone canaries into `[base, base + layout.total_size)`.
///
/// Zero-cost no-op when `layout.redzone_len == 0`.
///
/// # Safety
///
/// `[base, base + layout.total_size)` must be valid for writes and exclusively owned by the
/// caller for the duration of this call.
pub unsafe fn write_redzones(base: *mut u8, layout: RedzoneLayout, tag: Tag) {
    if layout.redzone_len == 0 {
        return;
    }
    layout.assert_valid();
    let mut i = 0usize;
    while i < layout.redzone_len {
        let head_byte = redzone_canary_byte(tag, layout.payload_len, false, i);
        // SAFETY: `i < layout.redzone_len <= layout.total_size`.
        let head_dst = unsafe { base.add(i) };
        // SAFETY: `head_dst` points to an exclusively writable byte in the head redzone.
        unsafe { core::ptr::write_volatile(head_dst, head_byte) };

        let tail_byte = redzone_canary_byte(tag, layout.payload_len, true, i);
        // SAFETY: `layout.tail_offset + i < layout.total_size`.
        let tail_dst = unsafe { base.add(layout.tail_offset + i) };
        // SAFETY: `tail_dst` points to an exclusively writable byte in the tail redzone.
        unsafe { core::ptr::write_volatile(tail_dst, tail_byte) };

        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
}

/// Verifies both head and tail software redzone canaries in `[base, base + layout.total_size)`.
///
/// Zero-cost no-op when `layout.redzone_len == 0`.
///
/// # Safety
///
/// `[base, base + layout.total_size)` must be valid for reads and have had its redzones
/// initialized via [`write_redzones`] with the same `layout` and `tag`.
pub unsafe fn check_redzones(
    base: *const u8,
    layout: RedzoneLayout,
    tag: Tag,
) -> Result<(), Corruption> {
    if layout.redzone_len == 0 {
        return Ok(());
    }
    layout.assert_valid();
    let mut i = 0usize;
    while i < layout.redzone_len {
        let expected = redzone_canary_byte(tag, layout.payload_len, false, i);
        // SAFETY: `i < layout.redzone_len <= layout.total_size`.
        let src = unsafe { base.add(i) };
        // SAFETY: `src` points to an initialized readable byte in the head redzone.
        let found = unsafe { core::ptr::read_volatile(src) };
        if found != expected {
            return Err(Corruption {
                kind: CorruptionKind::HeadRedzone,
                offset: i,
                expected,
                found,
            });
        }
        i += 1;
    }
    let mut j = 0usize;
    while j < layout.redzone_len {
        let expected = redzone_canary_byte(tag, layout.payload_len, true, j);
        // SAFETY: `layout.tail_offset + j < layout.total_size`.
        let src = unsafe { base.add(layout.tail_offset + j) };
        // SAFETY: `src` points to an initialized readable byte in the tail redzone.
        let found = unsafe { core::ptr::read_volatile(src) };
        if found != expected {
            return Err(Corruption {
                kind: CorruptionKind::TailRedzone,
                offset: j,
                expected,
                found,
            });
        }
        j += 1;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Bounded FIFO Quarantine Ring
// ---------------------------------------------------------------------------

/// One recently freed allocation held inside a [`QuarantineRing`] before reuse.
///
/// Invariant upheld by construction: `2 * redzone_len <= len`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct QuarantineEntry {
    ptr: NonNull<u8>,
    len: usize,
    tag: Tag,
    redzone_len: usize,
}

impl QuarantineEntry {
    /// Creates an unredzoned quarantine entry covering `[ptr, ptr + len)` for `tag`.
    #[inline]
    #[must_use]
    pub const fn new(ptr: NonNull<u8>, len: usize, tag: Tag) -> Self {
        Self { ptr, len, tag, redzone_len: 0 }
    }

    /// Creates a redzoned quarantine entry whose backing allocation starts at `ptr` (head
    /// redzone) and spans `redzone_len + payload_len + redzone_len` bytes.
    #[inline]
    pub const fn with_redzones(
        ptr: NonNull<u8>,
        payload_len: usize,
        tag: Tag,
        redzone_len: usize,
    ) -> Result<Self, HardenedError> {
        match RedzoneLayout::with_redzone_len(payload_len, redzone_len) {
            Ok(layout) => Ok(Self { ptr, len: layout.total_size, tag, redzone_len }),
            Err(err) => Err(err),
        }
    }

    /// Base pointer of the backing allocation (start of head redzone if redzoned).
    #[inline]
    #[must_use]
    pub const fn ptr(self) -> NonNull<u8> {
        self.ptr
    }

    /// Total backing byte length (`2 * redzone_len + payload_len`).
    #[inline]
    #[must_use]
    pub const fn len(self) -> usize {
        self.len
    }

    /// Subsystem tag of this allocation.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> Tag {
        self.tag
    }

    /// Per-side software redzone byte length (`0` if unredzoned).
    #[inline]
    #[must_use]
    pub const fn redzone_len(self) -> usize {
        self.redzone_len
    }

    /// Usable payload length in bytes (`len - 2 * redzone_len`).
    #[inline]
    #[must_use]
    pub const fn payload_len(self) -> usize {
        self.len - (self.redzone_len * 2)
    }

    /// Reconstructs the [`RedzoneLayout`] describing this entry.
    #[inline]
    #[must_use]
    pub const fn redzone_layout(self) -> RedzoneLayout {
        let payload_len = self.payload_len();
        RedzoneLayout {
            total_size: self.len,
            payload_offset: self.redzone_len,
            payload_len,
            tail_offset: self.redzone_len + payload_len,
            redzone_len: self.redzone_len,
        }
    }

    /// Returns a pointer to the start of the usable payload (`ptr + redzone_len`).
    ///
    /// # Safety
    ///
    /// `self.ptr` must point to a live allocation of at least `self.len` bytes.
    #[inline]
    #[must_use]
    pub unsafe fn payload_ptr(self) -> NonNull<u8> {
        // SAFETY: `self.redzone_len <= self.len` by construction, and caller guarantees `self.ptr`
        // points to a live allocation of at least `self.len` bytes.
        let raw = unsafe { self.ptr.as_ptr().add(self.redzone_len) };
        // SAFETY: `raw` is derived from a live non-null allocation pointer.
        unsafe { NonNull::new_unchecked(raw) }
    }
}

/// Corruption reported by [`QuarantineRing::retire`] or [`QuarantineRing::evict_one`], naming
/// both the offending [`QuarantineEntry`] and the exact byte-level [`Corruption`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct QuarantineViolation {
    /// Entry whose redzone or quarantined payload failed integrity verification.
    pub entry: QuarantineEntry,
    /// Exact byte-level mismatch detected.
    pub corruption: Corruption,
}

impl fmt::Display for QuarantineViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "quarantine violation for tag {:?} ({} bytes at {:p}): {}",
            self.entry.tag(),
            self.entry.len(),
            self.entry.ptr().as_ptr(),
            self.corruption
        )
    }
}

impl core::error::Error for QuarantineViolation {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.corruption)
    }
}

/// Bounded inline FIFO quarantine ring delaying reuse of recently freed allocations.
///
/// Stores up to `effective_cap = config.quarantine_cap.min(N)` entries inline (zero heap
/// allocation, pure `#![no_std]`).
///
/// On [`retire`](Self::retire):
/// 1. Under [`HardenedConfig::OFF`] (with unredzoned entries), returns `Ok(Some(entry))`
///    immediately with zero memory writes or ring overhead.
/// 2. Checks any software redzones immediately (catching underflow/overflow at free time).
/// 3. Immediately wipes secrets (`zero_on_free`) and optionally poisons (`poison_byte`).
/// 4. Enqueues the entry in FIFO order; if the ring is full, evicts the oldest entry and
///    verifies its redzones + poison/zero bytes before returning it to the backing allocator
///    (catching use-after-free writes that occurred while quarantined).
pub struct QuarantineRing<const N: usize> {
    config: HardenedConfig,
    slots: [Option<QuarantineEntry>; N],
    head: usize,
    len: usize,
}

impl<const N: usize> QuarantineRing<N> {
    /// Constructs an empty quarantine ring governed by `config`.
    #[inline]
    #[must_use]
    pub const fn new(config: HardenedConfig) -> Self {
        Self { config, slots: [None; N], head: 0, len: 0 }
    }

    /// Returns the active [`HardenedConfig`].
    #[inline]
    #[must_use]
    pub const fn config(&self) -> HardenedConfig {
        self.config
    }

    /// Effective FIFO slot capacity (`config.quarantine_cap.min(N)`).
    #[inline]
    #[must_use]
    pub const fn capacity(&self) -> usize {
        if self.config.quarantine_cap < N { self.config.quarantine_cap } else { N }
    }

    /// Number of freed allocations currently held in quarantine.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the quarantine ring currently holds zero entries.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether the quarantine ring is at effective capacity (`len() >= capacity()`).
    #[inline]
    #[must_use]
    pub const fn is_full(&self) -> bool {
        self.len >= self.capacity()
    }

    /// Retires a freed allocation into the quarantine ring.
    ///
    /// - Returns `Ok(None)` when `entry` was accepted into quarantine without evicting an older
    ///   allocation.
    /// - Returns `Ok(Some(ready))` when `ready` has passed all integrity checks and is ready to
    ///   be returned to the backing allocator (either `entry` itself when quarantine capacity is
    ///   `0`, or the oldest evicted FIFO entry when the ring was full).
    /// - Returns `Err(QuarantineViolation)` if either `entry`'s redzone was already corrupted at
    ///   free time or the evicted oldest entry was modified while sitting in quarantine.
    ///
    /// # Safety
    ///
    /// - `entry.ptr()` must point to a live, exclusively owned allocation of `entry.len()` bytes
    ///   that the caller will not free until this ring yields it back via `retire`, `evict_one`,
    ///   or `flush`.
    /// - Every entry already residing in `self` must remain mapped and exclusively owned by the
    ///   allocator until yielded back.
    pub unsafe fn retire(
        &mut self,
        entry: QuarantineEntry,
    ) -> Result<Option<QuarantineEntry>, QuarantineViolation> {
        // Zero-cost passthrough when hardening is completely off and no redzones exist.
        if self.config.is_off() && entry.redzone_len() == 0 {
            return Ok(Some(entry));
        }

        // 1. Check redzones on the newly freed entry BEFORE scrubbing payload (scrubbing only
        //    touches the payload, so we always wipe secrets even if a redzone was corrupted).
        let free_redzone_err = if entry.redzone_len() > 0 {
            // SAFETY: caller guarantees `entry` is a live allocation of `entry.len()` bytes with
            // redzones initialized via `write_redzones`.
            unsafe { check_redzones(entry.ptr().as_ptr(), entry.redzone_layout(), entry.tag()) }
                .err()
        } else {
            None
        };

        // 2. Immediately zeroize / poison the payload on free so secrets never linger in RAM.
        // SAFETY: caller guarantees `entry` is a live allocation of `entry.len()` bytes.
        let payload_ptr = unsafe { entry.payload_ptr() };
        // SAFETY: `[payload_ptr, payload_ptr + entry.payload_len())` is exclusively writable.
        unsafe { scrub_on_free(payload_ptr.as_ptr(), entry.payload_len(), self.config) };

        if let Some(corruption) = free_redzone_err {
            return Err(QuarantineViolation { entry, corruption });
        }

        let cap = self.capacity();
        if cap == 0 {
            return Ok(Some(entry));
        }

        // 3. If at capacity, pop oldest entry first (FIFO) and then enqueue the new entry.
        let evicted = if self.len >= cap { self.pop_raw() } else { None };
        self.push_raw(entry);

        // 4. Verify integrity of the evicted entry before returning it to the backing allocator.
        match evicted {
            None => Ok(None),
            Some(old) => {
                // SAFETY: `old` remained mapped and exclusively owned while in quarantine.
                unsafe { verify_quarantined_entry(old, self.config) }?;
                Ok(Some(old))
            }
        }
    }

    /// Evicts and verifies the oldest entry currently in quarantine (FIFO order).
    ///
    /// Returns `None` when the ring is empty.
    ///
    /// # Safety
    ///
    /// Every entry currently residing in `self` must remain mapped and exclusively owned until
    /// returned by this call.
    pub unsafe fn evict_one(&mut self) -> Option<Result<QuarantineEntry, QuarantineViolation>> {
        let old = self.pop_raw()?;
        // SAFETY: `old` remained mapped and exclusively owned while in quarantine.
        match unsafe { verify_quarantined_entry(old, self.config) } {
            Ok(()) => Some(Ok(old)),
            Err(violation) => Some(Err(violation)),
        }
    }

    /// Drains all entries from the quarantine ring in FIFO order, verifying each entry's redzone
    /// and poison/zero integrity before passing the result to `on_evict`.
    ///
    /// # Safety
    ///
    /// Every entry currently residing in `self` must remain mapped and exclusively owned until
    /// yielded to `on_evict`.
    pub unsafe fn flush<F>(&mut self, mut on_evict: F)
    where
        F: FnMut(Result<QuarantineEntry, QuarantineViolation>),
    {
        // SAFETY: caller guarantees every quarantined entry remains mapped until yielded.
        while let Some(res) = unsafe { self.evict_one() } {
            on_evict(res);
        }
    }

    /// Pops the oldest slot in FIFO order. Only called when `self.len > 0` (which implies `N > 0`).
    fn pop_raw(&mut self) -> Option<QuarantineEntry> {
        if self.len == 0 || N == 0 {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head = (self.head + 1) % N;
        self.len -= 1;
        item
    }

    /// Appends `entry` at the FIFO tail. Caller ensures `self.len < N` (which implies `N > 0`).
    fn push_raw(&mut self, entry: QuarantineEntry) {
        debug_assert!(N > 0 && self.len < N);
        let tail = (self.head + self.len) % N;
        self.slots[tail] = Some(entry);
        self.len += 1;
    }
}

/// Verifies a quarantined entry's software redzones and expected freed-memory fill byte before
/// returning it to the backing allocator.
///
/// # Safety
///
/// `entry` must still point to a live, readable allocation of `entry.len()` bytes whose payload
/// was previously scrubbed under `config`.
unsafe fn verify_quarantined_entry(
    entry: QuarantineEntry,
    config: HardenedConfig,
) -> Result<(), QuarantineViolation> {
    if entry.redzone_len() > 0 {
        // SAFETY: `entry` is a live allocation of `entry.len()` bytes with initialized redzones.
        if let Err(corruption) =
            unsafe { check_redzones(entry.ptr().as_ptr(), entry.redzone_layout(), entry.tag()) }
        {
            return Err(QuarantineViolation { entry, corruption });
        }
    }
    if let Some(expected) = config.expected_freed_byte() {
        // SAFETY: `entry` is a live allocation of `entry.len()` bytes.
        let payload_ptr = unsafe { entry.payload_ptr() };
        // SAFETY: `[payload_ptr, payload_ptr + entry.payload_len())` is readable and was scrubbed
        // to `expected` upon quarantine entry.
        if let Err(corruption) =
            unsafe { verify_fill(payload_ptr.as_ptr(), entry.payload_len(), expected) }
        {
            return Err(QuarantineViolation { entry, corruption });
        }
    }
    Ok(())
}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    use core::ptr::NonNull;

    use super::{
        CorruptionKind, DEFAULT_POISON_BYTE, GuardedSpan, HardenedConfig, HardenedError,
        QuarantineEntry, QuarantineRing, REDZONE_BYTES, RedzoneLayout, check_redzones,
        protect_guard_pages, scrub_on_free, unprotect_guard_pages, write_redzones, zeroize_bytes,
        zeroize_slice,
    };
    use crate::Tag;

    /// Reads a single byte at `base + idx` via volatile read.
    ///
    /// # Safety
    ///
    /// `base + idx` must point to a readable initialized byte.
    unsafe fn read_ptr_volatile(base: *const u8, idx: usize) -> u8 {
        // SAFETY: caller guarantees `base + idx` is in bounds of a live allocation.
        let ptr = unsafe { base.add(idx) };
        // SAFETY: `ptr` points to a readable initialized byte.
        unsafe { core::ptr::read_volatile(ptr) }
    }

    fn read_byte_volatile(buf: &[u8], idx: usize) -> u8 {
        assert!(idx < buf.len());
        // SAFETY: `idx < buf.len()` is asserted above.
        unsafe { read_ptr_volatile(buf.as_ptr(), idx) }
    }

    #[test]
    fn zeroize_bytes_wipes_secret_buffer_and_handles_empty() {
        let mut secret = [0xDEu8; 64];
        for (i, slot) in secret.iter_mut().enumerate() {
            *slot = (i as u8).wrapping_mul(37).wrapping_add(1);
        }
        // SAFETY: `secret` is a live, exclusively owned 64-byte buffer.
        unsafe { zeroize_bytes(secret.as_mut_ptr(), secret.len()) };
        for i in 0..secret.len() {
            assert_eq!(read_byte_volatile(&secret, i), 0, "byte {i} was not zeroized");
        }

        let mut slice_secret = [0xA5u8; 32];
        zeroize_slice(&mut slice_secret);
        for i in 0..slice_secret.len() {
            assert_eq!(read_byte_volatile(&slice_secret, i), 0);
        }

        // Zero-length wipe must be a safe no-op even on a dangling pointer.
        // SAFETY: `len == 0` is explicitly permitted by `zeroize_bytes`.
        unsafe { zeroize_bytes(NonNull::dangling().as_ptr(), 0) };
    }

    #[test]
    fn hardened_config_off_is_zero_cost_passthrough() {
        let cfg = HardenedConfig::OFF;
        assert!(cfg.is_off());
        assert_eq!(cfg, HardenedConfig::default());
        assert_eq!(cfg.expected_freed_byte(), None);

        let layout = RedzoneLayout::for_payload(48, cfg).expect("off layout");
        assert_eq!(layout.redzone_len, 0);
        assert_eq!(layout.payload_offset, 0);
        assert_eq!(layout.payload_len, 48);
        assert_eq!(layout.total_size, 48);

        let mut buf = [0x5Au8; 48];
        // SAFETY: `buf` is exclusively owned and writable.
        unsafe { scrub_on_free(buf.as_mut_ptr(), buf.len(), cfg) };
        for i in 0..buf.len() {
            assert_eq!(read_byte_volatile(&buf, i), 0x5A, "OFF scrub must not touch memory");
        }

        let ptr = NonNull::new(buf.as_mut_ptr()).expect("non-null stack ptr");
        let entry = QuarantineEntry::new(ptr, buf.len(), Tag::Other);
        let mut ring = QuarantineRing::<8>::new(cfg);
        assert_eq!(ring.capacity(), 0);
        assert!(ring.is_empty());

        // SAFETY: `buf` outlives `ring` and is exclusively owned by this test.
        let returned = unsafe { ring.retire(entry) }.expect("OFF retire passthrough");
        assert_eq!(returned, Some(entry));
        assert!(ring.is_empty());
        for i in 0..buf.len() {
            assert_eq!(read_byte_volatile(&buf, i), 0x5A, "OFF quarantine must not touch memory");
        }
    }

    #[test]
    fn redzone_detects_head_underflow_and_tail_overflow() {
        let cfg = HardenedConfig::STRICT;
        let layout = RedzoneLayout::for_payload(32, cfg).expect("strict layout");
        assert_eq!(layout.redzone_len, REDZONE_BYTES);
        assert_eq!(layout.payload_offset, REDZONE_BYTES);
        assert_eq!(layout.tail_offset, REDZONE_BYTES + 32);
        assert_eq!(layout.total_size, 32 + 2 * REDZONE_BYTES);

        let mut backing = [0u8; 32 + 2 * REDZONE_BYTES];
        // SAFETY: `backing` has exact length `layout.total_size`.
        unsafe { write_redzones(backing.as_mut_ptr(), layout, Tag::Store) };
        backing[layout.payload_offset..layout.tail_offset].fill(0x77);
        // SAFETY: redzones were initialized above.
        unsafe { check_redzones(backing.as_ptr(), layout, Tag::Store) }.expect("intact redzones");

        // Corrupt a byte in the head redzone (buffer underflow).
        let orig_head = backing[3];
        backing[3] = orig_head ^ 0xFF;
        // SAFETY: redzones were initialized above.
        let head_err = unsafe { check_redzones(backing.as_ptr(), layout, Tag::Store) }
            .expect_err("head corruption must be caught");
        assert_eq!(head_err.kind, CorruptionKind::HeadRedzone);
        assert_eq!(head_err.offset, 3);
        assert_eq!(head_err.expected, orig_head);
        assert_eq!(head_err.found, orig_head ^ 0xFF);

        // Restore head redzone and corrupt a byte in the tail redzone (buffer overflow).
        backing[3] = orig_head;
        let tail_idx = layout.tail_offset + 7;
        let orig_tail = backing[tail_idx];
        backing[tail_idx] = 0x00;
        // SAFETY: redzones were initialized above.
        let tail_err = unsafe { check_redzones(backing.as_ptr(), layout, Tag::Store) }
            .expect_err("tail corruption must be caught");
        assert_eq!(tail_err.kind, CorruptionKind::TailRedzone);
        assert_eq!(tail_err.offset, 7);
        assert_eq!(tail_err.expected, orig_tail);
        assert_eq!(tail_err.found, 0x00);
    }

    #[test]
    fn quarantine_ring_zeroizes_on_free_and_evicts_in_fifo_order() {
        // Deliberately use `quarantine_cap < N` (3 < 8) to exercise ring wrap-around below `N`.
        let cfg = HardenedConfig {
            zero_on_free: true,
            poison_byte: None,
            guard_pages: false,
            quarantine_cap: 3,
        };
        let mut ring = QuarantineRing::<8>::new(cfg);
        assert_eq!(ring.capacity(), 3);

        let mut bufs = [[0x11u8; 24], [0x22u8; 24], [0x33u8; 24], [0x44u8; 24], [0x55u8; 24]];
        let mut entries = [QuarantineEntry::new(NonNull::dangling(), 0, Tag::Other); 5];
        for (i, buf) in bufs.iter_mut().enumerate() {
            let ptr = NonNull::new(buf.as_mut_ptr()).expect("non-null");
            entries[i] = QuarantineEntry::new(ptr, buf.len(), Tag::Frames);
        }

        // First 3 frees fill the ring without evicting and immediately zeroize each buffer.
        for (i, entry) in entries.iter().copied().enumerate().take(3) {
            // SAFETY: `bufs[i]` remains live and exclusively owned for the entire test.
            let evicted = unsafe { ring.retire(entry) }.expect("retire into non-full ring");
            assert_eq!(evicted, None);
            assert_eq!(ring.len(), i + 1);
            for b in 0..24 {
                // SAFETY: `entry.ptr()` points to the live 24-byte buffer `bufs[i]`.
                let found = unsafe { read_ptr_volatile(entry.ptr().as_ptr(), b) };
                assert_eq!(
                    found, 0,
                    "buffer {i} byte {b} must be zeroized immediately on free"
                );
            }
        }
        assert!(ring.is_full());

        // 4th free evicts entry 0 (FIFO).
        // SAFETY: all buffers remain live and untouched while quarantined.
        let ev0 = unsafe { ring.retire(entries[3]) }.expect("evict #0");
        assert_eq!(ev0, Some(entries[0]));
        assert_eq!(ring.len(), 3);
        for b in 0..24 {
            // SAFETY: `entries[3].ptr()` points to the live 24-byte buffer `bufs[3]`.
            let found = unsafe { read_ptr_volatile(entries[3].ptr().as_ptr(), b) };
            assert_eq!(found, 0);
        }

        // 5th free evicts entry 1 (FIFO).
        // SAFETY: all buffers remain live and untouched while quarantined.
        let ev1 = unsafe { ring.retire(entries[4]) }.expect("evict #1");
        assert_eq!(ev1, Some(entries[1]));
        assert_eq!(ring.len(), 3);

        // Flushing drains entries 2, 3, 4 in exact FIFO order.
        let mut drained = [None; 3];
        let mut count = 0usize;
        // SAFETY: all quarantined buffers remain live.
        unsafe {
            ring.flush(|res| {
                let entry = res.expect("intact quarantined entry");
                drained[count] = Some(entry);
                count += 1;
            });
        }
        assert_eq!(count, 3);
        assert_eq!(drained, [Some(entries[2]), Some(entries[3]), Some(entries[4])]);
        assert!(ring.is_empty());
    }

    #[test]
    fn quarantine_ring_detects_use_after_free_and_redzone_corruption() {
        let cfg = HardenedConfig {
            zero_on_free: true,
            poison_byte: Some(DEFAULT_POISON_BYTE),
            guard_pages: true,
            quarantine_cap: 2,
        };
        let layout = RedzoneLayout::for_payload(24, cfg).expect("layout");
        let mut ring = QuarantineRing::<4>::new(cfg);

        const TOTAL: usize = 24 + 2 * REDZONE_BYTES;
        let mut bufs = [[0u8; TOTAL]; 3];
        let mut entries = [QuarantineEntry::new(NonNull::dangling(), 0, Tag::Other); 3];
        for (i, buf) in bufs.iter_mut().enumerate() {
            buf[layout.payload_offset..layout.tail_offset].fill(0x99);
            let ptr = NonNull::new(buf.as_mut_ptr()).expect("non-null");
            // SAFETY: `ptr` points to `buf` which has exact length `layout.total_size`.
            unsafe { write_redzones(ptr.as_ptr(), layout, Tag::Io) };
            entries[i] = QuarantineEntry::with_redzones(ptr, 24, Tag::Io, REDZONE_BYTES)
                .expect("redzoned entry");
        }

        // Retire #0 and #1 into quarantine.
        // SAFETY: buffers remain live for the entire test.
        assert_eq!(unsafe { ring.retire(entries[0]) }.expect("retire #0"), None);
        // SAFETY: buffers remain live for the entire test.
        assert_eq!(unsafe { ring.retire(entries[1]) }.expect("retire #1"), None);

        // Verify payload was scrubbed to poison byte after zeroization (using the raw pointer so
        // provenance stays valid under Stacked Borrows).
        for b in layout.payload_offset..layout.tail_offset {
            // SAFETY: `entries[0].ptr()` points to live buffer `bufs[0]` of length `TOTAL`.
            let found = unsafe { read_ptr_volatile(entries[0].ptr().as_ptr(), b) };
            assert_eq!(found, DEFAULT_POISON_BYTE);
        }

        // Simulate a use-after-free write to byte 5 of quarantined entry #0's payload.
        // SAFETY: `entries[0]` points to live buffer `bufs[0]` of length `TOTAL`.
        let uaf_payload = unsafe { entries[0].payload_ptr() };
        // SAFETY: offset 5 is within the 24-byte payload.
        let uaf_dst = unsafe { uaf_payload.as_ptr().add(5) };
        // SAFETY: `uaf_dst` points to a writable byte within `bufs[0]`.
        unsafe { core::ptr::write_volatile(uaf_dst, 0x42) };

        // Retiring #2 forces eviction of #0, which must detect the use-after-free write.
        // SAFETY: buffers remain live for the entire test.
        let violation = unsafe { ring.retire(entries[2]) }
            .expect_err("use-after-free write in quarantine must be detected on eviction");
        assert_eq!(violation.entry, entries[0]);
        assert_eq!(violation.corruption.kind, CorruptionKind::UseAfterFree);
        assert_eq!(violation.corruption.offset, 5);
        assert_eq!(violation.corruption.expected, DEFAULT_POISON_BYTE);
        assert_eq!(violation.corruption.found, 0x42);

        // Also verify immediate redzone corruption detection on retire while still wiping secrets.
        let mut bad_buf = [0u8; TOTAL];
        bad_buf[layout.payload_offset..layout.tail_offset].fill(0xAB);
        let bad_ptr = NonNull::new(bad_buf.as_mut_ptr()).expect("non-null");
        // SAFETY: `bad_ptr` points to `bad_buf` which has exact length `layout.total_size`.
        unsafe { write_redzones(bad_ptr.as_ptr(), layout, Tag::Io) };
        // SAFETY: `layout.tail_offset + 1 < TOTAL`.
        let corrupt_tail = unsafe { bad_ptr.as_ptr().add(layout.tail_offset + 1) };
        // SAFETY: `corrupt_tail` points to a readable byte inside `bad_buf`.
        let orig_tail = unsafe { core::ptr::read_volatile(corrupt_tail) };
        // SAFETY: `corrupt_tail` points to a writable byte inside `bad_buf`.
        unsafe { core::ptr::write_volatile(corrupt_tail, orig_tail ^ 0x01) };
        let bad_entry =
            QuarantineEntry::with_redzones(bad_ptr, 24, Tag::Io, REDZONE_BYTES).expect("entry");
        // SAFETY: `bad_buf` is live and exclusively owned.
        let rz_err = unsafe { ring.retire(bad_entry) }
            .expect_err("tail overflow must be detected at free time");
        assert_eq!(rz_err.corruption.kind, CorruptionKind::TailRedzone);
        assert_eq!(rz_err.corruption.offset, 1);
        // Even on redzone failure, payload must still have been wiped/poisoned (no secret leak).
        for b in layout.payload_offset..layout.tail_offset {
            // SAFETY: `bad_ptr` points to live buffer `bad_buf` of length `TOTAL`.
            let found = unsafe { read_ptr_volatile(bad_ptr.as_ptr(), b) };
            assert_eq!(found, DEFAULT_POISON_BYTE);
        }

        // Drain remaining valid entries cleanly.
        let mut ok_count = 0usize;
        // SAFETY: `bufs[1]` and `bufs[2]` remain live.
        unsafe {
            ring.flush(|res| {
                let evicted = res.expect("remaining quarantined entries intact");
                assert_eq!(evicted.tag(), Tag::Io);
                ok_count += 1;
            });
        }
        assert_eq!(ok_count, 2);
    }

    #[test]
    fn quarantine_ring_zero_const_n_scrubs_without_panicking() {
        let mut buf = [0xCCu8; 16];
        let ptr = NonNull::new(buf.as_mut_ptr()).expect("non-null");
        let entry = QuarantineEntry::new(ptr, buf.len(), Tag::Other);
        let cfg = HardenedConfig {
            zero_on_free: true,
            poison_byte: None,
            guard_pages: false,
            quarantine_cap: 16,
        };
        let mut ring = QuarantineRing::<0>::new(cfg);
        assert_eq!(ring.capacity(), 0);
        // SAFETY: `buf` is live and exclusively owned.
        let out = unsafe { ring.retire(entry) }.expect("N=0 passthrough after scrub");
        assert_eq!(out, Some(entry));
        for i in 0..buf.len() {
            assert_eq!(read_byte_volatile(&buf, i), 0);
        }
    }

    #[test]
    fn guard_page_validation_rejects_zero_and_unaligned_ranges() {
        assert!(matches!(
            GuardedSpan::allocate(0, HardenedConfig::STRICT),
            Err(HardenedError::ZeroSize)
        ));
        let unaligned = NonNull::new(core::ptr::without_provenance_mut::<u8>(1)).expect("non-null");
        // SAFETY: validation fails before any OS call is issued.
        assert!(matches!(
            unsafe { protect_guard_pages(unaligned, 0) },
            Err(HardenedError::ZeroSize)
        ));
        // SAFETY: validation fails before any OS call is issued.
        assert!(matches!(
            unsafe { protect_guard_pages(unaligned, crate::page_size()) },
            Err(HardenedError::UnalignedRange { .. })
        ));
        // SAFETY: validation fails before any OS call is issued.
        assert!(matches!(
            unsafe { unprotect_guard_pages(unaligned, crate::page_size()) },
            Err(HardenedError::UnalignedRange { .. })
        ));
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn guarded_span_brackets_usable_pages_and_supports_protect_cycle() {
        let page = crate::page_size();
        let mut span = GuardedSpan::allocate(128, HardenedConfig::STRICT).expect("guarded span");
        assert_eq!(span.requested_len(), 128);
        assert_eq!(span.usable_len(), page);
        assert_eq!(span.guard_page_size(), page);
        assert_eq!(span.as_ptr().addr() - span.head_guard().as_ptr().addr(), page);
        assert_eq!(span.tail_guard().as_ptr().addr() - span.as_ptr().addr(), page);

        // Usable pages between head and tail guards are readable and writable.
        let slice = span.as_mut_slice();
        assert_eq!(slice.len(), page);
        slice[0] = 0x5A;
        slice[page - 1] = 0xA5;
        assert_eq!(span.as_slice()[0], 0x5A);
        assert_eq!(span.as_slice()[page - 1], 0xA5);

        // Protect and unprotect the committed usable page cleanly via the OS seam.
        let usable_ptr = NonNull::new(span.as_ptr()).expect("non-null usable ptr");
        // SAFETY: `usable_ptr..usable_ptr + page` is committed, page-aligned, and unreferenced
        // while protected.
        unsafe { protect_guard_pages(usable_ptr, page) }.expect("protect_guard_pages");
        // SAFETY: same committed page-aligned span restored to RW.
        unsafe { unprotect_guard_pages(usable_ptr, page) }.expect("unprotect_guard_pages");
        assert_eq!(span.as_slice()[0], 0x5A);
        assert_eq!(span.as_slice()[page - 1], 0xA5);

        // Drop wipes usable pages via `zeroize_bytes` and releases the mapping cleanly.
        drop(span);
    }
}
