//! Copies over memory that another thread, or the kernel, may change while the copy runs: the
//! store's buffer pool reads a page optimistically
//! while the evictor may give it back (`MADV_DONTNEED`, `MADV_FREE_REUSABLE`) and a loader
//! may read a file into it again. A plain `&[u8]` read there would be a data race, which Rust
//! leaves undefined. Every access here uses the same atomic width. An unaligned subrange can
//! overlap the middle of another copy, where mixing byte and word atomics would be undefined.
//! The caller says whether the bytes are good, as a seqlock does: it reads its page's state
//! word before (Acquire), copies, fences (Acquire) and reads the word again, and keeps the copy
//! only when the word did not move.
//!
//! What writes such memory in Rust while a reader may copy it writes through [`zero`] and
//! [`copy_in`], so both sides are atomic: the loader's zeroing of what a short read left of a run.
//! Writes by the kernel (a read completing into the pages, a `madvise` dropping them) are outside
//! the program, and atomic loads observe them as some value.
//!
//! The store's optimistic reads are 16 to 96 bytes.

use core::sync::atomic::{AtomicU8, Ordering};

/// Copies `out.len()` bytes from `from` into `out`, each read with a relaxed atomic load. The
/// bytes may be torn when a writer or the kernel changed them during the copy.
///
/// # Safety
///
/// `[from, from + out.len())` is initialized, disjoint from `out`, and mapped readable
/// and writable for the whole call. This excludes evicted pages on Windows. Every write
/// that may race the copy is byte-atomic ([`zero`], [`copy_in`]) or the kernel's.
#[inline]
pub unsafe fn copy_out(from: *const u8, out: &mut [u8]) {
    for (at, byte) in out.iter_mut().enumerate() {
        // SAFETY: `from + at` is inside the range the caller says is mapped readable and
        // writable; every racing write to it is atomic or the kernel's.
        *byte = unsafe { AtomicU8::from_ptr(from.add(at).cast_mut()) }.load(Ordering::Relaxed);
    }
}

/// Writes `bytes` at `to` with relaxed atomic stores, so a [`copy_out`] racing it is defined: a
/// loader's write of a page's bytes that it does itself, rather than by a read into the pages.
///
/// # Safety
///
/// `[to, to + bytes.len())` is mapped readable and writable for the whole call, and nothing holds
/// a plain reference to it (a pinned `&[u8]`) meanwhile. Concurrent Rust accesses use `AtomicU8`.
#[inline]
pub unsafe fn copy_in(to: *mut u8, bytes: &[u8]) {
    for (at, &byte) in bytes.iter().enumerate() {
        // SAFETY: `to + at` is inside the range the caller says is mapped and unreferenced.
        unsafe { AtomicU8::from_ptr(to.add(at)) }.store(byte, Ordering::Relaxed);
    }
}

/// Zeroes `[to, to + len)` with relaxed atomic stores: what a loader does to the part of a run a
/// short read left, since pages given back on macOS (`MADV_FREE_REUSABLE`) may hold anything.
///
/// # Safety
///
/// As for [`copy_in`].
#[inline]
pub unsafe fn zero(to: *mut u8, len: usize) {
    for at in 0..len {
        // SAFETY: `to + at` is inside the range the caller says is mapped and unreferenced.
        unsafe { AtomicU8::from_ptr(to.add(at)) }.store(0, Ordering::Relaxed);
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests {
    use blaze_sim::{Config, Tape};

    use super::*;

    /// Bytes written with [`copy_in`] at any offset and length come back whole through
    /// [`copy_out`], and nothing
    /// outside the range moves; [`zero`] clears exactly its range.
    #[test]
    fn copies_round_trip_at_any_alignment() {
        blaze_sim::check(Config::DEFAULT, |tape| copies_round_trip(tape))
    }

    fn copies_round_trip(tape: &Tape) {
        let offset = tape.int_in(0..=15usize, "offset");
        let bytes: Vec<u8> = tape.vec(0..=80, "bytes", |tape| tape.int::<u8>("byte"));
        let mut buffer = [0xEEu8; 112];
        let at = buffer.as_mut_ptr().wrapping_add(offset);
        // SAFETY: `[at, at + bytes.len())` is inside `buffer` (16 + 80 <= 112), which only this
        // test reaches, through `at` alone until the copies end.
        unsafe { copy_in(at, &bytes) };
        let mut out = vec![0u8; bytes.len()]; // alloc: a test's copy
        // SAFETY: as above.
        unsafe { copy_out(at, &mut out) };
        assert_eq!(out, bytes);
        let end = offset + bytes.len();
        assert!(buffer[..offset].iter().chain(&buffer[end..]).all(|&it| it == 0xEE), "outside moved");
        let at = buffer.as_mut_ptr().wrapping_add(offset);
        // SAFETY: as above.
        unsafe { zero(at, bytes.len()) };
        assert!(buffer[offset..end].iter().all(|&it| it == 0), "zeroed");
        assert!(buffer[..offset].iter().chain(&buffer[end..]).all(|&it| it == 0xEE), "outside moved");
    }
}
