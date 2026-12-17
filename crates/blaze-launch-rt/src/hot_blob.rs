//! Epoch-stamped live blob slab for hot-swapped comptime tables and GPU shaders
//! (`Down::UpdateBlob { asset_id, bytes }`).
//!
//! Readers perform a single `Acquire` load of an `AtomicPtr` with zero locks and zero
//! stop-the-world pause. Replaced slabs are retained in a bounded retired ring
//! ([`MAX_RETIRED_BLOBS`], Rule 18) so any reader thread holding a previously loaded pointer
//! finishes safely without use-after-free.

use core::fmt;
use core::ptr;
use core::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::boxed::Box;
use std::vec::Vec;

use blaze_launch::wire::hot_patch::MAX_HOT_BLOB_BYTES;

/// Hard bound on distinct live blob `asset_id` slots in one process (Rule 18).
pub const MAX_LIVE_BLOBS: usize = 256;

/// Hard bound on retired blob slabs pinned for in-flight readers (Rule 18).
pub const MAX_RETIRED_BLOBS: usize = 1024;

/// Typed error returned when publishing a live blob fails (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlobError {
    /// More than [`MAX_LIVE_BLOBS`] distinct `asset_id`s were published.
    TableFull { capacity: usize },
    /// Retired slab ring hit [`MAX_RETIRED_BLOBS`].
    RetiredFull { capacity: usize },
    /// Payload exceeded [`MAX_HOT_BLOB_BYTES`].
    TooLarge { len: usize, max: usize },
}

impl fmt::Display for BlobError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            BlobError::TableFull { capacity } => {
                write!(f, "hot_blob: live blob table full (cap {capacity})")
            }
            BlobError::RetiredFull { capacity } => {
                write!(f, "hot_blob: retired blob slab ring full (cap {capacity})")
            }
            BlobError::TooLarge { len, max } => {
                write!(f, "hot_blob: payload of {len} bytes exceeds max {max}")
            }
        }
    }
}

impl core::error::Error for BlobError {}

/// Snapshot view of a live hot-swapped blob returned by [`HotBlobTable::read`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlobView {
    pub generation: u64,
    pub bytes: &'static [u8],
}

struct BlobSlot {
    /// 0 means unoccupied (when `occupied == 0`); `asset_id` may be any `u64` once `occupied == 1`.
    occupied: AtomicU64,
    asset_id: AtomicU64,
    slab: AtomicPtr<BlobView>,
}

impl BlobSlot {
    const EMPTY: BlobSlot = BlobSlot {
        occupied: AtomicU64::new(0),
        asset_id: AtomicU64::new(0),
        slab: AtomicPtr::new(ptr::null_mut()),
    };
}

/// Process-wide table with lock-free reads of hot-swapped comptime/shader blobs.
///
/// Single writer (the launcher control thread) publishes via [`HotBlobTable::publish`]; any
/// number of guest/mutator threads read concurrently via [`HotBlobTable::read`] or
/// [`__blaze_hot_blob_get`].
pub struct HotBlobTable {
    writer: std::sync::Mutex<()>,
    slots: [BlobSlot; MAX_LIVE_BLOBS],
    slot_count: AtomicUsize,
    generation: AtomicU64,
    retired: [AtomicPtr<BlobView>; MAX_RETIRED_BLOBS],
    retired_len: AtomicUsize,
}

impl HotBlobTable {
    pub const fn new() -> HotBlobTable {
        HotBlobTable {
            writer: std::sync::Mutex::new(()),
            slots: [BlobSlot::EMPTY; MAX_LIVE_BLOBS],
            slot_count: AtomicUsize::new(0),
            generation: AtomicU64::new(0),
            retired: [const { AtomicPtr::new(ptr::null_mut()) }; MAX_RETIRED_BLOBS],
            retired_len: AtomicUsize::new(0),
        }
    }

    /// Atomically publishes `bytes` under `asset_id`, returning the new monotonic generation.
    ///
    /// Previous slabs are retired into the bounded pinned ring so in-flight readers never observe
    /// freed memory.
    pub fn publish(&self, asset_id: u64, bytes: &[u8]) -> Result<u64, BlobError> {
        if bytes.len() > MAX_HOT_BLOB_BYTES {
            return Err(BlobError::TooLarge { len: bytes.len(), max: MAX_HOT_BLOB_BYTES });
        }
        // `publish` takes &self. Serialize slot selection through retirement so
        // concurrent writers cannot pair one asset id with another asset's slab
        // or consume the same last retirement slot. Readers never take this lock.
        // No state is mutated until the infallible atomic commit below. A
        // poison during preparation leaves the previous publication intact.
        let _writer = self.writer.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let count = self.slot_count.load(Ordering::Acquire);
        let found = self.slots.iter().take(count).find(|slot| {
            slot.occupied.load(Ordering::Acquire) != 0
                && slot.asset_id.load(Ordering::Relaxed) == asset_id
        });
        let (slot, retirement) = match found {
            Some(slot) => {
                let index = self.retired_len.load(Ordering::Acquire);
                let destination = self.retired.get(index)
                    .ok_or(BlobError::RetiredFull { capacity: MAX_RETIRED_BLOBS })?;
                (slot, Some((index, destination)))
            }
            None => {
                let slot = self.slots.get(count)
                    .ok_or(BlobError::TableFull { capacity: MAX_LIVE_BLOBS })?;
                (slot, None)
            }
        };

        let mut owned = Vec::with_capacity(bytes.len());
        owned.extend_from_slice(bytes);
        let leaked_slice: &'static [u8] = Box::leak(owned.into_boxed_slice());
        let mut view = Box::new(BlobView { generation: 0, bytes: leaked_slice });
        let next_gen = self.generation.fetch_add(1, Ordering::AcqRel).saturating_add(1);
        view.generation = next_gen;
        let slab = Box::into_raw(view);

        if let Some((index, destination)) = retirement {
            let old = slot.slab.swap(slab, Ordering::AcqRel);
            destination.store(old, Ordering::Release);
            self.retired_len.store(index + 1, Ordering::Release);
        } else {
            slot.asset_id.store(asset_id, Ordering::Relaxed);
            slot.slab.store(slab, Ordering::Release);
            slot.occupied.store(1, Ordering::Release);
            self.slot_count.store(count + 1, Ordering::Release);
        }
        Ok(next_gen)
    }

    /// Lock-free read of the current blob published under `asset_id`.
    pub fn read(&self, asset_id: u64) -> Option<BlobView> {
        let count = self.slot_count.load(Ordering::Acquire);
        for slot in self.slots.iter().take(count) {
            if slot.occupied.load(Ordering::Acquire) == 0 {
                continue;
            }
            if slot.asset_id.load(Ordering::Relaxed) != asset_id {
                continue;
            }
            let ptr = slot.slab.load(Ordering::Acquire);
            if ptr.is_null() {
                return None;
            }
            // SAFETY: Acquire observes the fully initialized Box::into_raw
            // view. Both the immutable view and its static slice stay leaked
            // even if the slot is replaced or the table itself is dropped.
            return Some(unsafe { *ptr });
        }
        None
    }

    /// Number of retired slabs currently pinned for in-flight readers.
    pub fn retired_count(&self) -> usize {
        self.retired_len.load(Ordering::Acquire)
    }
}

/// Process-wide live hot-blob table written by `RunMode` on `Down::UpdateBlob` and readable by
/// live guest code via [`__blaze_hot_blob_get`].
pub static LIVE_BLOBS: HotBlobTable = HotBlobTable::new();

/// C ABI lookup for live JIT'd guest code (shaders, comptime tables, UI assets).
///
/// Returns a non-null pointer to the immutable blob bytes (writing its length to `out_len` and
/// generation to `out_gen` when non-null), or null if `asset_id` has not been published yet.
///
/// # Safety
/// Each non-null output must be aligned and writable for one value of its
/// declared type, with exclusive access during this call. Treat the returned
/// bytes as read-only even after a subsequent publication.
// SAFETY: the launcher reserves this exported name for the guest C lookup ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __blaze_hot_blob_get(
    asset_id: u64,
    out_len: *mut usize,
    out_gen: *mut u64,
) -> *const u8 {
    match LIVE_BLOBS.read(asset_id) {
        Some(view) => {
            if !out_len.is_null() {
                // SAFETY: Caller contract guarantees `out_len` is valid and writable.
                unsafe { out_len.write(view.bytes.len()) };
            }
            if !out_gen.is_null() {
                // SAFETY: Caller contract guarantees `out_gen` is valid and writable.
                unsafe { out_gen.write(view.generation) };
            }
            view.bytes.as_ptr()
        }
        None => {
            if !out_len.is_null() {
                // SAFETY: Caller contract guarantees `out_len` is valid and writable.
                unsafe { out_len.write(0) };
            }
            if !out_gen.is_null() {
                // SAFETY: Caller contract guarantees `out_gen` is valid and writable.
                unsafe { out_gen.write(0) };
            }
            ptr::null()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blob_table_atomic_swap_pins_old_slab_and_advances_generation() {
        let table = HotBlobTable::new();
        assert_eq!(table.read(77), None);

        let g1 = table.publish(77, b"shader_v1").expect("publish v1");
        assert_eq!(g1, 1);
        let v1 = table.read(77).expect("read v1");
        assert_eq!(v1.generation, 1);
        assert_eq!(v1.bytes, b"shader_v1");

        let g2 = table.publish(77, b"shader_v2_updated").expect("publish v2");
        assert_eq!(g2, 2);
        let v2 = table.read(77).expect("read v2");
        assert_eq!(v2.generation, 2);
        assert_eq!(v2.bytes, b"shader_v2_updated");

        // Old reference remains valid and untouched in the retired ring!
        assert_eq!(v1.bytes, b"shader_v1");
        assert_eq!(table.retired_count(), 1);
    }

    #[test]
    fn c_abi_lookup_reads_live_blobs() {
        let asset = 0xDEAD_BEEF_1234;
        let g = LIVE_BLOBS.publish(asset, b"wgsl-entry").expect("publish global");
        let mut len = 0usize;
        let mut generation = 0u64;
        // SAFETY: `len` and `generation` are valid aligned stack locals.
        let ptr = unsafe { __blaze_hot_blob_get(asset, &mut len, &mut generation) };
        assert!(!ptr.is_null());
        assert_eq!(len, 10);
        assert_eq!(generation, g);
        // SAFETY: `ptr` points to `len` valid immutable bytes published above.
        let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
        assert_eq!(slice, b"wgsl-entry");
    }
}
