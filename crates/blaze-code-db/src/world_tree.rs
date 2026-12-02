//! [`CodeDbTree`]: [`blaze_world::Tree`] projection over a committed [`SnapshotDigest`] OR an
//! uncommitted in-memory [`CodeDbTx`] overlay (zero disk writes, zero stored allocators).
//!
//! Enables both `--source=codedb` compilation and in-memory pre-commit typechecking of
//! [`crate::refactor::DbRefactorPlan`] without ever touching the filesystem.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::planted::Planted;
use blaze_own::{
    BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec, replace_linear,
};
use blaze_world::Tree;
use bstd::block::BlockIoExt;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot};
use crate::ingest::render_module_source;
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx, read_asset_bytes};

/// One virtual file entry inside a [`CodeDbTree`] (`24` bytes on 64-bit, zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
struct VirtualFileEntry<'id> {
    path: UnmanagedString<'id>,
    offset: u32,
    len: u32,
}

impl<'id> VirtualFileEntry<'id> {
    #[inline]
    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.path.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VirtualFileEntry<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Virtual workspace file tree implementing [`blaze_world::Tree`] over either a committed
/// [`SnapshotDigest`] or an uncommitted in-memory [`CodeDbTx`] overlay.
///
/// Stores **no allocator** (`64` bytes on 64-bit) and answers [`Tree::file`] in `O(log N)`
/// binary search with zero allocations per lookup.
#[blaze::linear]
#[derive(Debug)]
pub struct CodeDbTree<'id> {
    snapshot: SnapshotDigest,
    entries: UnmanagedVec<'id, VirtualFileEntry<'id>>,
    arena: UnmanagedVec<'id, u8>,
}

impl<'id> CodeDbTree<'id> {
    /// Builds a read-only [`CodeDbTree`] over a committed `snapshot` in `db` (zero disk writes).
    pub fn over_snapshot<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CodeDbTree<'id>, CodeDbError> {
        Self::build(db, None, snapshot, alloc)
    }

    /// Builds a read-only [`CodeDbTree`] over an uncommitted in-memory `tx` overlay (zero disk
    /// writes — ideal for in-memory pre-commit typechecking of `DbRefactor`).
    pub fn over_tx<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: &mut CodeDbTx<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CodeDbTree<'id>, CodeDbError> {
        let snap = db.materialize_tx_snapshot(tx, alloc)?;
        Self::build(db, Some(tx), snap, alloc)
    }

    fn build<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: Option<&CodeDbTx<'id>>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CodeDbTree<'id>, CodeDbError> {
        if snapshot.is_empty() {
            return Ok(CodeDbTree {
                snapshot,
                entries: UnmanagedVec::new(),
                arena: UnmanagedVec::new(),
            });
        }

        let snap_bytes = LinearGuard::new(
            db.read_record_with_tx(tx, RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;

        let mut entries = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, VirtualFileEntry<'id>>| v.free_elements_with(alloc),
        );
        let mut arena = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );

        for m in sv.modules() {
            let rendered = LinearGuard::new(
                render_module_source(db, tx, m.module_digest, alloc)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            push_virtual_file(&mut entries, &mut arena, m.rel_path, rendered.as_bytes(), alloc)?;
        }

        for a in sv.assets() {
            let content = LinearGuard::new(
                read_asset_bytes(db, tx, a.content_id, alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            push_virtual_file(&mut entries, &mut arena, a.rel_path, content.as_slice(), alloc)?;
        }

        sort_entries(&mut entries, alloc);

        Ok(CodeDbTree {
            snapshot,
            entries: LinearGuard::dismiss(entries),
            arena: LinearGuard::dismiss(arena),
        })
    }

    /// Snapshot digest projected by this tree.
    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot
    }

    /// Number of virtual files exposed by this tree.
    #[inline]
    pub fn file_count(&self) -> usize {
        self.entries.len()
    }

    /// Returns the `idx`-th `(path, bytes)` pair in sorted relative-path order.
    pub fn entry(&self, idx: usize) -> Option<(&str, &[u8])> {
        let e = self.entries.as_slice().get(idx)?;
        let start = e.offset as usize;
        let end = start.checked_add(e.len as usize)?;
        let data = self.arena.as_slice().get(start..end)?;
        Some((e.path.as_str(), data))
    }

    /// Looks up a normalized relative path in `O(log N)` binary search.
    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        let normalized = path.strip_prefix("./").unwrap_or(path);
        let slice = self.entries.as_slice();
        let idx = slice.binary_search_by(|e| e.path.as_str().cmp(normalized)).ok()?;
        let e = slice.get(idx)?;
        let start = e.offset as usize;
        let end = start.checked_add(e.len as usize)?;
        self.arena.as_slice().get(start..end)
    }

    /// Frees all owned buffers in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let CodeDbTree { snapshot: _, entries, arena } = self;
        let _g = LinearGuard::new(arena, move |v| v.free(alloc));
        entries.free_elements_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CodeDbTree<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl Tree for CodeDbTree<'_> {
    #[inline]
    fn file(&self, path: &str) -> Option<&[u8]> {
        self.lookup(path)
    }
}

fn push_virtual_file<'id, A: Allocator>(
    entries: &mut UnmanagedVec<'id, VirtualFileEntry<'id>>,
    arena: &mut UnmanagedVec<'id, u8>,
    rel_path: &str,
    data: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    let offset = u32::try_from(arena.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let len = u32::try_from(data.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    arena.try_extend_from_slice(alloc, data).map_err(|_| CodeDbError::AllocFailure)?;
    let path = UnmanagedString::try_from_str_in(alloc, rel_path)
        .map_err(|_| CodeDbError::AllocFailure)?;
    let entry = VirtualFileEntry { path, offset, len };
    if let Err(r) = entries.try_push(alloc, entry) {
        r.value.free(alloc);
        return Err(CodeDbError::AllocFailure);
    }
    Ok(())
}

fn sort_entries<'id, A: Allocator>(
    entries: &mut UnmanagedVec<'id, VirtualFileEntry<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) {
    // Simple insertion sort on linear values (preserves zero-unsafe linear ownership without Drop).
    let n = entries.len();
    for i in 1..n {
        let mut j = i;
        while j > 0 && entries[j - 1].path.as_str() > entries[j].path.as_str() {
            let dummy = VirtualFileEntry { path: UnmanagedString::new(), offset: 0, len: 0 };
            let right = replace_linear(&mut entries[j], dummy);
            let left = replace_linear(&mut entries[j - 1], right);
            let old_dummy = replace_linear(&mut entries[j], left);
            old_dummy.free(alloc);
            j -= 1;
        }
    }
}
