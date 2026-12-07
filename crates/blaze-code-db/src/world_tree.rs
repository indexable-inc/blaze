//! [`CodeDbTree`]: [`blaze_world::Tree`] projection over a committed [`SnapshotDigest`] OR an
//! uncommitted in-memory [`CodeDbTx`] overlay (zero disk writes, zero stored allocators).
//!
//! Enables both `--source=codedb` compilation and in-memory pre-commit typechecking of
//! [`crate::refactor::DbRefactorPlan`] without ever touching the filesystem.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::marker::PhantomData;

use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::Planted;
use blaze_own::{
    Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec,
    replace_linear,
};
use blaze_world::Tree;
use bstd::block::BlockIoExt;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot};
use crate::ingest::render_module_source;
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx, with_asset_payload};

/// One virtual file entry inside a [`CodeDbTree`] (`24` bytes on 64-bit, zero stored allocator).
#[blaze::linear]
struct VirtualFileEntry {
    path: CompactString,
    offset: u32,
    len: u32,
}

impl fmt::Debug for VirtualFileEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VirtualFileEntry")
            .field("path", &self.path.as_str())
            .field("offset", &self.offset)
            .field("len", &self.len)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for VirtualFileEntry {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.path.drop_with(alloc);
    }
}

/// Virtual workspace file tree implementing [`blaze_world::Tree`] over either a committed
/// [`SnapshotDigest`] or an uncommitted in-memory [`CodeDbTx`] overlay.
///
/// Stores **no allocator** (`64` bytes on 64-bit) and answers [`Tree::file`] in `O(log N)`
/// binary search with zero allocations per lookup.
#[blaze::linear]
pub struct CodeDbTree<'id> {
    snapshot: SnapshotDigest,
    entries: CompactVec<VirtualFileEntry>,
    arena: CompactVec<u8>,
    _brand: PhantomData<Brand<'id>>,
}

impl fmt::Debug for CodeDbTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CodeDbTree")
            .field("snapshot", &self.snapshot)
            .field("entries", &self.entries.as_slice())
            .field("arena", &self.arena.as_slice())
            .finish()
    }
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
                entries: CompactVec::new(),
                arena: CompactVec::new(),
                _brand: PhantomData,
            });
        }

        let snap_bytes = LinearGuard::new(
            db.read_record_with_tx(tx, RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut entries = LinearGuard::new(CompactVec::new(), move |v: CompactVec<VirtualFileEntry>| {
            v.drop_with_alloc_elems(alloc_cap);
        });
        let mut arena = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u8>| v.drop_with(alloc_cap),
        );

        for m in sv.modules() {
            let rendered = LinearGuard::new(
                render_module_source(db, tx, m.module_digest, alloc)?,
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            with alloc = alloc_cap {
                push_virtual_file(&mut entries, &mut arena, m.rel_path, rendered.as_bytes())?;
            }
        }

        for a in sv.assets() {
            with_asset_payload(db, tx, a.content_id, alloc, |content| {
                with alloc = alloc_cap {
                    push_virtual_file(&mut entries, &mut arena, a.rel_path, content)
                }
            })?;
        }

        sort_entries(&mut entries, alloc_cap);

        Ok(CodeDbTree {
            snapshot,
            entries: LinearGuard::dismiss(entries),
            arena: LinearGuard::dismiss(arena),
            _brand: PhantomData,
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
        let CodeDbTree { entries, arena, .. } = self;
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let _arena = LinearGuard::new(arena, move |v| v.drop_with(alloc_cap));
        entries.drop_with_alloc_elems(alloc_cap);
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

fn push_virtual_file(
    entries: &mut CompactVec<VirtualFileEntry>,
    arena: &mut CompactVec<u8>,
    rel_path: &str,
    data: &[u8],
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    let offset = u32::try_from(arena.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let len = u32::try_from(data.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    arena.try_extend_from_slice(data).map_err(|_| CodeDbError::AllocFailure)?;
    let path = CompactString::try_from_str(rel_path)
        .map_err(|_| CodeDbError::AllocFailure)?;
    let entry = VirtualFileEntry { path, offset, len };
    if let Err(r) = entries.try_push(entry) {
        r.value.drop_with(alloc);
        return Err(CodeDbError::AllocFailure);
    }
    Ok(())
}

fn sort_entries(entries: &mut CompactVec<VirtualFileEntry>, alloc: Alloc<'_>) {
    // Simple insertion sort on linear values (preserves zero-unsafe linear ownership without Drop).
    let n = entries.len();
    for i in 1..n {
        let mut j = i;
        while j > 0 && entries[j - 1].path.as_str() > entries[j].path.as_str() {
            let dummy = VirtualFileEntry { path: CompactString::new(), offset: 0, len: 0 };
            let right = replace_linear(&mut entries[j], dummy);
            let left = replace_linear(&mut entries[j - 1], right);
            let old_dummy = replace_linear(&mut entries[j], left);
            old_dummy.drop_with(alloc);
            j -= 1;
        }
    }
}
