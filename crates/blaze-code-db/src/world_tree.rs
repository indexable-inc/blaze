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
};
use blaze_world::Tree;
use bstd::block::BlockIoExt;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot};
use crate::fst::{FstView, build_fst};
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
/// Stores no allocator and answers [`Tree::file`] through a compact relative-path FST.
#[blaze::linear]
pub struct CodeDbTree<'id> {
    snapshot: SnapshotDigest,
    entries: CompactVec<VirtualFileEntry>,
    arena: CompactVec<u8>,
    path_index: CompactVec<u8>,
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
            let erased = Erased::new(alloc.alloc());
            let path_index = with alloc = erased.handle() { build_fst(core::iter::empty()) }?;
            return Ok(CodeDbTree {
                snapshot,
                entries: CompactVec::new(),
                arena: CompactVec::new(),
                path_index,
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

        let mut modules = sv.modules_with_prefix("").peekable();
        let mut assets = sv.assets().peekable();
        while let Some(module) = modules.peek() {
            if let Some(asset) = assets.next_if(|asset| asset.rel_path < module.rel_path) {
                with_asset_payload(db, tx, asset.content_id, alloc, |content| {
                    with alloc = alloc_cap {
                        push_virtual_file(&mut entries, &mut arena, asset.rel_path, content)
                    }
                })?;
            } else {
                let rendered = LinearGuard::new(
                    render_module_source(db, tx, module.module_digest, alloc)?,
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                with alloc = alloc_cap {
                    push_virtual_file(&mut entries, &mut arena, module.rel_path, rendered.as_bytes())?;
                }
                let _ = modules.next();
            }
        }
        for asset in assets {
            with_asset_payload(db, tx, asset.content_id, alloc, |content| {
                with alloc = alloc_cap {
                    push_virtual_file(&mut entries, &mut arena, asset.rel_path, content)
                }
            })?;
        }

        let rows = entries.as_slice();
        let paths = rows.iter().enumerate().filter_map(|(idx, entry)| {
            let path = entry.path.as_bytes();
            // Module/asset collisions retain both rows and resolve to the last row,
            // as in the previous binary search over the sorted entries.
            if rows.get(idx + 1).is_some_and(|next| next.path.as_bytes() == path) {
                return None;
            }
            Some((path, idx as u64))
        });
        let path_index = with alloc = alloc_cap { build_fst(paths) }?;

        Ok(CodeDbTree {
            snapshot,
            entries: LinearGuard::dismiss(entries),
            arena: LinearGuard::dismiss(arena),
            path_index,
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

    /// Looks up a normalized relative path without allocating.
    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        let normalized = path.strip_prefix("./").unwrap_or(path);
        let index = FstView::from_built_bytes(self.path_index.as_slice()).ok()?;
        let idx = usize::try_from(index.get(normalized.as_bytes())?).ok()?;
        self.entry(idx).map(|(_, bytes)| bytes)
    }

    /// Frees all owned buffers in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let CodeDbTree { entries, arena, path_index, .. } = self;
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let _arena = LinearGuard::new(arena, move |v| v.drop_with(alloc_cap));
        path_index.drop_with(alloc_cap);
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

