//! [`CodeDbTree`]: [`blaze_world::Tree`] projection over a committed [`SnapshotDigest`] OR an
//! uncommitted in-memory [`CodeDbTx`] overlay (zero disk writes, zero stored allocators).
//!
//! Enables both `--source=codedb` compilation and in-memory pre-commit typechecking of
//! [`crate::refactor::DbRefactorPlan`] without ever touching the filesystem.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::marker::PhantomData;

use blaze_own::cap::CompactVec;
use blaze_own::planted::Planted;
use blaze_own::{
    Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec,
};
use blaze_world::Tree;
use bstd::block::BlockIoExt;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot};
use crate::fst::{FstLayout, FstView, build_fst};
use crate::ingest::render_module_source;
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx, with_asset_payload};

/// Offsets into the tree's arena. Path bytes immediately precede file bytes.
#[derive(Debug)]
struct VirtualFileEntry {
    path: u32,
    offset: u32,
    len: u32,
}

impl VirtualFileEntry {
    fn path<'a>(&self, arena: &'a [u8]) -> &'a [u8] {
        &arena[self.path as usize..self.offset as usize]
    }

    fn bytes<'a>(&self, arena: &'a [u8]) -> Option<&'a [u8]> {
        let start = self.offset as usize;
        arena.get(start..start.checked_add(self.len as usize)?)
    }
}

/// Virtual workspace file tree implementing [`blaze_world::Tree`] over either a committed
/// [`SnapshotDigest`] or an uncommitted in-memory [`CodeDbTx`] overlay.
///
/// Stores no allocator and answers [`Tree::file`] through a compact relative-path FST.
#[blaze::linear]
pub struct CodeDbTree<'id> {
    inner: SnapshotTree,
    _brand: PhantomData<Brand<'id>>,
}

/// Owned source projection with allocator-independent teardown.
#[blaze::linear]
pub(crate) struct SnapshotTree {
    snapshot: SnapshotDigest,
    entries: CompactVec<VirtualFileEntry>,
    arena: CompactVec<u8>,
    path_index: CompactVec<u8>,
    path_layout: FstLayout,
}

impl fmt::Debug for CodeDbTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CodeDbTree")
            .field("snapshot", &self.inner.snapshot)
            .field("entries", &self.inner.entries.as_slice())
            .field("arena", &self.inner.arena.as_slice())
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
        let inner = SnapshotTree::build(db, None, snapshot, false, alloc)?;
        Ok(Self { inner, _brand: PhantomData })
    }

    /// Builds a read-only [`CodeDbTree`] over an uncommitted in-memory `tx` overlay (zero disk
    /// writes — ideal for in-memory pre-commit typechecking of `DbRefactor`).
    pub fn over_tx<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: &mut CodeDbTx<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CodeDbTree<'id>, CodeDbError> {
        let snap = db.materialize_tx_snapshot(tx, alloc)?;
        let inner = SnapshotTree::build(db, Some(tx), snap, false, alloc)?;
        Ok(Self { inner, _brand: PhantomData })
    }

    /// Snapshot digest projected by this tree.
    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.inner.snapshot_digest()
    }

    /// Number of virtual files exposed by this tree.
    #[inline]
    pub fn file_count(&self) -> usize {
        self.inner.file_count()
    }

    /// Returns the `idx`-th `(path, bytes)` pair in sorted relative-path order.
    pub fn entry(&self, idx: usize) -> Option<(&str, &[u8])> {
        self.inner.entry(idx)
    }

    /// Looks up a normalized relative path without allocating.
    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        self.inner.lookup(path)
    }

    /// Frees all owned buffers in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { inner, .. } = self;
        let erased = Erased::new(alloc.alloc());
        inner.free_with(erased.handle());
    }
}

impl SnapshotTree {
    pub(crate) fn over_snapshot_sources<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        Self::build(db, None, snapshot, true, alloc)
    }

    fn build<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: Option<&CodeDbTx<'id>>,
        snapshot: SnapshotDigest,
        use_origins: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        if snapshot.is_empty() {
            let erased = Erased::new(alloc.alloc());
            let (path_index, path_layout) = with alloc = erased.handle() {
                build_path_index(core::iter::empty())
            }?;
            return Ok(Self {
                snapshot,
                entries: CompactVec::new(),
                arena: CompactVec::new(),
                path_index,
                path_layout,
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
            v.drop_with(alloc_cap);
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
                let origin = if use_origins { sv.origin_at_path(module.rel_path) } else { None };
                if let Some(origin) = origin {
                    with_asset_payload(db, tx, origin.original_bytes_id, alloc, |content| {
                        with alloc = alloc_cap {
                            push_virtual_file(&mut entries, &mut arena, module.rel_path, content)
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
            let path = entry.path(arena.as_slice());
            // Module/asset collisions retain both rows and resolve to the last row,
            // as in the previous binary search over the sorted entries.
            if rows.get(idx + 1).is_some_and(|next| next.path(arena.as_slice()) == path) {
                return None;
            }
            Some((path, idx as u64))
        });
        let (path_index, path_layout) = with alloc = alloc_cap { build_path_index(paths) }?;

        Ok(Self {
            snapshot,
            entries: LinearGuard::dismiss(entries),
            arena: LinearGuard::dismiss(arena),
            path_index,
            path_layout,
        })
    }

    /// Snapshot digest projected by this tree.
    #[inline]
    pub(crate) const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot
    }

    /// Number of virtual files exposed by this tree.
    #[inline]
    pub(crate) fn file_count(&self) -> usize {
        self.entries.len()
    }

    /// Returns the `idx`-th `(path, bytes)` pair in sorted relative-path order.
    pub(crate) fn entry(&self, idx: usize) -> Option<(&str, &[u8])> {
        let e = self.entries.as_slice().get(idx)?;
        let arena = self.arena.as_slice();
        let path = core::str::from_utf8(e.path(arena)).ok()?;
        Some((path, e.bytes(arena)?))
    }

    /// Looks up a normalized relative path without allocating.
    pub(crate) fn lookup(&self, path: &str) -> Option<&[u8]> {
        self.entries.as_slice().get(self.path_slot(path)?)?.bytes(self.arena.as_slice())
    }

    pub(crate) fn path_slot(&self, path: &str) -> Option<usize> {
        let normalized = path.strip_prefix("./").unwrap_or(path);
        let index = self.path_layout.view(self.path_index.as_slice());
        usize::try_from(index.get(normalized.as_bytes())?).ok()
    }

    #[inline]
    #[blaze::consumes]
    pub(crate) fn free_with(self, cap: Alloc<'_>) {
        let Self { entries, arena, path_index, .. } = self;
        arena.drop_with(cap);
        path_index.drop_with(cap);
        entries.drop_with(cap);
    }
}

fn build_path_index<'path>(
    paths: impl Iterator<Item = (&'path [u8], u64)>,
) -> Result<(CompactVec<u8>, FstLayout), CodeDbError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let bytes = LinearGuard::new(build_fst(paths)?, |bytes: CompactVec<u8>| bytes.drop_with(cap));
    let layout = FstView::from_built_bytes(bytes.as_slice())?.layout();
    Ok((LinearGuard::dismiss(bytes), layout))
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
    let path = u32::try_from(arena.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let path_len = u32::try_from(rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let offset = path.checked_add(path_len).ok_or(CodeDbError::LengthOverflow)?;
    let len = u32::try_from(data.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    arena.try_extend_from_slice(rel_path.as_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    arena.try_extend_from_slice(data).map_err(|_| CodeDbError::AllocFailure)?;
    entries.try_push(VirtualFileEntry { path, offset, len })
        .map_err(|_| CodeDbError::AllocFailure)
}

