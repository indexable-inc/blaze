//! Sparse source edits over an immutable CodeDb source projection.
#![blaze::sans_io]

use core::alloc::Allocator;
use core::marker::PhantomData;

use blaze_id::ItemKey;
use blaze_item_merkle::{TreeEntry, VerifiedModuleTree};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::Planted;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, with_brand};
use blaze_surface::Edition;
use blaze_world::Tree;
use bstd::block::BlockIoExt;
use bstd::cap::Map;

use crate::format::{
    CodeDbError, RecordKind, SnapshotDigest, VerifiedModuleRecord, VerifiedSnapshot,
    validate_rel_path,
};
use crate::fst::MAX_KEY_LEN;
use crate::ingest::{edition_from_u8, import_rust_file};
use crate::world_tree::SnapshotTree;
use crate::{CodeDb, CodeDbPlant, CodeDbTx};

mod snapshot;

type Key = [u8; 32];

/// LtHash-1024 with BLAKE3 expansion and little-endian wrapping lanes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LtHash([u16; 1024]);

impl LtHash {
    pub const fn zero() -> Self {
        Self([0; 1024])
    }

    pub fn from_bytes(bytes: &[u8; 2048]) -> Self {
        let mut hash = Self::zero();
        for (lane, pair) in hash.0.iter_mut().zip(bytes.chunks_exact(2)) {
            *lane = u16::from_le_bytes([pair[0], pair[1]]);
        }
        hash
    }

    pub fn combine(&self, other: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i].wrapping_add(other.0[i])))
    }

    pub fn subtract(&self, other: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i].wrapping_sub(other.0[i])))
    }

    pub fn add_contribution(&mut self, key: &[u8; 32]) {
        self.update(key, 1);
    }

    pub fn remove_contribution(&mut self, key: &[u8; 32]) {
        self.update(key, -1);
    }

    fn update(&mut self, key: &Key, multiplicity: i16) {
        let mut bytes = [0; 2048];
        let mut hash = blaze_blake3::Hasher::new();
        hash.update(key);
        hash.finalize_xof().fill(&mut bytes);
        for (lane, pair) in self.0.iter_mut().zip(bytes.chunks_exact(2)) {
            let value = u16::from_le_bytes([pair[0], pair[1]]);
            *lane = lane.wrapping_add(value.wrapping_mul(multiplicity as u16));
        }
    }

    pub fn to_bytes(&self) -> [u8; 2048] {
        let mut bytes = [0; 2048];
        for (pair, lane) in bytes.chunks_exact_mut(2).zip(&self.0) {
            pair.copy_from_slice(&lane.to_le_bytes());
        }
        bytes
    }

    pub fn checksum(&self) -> Key {
        blaze_blake3::hash(&self.to_bytes())
    }
}

/// Rust ingest context for an edited module. Assets use no Rust context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RustFile<'a> {
    pub crate_name: &'a str,
    pub edition: Edition,
}

/// Position-independent fingerprints for a top-level item.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ItemDigest {
    pub surface: [u8; 32],
    pub body: [u8; 32],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ItemDelta {
    pub key: ItemKey,
    pub before: Option<ItemDigest>,
    pub after: Option<ItemDigest>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeltaKind {
    Insert,
    Modify,
    Delete,
}

/// A file's signed contribution to the workspace multiset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FileContribution {
    Remove(Key),
    Add(Key),
}

impl FileContribution {
    pub const fn multiplicity(self) -> i16 {
        match self {
            Self::Remove(_) => -1,
            Self::Add(_) => 1,
        }
    }

    pub const fn digest(self) -> Key {
        match self {
            Self::Remove(key) | Self::Add(key) => key,
        }
    }
}

/// A coalesced change since the preceding drain.
#[derive(Clone, Copy, Debug)]
pub struct FileDelta<'a> {
    pub path: &'a str,
    pub kind: DeltaKind,
    pub before: Option<Key>,
    pub after: Option<Key>,
    pub items: &'a [ItemDelta],
}

impl FileDelta<'_> {
    pub fn contributions(&self) -> impl Iterator<Item = FileContribution> {
        contributions(self.before, self.after)
    }
}

fn contributions(before: Option<Key>, after: Option<Key>) -> impl Iterator<Item = FileContribution> {
    let changed = before != after;
    [
        if changed { before.map(FileContribution::Remove) } else { None },
        if changed { after.map(FileContribution::Add) } else { None },
    ].into_iter().flatten()
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Item {
    key: ItemKey,
    digest: ItemDigest,
}

impl From<TreeEntry> for Item {
    fn from(entry: TreeEntry) -> Self {
        Self {
            key: entry.key,
            digest: ItemDigest { surface: entry.surface_digest.0, body: entry.body_digest.0 },
        }
    }
}

#[derive(Clone, Copy)]
struct State<'a> {
    contribution: Option<Key>,
    items: &'a [Item],
    edition: Option<Edition>,
    empty_module_crate: Option<Key>,
}

impl State<'_> {
    const ABSENT: Self = Self {
        contribution: None,
        items: &[],
        edition: None,
        empty_module_crate: None,
    };
}

struct BaseFile {
    contribution: Key,
    edition: Option<Edition>,
    start: usize,
    end: usize,
}

/// A reusable, immutable source projection of one committed snapshot.
#[blaze::linear]
pub struct BaseTree<'id> {
    core: BaseTreeCore,
    _brand: PhantomData<Brand<'id>>,
}

#[blaze::linear]
pub(crate) struct BaseTreeCore {
    tree: Option<SnapshotTree>,
    root: LtHash,
    files: CompactVec<BaseFile>,
    items: CompactVec<Item>,
    sole_crate: Option<Key>,
}

impl<'id> BaseTree<'id> {
    pub fn empty() -> Self {
        Self { core: BaseTreeCore::empty(), _brand: PhantomData }
    }

    pub fn over_snapshot<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        let core = BaseTreeCore::over_snapshot(db, snapshot, alloc)?;
        Ok(Self { core, _brand: PhantomData })
    }

    pub const fn root(&self) -> &LtHash { &self.core.root }
    pub const fn snapshot_digest(&self) -> SnapshotDigest { self.core.snapshot_digest() }
    pub fn file_count(&self) -> usize { self.core.files.len() }
    pub fn lookup(&self, path: &str) -> Option<&[u8]> { self.core.tree.as_ref()?.lookup(path) }
    pub fn entry(&self, idx: usize) -> Option<(&str, &[u8])> { self.core.tree.as_ref()?.entry(idx) }

    pub fn overlay(&self) -> DiffOverlay<'_, 'id> {
        DiffOverlay { base: self, state: OverlayState::new(self.root()) }
    }

    #[blaze::consumes]
    pub fn into_workspace_overlay(self) -> WorkspaceOverlay {
        let Self { core, .. } = self;
        WorkspaceOverlay::from_core(core)
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { core, .. } = self;
        let erased = Erased::new(alloc.alloc());
        core.free_with(erased.handle());
    }
}

impl BaseTreeCore {
    fn empty() -> Self {
        Self {
            tree: None,
            root: LtHash::zero(),
            files: CompactVec::new(),
            items: CompactVec::new(),
            sole_crate: None,
        }
    }

    fn over_snapshot<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        if snapshot.is_empty() {
            return Ok(Self::empty());
        }
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        let tree = LinearGuard::new(
            SnapshotTree::over_snapshot_sources(db, snapshot, alloc)?,
            |tree: SnapshotTree| tree.free_with(cap),
        );
        let mut files = LinearGuard::new(
            with alloc = cap { CompactVec::try_with_capacity(tree.file_count()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            |files: CompactVec<BaseFile>| files.drop_with(cap),
        );
        let mut items = LinearGuard::new(CompactVec::new(), |v: CompactVec<Item>| v.drop_with(cap));
        let mut root = LtHash::zero();
        let record = LinearGuard::new(
            db.read_record(RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
            |bytes| bytes.free(alloc),
        );
        let view = VerifiedSnapshot::open(record.as_slice())?;
        // Item keys identify the crate when a module contains items. For an empty
        // module only a single-crate snapshot identifies the owner unambiguously.
        let sole_crate = if view.crate_count() == 1 {
            view.crates().next().map(|row| blaze_blake3::hash(row.crate_name.as_bytes()))
        } else {
            None
        };
        for idx in 0..tree.file_count() {
            let (path, bytes) = tree.entry(idx).ok_or(CodeDbError::Truncated)?;
            let start = items.len();
            let module = view.module_at_path(path);
            if module.is_some() && view.asset_at_path(path).is_some() {
                return Err(CodeDbError::Overlay { what: "path is both a module and an asset" });
            }
            let edition = if let Some(module) = module {
                let module_record = LinearGuard::new(
                    db.read_record(RecordKind::Module, module.module_digest.as_bytes(), alloc)?,
                    |bytes| bytes.free(alloc),
                );
                let edition = edition_from_u8(
                    VerifiedModuleRecord::open(module_record.as_slice())?.edition(),
                );
                let record = LinearGuard::new(
                    db.read_record(RecordKind::ModuleTree, module.tree_digest.as_bytes(), alloc)?,
                    |bytes| bytes.free(alloc),
                );
                let module = VerifiedModuleTree::open(record.as_slice())?;
                for entry in module.iter() {
                    with alloc = cap { items.try_push(Item::from(entry)) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
                Some(edition)
            } else {
                None
            };
            let contribution = file_contribution(path, bytes, edition.is_some());
            let end = items.len();
            root.add_contribution(&contribution);
            with alloc = cap {
                files.try_push(BaseFile { contribution, edition, start, end })
            }
            .map_err(|_| CodeDbError::AllocFailure)?;
        }
        Ok(Self {
            tree: Some(LinearGuard::dismiss(tree)),
            root,
            files: LinearGuard::dismiss(files),
            items: LinearGuard::dismiss(items),
            sole_crate,
        })
    }

    const fn snapshot_digest(&self) -> SnapshotDigest {
        match &self.tree {
            Some(tree) => tree.snapshot_digest(),
            None => SnapshotDigest::EMPTY,
        }
    }

    fn path_slot(&self, path: &str) -> Option<usize> {
        self.tree.as_ref()?.path_slot(path)
    }

    fn state(&self, path: &str) -> State<'_> {
        self.state_at(self.path_slot(path))
    }

    fn state_at(&self, slot: Option<usize>) -> State<'_> {
        let Some(file) = slot.and_then(|i| self.files.as_slice().get(i)) else {
            return State::ABSENT;
        };
        State {
            contribution: Some(file.contribution),
            items: &self.items.as_slice()[file.start..file.end],
            edition: file.edition,
            empty_module_crate: if file.edition.is_some() && file.start == file.end {
                self.sole_crate
            } else {
                None
            },
        }
    }

    #[blaze::consumes]
    fn free_with(self, cap: Alloc<'_>) {
        let Self { tree, files, items, .. } = self;
        if let Some(tree) = tree {
            tree.free_with(cap);
        }
        files.drop_with(cap);
        items.drop_with(cap);
    }
}

impl Tree for BaseTree<'_> {
    fn file(&self, path: &str) -> Option<&[u8]> {
        self.lookup(path)
    }
}

impl<'id, B: BlockIoExt, P: Planted<CodeDbPlant>> CodeDb<'id, B, P> {
    pub fn open_base_tree<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BaseTree<'id>, CodeDbError> {
        let snapshot = self.head_snapshot();
        BaseTree::over_snapshot(self, snapshot, alloc)
    }
}

#[blaze::linear]
struct File {
    bytes: CompactVec<u8>,
    contribution: Key,
    items: CompactVec<Item>,
    rust: Option<(CompactString, Edition)>,
}

impl File {
    fn state(&self) -> State<'_> {
        State {
            contribution: Some(self.contribution),
            items: self.items.as_slice(),
            edition: self.rust.as_ref().map(|(_, edition)| *edition),
            empty_module_crate: if self.items.is_empty() {
                self.rust_context().map(|rust| blaze_blake3::hash(rust.crate_name.as_bytes()))
            } else {
                None
            },
        }
    }

    fn rust_matches(&self, rust: Option<RustFile<'_>>) -> bool {
        self.rust_context() == rust
    }

    fn rust_context(&self) -> Option<RustFile<'_>> {
        self.rust.as_ref().map(|(name, edition)| RustFile {
            crate_name: name.as_str(),
            edition: *edition,
        })
    }

    #[blaze::consumes]
    fn free(self, cap: Alloc<'_>) {
        let Self { bytes, items, rust, .. } = self;
        bytes.drop_with(cap);
        items.drop_with(cap);
        if let Some((name, _)) = rust {
            name.drop_with(cap);
        }
    }
}

#[blaze::linear]
struct Dirty {
    path: CompactString,
    file: Option<File>,
}

impl<'a> DropWith<Alloc<'a>> for Dirty {
    #[blaze::consumes]
    fn drop_with(self, cap: Alloc<'a>) {
        let Self { path, file } = self;
        path.drop_with(cap);
        if let Some(file) = file {
            file.free(cap);
        }
    }
}

#[blaze::linear]
struct Notice {
    path: CompactString,
    before: Option<Key>,
    before_items: CompactVec<Item>,
    before_edition: Option<Edition>,
    before_empty_module_crate: Option<Key>,
    after: Option<Key>,
    changes: CompactVec<ItemDelta>,
}

/// Dense values give draining a bound in terms of live changes, even after
/// many cancellations have emptied a previously large table.
#[blaze::linear]
struct Changes<#[blaze::linear] T> {
    slots: Map<Key, usize>,
    rows: CompactVec<(Key, T)>,
}

impl<#[blaze::linear] T> Changes<T> {
    fn new() -> Self {
        Self { slots: Map::new(), rows: CompactVec::new() }
    }

    fn get(&self, key: &Key) -> Option<&T> {
        Some(&self.rows.as_slice()[*self.slots.get(key)?].1)
    }

    fn contains_key(&self, key: &Key) -> bool {
        self.slots.contains_key(key)
    }

    fn len(&self) -> usize {
        self.rows.len()
    }

    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn values(&self) -> impl Iterator<Item = &T> {
        self.rows.as_slice().iter().map(|(_, value)| value)
    }

    fn reserve_insert(&mut self, key: &Key) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
        if !self.contains_key(key) {
            self.slots.try_reserve(1).map_err(|_| CodeDbError::AllocFailure)?;
            self.rows.try_reserve(1).map_err(|_| CodeDbError::AllocFailure)?;
        }
        Ok(())
    }

    fn insert_reserved(&mut self, key: Key, #[blaze::consumes] value: T) -> Option<T> using alloc: Alloc<'_> {
        let last = self.rows.len();
        let old = self.slots.insert(key, last).map(|index| {
            let (_, old) = self.rows.remove_swap(index);
            self.reindex(index);
            *self.slots.get_mut(&key).expect("live key") = self.rows.len();
            old
        });
        self.rows.push((key, value));
        old
    }

    fn remove(&mut self, key: &Key) -> Option<T> {
        let index = self.slots.remove(key)?;
        let (_, value) = self.rows.remove_swap(index);
        self.reindex(index);
        Some(value)
    }

    fn reindex(&mut self, index: usize) {
        if let Some((key, _)) = self.rows.as_slice().get(index) {
            *self.slots.get_mut(key).expect("live key") = index;
        }
    }

    fn pop(&mut self) -> Option<T> {
        let (key, value) = self.rows.pop()?;
        self.slots.remove(&key);
        Some(value)
    }

    #[blaze::consumes]
    fn free<'a>(self, cap: Alloc<'a>)
    where
        T: DropWith<Alloc<'a>>,
    {
        let Self { slots, mut rows } = self;
        while let Some((_, value)) = rows.pop() {
            value.drop_with(cap);
        }
        rows.drop_with(cap);
        slots.drop_with(cap);
    }
}

impl<'a> DropWith<Alloc<'a>> for Notice {
    #[blaze::consumes]
    fn drop_with(self, cap: Alloc<'a>) {
        let Self { path, before_items, changes, .. } = self;
        path.drop_with(cap);
        before_items.drop_with(cap);
        changes.drop_with(cap);
    }
}

/// Cumulative work performed by the differential edit loop.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OverlayStats {
    pub base_lookups: u64,
    pub hash_updates: u64,
    pub put_calls: u64,
    pub delete_calls: u64,
    pub noop_edits: u64,
    pub drained_files: u64,
    pub drained_items: u64,
    pub overlay_delta_hits: u64,
}

/// A live, RAM-only source tree. Edits do one path lookup in the base and
/// allocate, parse and diff only the edited file. Sparse tables grow with edits.
#[blaze::linear]
pub struct DiffOverlay<'a, 'id> {
    base: &'a BaseTree<'id>,
    state: OverlayState,
}

impl<'id> DiffOverlay<'_, 'id> {
    pub const fn root(&self) -> &LtHash { &self.state.root }
    pub fn dirty_len(&self) -> usize { self.state.dirty.len() }
    pub const fn stats(&self) -> OverlayStats { self.state.stats }

    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        self.state.lookup(&self.base.core, path)
    }

    pub fn file_digest(&self, path: &str) -> Option<Key> {
        self.state.file_digest(&self.base.core, path)
    }

    pub fn item_digest(&self, path: &str, key: ItemKey) -> Option<ItemDigest> {
        self.state.item_digest(&self.base.core, path, key)
    }

    pub fn put<A: Allocator>(
        &mut self,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        self.state.put(&self.base.core, path, bytes, rust, erased.handle())
    }

    pub fn delete<A: Allocator>(
        &mut self,
        path: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        self.state.delete(&self.base.core, path, erased.handle())
    }

    /// Emits coalesced deltas since the previous drain.
    pub fn drain_delta<A: Allocator>(
        &mut self,
        emit: impl FnMut(FileDelta<'_>),
        alloc: &BrandedAlloc<'id, A>,
    ) -> usize {
        let erased = Erased::new(alloc.alloc());
        self.state.drain_delta(emit, erased.handle())
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { state, .. } = self;
        let erased = Erased::new(alloc.alloc());
        state.free(erased.handle());
    }
}

/// An owned live workspace source tree, independent of the database brand.
///
/// Like the allocator-free collections it owns, this tree requires the same backing
/// allocator at construction, mutation, and teardown. That allocator must outlive the tree.
#[blaze::linear]
pub struct WorkspaceOverlay {
    base: BaseTreeCore,
    state: OverlayState,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<WorkspaceOverlay>();
};

impl WorkspaceOverlay {
    pub fn empty() -> Self {
        Self::from_core(BaseTreeCore::empty())
    }

    pub fn over_snapshot<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        let base = BaseTreeCore::over_snapshot(db, snapshot, alloc)?;
        Ok(Self::from_core(base))
    }

    pub fn from_base_tree<'id>(#[blaze::consumes] base: BaseTree<'id>) -> Self {
        base.into_workspace_overlay()
    }

    fn from_core(#[blaze::consumes] base: BaseTreeCore) -> Self {
        let state = OverlayState::new(&base.root);
        Self { base, state }
    }

    pub const fn root(&self) -> &LtHash { &self.state.root }
    pub fn root_checksum(&self) -> [u8; 32] { self.root().checksum() }
    pub const fn base_root(&self) -> &LtHash { &self.base.root }
    pub const fn snapshot_digest(&self) -> SnapshotDigest { self.base.snapshot_digest() }
    pub fn base_file_count(&self) -> usize { self.base.files.len() }
    pub fn base_entry(&self, idx: usize) -> Option<(&str, &[u8])> { self.base.tree.as_ref()?.entry(idx) }
    pub fn dirty_len(&self) -> usize { self.state.dirty.len() }
    pub fn pending_len(&self) -> usize { self.state.pending.len() }
    pub const fn stats(&self) -> OverlayStats { self.state.stats }

    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        self.state.lookup(&self.base, path)
    }

    pub fn file_digest(&self, path: &str) -> Option<Key> {
        self.state.file_digest(&self.base, path)
    }

    pub fn item_digest(&self, path: &str, key: ItemKey) -> Option<ItemDigest> {
        self.state.item_digest(&self.base, path, key)
    }

    /// Modified paths, with no bytes for paths deleted from the base.
    pub fn dirty_entries(&self) -> impl Iterator<Item = (&str, Option<&[u8]>)> {
        self.state.dirty.values().map(|dirty| {
            (dirty.path.as_str(), dirty.file.as_ref().map(|file| file.bytes.as_slice()))
        })
    }

    pub fn put(
        &mut self,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        alloc: Alloc<'_>,
    ) -> Result<(), CodeDbError> {
        self.state.put(&self.base, path, bytes, rust, alloc)
    }

    pub fn delete(&mut self, path: &str, alloc: Alloc<'_>) -> Result<(), CodeDbError> {
        self.state.delete(&self.base, path, alloc)
    }

    pub fn drain_delta(&mut self, emit: impl FnMut(FileDelta<'_>), alloc: Alloc<'_>) -> usize {
        self.state.drain_delta(emit, alloc)
    }

    #[blaze::consumes]
    pub fn free(self, alloc: Alloc<'_>) {
        let Self { base, state } = self;
        state.free(alloc);
        base.free_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for WorkspaceOverlay {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.free(alloc);
    }
}

impl Tree for WorkspaceOverlay {
    fn file(&self, path: &str) -> Option<&[u8]> {
        self.lookup(path)
    }
}

#[blaze::linear]
struct OverlayState {
    root: LtHash,
    dirty: Changes<Dirty>,
    pending: Changes<Notice>,
    stats: OverlayStats,
}

impl OverlayState {
    fn new(root: &LtHash) -> Self {
        Self {
            root: root.clone(),
            dirty: Changes::new(),
            pending: Changes::new(),
            stats: OverlayStats::default(),
        }
    }

    fn lookup<'a>(&'a self, base: &'a BaseTreeCore, path: &str) -> Option<&'a [u8]> {
        let path = path.strip_prefix("./").unwrap_or(path);
        match self.dirty.get(&path_key(path)) {
            Some(dirty) => dirty.file.as_ref().map(|file| file.bytes.as_slice()),
            None => base.tree.as_ref()?.lookup(path),
        }
    }

    /// Returns the current path-bound contribution to the workspace hash.
    fn file_digest(&self, base: &BaseTreeCore, path: &str) -> Option<Key> {
        let path = path.strip_prefix("./").unwrap_or(path);
        self.state(base, path, &path_key(path)).contribution
    }

    fn item_digest(&self, base: &BaseTreeCore, path: &str, key: ItemKey) -> Option<ItemDigest> {
        let path = path.strip_prefix("./").unwrap_or(path);
        let state = self.state(base, path, &path_key(path));
        let at = state.items.binary_search_by_key(&key, |item| item.key).ok()?;
        Some(state.items[at].digest)
    }

    fn state<'a>(&'a self, base: &'a BaseTreeCore, path: &str, key: &Key) -> State<'a> {
        match self.dirty.get(key) {
            Some(dirty) => dirty.file.as_ref().map_or(State::ABSENT, File::state),
            None => base.state(path),
        }
    }

    fn put(
        &mut self,
        base: &BaseTreeCore,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        cap: Alloc<'_>,
    ) -> Result<(), CodeDbError> {
        self.stats.put_calls += 1;
        validate_path(path)?;
        let key = path_key(path);
        let dirty = self.dirty.get(&key);
        if dirty
            .and_then(|dirty| dirty.file.as_ref())
            .is_some_and(|file| file.rust_matches(rust) && file.bytes.as_slice() == bytes)
        {
            self.stats.noop_edits += 1;
            return Ok(());
        }

        self.stats.base_lookups += 1;
        let slot = base.path_slot(path);
        let base_state = base.state_at(slot);
        // Base modules do not carry the original edit context. Parse them before
        // comparing item digests, including when their bytes are unchanged.
        if rust.is_none()
            && dirty.is_none()
            && slot.is_some_and(|i| {
                base.files.as_slice()[i].edition.is_none()
                    && base.tree.as_ref().and_then(|tree| tree.entry(i))
                        .is_some_and(|(_, original)| original == bytes)
            })
        {
            self.stats.noop_edits += 1;
            return Ok(());
        }

        let contribution = contribution_for_key(&key, bytes, rust.is_some());
        let items = LinearGuard::new(
            match rust {
                Some(rust) => parse_items(base.snapshot_digest(), path, bytes, rust, cap)?,
                None => CompactVec::new(),
            },
            |v: CompactVec<Item>| v.drop_with(cap),
        );
        let owned_bytes = LinearGuard::new(
            with alloc = cap { CompactVec::try_from_slice(bytes) }.map_err(|_| CodeDbError::AllocFailure)?,
            |v: CompactVec<u8>| v.drop_with(cap),
        );
        let owned_rust = match rust {
            Some(rust) => Some((
                with alloc = cap { CompactString::try_from_str(rust.crate_name) }
                    .map_err(|_| CodeDbError::AllocFailure)?,
                rust.edition,
            )),
            None => None,
        };
        with alloc = cap {
            self.replace(base_state, path, key, Some(File {
                bytes: LinearGuard::dismiss(owned_bytes),
                contribution,
                items: LinearGuard::dismiss(items),
                rust: owned_rust,
            }))
        }
    }

    fn delete(
        &mut self,
        base: &BaseTreeCore,
        path: &str,
        cap: Alloc<'_>,
    ) -> Result<(), CodeDbError> {
        self.stats.delete_calls += 1;
        validate_path(path)?;
        self.stats.base_lookups += 1;
        with alloc = cap { self.replace(base.state(path), path, path_key(path), None) }
    }

    fn replace(
        &mut self,
        base: State<'_>,
        path: &str,
        key: Key,
        #[blaze::consumes] file: Option<File>,
    ) -> Result<(), CodeDbError>
    using alloc: Alloc<'_>
    {
        let cap = alloc;
        let file = LinearGuard::new(file, |file: Option<File>| {
            if let Some(file) = file { file.free(cap); }
        });
        let dirty = self.dirty.get(&key);
        let old = match dirty {
            Some(dirty) => dirty.file.as_ref().map_or(State::ABSENT, File::state),
            None => base,
        };
        let new = file.as_ref().map_or(State::ABSENT, File::state);
        if equal(old, new) {
            self.stats.noop_edits += 1;
            return Ok(());
        }
        let before = self.pending.get(&key).map_or(old, |notice| State {
            contribution: notice.before,
            items: notice.before_items.as_slice(),
            edition: notice.before_edition,
            empty_module_crate: notice.before_empty_module_crate,
        });
        let old_contribution = old.contribution;
        let new_contribution = new.contribution;
        let dirty = if equal(base, new) {
            None
        } else {
            let path = CompactString::try_from_str(path).map_err(|_| CodeDbError::AllocFailure)?;
            Some(path)
        };
        let dirty_path = LinearGuard::new(dirty, |path: Option<CompactString>| {
            if let Some(path) = path { path.drop_with(cap); }
        });
        let notice = if equal(before, new) {
            None
        } else {
            Some(prepare_notice(path, before, new)?)
        };
        let notice = LinearGuard::new(notice, |notice: Option<Notice>| {
            if let Some(notice) = notice { notice.drop_with(cap); }
        });

        if dirty_path.is_some() {
            self.dirty.reserve_insert(&key)?;
        }
        if notice.is_some() {
            self.pending.reserve_insert(&key)?;
        }

        let old_dirty = match LinearGuard::dismiss(dirty_path) {
            Some(path) => self.dirty.insert_reserved(key, Dirty { path, file: LinearGuard::dismiss(file) }),
            None => self.dirty.remove(&key),
        };
        if let Some(dirty) = old_dirty { dirty.drop_with(cap); }

        let old_notice = match LinearGuard::dismiss(notice) {
            Some(notice) => self.pending.insert_reserved(key, notice),
            None => self.pending.remove(&key),
        };
        if let Some(notice) = old_notice { notice.drop_with(cap); }

        for change in contributions(old_contribution, new_contribution) {
            self.stats.hash_updates += 1;
            self.root.update(&change.digest(), change.multiplicity());
        }
        Ok(())
    }

    fn drain_delta(
        &mut self,
        mut emit: impl FnMut(FileDelta<'_>),
        cap: Alloc<'_>,
    ) -> usize {
        let count = self.pending.len();
        while let Some(notice) = self.pending.pop() {
            let notice = LinearGuard::new(notice, |notice: Notice| notice.drop_with(cap));
            let kind = match (notice.before, notice.after) {
                (None, _) => DeltaKind::Insert,
                (_, None) => DeltaKind::Delete,
                _ => DeltaKind::Modify,
            };
            self.stats.drained_files += 1;
            self.stats.drained_items += notice.changes.len() as u64;
            emit(FileDelta {
                path: notice.path.as_str(),
                kind,
                before: notice.before,
                after: notice.after,
                items: notice.changes.as_slice(),
            });
        }
        self.stats.overlay_delta_hits += count as u64;
        count
    }

    #[blaze::consumes]
    fn free(self, cap: Alloc<'_>) {
        let Self { dirty, pending, .. } = self;
        dirty.free(cap);
        pending.free(cap);
    }
}

impl Tree for DiffOverlay<'_, '_> {
    fn file(&self, path: &str) -> Option<&[u8]> { self.lookup(path) }
}

fn validate_path(path: &str) -> Result<(), CodeDbError> {
    validate_rel_path(path)?;
    if path.len() > MAX_KEY_LEN {
        return Err(CodeDbError::InvalidName { what: "path exceeds FST key limit" });
    }
    Ok(())
}

fn path_key(path: &str) -> Key {
    blaze_blake3::hash(path.as_bytes())
}

/// Computes the path-bound key for one file in a workspace LtHash.
pub fn file_contribution(path: &str, bytes: &[u8], rust: bool) -> [u8; 32] {
    contribution_for_key(&path_key(path), bytes, rust)
}

fn parse_items(
    snapshot: SnapshotDigest,
    path: &str,
    bytes: &[u8],
    rust: RustFile<'_>,
    cap: Alloc<'_>,
) -> Result<CompactVec<Item>, CodeDbError> {
    let source = core::str::from_utf8(bytes).map_err(|_| CodeDbError::InvalidUtf8)?;
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(cap, brand);
        let mut tx = LinearGuard::new(CodeDbTx::begin(snapshot), |tx| tx.abort(&alloc));
        let module = import_rust_file(&mut tx, rust.crate_name, path, source, rust.edition, &alloc)?;
        let digest = module.tree_digest.0;
        let record = tx.get_staged_record(RecordKind::ModuleTree, &digest)
            .ok_or(CodeDbError::MissingRecord { kind: RecordKind::ModuleTree, digest })?;
        let mut items = LinearGuard::new(CompactVec::new(), |v: CompactVec<Item>| v.drop_with(cap));
        for entry in VerifiedModuleTree::open(record)?.iter() {
            with alloc = cap { items.try_push(Item::from(entry)) }
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
        Ok(LinearGuard::dismiss(items))
    })
}

fn contribution_for_key(key: &Key, bytes: &[u8], rust: bool) -> Key {
    let mut hash = blaze_blake3::Hasher::new_derive_key("blaze-code-db source contribution v1");
    hash.update(key);
    hash.update(&[u8::from(rust)]);
    hash.update(bytes);
    hash.finalize()
}

fn equal(left: State<'_>, right: State<'_>) -> bool {
    left.contribution == right.contribution
        && left.edition == right.edition
        && left.empty_module_crate == right.empty_module_crate
        && left.items == right.items
}

fn prepare_notice(path: &str, before: State<'_>, after: State<'_>) -> Result<Notice, CodeDbError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    let mut changes = LinearGuard::new(CompactVec::new(), |v: CompactVec<ItemDelta>| v.drop_with(cap));
    let mut left = before.items.iter().peekable();
    let mut right = after.items.iter().peekable();
    loop {
        let key = match (left.peek(), right.peek()) {
            (Some(a), Some(b)) => a.key.min(b.key),
            (Some(a), None) => a.key,
            (None, Some(b)) => b.key,
            (None, None) => break,
        };
        let old = left.next_if(|item| item.key == key).map(|item| item.digest);
        let new = right.next_if(|item| item.key == key).map(|item| item.digest);
        if old != new {
            changes.try_push(ItemDelta { key, before: old, after: new })
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }
    let before_items = LinearGuard::new(
        CompactVec::try_from_slice(before.items).map_err(|_| CodeDbError::AllocFailure)?,
        |v: CompactVec<Item>| v.drop_with(cap),
    );
    let path = CompactString::try_from_str(path).map_err(|_| CodeDbError::AllocFailure)?;
    Ok(Notice {
        path,
        before: before.contribution,
        before_items: LinearGuard::dismiss(before_items),
        before_edition: before.edition,
        before_empty_module_crate: before.empty_module_crate,
        after: after.contribution,
        changes: LinearGuard::dismiss(changes),
    })
}
