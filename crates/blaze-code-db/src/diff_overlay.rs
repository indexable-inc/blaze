//! Sparse source edits over an immutable CodeDb source projection.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_id::ItemKey;
use blaze_item_merkle::{TreeEntry, VerifiedModuleTree};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::Planted;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard};
use blaze_surface::Edition;
use blaze_world::Tree;
use bstd::block::BlockIoExt;
use bstd::cap::Map;

use crate::format::{CodeDbError, RecordKind, SnapshotDigest, VerifiedSnapshot, validate_rel_path};
use crate::fst::MAX_KEY_LEN;
use crate::ingest::import_rust_file;
use crate::{CodeDb, CodeDbPlant, CodeDbTree, CodeDbTx};

mod snapshot;

type Key = [u8; 32];

/// LtHash-1024 with BLAKE3 expansion and little-endian wrapping lanes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LtHash([u16; 1024]);

impl LtHash {
    const fn zero() -> Self {
        Self([0; 1024])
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
#[derive(Clone, Copy, Debug)]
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
}

impl State<'_> {
    const ABSENT: Self = Self { contribution: None, items: &[] };
}

struct BaseFile {
    contribution: Key,
    start: usize,
    end: usize,
}

/// A reusable, immutable source projection of one committed snapshot.
#[blaze::linear]
pub struct BaseTree<'id> {
    tree: CodeDbTree<'id>,
    root: LtHash,
    files: CompactVec<BaseFile>,
    items: CompactVec<Item>,
}

impl<'id> BaseTree<'id> {
    pub fn over_snapshot<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Self, CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        let tree = LinearGuard::new(
            CodeDbTree::over_snapshot_sources(db, snapshot, alloc)?,
            |tree: CodeDbTree<'id>| tree.free(alloc),
        );
        let mut files = LinearGuard::new(
            with alloc = cap { CompactVec::try_with_capacity(tree.file_count()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            |files: CompactVec<BaseFile>| files.drop_with(cap),
        );
        let mut items = LinearGuard::new(CompactVec::new(), |v: CompactVec<Item>| v.drop_with(cap));
        let mut root = LtHash::zero();
        if !snapshot.is_empty() {
            let record = LinearGuard::new(
                db.read_record(RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
                |bytes| bytes.free(alloc),
            );
            let view = VerifiedSnapshot::open(record.as_slice())?;
            for idx in 0..tree.file_count() {
                let (path, bytes) = tree.entry(idx).ok_or(CodeDbError::Truncated)?;
                let start = items.len();
                let module = view.module_at_path(path);
                if module.is_some() && view.asset_at_path(path).is_some() {
                    return Err(CodeDbError::Overlay { what: "path is both a module and an asset" });
                }
                if let Some(module) = module {
                    let record = LinearGuard::new(
                        db.read_record(RecordKind::ModuleTree, module.tree_digest.as_bytes(), alloc)?,
                        |bytes| bytes.free(alloc),
                    );
                    let module = VerifiedModuleTree::open(record.as_slice())?;
                    for entry in module.iter() {
                        with alloc = cap { items.try_push(Item::from(entry)) }
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                let contribution = contribution(path, bytes, module.is_some());
                root.update(&contribution, 1);
                with alloc = cap { files.try_push(BaseFile { contribution, start, end: items.len() }) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        Ok(Self {
            tree: LinearGuard::dismiss(tree),
            root,
            files: LinearGuard::dismiss(files),
            items: LinearGuard::dismiss(items),
        })
    }

    pub const fn root(&self) -> &LtHash { &self.root }
    pub const fn snapshot_digest(&self) -> SnapshotDigest { self.tree.snapshot_digest() }
    pub fn file_count(&self) -> usize { self.files.len() }
    pub fn lookup(&self, path: &str) -> Option<&[u8]> { self.tree.lookup(path) }

    pub fn overlay(&self) -> DiffOverlay<'_, 'id> {
        DiffOverlay {
            base: self,
            root: self.root.clone(),
            dirty: Changes::new(),
            pending: Changes::new(),
            #[cfg(test)]
            work: OverlayWork::default(),
        }
    }

    fn state(&self, path: &str) -> State<'_> {
        let Some(file) = self.tree.path_slot(path).and_then(|i| self.files.as_slice().get(i)) else {
            return State::ABSENT;
        };
        State { contribution: Some(file.contribution), items: &self.items.as_slice()[file.start..file.end] }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { tree, files, items, .. } = self;
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        tree.free(alloc);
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
        BaseTree::over_snapshot(self, self.head_snapshot(), alloc)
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
        State { contribution: Some(self.contribution), items: self.items.as_slice() }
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

impl Dirty {
    #[blaze::consumes]
    fn free(self, cap: Alloc<'_>) {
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

    fn insert_reserved(&mut self, key: Key, value: T) -> Option<T> using alloc: Alloc<'_> {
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
    fn free(self, cap: Alloc<'_>, mut release: impl FnMut(T)) {
        let Self { slots, mut rows } = self;
        while let Some((_, value)) = rows.pop() {
            release(value);
        }
        rows.drop_with(cap);
        slots.drop_with(cap);
    }
}

impl Notice {
    #[blaze::consumes]
    fn free(self, cap: Alloc<'_>) {
        let Self { path, before_items, changes, .. } = self;
        path.drop_with(cap);
        before_items.drop_with(cap);
        changes.drop_with(cap);
    }
}

#[cfg(test)]
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct OverlayWork {
    pub base_lookups: usize,
    pub hash_updates: usize,
    pub drained_rows: usize,
}

/// A live, RAM-only source tree. Edits do one path lookup in the base and
/// allocate, parse and diff only the edited file. Sparse tables grow with edits.
#[blaze::linear]
pub struct DiffOverlay<'a, 'id> {
    base: &'a BaseTree<'id>,
    root: LtHash,
    dirty: Changes<Dirty>,
    pending: Changes<Notice>,
    #[cfg(test)]
    work: OverlayWork,
}

impl<'id> DiffOverlay<'_, 'id> {
    pub const fn root(&self) -> &LtHash { &self.root }
    pub fn dirty_len(&self) -> usize { self.dirty.len() }

    #[cfg(test)]
    pub(crate) fn work(&self) -> &OverlayWork {
        &self.work
    }

    pub fn lookup(&self, path: &str) -> Option<&[u8]> {
        let path = path.strip_prefix("./").unwrap_or(path);
        match self.dirty.get(&path_key(path)) {
            Some(dirty) => dirty.file.as_ref().map(|file| file.bytes.as_slice()),
            None => self.base.lookup(path),
        }
    }

    /// Returns the current path-bound contribution to the workspace hash.
    pub fn file_digest(&self, path: &str) -> Option<Key> {
        let path = path.strip_prefix("./").unwrap_or(path);
        self.state(path, &path_key(path)).contribution
    }

    pub fn item_digest(&self, path: &str, key: ItemKey) -> Option<ItemDigest> {
        let path = path.strip_prefix("./").unwrap_or(path);
        let state = self.state(path, &path_key(path));
        let at = state.items.binary_search_by_key(&key, |item| item.key).ok()?;
        Some(state.items[at].digest)
    }

    fn state(&self, path: &str, key: &Key) -> State<'_> {
        match self.dirty.get(key) {
            Some(dirty) => dirty.file.as_ref().map_or(State::ABSENT, File::state),
            None => self.base.state(path),
        }
    }

    pub fn put<A: Allocator>(
        &mut self,
        path: &str,
        bytes: &[u8],
        rust: Option<RustFile<'_>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        validate_path(path)?;
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        let mut items = LinearGuard::new(CompactVec::new(), |v: CompactVec<Item>| v.drop_with(cap));
        if let Some(rust) = rust {
            let source = core::str::from_utf8(bytes).map_err(|_| CodeDbError::InvalidUtf8)?;
            let mut tx = LinearGuard::new(CodeDbTx::begin(self.base.snapshot_digest()), |t| t.abort(alloc));
            let module = import_rust_file(&mut tx, rust.crate_name, path, source, rust.edition, alloc)?;
            let record = tx.get_staged_record(RecordKind::ModuleTree, module.tree_digest.as_bytes())
                .ok_or(CodeDbError::MissingRecord { kind: RecordKind::ModuleTree, digest: module.tree_digest.0 })?;
            for entry in VerifiedModuleTree::open(record)?.iter() {
                with alloc = cap { items.try_push(Item::from(entry)) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        let key = path_key(path);
        let contribution = contribution_for_key(&key, bytes, rust.is_some());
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
            self.replace(path, key, Some(File {
                bytes: LinearGuard::dismiss(owned_bytes),
                contribution,
                items: LinearGuard::dismiss(items),
                rust: owned_rust,
            }))
        }
    }

    pub fn delete<A: Allocator>(
        &mut self,
        path: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        validate_path(path)?;
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.replace(path, path_key(path), None) }
    }

    fn replace(&mut self, path: &str, key: Key, file: Option<File>) -> Result<(), CodeDbError>
    using alloc: Alloc<'_>
    {
        let cap = alloc;
        let file = LinearGuard::new(file, |file: Option<File>| {
            if let Some(file) = file { file.free(cap); }
        });
        #[cfg(test)]
        { self.work.base_lookups += 1; }
        let base = self.base.state(path);
        let old = match self.dirty.get(&key) {
            Some(dirty) => dirty.file.as_ref().map_or(State::ABSENT, File::state),
            None => base,
        };
        let new = file.as_ref().map_or(State::ABSENT, File::state);
        if equal(old, new) {
            return Ok(());
        }
        let before = self.pending.get(&key).map_or(old, |notice| State {
            contribution: notice.before,
            items: notice.before_items.as_slice(),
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
            if let Some(notice) = notice { notice.free(cap); }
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
        if let Some(dirty) = old_dirty { dirty.free(cap); }

        let old_notice = match LinearGuard::dismiss(notice) {
            Some(notice) => self.pending.insert_reserved(key, notice),
            None => self.pending.remove(&key),
        };
        if let Some(notice) = old_notice { notice.free(cap); }

        for change in contributions(old_contribution, new_contribution) {
            #[cfg(test)]
            { self.work.hash_updates += 1; }
            self.root.update(&change.digest(), change.multiplicity());
        }
        Ok(())
    }

    /// Emits coalesced deltas since the previous drain. Dirty files remain
    /// available for lookup and flush. Drain visits only live pending rows.
    pub fn drain_delta<A: Allocator>(
        &mut self,
        mut emit: impl FnMut(FileDelta<'_>),
        alloc: &BrandedAlloc<'id, A>,
    ) -> usize {
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        let count = self.pending.len();
        while let Some(notice) = self.pending.pop() {
            #[cfg(test)]
            { self.work.drained_rows += 1; }
            let notice = LinearGuard::new(notice, |notice: Notice| notice.free(cap));
            let kind = match (notice.before, notice.after) {
                (None, _) => DeltaKind::Insert,
                (_, None) => DeltaKind::Delete,
                _ => DeltaKind::Modify,
            };
            emit(FileDelta {
                path: notice.path.as_str(),
                kind,
                before: notice.before,
                after: notice.after,
                items: notice.changes.as_slice(),
            });
        }
        count
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let Self { dirty, pending, .. } = self;
        let erased = Erased::new(alloc.alloc());
        let cap = erased.handle();
        dirty.free(cap, |value| value.free(cap));
        pending.free(cap, |value| value.free(cap));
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

fn contribution(path: &str, bytes: &[u8], rust: bool) -> Key {
    contribution_for_key(&path_key(path), bytes, rust)
}

fn contribution_for_key(key: &Key, bytes: &[u8], rust: bool) -> Key {
    let mut hash = blaze_blake3::Hasher::new_derive_key("blaze-code-db source contribution v1");
    hash.update(key);
    hash.update(&[u8::from(rust)]);
    hash.update(bytes);
    hash.finalize()
}

fn equal(left: State<'_>, right: State<'_>) -> bool {
    left.contribution == right.contribution && left.items == right.items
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
        after: after.contribution,
        changes: LinearGuard::dismiss(changes),
    })
}
