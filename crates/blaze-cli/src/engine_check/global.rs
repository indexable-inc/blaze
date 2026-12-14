//! Closed dependency heads. The set of heads demanded from a crate is not an input to
//! its unit key. A renewable unit root selects an immutable, content-bound generation;
//! two workspaces asking for different subsets can never put unequal bytes at one key.
//! A reader retains its generation even if another command extends the unit meanwhile.

use blaze_build::compiled_world::{
    GlobalShardKey, LocalShardId, MountedItemRef, SealedShardBuf, SealedShardView,
    ShardItem, ShardMountSet, item_key_from_content_id, target_triple_hash,
};
use blaze_cas::plain::Snapshot;
use blaze_core::Driver;
use blaze_drive::{Key, Tool};
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::front2::tables::head::FrozenHead;
use blaze_own::{Arc, BTreeMap, Heap, Share, SharedAlloc, String, Vec};
use bstd::Cx;

use crate::CliError;
use crate::engine_seeds::{CrateAt, dependency_key};
use crate::store::{CommandLent, CommandStore, PlaceError, Sharing, Store as _};

type Shared = SharedAlloc<'static>;

#[derive(Clone)]
pub(crate) struct Globals {
    target: u128,
    tool: Tool,
    heap: &'static Heap,
    units: Arc<BTreeMap<Key, Unit, Shared>, Shared>,
}

#[derive(Clone)]
struct Unit {
    identity: GlobalShardKey,
    toolchain: bool,
    mounted: Option<Arc<Mounted, Shared>>,
}

impl Unit {
    fn root(&self, alloc: Shared) -> String<Shared> {
        use core::fmt::Write as _;
        let mut name = String::new_in(alloc);
        write!(name, "global-heads.{:x}", self.identity.store_id()).expect("writing a string");
        name
    }

    fn generation(&self, bytes: &[u8]) -> Key {
        let mut identity = self.identity;
        identity.source_content_hash = Hasher::new("blaze closed dependency exports")
            .id(&identity.source_content_hash).update(bytes).finish();
        Key(identity.store_id())
    }
}

// Snapshot::get probes the snapshot's segments. Keep the successful projection
// with its owner so looking up a row never needs to probe those segments again.
#[expect(unsafe_code, reason = "the snapshot pins its immutable mapped bytes for the lifetime of Stored")]
mod pinned {
    use super::{Arc, CliError, Key, PlaceError, Shared, Snapshot};

    pub(super) struct Stored {
        _owner: Arc<Snapshot<Shared>, Shared>,
        bytes: *const [u8],
    }

    impl Stored {
        pub(super) fn open(owner: Arc<Snapshot<Shared>, Shared>, key: Key) -> Result<Self, CliError> {
            let bytes = owner.get(&blaze_cas::Key(key.0)).map_err(PlaceError::Snapshot)?
                .ok_or_else(|| CliError::Text { what: "a global dependency root names a missing shard" })?;
            let bytes = core::ptr::from_ref(bytes);
            Ok(Self { _owner: owner, bytes })
        }

        pub(super) fn bytes(&self) -> &[u8] {
            // SAFETY: only open constructs Stored. Snapshot::get lends immutable
            // mapped or arena bytes until the snapshot drops. Moving the Arc cannot
            // move its target, and this borrow keeps that Arc alive.
            unsafe { &*self.bytes }
        }
    }

    // SAFETY: Snapshot<Shared> is Send + Sync and the projection only lends
    // shared byte slices. Neither the owner nor the pointer can be replaced.
    unsafe impl Send for Stored where Arc<Snapshot<Shared>, Shared>: Send + Sync {}
    // SAFETY: concurrent readers borrow the same immutable snapshot bytes.
    unsafe impl Sync for Stored where Arc<Snapshot<Shared>, Shared>: Send + Sync {}
}

enum Backing {
    Stored(pinned::Stored),
    Fresh(SealedShardBuf<Shared>),
}

struct Mounted {
    key: Key,
    backing: Backing,
    // Offsets, not references into our own fields. Cloning a worker view only shares the
    // immutable mapping and the already validated dense ranges.
    rows: Vec<(Key, core::ops::Range<usize>), Shared>,
}

impl Mounted {
    fn bytes(&self) -> &[u8] {
        match &self.backing {
            Backing::Stored(stored) => stored.bytes(),
            Backing::Fresh(buf) => buf.as_bytes(),
        }
    }

    fn get(&self, key: Key) -> Option<&[u8]> {
        let at = self.rows.binary_search_by_key(&item_key_from_content_id(key.0), |(record, _)| item_key_from_content_id(record.0)).ok()?;
        let (record, range) = &self.rows[at];
        (*record == key).then(|| &self.bytes()[range.clone()])
    }

    fn open(
        key: Key, backing: Backing, names: Key, tool: Tool, unit: &Unit, alloc: Shared,
    ) -> Result<Arc<Self, Shared>, CliError> {
        let view = match &backing {
            Backing::Stored(stored) => {
                let bytes = stored.bytes();
                if unit.generation(bytes) != key {
                    return Err(CliError::Text { what: "the global shard does not match its closed dependency generation" });
                }
                SealedShardView::from_bytes(bytes)
                    .map_err(|_| CliError::Text { what: "invalid sealed dependency shard" })?
            }
            Backing::Fresh(buf) => buf.view(),
        };
        let mut mounts = ShardMountSet::new_in(alloc);
        let mount = mounts.mount(key.0, view)
            .map_err(|_| CliError::Text { what: "could not mount a sealed dependency shard" })?;
        let mut rows = Vec::new_in(alloc);
        for index in 0..u32::MAX {
            let Some(item) = mounts.item(MountedItemRef { mount, local: LocalShardId(index) }) else { break };
            let Some(raw) = item.payload.strip_prefix(&names.0.0[..]) else {
                return Err(CliError::Text { what: "a mounted head belongs to a different names record" });
            };
            let head = FrozenHead::read(raw)
                .map_err(|_| CliError::Text { what: "a mounted dependency head is malformed" })?;
            let record = dependency_key(names, head.want(), tool);
            if item.key != item_key_from_content_id(record.0) || item.content_hash != payload_hash(item.payload) {
                return Err(CliError::Text { what: "a mounted dependency head has the wrong key or digest" });
            }
            let start = item.payload.as_ptr() as usize - view.as_bytes().as_ptr() as usize;
            rows.push((record, start..start + item.payload.len()));
        }
        drop(mounts);
        Ok(Arc::new_in(Self { key, backing, rows }, alloc))
    }
}

fn payload_hash(bytes: &[u8]) -> u128 {
    ContentId::of("blaze frozen dependency payload", bytes).fingerprint().0
}

impl Globals {
    pub(crate) fn new(target: &str, tool: Tool, heap: &'static Heap) -> Self {
        Self { target: target_triple_hash(target), tool, heap, units: Arc::new_in(BTreeMap::new_in(heap.shared()), heap.shared()) }
    }

    pub(crate) fn probe<D: Driver, S: Sharing>(
        &mut self, cx: &Cx, store: &mut CommandStore<'_, '_, D, S>, crates: &[CrateAt],
    ) -> Result<(), CliError> {
        let _span = cx.span("engine: mount closed dependency shards");
        self.probe_with(crates, |name| store.named(name), |alloc| store.lazy_snapshot_in(alloc))
    }

    pub(crate) fn probe_lent(&mut self, lent: &CommandLent, crates: &[CrateAt]) -> Result<(), CliError> {
        self.probe_with(
            crates,
            |name| Ok(lent.get_root(name).map_err(PlaceError::Lent)?.map(|held| held.bytes)),
            |alloc| Ok(lent.open_lazy_snapshot_in(alloc).map_err(PlaceError::Snapshot)?),
        )
    }

    #[cfg(test)]
    pub(crate) fn probe_empty(&mut self, crates: &[CrateAt]) {
        self.probe_with(crates, |_| Ok(None), |_| unreachable!("no named roots")).expect("empty roots");
    }

    fn probe_with<'m>(
        &mut self, crates: &[CrateAt],
        named: impl Fn(&str) -> Result<Option<&'m [u8]>, CliError>,
        open: impl Fn(Shared) -> Result<Snapshot<Shared>, CliError>,
    ) -> Result<(), CliError> {
        let alloc = self.heap.shared();
        let mut snapshot = None;
        for krate in crates.iter().filter(|one| one.closed) {
            let Some(names) = krate.names_at else { continue };
            if self.units.contains_key(&names) {
                continue;
            }
            // CrateAt::closed excludes checkout inputs transitively. The unit key covers
            // the pack/lock, feature selection, cfg and dependency keys. The Signature
            // producer is exactly the one used by dependency_key.
            let mut unit = Unit {
                identity: GlobalShardKey {
                    source_content_hash: names.0,
                    target_triple_hash: self.target,
                    cfg_hash: krate.key.0.fingerprint().0,
                    semantic_producer_id: self.tool.0.fingerprint().0,
                },
                toolchain: krate.toolchain,
                mounted: None,
            };
            if let Some(bytes) = named(&unit.root(alloc))? {
                let key = Key(ContentId(bytes.try_into()
                    .map_err(|_| CliError::Text { what: "a global dependency root must name exactly one sealed shard" })?));
                if snapshot.is_none() {
                    snapshot = Some(Arc::new_in(open(alloc)?, alloc));
                }
                let owner = snapshot.as_ref().expect("installed above").share();
                let backing = Backing::Stored(pinned::Stored::open(owner, key)?);
                unit.mounted = Some(Mounted::open(key, backing, names, self.tool, &unit, alloc)?);
            }
            Arc::make_mut(&mut self.units).insert(names, unit);
        }
        Ok(())
    }

    pub(crate) fn get(&self, names: Key, key: Key) -> Option<&[u8]> {
        self.units.get(&names)?.mounted.as_ref()?.get(key)
    }

    /// Merge new demands with the previous generation. Identical repeated publications
    /// (e.g. successive waves using one HeadsOnce) do not reseal a crate.
    pub(crate) fn seal(&mut self, pending: &[(Key, Key, &[u8])]) -> Result<(), CliError> {
        let alloc = self.heap.shared();
        let scratch = self.heap.alloc();
        let mut batches = BTreeMap::new_in(scratch);
        for &(key, names, raw) in pending {
            if let Some(old) = self.get(names, key) {
                if &old[32..] != raw {
                    return Err(CliError::Text { what: "two dependency heads with the same key have unequal bytes" });
                }
                continue;
            }
            let mut payload = Vec::with_capacity_in(32 + raw.len(), scratch);
            payload.extend_from_slice(&names.0.0);
            payload.extend_from_slice(raw);
            batches.entry(names).or_insert_with(|| Vec::new_in(scratch)).push((key, payload));
        }
        for (names, batch) in batches {
            let unit = Arc::make_mut(&mut self.units).get_mut(&names)
                .ok_or_else(|| CliError::Text { what: "a dependency head was frozen before probing its closed crate" })?;
            let mut items = Vec::new_in(scratch);
            if let Some(previous) = &unit.mounted {
                let bytes = previous.bytes();
                for (key, range) in previous.rows.iter() {
                    let payload = &bytes[range.clone()];
                    items.push(ShardItem { key: item_key_from_content_id(key.0), content_hash: payload_hash(payload), payload });
                }
            }
            for (key, payload) in batch.iter() {
                items.push(ShardItem { key: item_key_from_content_id(key.0), content_hash: payload_hash(payload), payload });
            }
            items.sort_unstable_by_key(|item| item.key);
            let buf = SealedShardBuf::new_in(&items, &[], alloc)
                .map_err(|_| CliError::Text { what: "could not seal the closed dependency's head shard" })?;
            drop(items);
            let key = unit.generation(buf.as_bytes());
            let mounted = Mounted::open(key, Backing::Fresh(buf), names, self.tool, unit, alloc)?;
            // The wire directory holds only fingerprints. Check each newly supplied
            // full key against the identity reconstructed from the frozen payload.
            if batch.iter().any(|(record, _)| mounted.get(*record).is_none()) {
                return Err(CliError::Text { what: "a sealed dependency head has the wrong full record key" });
            }
            unit.mounted = Some(mounted);
        }
        Ok(())
    }

    /// A generation key can list many dependency heads. Count its rows without
    /// reading the payloads again or charging them as worker lookups.
    pub(crate) fn listed(&self) -> usize {
        self.units.values().filter_map(|unit| unit.mounted.as_ref()).map(|mounted| mounted.rows.len()).sum()
    }

    pub(crate) fn keys(&self) -> impl Iterator<Item = Key> + '_ {
        self.units.values().filter_map(|unit| unit.mounted.as_ref().map(|mounted| mounted.key))
    }

    pub(crate) fn commit<D: Driver, S: Sharing>(
        &self, cx: &Cx, store: &mut CommandStore<'_, '_, D, S>,
    ) -> Result<u32, CliError> {
        let mut count = 0u32;
        for unit in self.units.values() {
            let Some(mounted) = &unit.mounted else { continue };
            if let Backing::Fresh(buf) = &mounted.backing {
                store.put_local(cx, mounted.key, buf.as_bytes())?;
                count = count.saturating_add(1);
            }
            if unit.toolchain {
                store.keep_with_toolchain(mounted.key)?;
            }
        }
        for unit in self.units.values() {
            let Some(mounted) = &unit.mounted else { continue };
            let root = unit.root(self.heap.shared());
            if matches!(&mounted.backing, Backing::Fresh(_)) {
                store.pin(&root, &[mounted.key])?;
            } else if !store.renew_one(&root)? {
                return Err(CliError::Text { what: "a mounted dependency root expired before the answer commit" });
            }
        }
        Ok(count)
    }
}
