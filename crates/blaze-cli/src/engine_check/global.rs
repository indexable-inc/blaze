//! Closed dependency heads. The set of heads demanded from a crate is not an input to
//! its unit key. A shared directory selects an immutable, content-bound generation for each unit, so
//! two workspaces asking for different subsets can never put unequal bytes at one key.
//! A reader retains its generation even if another command extends the unit meanwhile.

use blaze_build::compiled_world::{
    CrateApiSummary, CrateShardSplit, DependencyHeads, DependencyHeadsError, GlobalShardKey,
    LocalShardId, MountId, MountedItemRef,
    SealedShardBuf, SealedShardView, ShardError, ShardItem, ShardMountSet, ShardVisibility,
    PrivShardView, VisibleShardItem, item_key_from_content_id,
};
use blaze_cas::plain::{ExtentFamily, ExtentLend, ExtentSpec, Lent, Namespace, Snapshot};
use blaze_core::Driver;
use blaze_drive::{Key, Tool};
use blaze_ids::extent::{ExtentRef, STORE_EXTENT_ALIGNMENT};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::front2::tables::head::{FrozenHead, WANT_BYTES, want_bytes};
use blaze_own::{Arc, BTreeMap, Bump, Heap, Share, SharedAlloc};
use blaze_run::guarded::GuardedVec;
use blaze_scope::public_api::PublicApiSlice;
use bstd::Cx;
use bstd::mem::Frame;
use core::alloc::Allocator;
use std::alloc::Global;

use crate::CliError;
use crate::engine_seeds::{CrateAt, dependency_key};
use crate::store::{CommandLent, CommandStore, PlaceError, Sharing, Store as _, StoreAlloc};

type Shared = SharedAlloc<'static>;

pub(crate) const GLOBAL_SHARDS_DIR_ROOT: &str = "global-shards.dir.v1";
// CAS roots sort and deduplicate keys. Keep the directory pointer a singleton and
// its opaque children in a companion GC pin. Readers never resolve the GC pin.
// CAS fate_head groups dot-suffix roots for both expiry and budget eviction.
const SHARD_DATA: &str = "global-shards.dir.v1.data";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct GlobalShardSeed {
    pub(crate) source_content_hash: ContentId,
    pub(crate) target_triple_hash: ContentId,
    pub(crate) cfg_hash: ContentId,
    pub(crate) features_hash: ContentId,
    pub(crate) semantic_producer_id: ContentId,
}

impl GlobalShardSeed {
    fn closed(krate: &CrateAt, names: Key, target: ContentId, tool: Tool) -> Self {
        Self::from_inputs(krate.key.0, names, target, tool)
    }

    pub(crate) fn from_inputs(key: ContentId, names: Key, target: ContentId, tool: Tool) -> Self {
        // CrateAt exposes cfg and features only through the combined unit key.
        // Bind that whole key, the Names generation and the full producer before
        // projecting any field into the narrower GlobalShardKey ABI.
        Self {
            source_content_hash: Hasher::new("blaze closed shard inputs 1")
                .id(&key).id(&names.0).finish(),
            target_triple_hash: target,
            cfg_hash: key,
            features_hash: ContentId::of("blaze closed feature selection 1", &key.0),
            semantic_producer_id: tool.0,
        }
    }

    pub(crate) fn into_key(self) -> GlobalShardKey {
        let selection = Hasher::new("blaze global shard cfg and features 1")
            .id(&self.cfg_hash).id(&self.features_hash).finish();
        GlobalShardKey {
            source_content_hash: Hasher::new("blaze closed shard identity 1")
                .id(&self.source_content_hash).id(&self.target_triple_hash)
                .id(&selection).id(&self.semantic_producer_id).finish(),
            target_triple_hash: self.target_triple_hash.fingerprint().0,
            cfg_hash: selection.fingerprint().0,
            semantic_producer_id: self.semantic_producer_id.fingerprint().0,
        }
    }
}

fn generation(identity: ContentId, bytes: &[u8]) -> Key {
    Key(Hasher::new("blaze closed dependency generation 1").id(&identity).update(bytes).finish())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ShardSlot {
    Record(Key),
    Extent(Key),
}

impl ShardSlot {
    fn key(self) -> Key {
        match self {
            Self::Record(key) | Self::Extent(key) => key,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    identity: ContentId,
    slot: ShardSlot,
    generation: Key,
    toolchain: bool,
}

type Directory = std::vec::Vec<Entry>;
const MAGIC: &[u8; 6] = b"BZGD01";
const ROW: usize = 98;

pub(crate) fn is_directory(bytes: &[u8]) -> bool {
    bytes.starts_with(MAGIC)
}

fn encode(entries: &[Entry]) -> Result<std::vec::Vec<u8>, &'static str> {
    let mut out = std::vec::Vec::new();
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&u32::try_from(entries.len()).map_err(|_| "too many global shards")?.to_le_bytes());
    for entry in entries {
        out.extend_from_slice(&entry.identity.0);
        out.push(match entry.slot { ShardSlot::Record(_) => 0, ShardSlot::Extent(_) => 1 });
        out.extend_from_slice(&entry.slot.key().0.0);
        out.extend_from_slice(&entry.generation.0.0);
        out.push(u8::from(entry.toolchain));
    }
    Ok(out)
}

fn decode(bytes: &[u8]) -> Result<Directory, &'static str> {
    if bytes.len() < 12 {
        return Err("short global shard directory");
    }
    let (header, body) = bytes.split_at(12);
    if !is_directory(header) || header[6..8] != 1u16.to_le_bytes() {
        return Err("unknown global shard directory format");
    }
    let count = u32::from_le_bytes(header[8..].try_into().map_err(|_| "invalid global shard count")?);
    let rows = body.chunks_exact(ROW);
    if !rows.remainder().is_empty() || u32::try_from(rows.len()) != Ok(count) {
        return Err("wrong global shard directory length");
    }
    let mut entries = Directory::new();
    entries.try_reserve_exact(rows.len()).map_err(|_| "cannot allocate global shard directory")?;
    for row in rows {
        let identity = ContentId(row[..32].try_into().map_err(|_| "invalid global shard identity")?);
        if matches!(entries.last(), Some(last) if last.identity >= identity) {
            return Err("unordered or duplicate global shard identity");
        }
        let key = pointer(&row[33..65])?;
        let generation = pointer(&row[65..97])?;
        let slot = match row[32] {
            0 if key == generation => ShardSlot::Record(key),
            1 => ShardSlot::Extent(key),
            _ => return Err("invalid global shard slot or record generation"),
        };
        let toolchain = match row[97] {
            0 => false,
            1 => true,
            _ => return Err("invalid global shard toolchain flag"),
        };
        entries.push(Entry { identity, slot, generation, toolchain });
    }
    Ok(entries)
}

fn merge(entries: &mut Directory, updates: impl IntoIterator<Item = Entry>) {
    let mut by_id = std::collections::BTreeMap::new();
    for entry in entries.drain(..).chain(updates) {
        by_id.insert(entry.identity, entry);
    }
    entries.extend(by_id.into_values());
}

fn directory_key(bytes: &[u8]) -> Key {
    Key(ContentId::of("blaze global shard directory 1", bytes))
}

fn pointer(root: &[u8]) -> Result<Key, &'static str> {
    Ok(Key(ContentId(root.try_into().map_err(|_| "expected exactly one global directory key")?)))
}

fn checked_directory(key: Key, bytes: &[u8]) -> Result<Directory, &'static str> {
    if directory_key(bytes) != key {
        return Err("global shard directory digest mismatch");
    }
    decode(bytes)
}

fn invalid(what: &'static str) -> CliError {
    CliError::Text { what }
}

/// The portable shard interface returns static diagnostics shared with the
/// sysroot transport. Count the underlying failure at the translation site.
#[track_caller]
fn shard_refusal<#[blaze::linear] E: core::fmt::Display>(error: E, what: &'static str) -> &'static str {
    bstd::error::ignored(error, super::Ignore::ShardRefusal);
    what
}

fn schema(family: ExtentFamily) -> ContentId {
    ContentId::of("blaze closed shard extent schema 1", &[family.tag()])
}

pub(crate) fn is_shard_extent(spec: ExtentSpec) -> bool {
    matches!(spec.family, ExtentFamily::PrivShard | ExtentFamily::ApiShard) && spec.schema == schema(spec.family)
}

fn shard_spec(family: ExtentFamily, logical: ContentId, bytes: &[u8]) -> ExtentSpec {
    ExtentSpec {
        family, logical, schema: schema(family),
        extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, bytes),
    }
}

fn api_shard_extent_spec(summary: CrateApiSummary, bytes: &[u8]) -> ExtentSpec {
    shard_spec(ExtentFamily::ApiShard, summary.api_digest, bytes)
}

fn sealed_shard_extent_spec(identity: ContentId, bytes: &[u8]) -> ExtentSpec {
    shard_spec(ExtentFamily::PrivShard, identity, bytes)
}

fn verify_extent(
    extent: &ExtentLend<'_>, family: ExtentFamily, logical: ContentId, key: Key,
) -> Result<(), &'static str> {
    if extent.spec.family != family || !is_shard_extent(extent.spec) || extent.spec.logical != logical
        || extent.spec.key().map_err(|error| shard_refusal(error, "invalid shard extent spec"))?.0 != key.0
        || extent.file_offset % STORE_EXTENT_ALIGNMENT != 0 || !extent.verify_bytes()
    {
        return Err("global shard extent contract or digest mismatch");
    }
    Ok(())
}

fn admit_api_shard_extent<D: Driver>(
    store: &Lent<D, StoreAlloc>, summary: CrateApiSummary, bytes: &[u8],
) -> Result<Key, &'static str> {
    let spec = api_shard_extent_spec(summary, bytes);
    let key = spec.key().map_err(|error| shard_refusal(error, "invalid API shard extent spec"))?;
    let extent = match store.get_extent(key).map_err(|error| shard_refusal(error, "cannot read installed API extent"))? {
        Some(extent) => extent,
        None => {
            let admitted = store.admit_extent(Namespace::LOCAL, spec, bytes).map_err(|error| shard_refusal(error, "cannot admit API shard extent"))?;
            if admitted.key() != key {
                return Err("admitted API shard has the wrong extent key");
            }
            store.get_extent(key).map_err(|error| shard_refusal(error, "cannot read admitted API extent"))?
                .ok_or("missing admitted API extent")?
        }
    };
    mount_upstream_api_from_extent(summary, &extent, &mut ShardMountSet::new_in(Global))
        .map_err(|error| shard_refusal(error, "cannot mount admitted API extent"))?;
    Ok(Key(key.0))
}

pub(crate) fn mount_upstream_api_from_extent<'a>(
    summary: CrateApiSummary, extent: &ExtentLend<'a>, mounts: &mut ShardMountSet<'a, impl Allocator + Copy>,
) -> Result<MountId, CliError> {
    let key = extent.spec.key().map_err(|error| invalid(shard_refusal(error, "invalid API extent spec")))?;
    verify_extent(extent, ExtentFamily::ApiShard, summary.api_digest, Key(key.0)).map_err(invalid)?;
    mounts.mount_upstream_api(&summary, |digest| (digest == summary.api_digest).then_some(extent.bytes))
        .map_err(|_| invalid("invalid API extent frame or summary digest"))
}

fn exports_row() -> ContentId {
    ContentId::of("blaze Names shard row 1", b"public BZCS")
}

fn generation_row() -> ContentId {
    ContentId::of("blaze Names shard row 1", b"private generation")
}

fn public_exports(bytes: &[u8]) -> Result<PublicApiSlice<'_>, &'static str> {
    let api = PublicApiSlice::read(bytes)
        .map_err(|_| "invalid public BZCS in a Names API shard")?;
    if blaze_scope::crate_scope::is_error_record(bytes) {
        return Err("a failed Names record cannot supply an API shard");
    }
    Ok(api)
}

/// Only the private row depends on the generation key covering the full Names head and payload.
pub(crate) fn split_names_api(
    exports: &[u8], generation: Key, bump: Bump<'_>,
) -> Result<CrateShardSplit<Global>, &'static str> {
    let api = public_exports(blaze_scope::resolve::aligned_ref(exports, bump))?;
    let rows = [
        VisibleShardItem {
            visibility: ShardVisibility::PublicApi,
            item: ShardItem {
                key: item_key_from_content_id(exports_row()),
                content_hash: api.api_digest().fingerprint().0,
                payload: api.as_bytes(),
            },
        },
        VisibleShardItem {
            visibility: ShardVisibility::PrivateImpl,
            item: ShardItem {
                key: item_key_from_content_id(generation_row()),
                content_hash: generation.0.fingerprint().0,
                payload: &generation.0.0,
            },
        },
    ];
    let split = CrateShardSplit::build_in(&rows, &[], Global)
        .map_err(|_| "could not seal the Names API and implementation shards")?;
    if split.summary.api_digest == split.summary.priv_digest {
        return Err("the Names API and implementation shards have the same digest");
    }
    Ok(split)
}

pub(crate) struct MountedUpstreamApi<'f> {
    pub(crate) summary: CrateApiSummary,
    pub(crate) exports: &'f [u8],
}

pub(crate) fn mount_upstream_api<'a, 'f>(
    summary: CrateApiSummary, fetch: impl FnOnce(ContentId) -> Option<&'a [u8]>, frame: &'f Frame,
) -> Result<MountedUpstreamApi<'f>, CliError> {
    if summary.api_item_count != 1 || summary.priv_item_count != 1 {
        return Err(CliError::Text { what: "expected one public and one private row in the Names shard summary" });
    }
    let mut mounts = ShardMountSet::new_in(Global);
    let mount = mounts.mount_upstream_api(&summary, fetch).map_err(|error| CliError::Text {
        what: match error {
            ShardError::MissingShard(_) => "the Names summary references a missing API shard",
            ShardError::AliasedDigests => "the Names summary aliases its API and implementation shards",
            ShardError::DigestMismatch { .. } => "the upstream API shard digest differs from its Names summary",
            ShardError::Frame(_) | ShardError::Magic | ShardError::Version(_)
            | ShardError::InvalidPartition { .. } | ShardError::WrongShard(_) | ShardError::Overflow
            | ShardError::HeaderBounds | ShardError::PayloadBounds | ShardError::UnsortedKeys
            | ShardError::UnsortedImports | ShardError::DuplicateImport | ShardError::Checksum
            | ShardError::ApiCountMismatch { .. } | ShardError::DuplicateItem(_) | ShardError::MissingItem(_)
            | ShardError::MissingUpsert(_) | ShardError::InvalidDelta | ShardError::DuplicateShard(_)
            | ShardError::TooManyMounts => "invalid upstream Names API shard frame",
        },
    })?;
    let item = mounts.item(MountedItemRef { mount, local: LocalShardId(0) })
        .ok_or_else(|| CliError::Text { what: "missing BZCS row in the upstream Names API shard" })?;
    // The fetched image can be transient and its row offset need not be 16-aligned.
    let api = public_exports(blaze_scope::resolve::aligned(item.payload, Bump::of(frame)))
        .map_err(|what| CliError::Text { what })?;
    if item.key != item_key_from_content_id(exports_row()) || item.content_hash != api.api_digest().fingerprint().0 {
        return Err(CliError::Text { what: "wrong BZCS row key or public digest in the upstream Names API shard" });
    }
    Ok(MountedUpstreamApi { summary, exports: api.as_bytes() })
}

#[derive(Clone)]
pub(crate) struct Globals {
    target: ContentId,
    tool: Tool,
    heap: &'static Heap,
    triple: std::sync::Arc<str>,
    std_cache: Option<std::sync::Arc<StdCache>>,
    units: Arc<BTreeMap<Key, Unit, Shared>, Shared>,
}

struct StdCache {
    paths: crate::sysroot_stream::StdPaths,
    image: Option<crate::sysroot_stream::StdImage>,
}

#[derive(Clone)]
struct Unit {
    identity: GlobalShardKey,
    toolchain: bool,
    // A local reseal can still include rows from a signed download.
    expires: Option<u64>,
    mounted: Option<Arc<Mounted, Shared>>,
}

// The standing and live probes share this boundary. Arguments after "--"
// belong to the user's program, which may have its own offline policy.
fn shards_offline(env: Option<&std::ffi::OsStr>, args: impl Iterator<Item = std::ffi::OsString>) -> bool {
    env.map_or(false, |raw| {
        let raw = raw.to_string_lossy();
        let value = raw.trim();
        value == "1" || value.eq_ignore_ascii_case("true") || value.eq_ignore_ascii_case("yes")
    }) || args.take_while(|arg| arg.as_os_str() != "--").any(|arg| arg == "--offline")
}

#[cfg(test)]
#[test]
fn offline_shard_policy_stops_at_program_arguments() {
    let offline = |env: Option<&str>, args: &[&str]| {
        shards_offline(env.map(std::ffi::OsStr::new), args.iter().copied().map(std::ffi::OsString::from))
    };
    assert!(offline(None, &["check", "--offline"]));
    assert!(offline(Some("0"), &["run", "--offline", "--", "arg"]));
    assert!(!offline(Some("false"), &["run", "--", "--offline"]));
    assert!(offline(Some(" YES "), &["run", "--", "--offline"]));
}

fn check_expiry(expires: Option<u64>) -> Result<(), CliError> {
    let Some(deadline) = expires else { return Ok(()) };
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .map_err(|_| invalid("invalid clock for signed dependency shard"))?;
    if now.as_secs() >= deadline {
        return Err(invalid("signed dependency shard expired before mounting or publication"));
    }
    Ok(())
}

// Snapshot::get probes the snapshot's segments. Keep the successful projection
// with its owner so looking up a row never needs to probe those segments again.
#[expect(unsafe_code, reason = "the snapshot pins its immutable mapped bytes for the lifetime of Stored")]
mod pinned {
    use super::{Arc, CliError, Entry, ExtentFamily, Key, PlaceError, ShardSlot, Share, Shared, Snapshot, invalid, verify_extent};

    enum Projection {
        Extent(*const [u8]),
        Record(Key),
    }

    pub(super) struct Stored {
        _owner: Arc<Snapshot<Shared>, Shared>,
        bytes: *const [u8],
    }

    pub(super) fn open(
        mut snap: Snapshot<Shared>, hits: &[Entry], alloc: Shared,
    ) -> Result<std::vec::Vec<Stored>, CliError> {
        let mut projections = std::vec::Vec::with_capacity(hits.len());
        for entry in hits {
            let projection = match entry.slot {
                ShardSlot::Extent(key) => {
                    let extent = snap.get_extent(blaze_cas::Key(key.0))
                        .map_err(|error| invalid(super::shard_refusal(error, "cannot read global shard extent")))?
                        .ok_or_else(|| invalid("missing global shard extent"))?;
                    verify_extent(&extent, ExtentFamily::PrivShard, entry.identity, key).map_err(invalid)?;
                    Projection::Extent(core::ptr::from_ref(extent.bytes))
                }
                ShardSlot::Record(key) => Projection::Record(key),
            };
            projections.push(projection);
        }
        let owner = Arc::new_in(snap, alloc);
        projections.into_iter().map(|projection| {
            let bytes: *const [u8] = match projection {
                Projection::Extent(bytes) => bytes,
                Projection::Record(key) => owner.get(&blaze_cas::Key(key.0)).map_err(PlaceError::Snapshot)?
                    .ok_or_else(|| invalid("missing global shard record"))?,
            };
            Ok(Stored { _owner: owner.share(), bytes })
        }).collect()
    }

    impl Stored {
        pub(super) fn bytes(&self) -> &[u8] {
            // SAFETY: open alone constructs Stored. Both get_extent paths use
            // Listed::lend_extent, slicing Mapping::bytes from a mapped segment
            // or its initialized lazy OnceLock. Mapping owns Arc<Held>: moving
            // Snapshot moves handles only. Both Held::File's mmap and
            // Held::Copied's aligned heap allocation live outside Snapshot.
            // Later &mut Snapshot borrows can update location metadata but
            // never retag, mutate or replace either allocation behind the Arc.
            // Record projections come from get after the snapshot is shared and
            // may also reference its pinned arena. Each pointer preserves the
            // original slice length and provenance, is paired with that very
            // snapshot, and is reborrowed only while its owning Arc lives.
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
    Mapped(blaze_core::Mapping, core::ops::Range<usize>, ExtentSpec),
    #[cfg(feature = "fetch")]
    Download(std::sync::Arc<[u8]>, core::ops::Range<usize>, ExtentSpec),
    Fresh(SealedShardBuf<Shared>, ExtentSpec),
}

impl Backing {
    fn bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Stored(stored) => Some(stored.bytes()),
            Self::Fresh(buf, _) => Some(buf.as_bytes()),
            Self::Mapped(mapping, range, _) => mapping.bytes().get(range.clone()),
            #[cfg(feature = "fetch")]
            Self::Download(object, range, _) => object.get(range.clone()),
        }
    }

    fn admission(&self) -> Option<ExtentSpec> {
        match self {
            Self::Stored(_) => None,
            Self::Fresh(_, spec) | Self::Mapped(_, _, spec) => Some(*spec),
            #[cfg(feature = "fetch")]
            Self::Download(_, _, spec) => Some(*spec),
        }
    }
}

struct Mounted {
    // Answer and GC pins use the physical address. The portable generation
    // authenticates the inner sealed image independently of CAS placement.
    key: Key,
    generation: Key,
    backing: Backing,
    // Offsets, not references into our own fields. Cloning a worker view only shares the
    // immutable mapping and the already validated dense ranges.
    rows: std::vec::Vec<(Key, core::ops::Range<usize>), Shared>,
}

impl Mounted {
    fn bytes(&self) -> Result<&[u8], CliError> {
        self.backing.bytes().ok_or_else(|| invalid("invalid mounted dependency shard range"))
    }

    fn get(&self, key: Key) -> Option<&[u8]> {
        let Ok(at) = self.rows.binary_search_by_key(&item_key_from_content_id(key.0), |(record, _)| item_key_from_content_id(record.0)) else {
            return None;
        };
        let (record, range) = self.rows.get(at)?;
        if *record != key {
            return None;
        }
        // Both ranges were checked in open against this immutable backing.
        self.backing.bytes()?.get(range.clone())
    }

    fn open(
        key: Key, physical: Key, backing: Backing, names: Key, tool: Tool, unit: &Unit, alloc: Shared,
    ) -> Result<Arc<Self, Shared>, CliError> {
        let bytes = backing.bytes().ok_or_else(|| invalid("invalid dependency shard range"))?;
        if !matches!(&backing, Backing::Fresh(..)) && generation(unit.identity.store_id(), bytes) != key {
            return Err(invalid("the global shard does not match its closed dependency generation"));
        }
        let mut rows = std::vec::Vec::new_in(alloc);
        check_heads(bytes, Some((names, tool)), Some(&mut rows)).map_err(invalid)?;
        Ok(Arc::new_in(Self { key: physical, generation: key, backing, rows }, alloc))
    }
}

// The portable sysroot directory has no request-specific producer. Even there,
// validate the full frame, canonical wants, one Names key and every payload
// before publication. With a request, also bind each row to its record key.
fn check_heads<'a>(
    bytes: &'a [u8], expected: Option<(Key, Tool)>,
    mut index: Option<&mut std::vec::Vec<(Key, core::ops::Range<usize>), Shared>>,
) -> Result<SealedShardView<'a, DependencyHeads>, &'static str> {
    SealedShardView::from_bytes_with(bytes, |row| {
        let raw = row.head();
        let head = FrozenHead::read(raw).map_err(|_| "invalid frozen dependency head")?;
        if raw.get(8..8 + WANT_BYTES) != Some(want_bytes(head.want()).as_slice()) {
            return Err("noncanonical frozen dependency head");
        }
        if let Some((requested, tool)) = expected {
            let record = dependency_key(requested, head.want(), tool);
            if row.names_key() != requested.0.0 || row.key() != item_key_from_content_id(record.0) {
                return Err("a dependency head belongs to a different Names record or producer");
            }
            if let Some(rows) = index.as_mut() {
                rows.try_reserve(1).map_err(|_| "cannot index dependency shard")?;
                rows.push((record, row.payload_range()));
            }
        }
        Ok(())
    }).map_err(|error| head_error(error, |source| source))
}

fn head_error<E>(error: DependencyHeadsError<E>, decode: impl FnOnce(E) -> &'static str) -> &'static str {
    match error {
        DependencyHeadsError::Shard(error) => shard_refusal(error, "invalid sealed dependency shard"),
        DependencyHeadsError::Empty => "empty dependency shard",
        DependencyHeadsError::Imports => "unexpected imports in closed dependency shard",
        DependencyHeadsError::Truncated(_) => "short dependency shard row",
        DependencyHeadsError::Magic(_) => "wrong frozen dependency head magic",
        DependencyHeadsError::Digest(_) => "wrong frozen dependency payload digest",
        DependencyHeadsError::Names(_) => "inconsistent Names key in dependency shard",
        DependencyHeadsError::Decode { source, .. } => decode(source),
    }
}

#[cfg(feature = "fetch")]
pub(crate) fn verify_heads(
    identity: ContentId, names: Key, tool: Tool, bytes: &[u8],
) -> Result<ContentId, &'static str> {
    check_heads(bytes, Some((names, tool)), None)?;
    Ok(generation(identity, bytes).0)
}

fn payload_hash(bytes: &[u8]) -> u128 {
    ContentId::of("blaze frozen dependency payload", bytes).fingerprint().0
}

pub(crate) fn is_head_shard(bytes: &[u8]) -> Result<bool, &'static str> {
    SealedShardView::classify_dependency_heads(bytes)
        .map(|candidate| candidate.is_some())
        .map_err(|error| head_error(error, |never| match never {}))
}

impl Globals {
    pub(crate) fn new(target: &str, tool: Tool, heap: &'static Heap) -> Self {
        Self {
            target: ContentId::of("blaze target triple 1", target.as_bytes()), tool, heap,
            triple: target.into(), std_cache: None,
            units: Arc::new_in(BTreeMap::new_in(heap.shared()), heap.shared()),
        }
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
            |name| directory_root(lent, name).map_err(invalid),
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
        open: impl FnOnce(Shared) -> Result<Snapshot<Shared>, CliError>,
    ) -> Result<(), CliError> {
        let alloc = self.heap.shared();
        let mut pending = BTreeMap::new_in(alloc);
        for krate in crates.iter().filter(|one| one.closed) {
            if krate.member {
                return Err(invalid("a workspace member cannot supply a closed global shard"));
            }
            let Some(names) = krate.names_at else { continue };
            let identity = GlobalShardSeed::closed(krate, names, self.target, self.tool).into_key();
            if let Some(old) = self.units.get(&names).or_else(|| pending.get(&names)) {
                if old.identity != identity || old.toolchain != krate.toolchain {
                    return Err(invalid("conflicting closed units for one Names generation"));
                }
                continue;
            }
            pending.insert(names, Unit { identity, toolchain: krate.toolchain, expires: None, mounted: None });
        }
        if pending.is_empty() {
            return Ok(());
        }
        if let Some(root) = named(GLOBAL_SHARDS_DIR_ROOT)? {
            let key = pointer(root).map_err(invalid)?;
            let snap = open(alloc)?;
            let bytes = snap.get(&blaze_cas::Key(key.0)).map_err(PlaceError::Snapshot)?
                .ok_or_else(|| invalid("missing global shard directory"))?;
            let directory = checked_directory(key, bytes).map_err(invalid)?;
            let mut hits = std::vec::Vec::new();
            let mut matched = std::vec::Vec::new();
            for (names, unit) in pending.iter() {
                let id = unit.identity.store_id();
                if let Ok(at) = directory.binary_search_by_key(&id, |entry| entry.identity) {
                    let entry = *directory.get(at).ok_or_else(|| invalid("invalid global shard directory index"))?;
                    if entry.toolchain != unit.toolchain {
                        return Err(invalid("wrong global shard toolchain classification"));
                    }
                    matched.push(*names);
                    hits.push(entry);
                }
            }
            let stored = pinned::open(snap, &hits, alloc)?;
            for ((names, entry), stored) in matched.into_iter().zip(hits).zip(stored) {
                let unit = pending.get_mut(&names).ok_or_else(|| invalid("missing matched pending unit"))?;
                let mounted = Mounted::open(entry.generation, entry.slot.key(), Backing::Stored(stored), names, self.tool, unit, alloc)?;
                unit.mounted = Some(mounted);
            }
        }
        // The directory can contain newer, demand-extended generations.
        // Consult the portable image and signed origin only for absent slots.
        if pending.values().any(|unit| unit.toolchain && unit.mounted.is_none()) {
            // Simulated stores inject paths and never consult the developer's home.
            if self.std_cache.is_none() && !cfg!(test) {
                let paths = crate::sysroot_stream::StdPaths::discover(&self.triple, self.tool.0)
                    .map_err(|why| self.sysroot_error(why))?;
                self.open_std(paths)?;
            }
            if let Some(image) = self.std_cache.as_ref().and_then(|cache| cache.image.as_ref()) {
                for (names, unit) in pending.iter_mut() {
                    if !unit.toolchain || unit.mounted.is_some() {
                        continue;
                    }
                    let id = unit.identity.store_id();
                    let Some((generation, range)) = image.index.lookup(id) else { continue };
                    let bytes = image.mapping.bytes().get(range.clone()).ok_or_else(|| invalid("invalid sysroot shard range"))?;
                    let spec = sealed_shard_extent_spec(id, bytes);
                    let backing = Backing::Mapped(image.mapping.clone(), range, spec);
                    self.mount_external(*names, unit, generation, backing, image.expires)?;
                }
            }
        }
        let prefetch = !cfg!(test)
            && pending.values().any(|unit| !unit.toolchain && unit.mounted.is_none())
            && std::env::var_os("BLAZE_SHARD_ORIGIN").is_some()
            && !shards_offline(std::env::var_os("BLAZE_OFFLINE").as_deref(), std::env::args_os().skip(1));
        #[cfg(not(feature = "fetch"))]
        if prefetch {
            return Err(self.sysroot_error(crate::sysroot_stream::SysrootError::FetchFeatureDisabled));
        }
        #[cfg(feature = "fetch")]
        if prefetch {
            let missing: std::vec::Vec<_> = crates.iter().filter_map(|krate| {
                let names = krate.names_at?;
                let unit = pending.get(&names)?;
                (krate.closed && !unit.toolchain && unit.mounted.is_none())
                    .then(|| (unit.identity.store_id(), names, krate.key.0))
            }).collect();
            let batch = crate::sysroot_stream::remote_shards::automatic(self.target, self.tool, self.heap, &missing);
            match batch {
                Ok(hits) => {
                    for (names, generation, spec, object, range, expires) in hits {
                        let unit = pending.get_mut(&names).ok_or_else(|| invalid("unexpected remote shard"))?;
                        self.mount_external(names, unit, generation, Backing::Download(object, range, spec), Some(expires))?;
                    }
                }
                Err(blaze_fetch::shard_cas::RemoteShardError::Miss(why)) => {
                    eprintln!("shard cache miss ({why:?}), compiling missing dependencies locally");
                }
                Err(why) => return Err(self.sysroot_error(crate::sysroot_stream::SysrootError::RemoteShard(why))),
            }
        }
        Arc::make_mut(&mut self.units).extend(pending);
        Ok(())
    }

    fn sysroot_error(&self, why: crate::sysroot_stream::SysrootError) -> CliError {
        CliError::Sysroot(blaze_own::Box::new_in(why, self.heap.alloc()))
    }

    fn open_std(&mut self, paths: crate::sysroot_stream::StdPaths) -> Result<(), CliError> {
        let image = paths.load().map_err(|why| self.sysroot_error(why))?;
        self.std_cache = Some(std::sync::Arc::new(StdCache { paths, image }));
        Ok(())
    }

    fn mount_external(
        &self, names: Key, unit: &mut Unit, generation: ContentId, backing: Backing, expires: Option<u64>,
    ) -> Result<(), CliError> {
        let spec = backing.admission().ok_or_else(|| invalid("missing external extent"))?;
        if spec.logical != unit.identity.store_id() || unit.mounted.is_some() {
            return Err(invalid("unexpected closed dependency extent identity"));
        }
        let physical = Key(spec.key().map_err(|error| invalid(shard_refusal(error, "invalid external shard extent spec")))?.0);
        let mounted = Mounted::open(
            Key(generation), physical, backing, names, self.tool, unit, self.heap.shared(),
        )?;
        check_expiry(expires)?;
        unit.expires = expires;
        unit.mounted = Some(mounted);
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
                if old.get(32..) != Some(raw) {
                    return Err(CliError::Text { what: "two dependency heads with the same key have unequal bytes" });
                }
                continue;
            }
            let len = raw.len().checked_add(32).ok_or_else(|| invalid("dependency payload length overflow"))?;
            let mut payload = GuardedVec::new_in(scratch);
            payload.try_reserve(len)
                .map_err(|_| invalid("cannot allocate dependency payload"))?;
            payload.extend_from_slice(&names.0.0);
            payload.extend_from_slice(raw);
            batches.entry(names).or_insert_with(|| GuardedVec::new_in(scratch)).push((key, payload));
        }
        for (names, batch) in batches {
            let unit = Arc::make_mut(&mut self.units).get_mut(&names)
                .ok_or_else(|| CliError::Text { what: "a dependency head was frozen before probing its closed crate" })?;
            let mut items = GuardedVec::new_in(scratch);
            if let Some(previous) = &unit.mounted {
                let bytes = previous.bytes()?;
                for (key, range) in previous.rows.iter() {
                    let payload = bytes.get(range.clone()).ok_or_else(|| invalid("invalid dependency head range"))?;
                    items.push(ShardItem { key: item_key_from_content_id(key.0), content_hash: payload_hash(payload), payload });
                }
            }
            for (key, payload) in batch.iter() {
                items.push(ShardItem { key: item_key_from_content_id(key.0), content_hash: payload_hash(payload), payload });
            }
            items.sort_unstable_by_key(|item| item.key);
            let buf = SealedShardBuf::new_in(&items, &[], alloc)
                .map_err(|error| super::EngineCheckError::Shard { what: "could not seal the closed dependency's head shard", error })?;
            drop(items);
            let identity = unit.identity.store_id();
            let key = generation(identity, buf.as_bytes());
            let spec = sealed_shard_extent_spec(identity, buf.as_bytes());
            let physical = Key(spec.key().map_err(|error| invalid(shard_refusal(error, "invalid sealed shard extent spec")))?.0);
            let mounted = Mounted::open(key, physical, Backing::Fresh(buf, spec), names, self.tool, unit, alloc)?;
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
        let mut updates = std::vec::Vec::new();
        let mut mounted_any = false;
        let mut updates_std = false;
        for unit in self.units.values() {
            let Some(mounted) = &unit.mounted else { continue };
            mounted_any = true;
            if let Some(spec) = mounted.backing.admission() {
                check_expiry(unit.expires)?;
                let physical = store.admit_extent(cx, spec, mounted.bytes()?)?;
                if physical != mounted.key {
                    return Err(invalid("admitted global shard has the wrong extent key"));
                }
                updates_std |= unit.toolchain && matches!(&mounted.backing, Backing::Fresh(..));
                updates.push(Entry {
                    identity: spec.logical, generation: mounted.generation,
                    slot: ShardSlot::Extent(physical), toolchain: unit.toolchain,
                });
            }
            if unit.toolchain {
                store.keep_with_toolchain(mounted.key)?;
            }
        }
        if updates.is_empty() {
            if mounted_any && (!store.renew_one(SHARD_DATA)? || !store.renew_one(GLOBAL_SHARDS_DIR_ROOT)?) {
                return Err(invalid("global shard directory expired before answer commit"));
            }
            return Ok(0);
        }
        let count = u32::try_from(updates.len()).map_err(|_| invalid("too many fresh global shards"))?;
        let mut entries = match store.named(GLOBAL_SHARDS_DIR_ROOT)? {
            None => Directory::new(),
            Some(root) => {
                let key = pointer(root).map_err(invalid)?;
                let record = store.get(cx, key)?.ok_or_else(|| invalid("missing global shard directory at commit"))?;
                checked_directory(key, record.bytes).map_err(invalid)?
            }
        };
        merge(&mut entries, updates);
        let bytes = encode(&entries).map_err(invalid)?;
        let key = directory_key(&bytes);
        store.put_local(cx, key, &bytes)?;
        let keys: std::vec::Vec<_> = entries.iter().map(|entry| entry.slot.key()).collect();
        store.pin(SHARD_DATA, &keys)?;
        store.pin(GLOBAL_SHARDS_DIR_ROOT, &[key])?;
        if updates_std {
            if let Some(cache) = &self.std_cache {
                if cache.image.as_ref().map_or(true, |image| image.bundled) {
                    self.persist_std(&cache.paths)?;
                }
            } else if !cfg!(test) {
                // A local directory hit can still need additional heads.
                let paths = crate::sysroot_stream::StdPaths::discover(&self.triple, self.tool.0)
                    .map_err(|why| self.sysroot_error(why))?;
                self.persist_std(&paths)?;
            }
        }
        Ok(count)
    }

    fn persist_std(&self, paths: &crate::sysroot_stream::StdPaths) -> Result<(), CliError> {
        let mut rows = std::vec::Vec::new();
        for unit in self.units.values().filter(|unit| unit.toolchain) {
            let Some(mounted) = unit.mounted.as_ref() else { continue };
            check_expiry(unit.expires)?;
            rows.push((unit.identity.store_id(), mounted.generation.0, mounted.bytes()?));
        }
        rows.sort_unstable_by_key(|row| row.0);
        paths.persist(&rows).map_err(|why| self.sysroot_error(why))
    }
}

pub(crate) fn transport_key(bytes: &[u8]) -> ContentId {
    ContentId::of("blaze sysroot toolchain shard directory 1", bytes)
}

fn directory_root<'a, D: Driver>(lent: &'a Lent<D, StoreAlloc>, name: &str) -> Result<Option<&'a [u8]>, &'static str> {
    match lent.get_root(name).map_err(|error| shard_refusal(error, "cannot read global shard root"))? {
        Some(root) if root.tag == ReservedTag::Root.tag() => Ok(Some(root.bytes)),
        Some(_) => Err("wrong global shard root record tag"),
        None if lent.root_named(name).is_some() => Err("missing global shard root record"),
        None => Ok(None),
    }
}

fn read_directory<D: Driver>(lent: &Lent<D, StoreAlloc>) -> Result<Directory, &'static str> {
    let Some(root) = directory_root(lent, GLOBAL_SHARDS_DIR_ROOT)? else {
        return Ok(Directory::new());
    };
    let key = pointer(root)?;
    checked_directory(key, record(lent, key)?)
}

fn publish<D: Driver>(lent: &Lent<D, StoreAlloc>, entries: &[Entry]) -> Result<(), &'static str> {
    let bytes = encode(entries)?;
    let key = blaze_cas::Key(directory_key(&bytes).0);
    lent.put(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), &bytes).map_err(|error| shard_refusal(error, "cannot store global directory"))?;
    let keys: std::vec::Vec<_> = entries.iter().map(|entry| blaze_cas::Key(entry.slot.key().0)).collect();
    lent.root_for(SHARD_DATA, &keys, blaze_cas::plain::ROOT_LIFE_NS).map_err(|error| shard_refusal(error, "cannot pin global shard data"))?;
    lent.root_for(GLOBAL_SHARDS_DIR_ROOT, &[key], blaze_cas::plain::ROOT_LIFE_NS).map_err(|error| shard_refusal(error, "cannot pin global shard directory"))?;
    Ok(())
}

// Validate the portable frame before publishing any root. The request-specific
// signature producer and expected Names key are checked again by Mounted::open.
fn verify_record(entry: Entry, bytes: &[u8]) -> Result<Key, &'static str> {
    if generation(entry.identity, bytes) != entry.generation {
        return Err("wrong global shard generation");
    }
    let view = check_heads(bytes, None, None)?;
    Ok(Key(ContentId(view.names_key())))
}

fn record<D: Driver>(lent: &Lent<D, StoreAlloc>, key: Key) -> Result<&[u8], &'static str> {
    let found = lent.get(&blaze_cas::Key(key.0)).map_err(|error| shard_refusal(error, "cannot read toolchain shard"))?
        .ok_or("missing toolchain shard")?;
    if found.tag != ReservedTag::Drive.tag() {
        return Err("wrong toolchain shard record tag");
    }
    Ok(found.bytes)
}

type Transport<'a> = (std::vec::Vec<(ContentId, &'a [u8])>, std::vec::Vec<u8>);

// Transport the payload, never a local BLPS envelope with placement-dependent
// padding. Both local slot kinds have the same portable generation address.
pub(crate) fn export_toolchain<'a, D: Driver>(
    lent: &'a Lent<D, StoreAlloc>, indexed_keys: &[blaze_cas::Key],
) -> Result<Transport<'a>, &'static str> {
    let mut entries = read_directory(lent)?;
    entries.retain(|entry| entry.toolchain && [entry.slot.key(), entry.generation].into_iter()
        .any(|key| indexed_keys.binary_search(&blaze_cas::Key(key.0)).is_ok()));
    let mut records = std::vec::Vec::with_capacity(entries.len());
    for entry in &mut entries {
        let bytes = match entry.slot {
            ShardSlot::Record(key) => record(lent, key)?,
            ShardSlot::Extent(key) => {
                let extent = lent.get_extent(blaze_cas::Key(key.0)).map_err(|error| shard_refusal(error, "cannot read toolchain extent"))?
                    .ok_or("missing toolchain extent")?;
                verify_extent(&extent, ExtentFamily::PrivShard, entry.identity, key)?;
                extent.bytes
            }
        };
        verify_record(*entry, bytes)?;
        records.push((entry.generation.0, bytes));
        entry.slot = ShardSlot::Record(entry.generation);
    }
    let bytes = if entries.is_empty() { std::vec::Vec::new() } else { encode(&entries)? };
    Ok((records, bytes))
}

pub(crate) struct Imported(Directory);

impl Imported {
    pub(crate) fn publish<D: Driver>(self, lent: &Lent<D, StoreAlloc>) -> Result<(), &'static str> {
        publish(lent, &self.0)
    }
}

pub(crate) fn import_toolchain<D: Driver>(
    lent: &Lent<D, StoreAlloc>, bytes: &[u8], head_keys: &[blaze_cas::Key],
) -> Result<Imported, &'static str> {
    let incoming = decode(bytes)?;
    if incoming.is_empty() || incoming.len() != head_keys.len() {
        return Err("empty or incomplete sysroot shard directory");
    }
    let mut entries = read_directory(lent)?;
    let mut updates = std::vec::Vec::new();
    for entry in incoming {
        if !entry.toolchain || entry.slot != ShardSlot::Record(entry.generation)
            || head_keys.binary_search(&blaze_cas::Key(entry.generation.0)).is_err()
        {
            return Err("invalid or missing sysroot toolchain shard reference");
        }
        let names = verify_record(entry, record(lent, entry.generation)?)?;
        let _validated = names_api(lent, names)?;
        if let Ok(at) = entries.binary_search_by_key(&entry.identity, |old| old.identity) {
            let old = *entries.get(at).ok_or("invalid installed shard index")?;
            if !old.toolchain {
                return Err("sysroot shard conflicts with a registry dependency");
            }
            if let ShardSlot::Extent(key) = old.slot {
                let extent = lent.get_extent(blaze_cas::Key(key.0)).map_err(|error| shard_refusal(error, "cannot read installed toolchain extent"))?
                    .ok_or("missing installed toolchain extent")?;
                verify_extent(&extent, ExtentFamily::PrivShard, old.identity, key)?;
                verify_record(old, extent.bytes)?;
                if old.generation == entry.generation {
                    continue;
                }
            }
        }
        updates.push(entry);
    }
    merge(&mut entries, updates);
    Ok(Imported(entries))
}

// Names sidecars are optional. When present, authenticate the BZNAS001 binding
// used by engine_names before importing its public image into an API extent.
fn names_api<D: Driver>(
    lent: &Lent<D, StoreAlloc>, names: Key,
) -> Result<Option<(CrateApiSummary, &[u8])>, &'static str> {
    let key = ContentId::of("blaze-cli Names API summary 1", &names.0.0);
    let Some(found) = lent.get(&blaze_cas::Key(key)).map_err(|error| shard_refusal(error, "cannot read imported Names sidecar"))? else {
        return Ok(None);
    };
    if found.tag != ReservedTag::Drive.tag() {
        return Err("wrong imported Names sidecar tag");
    }
    let bytes = found.bytes;
    if bytes.len() != 112 || &bytes[..8] != b"BZNAS001" || bytes[8..16] != [1, 0, 0, 0, 1, 0, 0, 0]
        || bytes[80..] != Hasher::new("blaze-cli Names API summary bytes 1").id(&names.0).update(&bytes[..80]).finish().0
    {
        return Err("invalid toolchain Names API summary");
    }
    let summary = CrateApiSummary {
        api_digest: ContentId(bytes[16..48].try_into().map_err(|_| "invalid API digest")?),
        priv_digest: ContentId(bytes[48..80].try_into().map_err(|_| "invalid private digest")?),
        api_item_count: 1, priv_item_count: 1,
    };
    let api = record(lent, Key(summary.api_digest))?;
    let private = record(lent, Key(summary.priv_digest))?;
    let view = PrivShardView::from_bytes(private).map_err(|_| "invalid Names private image")?;
    let row = view.item(0).ok_or("missing Names private row")?;
    if view.digest() != summary.priv_digest || view.header().item_count != 1
        || row.key != item_key_from_content_id(generation_row())
        || row.content_hash != names.0.fingerprint().0 || row.payload != names.0.0
    {
        return Err("wrong private shard digest or Names generation");
    }
    ShardMountSet::new_in(Global).mount_upstream_api(&summary, |_| Some(api))
        .map_err(|_| "wrong toolchain API digest or frame")?;
    Ok(Some((summary, api)))
}

// The borrowed fetch path has already committed a complete record directory.
// Each admission may commit independently. Publish the replacement directory
// only after all extents are durable and the API projections have been checked.
pub(crate) fn upgrade_toolchain<D: Driver>(
    lent: Lent<D, StoreAlloc>, toolchain: blaze_toolchain::ToolchainId, transport: ContentId,
) -> Result<(), &'static str> {
    let mut entries = read_directory(&lent)?;
    let directory = lent.get(&blaze_cas::Key(transport)).map_err(|error| shard_refusal(error, "cannot read installed sysroot directory"))?
        .ok_or("missing installed sysroot directory")?;
    if directory.tag != crate::sysroot_stream::SHARD_DIRECTORY_TAG || transport_key(directory.bytes) != transport {
        return Err("installed sysroot directory digest mismatch");
    }
    let incoming = decode(directory.bytes)?;
    let mut pins = std::vec::Vec::new();
    let mut changed = false;
    for imported in incoming {
        let at = entries.binary_search_by_key(&imported.identity, |entry| entry.identity)
            .map_err(|_| "missing installed sysroot identity")?;
        let entry = entries.get_mut(at).ok_or("invalid installed sysroot index")?;
        if !entry.toolchain || !imported.toolchain || imported.slot != ShardSlot::Record(imported.generation)
            || entry.generation != imported.generation {
            return Err("installed sysroot generation changed before extent admission");
        }
        let names = match entry.slot {
            ShardSlot::Record(key) => {
                let bytes = record(&lent, key)?;
                let names = verify_record(*entry, bytes)?;
                let spec = sealed_shard_extent_spec(entry.identity, bytes);
                let admitted = lent.admit_extent(Namespace::LOCAL, spec, bytes).map_err(|error| shard_refusal(error, "cannot admit sealed shard extent"))?;
                entry.slot = ShardSlot::Extent(Key(admitted.key().0));
                changed = true;
                names
            }
            ShardSlot::Extent(key) => {
                let extent = lent.get_extent(blaze_cas::Key(key.0)).map_err(|error| shard_refusal(error, "cannot read installed toolchain extent"))?
                    .ok_or("missing installed toolchain extent")?;
                verify_extent(&extent, ExtentFamily::PrivShard, entry.identity, key)?;
                verify_record(*entry, extent.bytes)?
            }
        };
        // A locally sealed head can predate this import and its API sidecar.
        // Both physical keys must be kept by the importing toolchain.
        pins.push(blaze_cas::Key(entry.slot.key().0));
        if let Some((summary, api)) = names_api(&lent, names)? {
            let key = admit_api_shard_extent(&lent, summary, api)?;
            pins.push(blaze_cas::Key(key.0));
        }
    }
    if !pins.is_empty() {
        if changed {
            publish(&lent, &entries)?;
        }
        let _root = crate::store::roots::keep_toolchain(&lent, toolchain, &pins, &[])
            .map_err(|error| shard_refusal(error, "cannot pin toolchain extents"))?.ok_or("missing toolchain extent root")?;
        lent.commit().map_err(|error| shard_refusal(error, "cannot commit toolchain extent directory"))?;
    }
    Ok(())
}

#[cfg(test)]
#[track_caller]
fn expect_refusal<T>(result: Result<T, CliError>, expected: &str) {
    match result {
        Err(CliError::Text { what }) => assert_eq!(what, expected),
        Err(error) => panic!("unexpected shard failure: {error}"),
        Ok(_) => panic!("expected shard refusal: {expected}"),
    }
}

#[cfg(test)]
#[test]
fn names_shard_mount_survives_a_private_edit_and_rejects_corruption() {
    use blaze_scope::resolve::{CrateInput, SourceTexts};
    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    struct File(&'static str);
    impl<'a> SourceTexts<'a> for File {
        fn read(&self, _: usize, path: &str) -> Option<&'a str> {
            (path == "/lib.rs").then_some(self.0)
        }
    }

    let frame = Frame::with_reserve(8 << 20, bstd::mem::Tag::Nameres).expect("Names shard test");
    let bump = Bump::of(&frame);
    let input = CrateInput {
        key: blaze_id::CrateItemKey(ContentId::of("Names shard test", b"demo")),
        name: "demo",
        root: "/lib.rs",
        shown_from: "/",
        edition: blaze_surface::Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        features: &[], deps: &[], cfg: &[], script: None,
    };
    let split = |text: &'static str| {
        let scope = blaze_scope::crate_scope::resolve_crate(
            &input, &[], blaze_scope::graph::Sysroot::default(), &File(text), 0,
            &blaze_scope::task::Serial, blaze_scope::prepares::Prepares::new_in(bump), bump,
        ).expect("resolve demo");
        let generation = Key(ContentId::of("Names shard test generation", text.as_bytes()));
        split_names_api(&scope.record, generation, bump).expect("split demo")
    };
    let first = split("#![no_core]\npub struct Api; fn helper() -> u32 { 1 }");
    let edited = split("#![no_core]\npub struct Api; fn helper() -> u32 { 2 }");
    assert!(!first.summary.api_changed(&edited.summary));
    assert!(first.summary.priv_changed(&edited.summary));
    assert_eq!(first.api.as_bytes(), edited.api.as_bytes());
    let payload = first.api.view().item(0).expect("public row").payload;
    let offset = first.api.as_bytes().iter().position(|byte| core::ptr::eq(byte, payload.as_ptr()))
        .expect("the first API row borrows its payload from the shard");
    let mounted = {
        // Force an unaligned BZCS row and drop the fetched image before using the mount.
        let bytes = first.api.as_bytes();
        let mut image = GuardedVec::<u8>::with_capacity_in(bytes.len() + 1, blaze_own::Alloc::global());
        if image.as_ptr().wrapping_add(offset).align_offset(16) == 0 {
            image.push(0);
        }
        let start = image.len();
        image.extend_from_slice(bytes);
        assert_ne!(image[start + offset..].as_ptr().align_offset(16), 0);
        mount_upstream_api(edited.summary, |id| {
            assert_eq!(id, edited.summary.api_digest);
            Some(&image[start..])
        }, &frame).expect("mount unchanged API")
    };
    assert_eq!(mounted.exports.as_ptr().align_offset(16), 0);
    assert_eq!(mounted.exports, payload);
    expect_refusal(mount_upstream_api(edited.summary, |_| None, &frame),
        "the Names summary references a missing API shard");
    expect_refusal(mount_upstream_api(edited.summary, |_| Some(edited.priv_impl.as_bytes()), &frame),
        "invalid upstream Names API shard frame");
    let changed = split("#![no_core]\npub struct NewApi;");
    let lent = fixture_store();
    let key = admit_api_shard_extent(&lent, first.summary, first.api.as_bytes()).expect("admit API");
    let mut snap = lent.open_lazy_snapshot_in(Global).expect("API snapshot");
    let extent = snap.get_extent(blaze_cas::Key(key.0)).expect("API extent").expect("present");
    assert_eq!(extent.file_offset % 16384, 0);
    let expected = extent.bytes[offset..].as_ptr();
    let mut mounts = ShardMountSet::new_in(Global);
    let mount = mount_upstream_api_from_extent(first.summary, &extent, &mut mounts).expect("mount API");
    let row = mounts.item(MountedItemRef { mount, local: LocalShardId(0) }).expect("row");
    assert_eq!(row.payload.as_ptr(), expected);
    assert_eq!(row.payload, payload);
    drop(mounts);
    let mut corrupt = snap.get_extent(blaze_cas::Key(key.0)).expect("API extent").expect("present");
    corrupt.bytes = &corrupt.bytes[1..];
    expect_refusal(mount_upstream_api_from_extent(first.summary, &corrupt, &mut ShardMountSet::new_in(Global)),
        "global shard extent contract or digest mismatch");
    let extent = snap.get_extent(blaze_cas::Key(key.0)).expect("API extent").expect("present");
    expect_refusal(mount_upstream_api_from_extent(changed.summary, &extent, &mut ShardMountSet::new_in(Global)),
        "global shard extent contract or digest mismatch");
    assert!(first.summary.api_changed(&changed.summary));
    expect_refusal(mount_upstream_api(changed.summary, |_| Some(first.api.as_bytes()), &frame),
        "the upstream API shard digest differs from its Names summary");
}

#[cfg(test)]
fn fixture_crate(id: &[u8], toolchain: bool) -> CrateAt {
    let key = blaze_id::CrateItemKey(ContentId::of("global shard test crate", id));
    CrateAt {
        prefix: key.0.0[..8].try_into().expect("crate prefix"),
        key, names_at: Some(Key(ContentId::of("global shard test names", id))),
        member: false, closed: true, toolchain,
    }
}

#[cfg(test)]
fn fixture_globals() -> Globals {
    Globals::new("aarch64-apple-darwin", Tool(ContentId([43; 32])), blaze_own::testing::heap())
}

#[cfg(test)]
fn fixture_head() -> std::vec::Vec<u8> {
    use blaze_ladder::front2::tables::head::VERSION;
    // A Head want with an empty BZFZ entry directory.
    let mut bytes = std::vec![0; 12 + WANT_BYTES];
    bytes[..4].copy_from_slice(b"BZFZ");
    bytes[4..8].copy_from_slice(&VERSION.to_le_bytes());
    bytes[8] = 1;
    bytes
}

#[cfg(test)]
fn fixture_seal(crates: &[CrateAt]) -> Globals {
    let mut globals = fixture_globals();
    globals.probe_empty(crates);
    let raw = fixture_head();
    let want = FrozenHead::read(&raw).expect("test frozen head").want();
    for krate in crates.iter().filter(|krate| krate.closed) {
        let names = krate.names_at.expect("Names");
        let key = dependency_key(names, want, globals.tool);
        globals.seal(&[(key, names, &raw)]).expect("seal fixture");
    }
    globals
}

#[cfg(test)]
pub(crate) fn seed_toolchain(lent: &CommandLent) -> (ContentId, std::vec::Vec<u8>) {
    let globals = fixture_seal(&[fixture_crate(b"std", true)]);
    let unit = globals.units.values().next().expect("std");
    let mounted = unit.mounted.as_ref().expect("sealed std");
    let entry = Entry {
        identity: unit.identity.store_id(), slot: ShardSlot::Record(mounted.generation),
        generation: mounted.generation, toolchain: true,
    };
    lent.put(&blaze_cas::Key(mounted.generation.0), Namespace::LOCAL, ReservedTag::Drive.tag(), mounted.bytes().expect("std image"))
        .expect("put std");
    publish(lent, &[entry]).expect("publish std");
    (mounted.generation.0, encode(&[entry]).expect("transport directory"))
}

#[cfg(test)]
pub(crate) fn assert_toolchain_hit(lent: &CommandLent, heap: &'static Heap) {
    let mut globals = Globals::new("aarch64-apple-darwin", Tool(ContentId([43; 32])), heap);
    let krate = fixture_crate(b"std", true);
    globals.probe_lent(lent, &[krate]).expect("probe installed std");
    assert_eq!(globals.listed(), 1);
    let names = krate.names_at.expect("std Names");
    let raw = fixture_head();
    let key = dependency_key(names, FrozenHead::read(&raw).expect("head").want(), globals.tool);
    assert_eq!(&globals.get(names, key).expect("std hit")[32..], raw.as_slice());
}

#[cfg(test)]
fn fixture_store() -> CommandLent {
    use crate::store::{Facts, Home, HomeRoot};
    use bstd::io::{Io, Limits, SimWorld};
    let io = Io::simulated(SimWorld::new(2041, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
    let fs = io.need_fs().expect("fs");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/global-shard-test"))).expect("home");
    home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 101 },
        blaze_own::testing::heap().alloc()).expect("test store")
}

#[cfg(test)]
#[test]
fn rule_21_each_input_and_both_full_keys_change_the_address() {
    let krate = fixture_crate(b"std", true);
    let names = krate.names_at.expect("Names");
    let globals = fixture_globals();
    let seed = GlobalShardSeed::closed(&krate, names, globals.target, globals.tool);
    let mut keys = std::collections::BTreeSet::new();
    let high_bit = |mut digest: ContentId| {
        digest.0[31] ^= 0x80;
        digest
    };
    assert_eq!(seed.into_key().target_triple_hash, blaze_build::compiled_world::target_triple_hash("aarch64-apple-darwin"));
    for variant in [
        seed,
        GlobalShardSeed { source_content_hash: ContentId([1; 32]), ..seed },
        GlobalShardSeed::closed(&krate, names, high_bit(globals.target), globals.tool),
        GlobalShardSeed { cfg_hash: high_bit(seed.cfg_hash), ..seed },
        GlobalShardSeed { features_hash: high_bit(seed.features_hash), ..seed },
        GlobalShardSeed::closed(&krate, names, globals.target, Tool(high_bit(globals.tool.0))),
    ] {
        assert!(keys.insert(variant.into_key().store_id()));
    }
    let mut other = krate;
    other.key.0.0[31] ^= 1;
    let mut changed = names;
    changed.0.0[31] ^= 1;
    for (unit, at) in [(other, names), (krate, changed)] {
        assert!(keys.insert(GlobalShardSeed::closed(&unit, at, globals.target, globals.tool).into_key().store_id()));
    }
}

#[cfg(test)]
#[test]
fn rule_21_batch_extents_survive_workspace_changes_and_reject_swapped_slots() {
    let workspace = |root: &[u8]| {
        let mut member = fixture_crate(root, false);
        member.member = true;
        member.closed = false;
        [member, fixture_crate(b"std", true), fixture_crate(b"registry/serde-1", false)]
    };
    let first = workspace(b"/Users/alice/alpha");
    let second = workspace(b"/build/bob/other");
    let fresh = fixture_seal(&first);
    let lent = fixture_store();
    let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(2042, bstd::io::Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
    let err = io.need_err().expect("err");
    let erased = blaze_own::Erased::new(cx.frame());
    let mut command = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, erased.handle())
        .expect("command store");
    let staged = Key(ContentId::of("global shard test", b"previous phase"));
    command.put_local(&cx, staged, b"previous phase").expect("put");
    lent.stage_payloads_par(&blaze_cas::plain::Serial).expect("stage");
    assert_ne!(lent.staged_segments_len(), 0);
    command.pin("prior", &[staged]).expect("pending root");
    assert_eq!(fresh.commit(&cx, &mut command).expect("commit fresh shards"), 2);
    assert!(lent.has_pending_roots());
    assert!(lent.root_named("prior").is_none());
    assert!(lent.root_named(GLOBAL_SHARDS_DIR_ROOT).is_none());
    for key in fresh.keys() {
        let extent = lent.get_extent(blaze_cas::Key(key.0)).expect("read before root commit").expect("admitted");
        assert!(extent.verify_bytes());
    }
    lent.commit().expect("commit");
    assert_eq!(lent.get_root("prior").expect("prior root").expect("prior pin").bytes, &staged.0.0[..]);
    let mut entries = read_directory(&lent).expect("fresh directory");
    assert_eq!(entries.len(), 2);
    let keys: std::collections::BTreeSet<_> = fresh.keys().collect();
    let mut probe = fixture_globals();
    let mut snap = lent.open_lazy_snapshot_in(fresh.heap.shared()).expect("snapshot");
    let mut pointers = std::collections::BTreeMap::new();
    for entry in &entries {
        assert!(matches!(entry.slot, ShardSlot::Extent(key) if keys.contains(&key)));
        let extent = snap.get_extent(blaze_cas::Key(entry.slot.key().0)).expect("extent").expect("present");
        assert_eq!(extent.file_offset % STORE_EXTENT_ALIGNMENT, 0);
        assert_eq!(generation(entry.identity, extent.bytes), entry.generation);
        assert!(extent.verify_bytes());
        pointers.insert(entry.slot.key(), extent.bytes.as_ptr());
    }
    let lookups = core::cell::Cell::new(0);
    probe.probe_with(&second, |root| {
        lookups.set(lookups.get() + 1);
        assert_eq!(root, GLOBAL_SHARDS_DIR_ROOT);
        Ok(Some(lent.get_root(root).expect("root").expect("present").bytes))
    }, |_| Ok(snap)).expect("one snapshot");
    assert_eq!(lookups.get(), 1);
    assert_eq!(probe.listed(), 2);
    for unit in probe.units.values() {
        let mounted = unit.mounted.as_ref().expect("extent hit");
        assert_eq!(mounted.bytes().expect("extent bytes").as_ptr(), pointers[&mounted.key]);
    }
    let mut other = fixture_globals();
    other.probe_lent(&lent, &second).expect("second checkout");
    assert_eq!(other.keys().count(), 2);
    assert_eq!(other.listed(), 2);
    for (a, b) in first[1..].iter().zip(&second[1..]) {
        let names = a.names_at.expect("Names");
        assert_eq!(GlobalShardSeed::closed(a, names, fresh.target, fresh.tool),
            GlobalShardSeed::closed(b, b.names_at.expect("Names"), other.target, other.tool));
        assert_eq!(fresh.units.get(&names).expect("first").identity, other.units.get(&names).expect("second").identity);
        let raw = fixture_head();
        let key = dependency_key(names, FrozenHead::read(&raw).expect("head").want(), other.tool);
        assert_eq!(other.get(names, key), fresh.get(names, key));
    }
    // A subsequent command adds a registry extent through the production
    // commit path. Both existing extent addresses must survive unchanged.
    let extra = fixture_crate(b"registry/new-1", false);
    drop(command);
    let mut command = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().expect("clock"), &err, erased.handle())
        .expect("command store");
    let added = fixture_seal(&[extra]);
    assert_eq!(added.commit(&cx, &mut command).expect("commit registry"), 1);
    lent.commit().expect("publish registry");
    let merged = read_directory(&lent).expect("read merged directory");
    assert_eq!(merged.len(), 3);
    assert!(merged.iter().all(|entry| matches!(entry.slot, ShardSlot::Extent(_))));
    for entry in &entries {
        let at = merged.binary_search_by_key(&entry.identity, |row| row.identity).expect("retained identity");
        assert_eq!(merged[at], *entry);
    }
    let mut mixed = fixture_globals();
    mixed.probe(&cx, &mut command, &[second[1], second[2], extra]).expect("mixed probe");
    assert_eq!(mixed.listed(), 3);
    assert_eq!(mixed.commit(&cx, &mut command).expect("renew mixed directory"), 0);
    drop(command);
    let canonical = encode(&entries).expect("directory");
    for offset in [0, 6, 8, 12 + 32, 12 + 97] {
        let mut bad = canonical.clone();
        bad[offset] = 255;
        assert!(decode(&bad).is_err());
    }
    assert!(decode(&canonical[..canonical.len() - 1]).is_err());
    assert!(decode(&encode(&[entries[1], entries[0]]).expect("unordered")).is_err());
    assert!(decode(&encode(&[entries[0], entries[0]]).expect("duplicate")).is_err());
    let at = entries.iter().position(|entry| entry.toolchain).expect("std");
    let std = entries[at];
    let (records, transport) = export_toolchain(&lent, &[blaze_cas::Key(std.slot.key().0)]).expect("export extent");
    assert_eq!(records.len(), 1);
    assert_eq!(records[0].0, std.generation.0);
    assert_eq!(generation(std.identity, records[0].1), std.generation);
    assert_eq!(decode(&transport).expect("portable directory"), [Entry { slot: ShardSlot::Record(std.generation), ..std }]);
    entries[at].slot = entries[(at + 1) % entries.len()].slot;
    publish(&lent, &entries).expect("plant swapped extent");
    lent.commit().expect("commit planted directory");
    let mut rejected = fixture_globals();
    expect_refusal(rejected.probe_lent(&lent, &second), "global shard extent contract or digest mismatch");
    assert_eq!(rejected.listed(), 0);

    // Reusing a matching local extent must still authenticate the imported API.
    publish(&lent, &merged).expect("restore local extents");
    let key = transport_key(&transport);
    lent.put(&blaze_cas::Key(key), Namespace::LOCAL, crate::sysroot_stream::SHARD_DIRECTORY_TAG, &transport)
        .expect("install portable directory");
    let names = second[1].names_at.expect("std Names");
    let sidecar = ContentId::of("blaze-cli Names API summary 1", &names.0.0);
    lent.put(&blaze_cas::Key(sidecar), Namespace::LOCAL, ReservedTag::Drive.tag(), b"bad summary")
        .expect("plant invalid summary");
    lent.commit().expect("commit imported sidecar");
    assert_eq!(upgrade_toolchain(lent, blaze_toolchain::PINNED, key), Err("invalid toolchain Names API summary"));
}

#[cfg(test)]
#[test]
fn portable_std_maps_once_and_only_mounts_verified_generations() {
    use crate::sysroot_stream::StdPaths;
    let dir = std::env::temp_dir().join(format!("blaze-std-mount-{}", std::process::id()));
    std::fs::create_dir(&dir).expect("isolated std home");
    let std_unit = fixture_crate(b"std", true);
    let other = fixture_crate(b"registry", false);
    let mut source = fixture_seal(&[std_unit, other]);
    let paths = StdPaths::new(Some(&dir), &dir.join("bin/blaze"), &source.triple, source.tool.0).unwrap();
    source.open_std(paths).unwrap();
    assert!(source.std_cache.as_ref().unwrap().image.is_none());
    let lent = fixture_store();
    let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(2043, bstd::io::Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap();
    let err = io.need_err().unwrap();
    let erased = blaze_own::Erased::new(cx.frame());
    let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().unwrap(), &err, erased.handle()).unwrap();
    assert_eq!(source.commit(&cx, &mut store).unwrap(), 2);
    let paths = StdPaths::new(Some(&dir), &dir.join("bin/blaze"), &source.triple, source.tool.0).unwrap();
    // A second writer with a different demand set must preserve the first image.
    fixture_seal(&[fixture_crate(b"core", true)]).persist_std(&paths).unwrap();
    let mut reader = fixture_globals();
    reader.open_std(paths).unwrap();
    let cache = reader.std_cache.clone().unwrap();
    let image = cache.image.as_ref().unwrap();
    let names = std_unit.names_at.unwrap();
    let id = source.units.get(&names).unwrap().identity.store_id();
    let (generation, range) = image.index.lookup(id).unwrap();
    let expected = &image.mapping.bytes()[range.clone()];
    reader.probe_empty(&[std_unit, other]);
    assert_eq!(reader.listed(), 1);
    let get = |globals: &Globals| globals.units.get(&names).unwrap().mounted.as_ref().unwrap().clone();
    let mounted = get(&reader);
    assert!(core::ptr::eq(mounted.bytes().expect("mapped bytes"), expected));
    reader.probe_empty(&[std_unit]);
    assert!(core::ptr::eq(&*mounted, &*get(&reader)));
    let mut bad = generation;
    bad.0[31] ^= 1;
    let mut unit = Unit { identity: source.units.get(&names).unwrap().identity, toolchain: true, expires: None, mounted: None };
    let backing = || Backing::Mapped(image.mapping.clone(), range.clone(), sealed_shard_extent_spec(id, expected));
    expect_refusal(reader.mount_external(names, &mut unit, bad, backing(), None),
        "the global shard does not match its closed dependency generation");
    assert!(unit.mounted.is_none());
    expect_refusal(reader.mount_external(names, &mut unit, generation, backing(), Some(0)),
        "signed dependency shard expired before mounting or publication");
    assert!(unit.mounted.is_none());
    // Expiry after a successful probe must still prevent CAS admission.
    Arc::make_mut(&mut reader.units).get_mut(&names).unwrap().expires = Some(0);
    expect_refusal(reader.commit(&cx, &mut store),
        "signed dependency shard expired before mounting or publication");
    drop(mounted);
    drop(reader);
    drop(cache);
    std::fs::remove_dir_all(&dir).unwrap();
}
