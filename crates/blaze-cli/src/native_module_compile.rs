//! On-demand self-compilation of `UnitKind::BuildScript` (`build.rs`) and `UnitKind::ProcMacro`
//! crates directly to signed host-native ARM64 binaries (`script.bin`) and shared libraries
//! (`module.dylib` on macOS / `module.so` on Linux) via `blaze-ladder -> blaze-emit -> blaze-export`
//! (zero `rustc`, zero `toolrun.sh`, zero Wasm64, zero Wasmtime).
//!
//! Invoked on a module-store miss by `script_modules::run` (build scripts) and `macros::run`
//! (proc-macro crates). Compiled artifacts are atomically published to
//! `<store>/build-script/modules/<key>/` and `<store>/proc-macro/modules/<key>/` in the exact
//! record layout read by `blaze_proc_macro::{script_unit, native_unit, module, host}`, so both
//! the current command's wave 1 `Script`/`CrateScope` tasks and every subsequent command reuse
//! them directly.

use core::cell::RefCell;
use core::fmt::Write as _;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use blaze_build_script::key::CMode;
use blaze_build_script::outputs::OutputsRef;
use blaze_build_script::toolchain::Mode;
use blaze_code::datum::{DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
use blaze_core::lock::Lock as BlazeLock;
use blaze_export::{
    Data, DataPlace, DataWord, Entry, ExportRunner, MaterializeRecordError, MaterializedRecord,
    Panic as ExportPanic, Platform, RecordFunction, RecordsProgramIn, SequentialExportRunner, Tier,
    TlsRuntime, materialize_record_bytes,
};
use blaze_tier::record::{RecordView, read as read_record};
use blaze_fetch::{FileBytes, PackView};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_ids::producer::{CodeBuilder, Producers};
use blaze_ladder::body_ids::{Begun, BodyId, BodyIds, EntryForm, Make, Pending, Read as BodyRead, RowKind, Scratch as WalkScratch, Stepped, Walk, each_item};
use blaze_ladder::code_records::{Builder, CodeClass, CodeKey, CodeStore, EntryView, MemoryStore, PolyCanonicalArtifact, StoreError, make_getter_entry, statics};
use blaze_ladder::crates::ShelfFile;
use blaze_ladder::front2::body_host::Sourced;
use blaze_ladder::front2::buckets::{
    ImplTables, ShelfSource, check_framed, impl_tables_name, impl_tables_task,
};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::program::lazy::{SharedLazyFront, SharedLazyFrontHandle};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::run::{OverflowChecks, RunError};
use blaze_ladder::run::closure::{AlwaysCheck, SharedTyping, WorkerEpochBudget};
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::{EntryForm as SpecialEntryForm, MakerStart, Roots, run_roots};
use blaze_ladder::symbols::{encode_instance, fn_symbol_of_name, static_symbol, tls_desc_symbol, tls_getter_symbol};
use blaze_ladder::tls_index::{make_ender_entry, tls_ender_symbol};
use blaze_manifest::lock::{Checksum, Lock, LockId, LockSource};
use blaze_mem::{Arena, Frame, Tag};
use blaze_own::arc::Weak as OwnWeak;
use blaze_own::{AVec, Alloc, Arc as OwnArc, Bump, Erased, SharedAlloc, Vec as OwnVec};
use blaze_proc_macro::module::{Exported, NATIVE_MODULE_FILE, sha256_hex};
use blaze_proc_macro::script::ScriptRuntime;
use blaze_proc_macro::script_sandbox::{ScriptRoot, Tree, dir_tree, mem_tree_with_submodules};
use blaze_proc_macro::script_unit::{self, Setting};
use blaze_proc_macro::spawn_route::SpawnSetting;
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{Kept, Ready, Solved, resolve_kept};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, SourceTexts, aligned};
use blaze_scope::task::{Par, Scratch, Serial, proc_macro_decls_key};
use blaze_scope::{items_record, names_record};
use blaze_surface::{Edition, ItemKind, ProcKind};
use blaze_toolchain::ToolchainId;
use blaze_typeck::{ItemKey, List, PortableTys};
use blaze_ladder::body_ids::is_synthetic_item_key;
use blaze_unit_graph::{
    CfgAtom, Records as SourceRecords, StoreSources, Unit, UnitGraph, UnitId, UnitKind, implicit,
};

/// The exported static symbol holding `&'static [Client]` in self-compiled native proc-macro dylibs.
const PROC_MACRO_DECLS_GLOBAL: &str = "__rustc_proc_macro_decls_blaze__";

/// Name of the safety classification marker file written alongside `script.bin` / `module.dylib`.
const SAFETY_MARKER_FILE: &str = "safety";

/// Soft cap for the scratch arena of one on-demand native module compile (`Frame::with_reserve`
/// commits zero pages until touched and unmaps on drop).
const COMPILE_FRAME_RESERVE: usize = 8 << 30;

/// Resident budget kept warm in `CompilePar::call_frame` between macro calls (one 2 MiB chunk).
const COMPILE_CALL_SCRATCH_KEEP: usize = 2 << 20;

/// Maximum rows walked in one self-compiled proc-macro or build-script closure (Rule 18).
const WALK_MOST: usize = 1 << 20;

/// Deterministic compiler provenance stamp embedded into exported native proc-macro dylibs and
/// build-script binaries (`__TEXT,__blaze_ver` / `.comment`).
const MODULE_PRODUCER: &str = concat!("blaze ", env!("CARGO_PKG_VERSION"));

/// Target artifact mode for on-demand native self-compilation.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) enum CompileMode {
    BuildScript = 0,
    ProcMacro = 1,
}

impl CompileMode {
    #[inline]
    pub(crate) const fn index(self) -> usize {
        match self {
            Self::BuildScript => 0,
            Self::ProcMacro => 1,
        }
    }
}

type SharedEntryBytes = OwnArc<[u8], SharedAlloc<'static>>;

/// Binary magic and safety caps for persisted `<store>/native-code-v2/` pure host-toolchain and
/// per-dep content-addressed code & scope caches (Rule 18, Rule 21, Rule 51, Rule 74).
const NATIVE_CODE_CACHE_MAGIC: [u8; 8] = *b"BZNCOD02";
const NATIVE_CODE_CACHE_DOMAIN: &str = "blaze-cli native host code cache 2";
const NATIVE_DEP_CODE_CACHE_DOMAIN: &str = "blaze-cli native dep host code cache 2";
const NATIVE_DEP_SCOPE_CACHE_MAGIC: [u8; 8] = *b"BZNDSC01";
const NATIVE_DEP_SCOPE_CACHE_DOMAIN: &str = "blaze-cli native dep host scope cache 1";
const NATIVE_IMPL_TABLES_CACHE_DOMAIN: &str = "blaze-cli native impl tables cache 1";
const NATIVE_POS_CACHE_MAGIC: [u8; 8] = *b"BZNPOS01";
const NATIVE_POS_CACHE_DOMAIN: &str = "blaze-cli native source pos cache 1";
const MAX_NATIVE_CODE_CACHE_ENTRIES: usize = 65_536;
const MAX_NATIVE_CODE_CACHE_ENTRY_BYTES: usize = 16 << 20;
const MAX_NATIVE_CODE_CACHE_FILE_BYTES: usize = 256 << 20;
const MAX_NATIVE_DEP_SCOPE_CACHE_BYTES: usize = 64 << 20;
const MAX_NATIVE_IMPL_TABLES_BYTES: usize = 64 << 20;
const MAX_NATIVE_POS_CACHE_ENTRIES: usize = 262_144;
const MAX_NATIVE_POS_CACHE_BYTES: usize = 16 << 20;

/// Canonical persistence shard for a pure entry stored in [`SharedNativeCodeCache`]:
/// - [`CodeShard::Toolchain`]: reads ONLY strict host-toolchain crates (`core`/`alloc`/`std`/
///   `proc_macro`); persisted under `<store>/native-code-v2/<toolchain_key>.bin`.
/// - [`CodeShard::Context`]: mode-local bindings and opaque answers, never persisted.
/// - [`CodeShard::Dep`]: reads strict host-toolchain crates plus shareable immutable crates.io
///   host dependencies uniquely dominated in the dep DAG by `CrateItemKey` (e.g. `syn`, `quote`,
///   `proc-macro2`, `unicode-ident`, `cc`, `autocfg`, and `std`/`alloc` monomorphizations over
///   their types); persisted per-dep under `<store>/native-code-v2/deps/<dep_shard_key>.bin`.
/// - [`CodeShard::WaveOnly`]: touches incomparable sibling shareable deps with no single
///   dominating `CrateItemKey`; reused in memory across the active wave only.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
enum CodeShard {
    Toolchain,
    Context,
    Dep(CrateItemKey),
    WaveOnly,
}

struct CachedPointer {
    content: CodeKey,
    shard: CodeShard,
    /// Zero for disk imports. Only unsaved local edits can supersede a newer disk snapshot.
    changed_at: u64,
}

struct SharedNativeCodeInner {
    /// Cached pure `CodeRecord` entries: `(bytes, persistence_shard)`.
    entries: Map<CodeKey, (SharedEntryBytes, CodeShard), FixedState, SharedAlloc<'static>>,
    pointers: Map<CodeKey, CachedPointer, FixedState, SharedAlloc<'static>>,
    /// Distinct cache file paths already loaded into this partition.
    loaded_paths: std::vec::Vec<PathBuf>,
    /// Monotonically incremented per persistable [`CodeShard`] whenever an entry or pointer in
    /// that shard changes.
    dirty_gens: Map<CodeShard, u64, FixedState, SharedAlloc<'static>>,
    /// Last `dirty_gen` durably published per cache file path.
    saved_path_gens: std::vec::Vec<(PathBuf, u64)>,
}

/// A wave owns one pure toolchain cache and one overlay per mode. Only bytes and
/// pointers cross compile boundaries. The walk verifies reads against the current maker.
struct SharedNativeCodeCache {
    inner: BlazeLock<SharedNativeCodeInner>,
    /// Serializes disk loads and snapshots per partition so a loader cannot race a concurrent
    /// save and an older snapshot can never rename over a newer one.
    save_lock: BlazeLock<()>,
    shared: SharedAlloc<'static>,
    /// Count of [`CodeRecord`] entry fetches served from this shared cache (Rule 23 telemetry).
    hits: core::sync::atomic::AtomicUsize,
    /// Count of verified [`CodeRecord`] entries loaded from disk shards into this partition.
    disk_loaded_entries: core::sync::atomic::AtomicUsize,
    /// Count of dirty shards durably written to disk from this partition.
    disk_saved_shards: core::sync::atomic::AtomicUsize,
}

impl SharedNativeCodeCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            inner: BlazeLock::new(
                "native_compile.wave.shared_code",
                SharedNativeCodeInner {
                    entries: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    pointers: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    loaded_paths: std::vec::Vec::new(),
                    dirty_gens: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    saved_path_gens: std::vec::Vec::new(),
                },
            ),
            save_lock: BlazeLock::new("native_compile.wave.shared_code.save", ()),
            shared,
            hits: core::sync::atomic::AtomicUsize::new(0),
            disk_loaded_entries: core::sync::atomic::AtomicUsize::new(0),
            disk_saved_shards: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    #[cfg(test)]
    fn hit_count(&self) -> usize {
        self.hits.load(core::sync::atomic::Ordering::Relaxed)
    }

    #[cfg(test)]
    fn disk_loaded_entry_count(&self) -> usize {
        self.disk_loaded_entries.load(core::sync::atomic::Ordering::Relaxed)
    }

    #[cfg(test)]
    fn disk_saved_shard_count(&self) -> usize {
        self.disk_saved_shards.load(core::sync::atomic::Ordering::Relaxed)
    }

    fn bump_dirty(dirty_gens: &mut Map<CodeShard, u64, FixedState, SharedAlloc<'static>>, shard: CodeShard) -> u64 {
        if matches!(shard, CodeShard::WaveOnly | CodeShard::Context) {
            return 0;
        }
        let generation = dirty_gens.entry(shard).or_insert(0);
        *generation = generation.checked_add(1).expect("native cache generation exhausted");
        *generation
    }

    fn get_entry(&self, key: CodeKey) -> Option<SharedEntryBytes> {
        let guard = self.inner.lock();
        let found = guard.entries.get(&key).map(|(bytes, _)| OwnArc::clone(bytes));
        if found.is_some() {
            self.hits.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }
        found
    }

    fn pointed(&self, key: CodeKey) -> Option<CodeKey> {
        let guard = self.inner.lock();
        guard.pointers.get(&key).map(|pointer| pointer.content)
    }

    /// Returns the persistence [`CodeShard`] of an already-cached content entry (including entries
    /// loaded from `<store>/native-code-v2/` or inserted by an earlier compile in this wave) so
    /// [`WaveCodeStore::point`] persists pointers to reused entries instead of dropping them into
    /// ephemeral local storage.
    fn shard_of_entry(&self, content: CodeKey) -> Option<CodeShard> {
        let guard = self.inner.lock();
        guard.entries.get(&content).map(|&(_, shard)| shard)
    }

    #[cfg(test)]
    fn put(&self, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        self.put_in_shard(key, bytes, CodeShard::Toolchain)
    }

    fn put_in_shard(&self, key: CodeKey, bytes: &[u8], shard: CodeShard) -> Result<(), StoreError> {
        let mut guard = self.inner.lock();
        if let Some((existing, _)) = guard.entries.get(&key) {
            return if existing.as_ref() == bytes { Ok(()) } else { Err(StoreError::TwoValues { key }) };
        }
        let stored = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(bytes, self.shared);
        guard.entries.insert(key, (stored, shard));
        Self::bump_dirty(&mut guard.dirty_gens, shard);
        Ok(())
    }

    #[cfg(test)]
    fn point(&self, key: CodeKey, content: CodeKey) {
        self.point_in_shard(key, content, CodeShard::Toolchain);
    }

    fn point_in_shard(&self, key: CodeKey, content: CodeKey, shard: CodeShard) {
        let mut guard = self.inner.lock();
        if guard.pointers.get(&key).is_some_and(|prev| prev.content == content && prev.shard == shard) {
            return;
        }
        let changed_at = Self::bump_dirty(&mut guard.dirty_gens, shard);
        guard.pointers.insert(key, CachedPointer { content, shard, changed_at });
    }

    fn merge_shard_from_disk_locked(&self, shard: CodeShard, path: &Path) -> Result<bool, SelfCompileError> {
        use std::io::Read as _;
        let file = match fs::File::open(path) {
            Ok(file) => file,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(err) => return Err(cache_error(path, err)),
        };
        let mut bytes = std::vec::Vec::new();
        let limit = u64::try_from(MAX_NATIVE_CODE_CACHE_FILE_BYTES).expect("native shard limit fits u64");
        file.take(limit + 1)
            .read_to_end(&mut bytes).map_err(|err| cache_error(path, err))?;
        let (entries, pointers) = decode_native_code_cache(path, &bytes, self.shared)
            .ok_or_else(|| cache_error(path, "invalid native code shard"))?;
        let loaded = entries.len();
        let mut guard = self.inner.lock();
        for (key, payload) in entries {
            guard.entries.entry(key).or_insert((payload, shard));
        }
        let saved = guard.saved_path_gens.iter().find(|(p, _)| p == path).map_or(0, |&(_, generation)| generation);
        for (key, content) in pointers {
            // Another writer may have repointed a key since our initial load. Retain
            // only our unsaved changes, never roll back disk state with a stale hit.
            if guard.pointers.get(&key).is_none_or(|p| p.shard == shard && p.changed_at <= saved) {
                guard.pointers.insert(key, CachedPointer { content, shard, changed_at: 0 });
            }
        }
        self.disk_loaded_entries.fetch_add(loaded, core::sync::atomic::Ordering::Relaxed);
        Ok(true)
    }

    /// Only a validated, nonempty shard can make a later probe warm. A miss
    /// must retry because another command may publish the file at any time.
    fn load_shard_from_disk_once(&self, shard: CodeShard, path: &Path) -> Result<bool, SelfCompileError> {
        let _io_guard = self.save_lock.lock();
        if self.inner.lock().loaded_paths.iter().any(|p| p == path) {
            return Ok(true);
        }
        let loaded = self.merge_shard_from_disk_locked(shard, path)?;
        if loaded {
            self.inner.lock().loaded_paths.push(path.to_path_buf());
        }
        Ok(loaded)
    }

    #[cfg(test)]
    fn load_from_disk_once(&self, path: &Path) -> Result<bool, SelfCompileError> {
        self.load_shard_from_disk_once(CodeShard::Toolchain, path)
    }

    /// Atomically persists `shard`'s [`CodeRecord`] entries and pointers to `path` when new
    /// entries or pointers in `shard` were recorded during this wave (Rule 51). Serialized per
    /// partition via `save_lock`, merges any on-disk entries written by another wave/process before
    /// encoding, and advances the per-path saved generation ONLY after atomic rename succeeds.
    fn save_shard_to_disk_if_dirty(&self, shard: CodeShard, path: &Path) -> Result<(), SelfCompileError> {
        if matches!(shard, CodeShard::WaveOnly | CodeShard::Context) {
            return Ok(());
        }
        let _save_guard = self.save_lock.lock();
        let needs_save = {
            let guard = self.inner.lock();
            let dirty = guard.dirty_gens.get(&shard).copied().unwrap_or(0);
            if dirty == 0 || guard.entries.is_empty() || guard.pointers.is_empty() {
                false
            } else {
                guard
                    .saved_path_gens
                    .iter()
                    .find(|(p, _)| p == path)
                    .is_none_or(|&(_, saved)| saved != dirty)
            }
        };
        if !needs_save {
            return Ok(());
        }
        // Lock a stable sibling across the merge and rename. The shard inode
        // itself is replaced on every publication, and save_lock is wave-local.
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|e| cache_error(parent, e))?;
        }
        let lock_path = path.with_extension("lock");
        let writer = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false)
            .open(&lock_path).map_err(|e| cache_error(&lock_path, e))?;
        writer.lock().map_err(|e| cache_error(&lock_path, e))?;
        self.merge_shard_from_disk_locked(shard, path)?;
        let (target_gen, entries, pointers) = {
            let guard = self.inner.lock();
            let mut pointers = std::vec::Vec::new();
            let mut needed_contents = Set::new(SetOpts {
                hasher: FixedState,
                alloc: self.shared,
                capacity: None,
            });
            for (&k, pointer) in guard.pointers.iter() {
                if pointer.shard == shard && guard.entries.contains_key(&pointer.content) {
                    pointers.push((k, pointer.content));
                    needed_contents.insert(pointer.content);
                }
            }
            let mut entries = std::vec::Vec::new();
            for &c in needed_contents.iter() {
                if let Some((v, _)) = guard.entries.get(&c) {
                    entries.push((c, OwnArc::clone(v)));
                }
            }
            if pointers.is_empty() {
                return Ok(());
            }
            let dirty = guard.dirty_gens.get(&shard).copied().unwrap_or(0);
            (dirty, entries, pointers)
        };
        let blob = encode_native_code_cache(path, &entries, &pointers)
            .ok_or_else(|| cache_error(path, "native code shard exceeds format limits"))?;
        let tmp = atomic_stage_tmp_path(path, "native-code.bin");
        if let Err(err) = fs::write(&tmp, &blob).and_then(|()| fs::rename(&tmp, path)) {
            if let Err(cleanup) = fs::remove_file(&tmp)
                && cleanup.kind() != std::io::ErrorKind::NotFound
            {
                return Err(cache_error(path, std::format!("{err}, removing {}: {cleanup}", tmp.display())));
            }
            return Err(cache_error(path, err));
        }
        self.disk_saved_shards.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        let mut guard = self.inner.lock();
        if let Some((_, saved)) = guard.saved_path_gens.iter_mut().find(|(p, _)| p == path) {
            *saved = target_gen;
        } else {
            guard.saved_path_gens.push((path.to_path_buf(), target_gen));
        }
        if !guard.loaded_paths.iter().any(|p| p == path) {
            guard.loaded_paths.push(path.to_path_buf());
        }
        Ok(())
    }
}

fn cache_error(path: &Path, why: impl core::fmt::Display) -> SelfCompileError {
    SelfCompileError::StoreError(std::format!("native code cache {}: {why}", path.display()))
}

// Bind the checksum to the shard identity, including producer and (for dependencies)
// mode. A valid overlay copied to a canonical path must fail before admission.
fn shard_checksum(path: &Path, bytes: &[u8]) -> Option<[u8; 32]> {
    let mut h = blaze_ids::Hasher::new(NATIVE_CODE_CACHE_DOMAIN);
    h.part(path.file_name()?.as_encoded_bytes());
    h.update(bytes);
    Some(h.finish().0)
}

fn encode_native_code_cache(
    path: &Path,
    entries: &[(CodeKey, SharedEntryBytes)],
    pointers: &[(CodeKey, CodeKey)],
) -> Option<std::vec::Vec<u8>> {
    if entries.len() > MAX_NATIVE_CODE_CACHE_ENTRIES
        || pointers.len() > MAX_NATIVE_CODE_CACHE_ENTRIES
    {
        return None;
    }
    let mut sorted_entries: std::vec::Vec<(CodeKey, &SharedEntryBytes)> =
        entries.iter().map(|(k, v)| (*k, v)).collect();
    sorted_entries.sort_unstable_by_key(|(k, _)| k.0.0);
    let mut sorted_pointers: std::vec::Vec<(CodeKey, CodeKey)> = pointers.to_vec();
    sorted_pointers.sort_unstable_by_key(|(k, _)| k.0.0);

    let mut total = 16usize + 32;
    for (_, payload) in &sorted_entries {
        if payload.len() > MAX_NATIVE_CODE_CACHE_ENTRY_BYTES {
            return None;
        }
        total = total.checked_add(36)?.checked_add(payload.len())?;
    }
    total = total.checked_add(sorted_pointers.len().checked_mul(64)?)?;
    if total > MAX_NATIVE_CODE_CACHE_FILE_BYTES {
        return None;
    }

    let mut out = std::vec::Vec::with_capacity(total);
    out.extend_from_slice(&NATIVE_CODE_CACHE_MAGIC);
    out.extend_from_slice(&u32::try_from(sorted_entries.len()).ok()?.to_le_bytes());
    out.extend_from_slice(&u32::try_from(sorted_pointers.len()).ok()?.to_le_bytes());
    for (key, payload) in sorted_entries {
        out.extend_from_slice(&key.0.0);
        out.extend_from_slice(&u32::try_from(payload.len()).ok()?.to_le_bytes());
        out.extend_from_slice(payload.as_ref());
    }
    for (key, content) in sorted_pointers {
        out.extend_from_slice(&key.0.0);
        out.extend_from_slice(&content.0.0);
    }
    let digest = shard_checksum(path, &out)?;
    out.extend_from_slice(&digest);
    Some(out)
}

fn decode_native_code_cache(
    path: &Path,
    bytes: &[u8],
    shared: SharedAlloc<'static>,
) -> Option<(std::vec::Vec<(CodeKey, SharedEntryBytes)>, std::vec::Vec<(CodeKey, CodeKey)>)> {
    if bytes.len() < 16 + 32 || bytes.len() > MAX_NATIVE_CODE_CACHE_FILE_BYTES {
        return None;
    }
    let body_len = bytes.len().checked_sub(32)?;
    let (body, trailer) = bytes.split_at(body_len);
    if body.get(..8)? != &NATIVE_CODE_CACHE_MAGIC {
        return None;
    }
    // Verify full payload BLAKE3 checksum ONCE before decoding any entry (Rule 74 & Trust rule).
    let expected = shard_checksum(path, body)?;
    if trailer != expected.as_slice() {
        return None;
    }
    let entry_count = usize::try_from(u32::from_le_bytes(body.get(8..12)?.try_into().ok()?)).ok()?;
    let pointer_count = usize::try_from(u32::from_le_bytes(body.get(12..16)?.try_into().ok()?)).ok()?;
    if entry_count == 0 || pointer_count == 0 || entry_count > MAX_NATIVE_CODE_CACHE_ENTRIES || pointer_count > MAX_NATIVE_CODE_CACHE_ENTRIES {
        return None;
    }
    let mut pos = 16usize;
    let mut entries: std::vec::Vec<(CodeKey, SharedEntryBytes)> = std::vec::Vec::with_capacity(entry_count);
    for _ in 0..entry_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        if entries.last().is_some_and(|(prev, _)| prev.0.0 >= key_bytes) {
            return None;
        }
        pos = pos.checked_add(32)?;
        let len = usize::try_from(u32::from_le_bytes(body.get(pos..pos.checked_add(4)?)?.try_into().ok()?)).ok()?;
        pos = pos.checked_add(4)?;
        if len > MAX_NATIVE_CODE_CACHE_ENTRY_BYTES {
            return None;
        }
        let payload = body.get(pos..pos.checked_add(len)?)?;
        pos = pos.checked_add(len)?;
        if blaze_ladder::code_records::content_key(payload).0.0 != key_bytes {
            return None;
        }
        let arc = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(payload, shared);
        entries.push((CodeKey(ContentId(key_bytes)), arc));
    }
    let mut pointers: std::vec::Vec<(CodeKey, CodeKey)> = std::vec::Vec::with_capacity(pointer_count);
    for _ in 0..pointer_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        if pointers.last().is_some_and(|(prev, _)| prev.0.0 >= key_bytes) {
            return None;
        }
        pos = pos.checked_add(32)?;
        let content_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        pos = pos.checked_add(32)?;
        entries.binary_search_by_key(&content_bytes, |(key, _)| key.0.0).ok()?;
        pointers.push((CodeKey(ContentId(key_bytes)), CodeKey(ContentId(content_bytes))));
    }
    if pos != body.len() {
        return None;
    }
    Some((entries, pointers))
}

/// Formats `<64-hex>.bin` on the stack with zero heap allocations.
fn hex_bin_file_name(digest: [u8; 32]) -> [u8; 68] {
    let hex = Hex64::from_bytes(digest);
    let mut buf = [0u8; 68];
    buf[..64].copy_from_slice(hex.as_str().as_bytes());
    buf[64..68].copy_from_slice(b".bin");
    buf
}

fn atomic_stage_tmp_path(path: &Path, fallback_name: &str) -> PathBuf {
    let seq = next_stage_seq();
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(fallback_name);
    path.with_file_name(std::format!(
        ".{file_name}.{}.{seq}.tmp",
        std::process::id()
    ))
}

#[derive(Clone, Copy)]
enum DiskCacheProbeIgnore {
    DirUnreadable,
    EntryUnreadable,
}

impl bstd::error::Why for DiskCacheProbeIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::DirUnreadable => "native-code-v2-probe-dir: absent or unreadable cache dir falls back to cold warmup",
            Self::EntryUnreadable => "native-code-v2-probe-entry: unreadable cache dir entry skipped during warmup hint scan",
        }
    }
}

/// Startup directory scan reporting whether `<store>/native-code-v2/` already holds a persisted
/// host-toolchain shard for `[BuildScript, ProcMacro]` so `ScriptQueue` can fan out steady-state
/// concurrent compiles immediately at `t = 0` on warm stores (still guarded by `CompileGate` if
/// the on-disk shard belongs to an older producer).
pub(crate) fn has_cached_toolchain_code_on_disk(store: &Path) -> [bool; 2] {
    let dir = store.join("native-code-v2");
    let entries = match fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(err) => {
            bstd::error::ignored(err, DiskCacheProbeIgnore::DirUnreadable);
            return [false, false];
        }
    };

    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(err) => {
                bstd::error::ignored(err, DiskCacheProbeIgnore::EntryUnreadable);
                continue;
            }
        };
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else { continue };
        if let Some(hex) = name_str.strip_suffix(".bin")
            && Hex64::from_hex_bytes(hex.as_bytes()).is_some()
            && entry.path().is_file()
        {
            return [true; 2];
        }
    }
    [false; 2]
}

fn native_code_hasher(
    domain: &'static str,
    producers_digest: &ContentId,
    keys: &[CrateItemKey],
    lang_crates: &[usize],
) -> blaze_ids::Hasher {
    let mut h = blaze_ids::Hasher::new(domain);
    h.id(producers_digest);
    for &idx in lang_crates {
        h.id(&keys[idx].0);
    }
    h
}

fn native_code_cache_path(
    store: &Path,
    producers_digest: &ContentId,
    keys: &[CrateItemKey],
    lang_crates: &[usize],
) -> PathBuf {
    let h = native_code_hasher(NATIVE_CODE_CACHE_DOMAIN, producers_digest, keys, lang_crates);
    store.join("native-code-v2").join(std::format!("{}.bin", Hex64::from_bytes(h.finish().0).as_str()))
}

fn native_dep_code_cache_path(
    store: &Path,
    producers_digest: &ContentId,
    mode: CompileMode,
    keys: &[CrateItemKey],
    lang_crates: &[usize],
    dep_key: CrateItemKey,
) -> PathBuf {
    let mut h = native_code_hasher(NATIVE_DEP_CODE_CACHE_DOMAIN, producers_digest, keys, lang_crates);
    h.part(&[mode as u8]);
    if mode == CompileMode::ProcMacro {
        h.part(&blaze_blake3::hash(NATIVE_PROC_MACRO_SHIM.as_bytes()));
    }
    h.id(&dep_key.0);
    store.join("native-code-v2").join("deps").join(std::format!("{}.bin", Hex64::from_bytes(h.finish().0).as_str()))
}

/// Content-addressed disk shard path for one immutable crates.io host dependency's resolved scope
/// records (`<store>/native-code-v2/scopes/<key>.bin`, Rule 21, Rule 25, Rule 51).
fn native_dep_scope_cache_path(
    store: &Path,
    producers: &Producers,
    tc_keys: &[CrateItemKey],
    dep_key: CrateItemKey,
) -> PathBuf {
    let mut h = blaze_ids::Hasher::new(NATIVE_DEP_SCOPE_CACHE_DOMAIN);
    h.id(producers.get::<blaze_ids::producer::Names>().id());
    h.id(producers.get::<blaze_ids::producer::Expander>().id());
    h.id(producers.get::<blaze_ids::producer::Whole>().id());
    for k in tc_keys {
        h.id(&k.0);
    }
    h.id(&dep_key.0);
    let digest = h.finish();
    let name = hex_bin_file_name(digest.0);
    let name_str = core::str::from_utf8(&name).unwrap_or("dep-scope.bin");
    store.join("native-code-v2").join("scopes").join(name_str)
}

/// Content-addressed disk shard path for one immutable crate's pre-filed `bzimpl3` impl tables
/// (`<store>/native-code-v2/impls/<key>.bin`, Rule 21, Rule 25, Rule 51). Covers host toolchain
/// crates (`core`/`alloc`/`std`/`proc_macro`) and immutable crates.io host dependencies (`syn`/
/// `quote`/`proc-macro2`/...) so workers read pre-filed impl buckets in O(1) instead of running
/// whole-crate `Buckets::admit` on every worker and every epoch reset.
fn native_impl_tables_cache_path(
    store: &Path,
    producers: &Producers,
    tc_keys: &[CrateItemKey],
    crate_key: CrateItemKey,
) -> PathBuf {
    let mut h = blaze_ids::Hasher::new(NATIVE_IMPL_TABLES_CACHE_DOMAIN);
    h.id(producers.get::<blaze_ids::producer::Names>().id());
    h.id(producers.get::<blaze_ids::producer::Expander>().id());
    h.id(producers.get::<blaze_ids::producer::Lowering>().id());
    h.id(producers.get::<blaze_ids::producer::Whole>().id());
    for k in tc_keys {
        h.id(&k.0);
    }
    h.id(&crate_key.0);
    let digest = h.finish();
    let name = hex_bin_file_name(digest.0);
    let name_str = core::str::from_utf8(&name).unwrap_or("impl-tables.bin");
    store.join("native-code-v2").join("impls").join(name_str)
}

/// Content-addressed disk shard path for resolved `(ItemKey, site) -> (line, col)` source
/// positions belonging to either the host toolchain (`dep_key == None`) or one immutable
/// crates.io host dependency (`dep_key == Some(k)`) under `<store>/native-code-v2/pos/`.
fn native_pos_cache_path(
    store: &Path,
    producers: &Producers,
    tc_keys: &[CrateItemKey],
    dep_key: Option<CrateItemKey>,
) -> PathBuf {
    let mut h = blaze_ids::Hasher::new(NATIVE_POS_CACHE_DOMAIN);
    h.id(producers.get::<blaze_ids::producer::Names>().id());
    h.id(producers.get::<blaze_ids::producer::Expander>().id());
    h.id(producers.get::<blaze_ids::producer::Whole>().id());
    for k in tc_keys {
        h.id(&k.0);
    }
    if let Some(dk) = dep_key {
        h.part(&[1]);
        h.id(&dk.0);
    } else {
        h.part(&[0]);
    }
    let digest = h.finish();
    let name = hex_bin_file_name(digest.0);
    let name_str = core::str::from_utf8(&name).unwrap_or("pos-cache.bin");
    store.join("native-code-v2").join("pos").join(name_str)
}
/// Bounded wait cap for callers queued on [`CompileGate`] (Rule 18).
/// On 3-vCPU runners (`macos-15`) where `steady_worker_budget(3)` serializes native modules one at
/// a time, a cold workspace wave can queue 10+ build scripts and proc-macros sequentially; 1800s
/// bounds stalls while preventing spurious queue timeouts (always clamped by `cx.deadline()`).
const COMPILE_GATE_WAIT: core::time::Duration = core::time::Duration::from_secs(1800);

struct ModuleWaitClock<'a>(&'a bstd::clock::Clock);

impl blaze_core::wait::Clock for ModuleWaitClock<'_> {
    fn now(&self) -> core::time::Duration {
        self.0.now().since_start()
    }
}

/// Both modes warm the same host toolchain. While cold, any active compile is
/// the sole leader, even if its caller capped the number of workers it can use.
struct CompileGateInner {
    active_workers: usize,
    warmed: bool,
    waiters: OwnVec<OwnArc<blaze_core::wait::Parker, SharedAlloc<'static>>, SharedAlloc<'static>>,
}

struct CompileGate {
    state: BlazeLock<CompileGateInner>,
    shared: SharedAlloc<'static>,
}

struct CompileGateGuard<'a> {
    gate: &'a CompileGate,
    worker_budget: usize,
    mark_warmed: bool,
}

impl CompileGateGuard<'_> {
    #[inline]
    fn worker_budget(&self) -> usize {
        self.worker_budget
    }

    #[inline]
    fn mark_warmed(&mut self) {
        self.mark_warmed = true;
    }
}

impl Drop for CompileGateGuard<'_> {
    fn drop(&mut self) {
        let to_wake = {
            let mut inner = self.gate.state.lock();
            inner.active_workers = inner.active_workers.saturating_sub(self.worker_budget);
            inner.warmed |= self.mark_warmed;
            core::mem::replace(&mut inner.waiters, OwnVec::new_in(self.gate.shared))
        };
        for waiter in to_wake {
            waiter.unpark();
        }
    }
}

/// Maximum number of concurrent steady-state native module self-compiles for a pool of
/// `total_workers` threads (ONE canonical home shared by `CompileGate` and `engine_scripts`,
/// Rule 30):
/// - `total = 1..=3` (e.g. 3-vCPU CI): `max = 1`, `budget = total`
/// - `total = 4`: `max = 2`, `budget = 2`
/// - `total = 8`: `max = 4`, `budget = 2` (eliminates `1.02x` serialization on 8-core hosts)
/// - `total >= 12`: `max = 6`, `budget = total / 6`
pub(crate) fn steady_max_compiles(total_workers: usize) -> usize {
    let total = total_workers.clamp(1, crate::code_pool::MAX_WORKERS);
    (total / 2).clamp(1, 6)
}

/// Pool-slot budget (coordinator thread + `CodePool` workers) reserved per steady-state native
/// module self-compile (ONE canonical home shared by `CompileGate` and `engine_scripts`, Rule 30).
pub(crate) fn steady_worker_budget(total_workers: usize) -> usize {
    let total = total_workers.clamp(1, crate::code_pool::MAX_WORKERS);
    let steady_max = steady_max_compiles(total);
    (total / steady_max).clamp(1, crate::code_pool::MAX_WORKERS)
}

impl CompileGate {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            state: BlazeLock::new(
                "native_compile.wave.compile_gate",
                CompileGateInner {
                    active_workers: 0,
                    warmed: false,
                    waiters: OwnVec::new_in(shared),
                },
            ),
            shared,
        }
    }

    /// A successful disk load can admit steady compiles before the first walk ends.
    fn mark_warmed(&self) {
        let to_wake = {
            let mut inner = self.state.lock();
            if inner.warmed {
                return;
            }
            inner.warmed = true;
            core::mem::replace(&mut inner.waiters, OwnVec::new_in(self.shared))
        };
        for waiter in to_wake {
            waiter.unpark();
        }
    }

    fn acquire_capped<'a>(
        &'a self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        total_workers: usize,
        max_budget: Option<usize>,
    ) -> Result<CompileGateGuard<'a>, SelfCompileError> {
        let shared = self.shared;
        let total = total_workers.clamp(1, crate::code_pool::MAX_WORKERS);
        let steady = max_budget.map_or_else(|| steady_worker_budget(total), |b| b.clamp(1, total));
        let cold = max_budget.unwrap_or(total).clamp(1, total);
        let wait_clock = ModuleWaitClock(clock);
        let cap = blaze_core::wait::Deadline::after(
            blaze_core::wait::Clock::now(&wait_clock),
            COMPILE_GATE_WAIT,
        );
        let deadline = match cx.deadline().finite() {
            Some(cx_dl) if cx_dl.get() < cap.get() => cx_dl,
            _ => cap,
        };
        let mut parker: Option<OwnArc<blaze_core::wait::Parker, SharedAlloc<'static>>> = None;
        loop {
            {
                let mut inner = self.state.lock();
                let budget = if inner.warmed { steady } else { cold };
                if inner.active_workers == 0
                    || (inner.warmed && inner.active_workers + budget <= total)
                {
                    inner.active_workers += budget;
                    return Ok(CompileGateGuard {
                        gate: self,
                        worker_budget: budget,
                        mark_warmed: false,
                    });
                }
                let p = parker
                    .get_or_insert_with(|| OwnArc::new_in(blaze_core::wait::Parker::new(), shared));
                inner.waiters.push(OwnArc::clone(p));
            }
            let _span = cx.span("native compile: wait compile gate");
            let p = parker.as_ref().expect("parker initialized before park");
            let parked = p.park("native compile: wait compile gate", Some(deadline), &wait_clock);
            // Ready waiters were drained before unpark. A deadline or a kernel error
            // can instead leave our registration behind while the leader is busy.
            if !matches!(&parked, Ok(blaze_core::wait::Waited::Ready(()))) {
                self.state.lock().waiters.retain(|waiter| !OwnArc::ptr_eq(waiter, p));
            }
            match parked {
                Ok(blaze_core::wait::Waited::Ready(())) => continue,
                Ok(blaze_core::wait::Waited::Deadline) => {
                    return Err(SelfCompileError::TimedOut(blaze_text::text_in(shared, |out| {
                        use blaze_text::Writes as _;
                        out.str("timed out after ")
                            .int(COMPILE_GATE_WAIT.as_secs())
                            .str("s waiting for native compile concurrency gate")
                    })));
                }
                Err(error) => {
                    return Err(SelfCompileError::TimedOut(blaze_text::text_in(shared, |out| {
                        use blaze_text::{PutDisplay as _, Writes as _};
                        out.str("native compile gate park failed: ").put_display(&error)
                    })));
                }
            }
        }
    }
}

/// Wave-scoped on-demand Linux host native build-script runner opened ONLY when a cold proc-macro
/// (or build-script) self-compilation needs to execute a dependency `build.rs` on a
/// `Sysroot::LinuxHost` host whose command deferred eager `/usr/include` + GCC runtime hashing
/// because zero top-level target `Script` tasks were planned (Rules 21, 30, 51, 75).
///
/// Warm proc-macro-only commands never reach `native_module_compile` and pay zero sysroot hashing.
/// Cold proc-macro compiles coalesce onto ONE `DepLinuxNativeRun` per active wave via
/// `bstd::sync::Once`, revalidate the live Linux host sysroot via [`Self::verify_unchanged`] before
/// publishing, and remove the jobserver FIFO cleanly on wave drop.
struct DepLinuxNativeRun {
    shelf: blaze_own::String<SharedAlloc<'static>>,
    sdk: blaze_own::String<SharedAlloc<'static>>,
    sdk_extra: Option<blaze_own::String<SharedAlloc<'static>>>,
    sdk_lib: Option<blaze_own::String<SharedAlloc<'static>>>,
    sdk_gcc_lib: Option<blaze_own::String<SharedAlloc<'static>>>,
    sdk_dynamic_linker: Option<blaze_own::String<SharedAlloc<'static>>>,
    sdk_rpaths_nul: blaze_own::String<SharedAlloc<'static>>,
    sdk_extra_reads_nul: blaze_own::String<SharedAlloc<'static>>,
    sdk_version: blaze_own::String<SharedAlloc<'static>>,
    sysroot: blaze_build_script::toolchain::Sysroot,
    work: blaze_own::String<SharedAlloc<'static>>,
    shim: blaze_own::String<SharedAlloc<'static>>,
    deadline: core::time::Duration,
    jobs: blaze_proc_macro::jobserver::Jobserver,
    fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
    raw_sysroot_dir: blaze_own::String<SharedAlloc<'static>>,
    raw_lib_dir: Option<blaze_own::String<SharedAlloc<'static>>>,
    raw_dynamic_linker: Option<blaze_own::String<SharedAlloc<'static>>>,
    raw_rpaths: OwnVec<blaze_own::String<SharedAlloc<'static>>, SharedAlloc<'static>>,
    sysroot_id: [u8; 32],
}

impl DepLinuxNativeRun {
    fn setting(&self) -> blaze_proc_macro::native_unit::NativeSetting<'_> {
        blaze_proc_macro::native_unit::NativeSetting {
            shelf: self.shelf.as_str(),
            sdk: self.sdk.as_str(),
            sdk_extra: self.sdk_extra.as_deref(),
            sdk_lib: self.sdk_lib.as_deref(),
            sdk_gcc_lib: self.sdk_gcc_lib.as_deref(),
            sdk_dynamic_linker: self.sdk_dynamic_linker.as_deref(),
            sdk_rpaths: blaze_proc_macro::native_unit::Rpaths::from_nul(self.sdk_rpaths_nul.as_str()),
            sdk_extra_reads: blaze_proc_macro::native_unit::Rpaths::from_nul(
                self.sdk_extra_reads_nul.as_str(),
            ),
            sdk_version: self.sdk_version.as_str(),
            sysroot: self.sysroot,
            work: self.work.as_str(),
            deadline: self.deadline,
            jobs: &self.jobs,
            shim: Some(self.shim.as_str()),
            fs_root: &self.fs_root,
        }
    }

    fn verify_unchanged(&self, host: &str, alloc: Alloc<'_>) -> Result<(), SelfCompileError> {
        let mut rpaths: AVec<'_, &str> = OwnVec::with_capacity_in(self.raw_rpaths.len(), alloc);
        for rpath in self.raw_rpaths.iter() {
            rpaths.push(rpath.as_str());
        }
        let link = blaze_proc_macro::native_setting::LinuxLinkInputs {
            lib_dir: self.raw_lib_dir.as_deref(),
            dynamic_linker: self.raw_dynamic_linker.as_deref(),
            rpaths: rpaths.as_slice(),
        };
        blaze_proc_macro::native_setting::verify_linux_sysroot_unchanged(
            self.raw_sysroot_dir.as_str(),
            link,
            host,
            self.sysroot_id,
            alloc,
        )
        .map_err(|err| {
            let msg = blaze_text::text_in(alloc, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("Linux host sysroot changed during native module self-compilation: ")
                    .put_display(&err)
            });
            SelfCompileError::HostToolUnavailable(msg.as_str().into())
        })
    }
}

impl Drop for DepLinuxNativeRun {
    fn drop(&mut self) {
        crate::scripts::end_jobs(&self.jobs);
    }
}

/// Returns `true` iff `err` is the command-edge deferral emitted by `scripts.rs` when zero
/// top-level target `Script` tasks were planned on a `Sysroot::LinuxHost` host, so cold
/// proc-macro dependency build scripts can lazily open a wave-scoped [`DepLinuxNativeRun`].
/// Every other `ProbeSetupError` (missing `blaze-fact-shim`, broken Nix flags, offline clang
/// shelf, macOS SDK failure, etc.) returns `false` and is propagated verbatim (Rule 3).
fn is_deferred_linux_sysroot_error(
    host: &str,
    err: &crate::scripts::ProbeSetupError,
) -> bool {
    blaze_proc_macro::native_setting::host_sysroot(host)
        == Ok(blaze_build_script::toolchain::Sysroot::LinuxHost)
        && err.kind == crate::scripts::ProbeErrorKind::NativeRunOpen
        && err
            .detail
            .as_str()
            .contains("Linux host sysroot was not resolved for this command")
}

/// Typed failure from lazily opening the wave-scoped Linux host native runner (Rule 19).
struct DepLinuxNativeRunError(blaze_own::String<SharedAlloc<'static>>);

#[expect(clippy::too_many_arguments, reason = "explicit capability arguments for wave-scoped Linux native runner setup")]
fn open_dep_linux_native_run(
    store: &Path,
    host: &str,
    workers: u32,
    fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
    host_env: NativeHostEnv<'_>,
    heap: &'static blaze_own::Heap,
    shared: SharedAlloc<'static>,
    require_clang_shelf: bool,
) -> Result<OwnArc<DepLinuxNativeRun, SharedAlloc<'static>>, DepLinuxNativeRunError> {
    let err_str = |s: &str| DepLinuxNativeRunError(blaze_own::String::from_str_in(s, shared));
    let Some(workers) = core::num::NonZeroU32::new(workers) else {
        return Err(err_str(
            "the command's worker count is 0: the native runner's jobserver needs at least one",
        ));
    };
    let Ok(scratch) = Frame::new(Tag::Other) else {
        return Err(err_str("failed to reserve scratch frame for Linux native runner setup"));
    };
    let scratch_erased = Erased::new(&scratch);
    let scratch_alloc = scratch_erased.handle();

    let shim_dir = match host_env.exe_dir {
        Ok(dir) => dir,
        Err(why) => {
            let msg = blaze_text::text_in(&scratch, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("the native runner's fact shim (D112, N7): ").put_display(&why)
            });
            return Err(err_str(msg.as_str()));
        }
    };
    let shelf_root_path = store.join("toolchain/clang");
    let Some(shelf_root_str) = shelf_root_path.to_str() else {
        return Err(err_str("clang shelf root path is not UTF-8"));
    };
    let work_path = store.join(if require_clang_shelf {
        "native-work/native"
    } else {
        "native-work/native-safe"
    });
    let Some(work_str) = work_path.to_str() else {
        return Err(err_str("native work folder path is not UTF-8"));
    };

    let resolved = crate::sdk::linux_host_with_id(
        crate::sdk::resolve_linux_host_sysroot(&host_env.linux_sysroot_env, &scratch),
        scratch_alloc,
        &scratch,
    )
    .map_err(err_str)?;
    let Some(resolved) = resolved else {
        return Err(err_str(
            "the native runner's setting (D112): no Linux host sysroot (/usr/include/features.h or NIX_CFLAGS_COMPILE/NIX_LDFLAGS/PATH) found for proc-macro dependency build script",
        ));
    };

    let owned = if require_clang_shelf {
        let ensured = blaze_proc_macro::clang_shelf::ensure_clang_shelf_at_root(
            shelf_root_str,
            host,
            host_env.shelf_mode,
            blaze_proc_macro::clang_shelf::TlsCertPlaces {
                cert_file: host_env.cert_file,
                cert_dir: host_env.cert_dir,
            },
            heap,
            None,
        )
        .map_err(|error| {
            let msg = blaze_text::text_in(&scratch, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("the native runner's setting (D112): ").put_display(&error)
            });
            err_str(msg.as_str())
        })?;
        blaze_proc_macro::native_setting::native_setting_from_resolved_linux(
            ensured.shelf_dir(),
            resolved.as_setting(),
            work_str,
            host,
            scratch_alloc,
        )
    } else {
        blaze_proc_macro::native_setting::native_setting_from_resolved_linux_no_shelf(
            resolved.as_setting(),
            work_str,
            host,
            scratch_alloc,
        )
    }
    .map_err(|error| {
        let msg = blaze_text::text_in(&scratch, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("the native runner's setting (D112): ").put_display(&error)
        });
        err_str(msg.as_str())
    })?;

    let mut shim_path = blaze_own::String::with_capacity_in(
        shim_dir.len() + 1 + blaze_build_script::fact_shim::SHIM_NAME.len(),
        &scratch,
    );
    shim_path.push_str(shim_dir);
    shim_path.push('/');
    shim_path.push_str(blaze_build_script::fact_shim::SHIM_NAME);

    let run = blaze_proc_macro::native_setting::NativeRun::new(
        blaze_proc_macro::native_setting::NativeRunOpts {
            setting: owned,
            shim: shim_path.as_str(),
            workers,
            fs_root,
        },
    )
    .map_err(|error| {
        let msg = blaze_text::text_in(&scratch, |out| {
            use blaze_text::PutDisplay as _;
            out.put_display(&error)
        });
        err_str(msg.as_str())
    })?;

    let s = run.setting();
    let shelf = blaze_own::String::from_str_in(s.shelf, shared);
    let sdk = blaze_own::String::from_str_in(s.sdk, shared);
    let sdk_extra = s.sdk_extra.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_lib = s.sdk_lib.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_gcc_lib = s.sdk_gcc_lib.map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_dynamic_linker = s
        .sdk_dynamic_linker
        .map(|v| blaze_own::String::from_str_in(v, shared));
    let sdk_rpaths_nul = blaze_own::String::from_str_in(s.sdk_rpaths.as_nul(), shared);
    let sdk_extra_reads_nul = blaze_own::String::from_str_in(s.sdk_extra_reads.as_nul(), shared);
    let sdk_version = blaze_own::String::from_str_in(s.sdk_version, shared);
    let sysroot = s.sysroot;
    let work = blaze_own::String::from_str_in(s.work, shared);
    let deadline = s.deadline;
    let shim = blaze_own::String::from_str_in(run.shim.as_str(), shared);
    let mut raw_rpaths = OwnVec::with_capacity_in(resolved.sysroot.rpaths.len(), shared);
    for &rpath in resolved.sysroot.rpaths {
        raw_rpaths.push(blaze_own::String::from_str_in(rpath, shared));
    }

    Ok(OwnArc::new_in(
        DepLinuxNativeRun {
            shelf,
            sdk,
            sdk_extra,
            sdk_lib,
            sdk_gcc_lib,
            sdk_dynamic_linker,
            sdk_rpaths_nul,
            sdk_extra_reads_nul,
            sdk_version,
            sysroot,
            work,
            shim,
            deadline,
            jobs: run.jobs,
            fs_root: run.fs_root,
            raw_sysroot_dir: blaze_own::String::from_str_in(resolved.sysroot.dir, shared),
            raw_lib_dir: resolved
                .sysroot
                .lib_dir
                .map(|v| blaze_own::String::from_str_in(v, shared)),
            raw_dynamic_linker: resolved
                .sysroot
                .dynamic_linker
                .map(|v| blaze_own::String::from_str_in(v, shared)),
            raw_rpaths,
            sysroot_id: resolved.id,
        },
        shared,
    ))
}

/// Frozen resolved scope records for one immutable crates.io host dependency crate
/// (`syn`, `quote`, `proc-macro2`, `unicode-ident`, ...) cached in [`WaveDepScopeCache`] so
/// subsequent proc-macros and build scripts in the same command wave reuse `Solved::Found` via
/// `blaze_scope::crate_scope::resolve_kept` without re-lexing, re-parsing, or re-expanding
/// (Rule 21, Rule 51).
struct CachedDepScope {
    exports: SharedEntryBytes,
    inner: SharedEntryBytes,
    read: SharedEntryBytes,
    names: SharedEntryBytes,
    items: SharedEntryBytes,
    link_table: SharedEntryBytes,
    files: OwnVec<
        (blaze_own::String<SharedAlloc<'static>>, blaze_own::String<SharedAlloc<'static>>),
        SharedAlloc<'static>,
    >,
    expansions: OwnVec<(LibKey, blaze_own::String<SharedAlloc<'static>>), SharedAlloc<'static>>,
    origins: OwnVec<(LibKey, SharedEntryBytes), SharedAlloc<'static>>,
}

fn encode_cached_dep_scope(
    scope: &CachedDepScope,
    shared: SharedAlloc<'static>,
) -> Option<OwnVec<u8, SharedAlloc<'static>>> {
    let mut total = 8usize + 32;
    let fixed: [&[u8]; 6] = [
        scope.exports.as_ref(),
        scope.inner.as_ref(),
        scope.read.as_ref(),
        scope.names.as_ref(),
        scope.items.as_ref(),
        scope.link_table.as_ref(),
    ];
    for blob in fixed {
        let _ = u32::try_from(blob.len()).ok()?;
        total = total.checked_add(4)?.checked_add(blob.len())?;
    }
    total = total.checked_add(12)?;
    for (p, t) in scope.files.iter() {
        let _ = u32::try_from(p.len()).ok()?;
        let _ = u32::try_from(t.len()).ok()?;
        total = total.checked_add(8)?.checked_add(p.len())?.checked_add(t.len())?;
    }
    for (_, text) in scope.expansions.iter() {
        let _ = u32::try_from(text.len()).ok()?;
        total = total.checked_add(36)?.checked_add(text.len())?;
    }
    for (_, orig) in scope.origins.iter() {
        let _ = u32::try_from(orig.len()).ok()?;
        total = total.checked_add(36)?.checked_add(orig.len())?;
    }
    if total > MAX_NATIVE_DEP_SCOPE_CACHE_BYTES {
        return None;
    }
    let mut out = OwnVec::with_capacity_in(total, shared);
    out.extend_from_slice(&NATIVE_DEP_SCOPE_CACHE_MAGIC);
    for blob in fixed {
        out.extend_from_slice(&u32::try_from(blob.len()).ok()?.to_le_bytes());
        out.extend_from_slice(blob);
    }
    out.extend_from_slice(&u32::try_from(scope.files.len()).ok()?.to_le_bytes());
    for (p, t) in scope.files.iter() {
        out.extend_from_slice(&u32::try_from(p.len()).ok()?.to_le_bytes());
        out.extend_from_slice(p.as_bytes());
        out.extend_from_slice(&u32::try_from(t.len()).ok()?.to_le_bytes());
        out.extend_from_slice(t.as_bytes());
    }
    out.extend_from_slice(&u32::try_from(scope.expansions.len()).ok()?.to_le_bytes());
    for (call, text) in scope.expansions.iter() {
        out.extend_from_slice(&call.0.0);
        out.extend_from_slice(&u32::try_from(text.len()).ok()?.to_le_bytes());
        out.extend_from_slice(text.as_bytes());
    }
    out.extend_from_slice(&u32::try_from(scope.origins.len()).ok()?.to_le_bytes());
    for (call, orig) in scope.origins.iter() {
        out.extend_from_slice(&call.0.0);
        out.extend_from_slice(&u32::try_from(orig.len()).ok()?.to_le_bytes());
        out.extend_from_slice(orig.as_ref());
    }
    let digest = blaze_blake3::hash(out.as_slice());
    out.extend_from_slice(&digest);
    Some(out)
}

fn decode_cached_dep_scope(
    bytes: &[u8],
    shared: SharedAlloc<'static>,
) -> Option<OwnArc<CachedDepScope, SharedAlloc<'static>>> {
    if bytes.len() < 8 + 32 || bytes.len() > MAX_NATIVE_DEP_SCOPE_CACHE_BYTES {
        return None;
    }
    let body_len = bytes.len().checked_sub(32)?;
    let (body, trailer) = bytes.split_at(body_len);
    if body.get(..8)? != &NATIVE_DEP_SCOPE_CACHE_MAGIC {
        return None;
    }
    // Verify full BLAKE3 checksum ONCE before decoding any field (Rule 74 & Trust rule).
    if trailer != blaze_blake3::hash(body).as_slice() {
        return None;
    }
    let mut pos = 8usize;
    let take_u32 = |pos: &mut usize| -> Option<usize> {
        let end = pos.checked_add(4)?;
        let n = u32::from_le_bytes(body.get(*pos..end)?.try_into().ok()?);
        *pos = end;
        usize::try_from(n).ok()
    };
    let take_slice = |pos: &mut usize| -> Option<&[u8]> {
        let len = take_u32(pos)?;
        let end = pos.checked_add(len)?;
        let s = body.get(*pos..end)?;
        *pos = end;
        Some(s)
    };
    let exports = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
    let inner = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
    let read = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
    let names = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
    let items = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
    let link_table = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);

    let file_count = take_u32(&mut pos)?;
    if file_count > MAX_NATIVE_CODE_CACHE_ENTRIES {
        return None;
    }
    let mut files = OwnVec::with_capacity_in(file_count, shared);
    for _ in 0..file_count {
        let p = core::str::from_utf8(take_slice(&mut pos)?).ok()?;
        let t = core::str::from_utf8(take_slice(&mut pos)?).ok()?;
        files.push((
            blaze_own::String::from_str_in(p, shared),
            blaze_own::String::from_str_in(t, shared),
        ));
    }
    let exp_count = take_u32(&mut pos)?;
    if exp_count > MAX_NATIVE_CODE_CACHE_ENTRIES {
        return None;
    }
    let mut expansions = OwnVec::with_capacity_in(exp_count, shared);
    for _ in 0..exp_count {
        let end = pos.checked_add(32)?;
        let key_bytes: [u8; 32] = body.get(pos..end)?.try_into().ok()?;
        pos = end;
        let text = core::str::from_utf8(take_slice(&mut pos)?).ok()?;
        expansions.push((LibKey(ContentId(key_bytes)), blaze_own::String::from_str_in(text, shared)));
    }
    let orig_count = take_u32(&mut pos)?;
    if orig_count > MAX_NATIVE_CODE_CACHE_ENTRIES {
        return None;
    }
    let mut origins = OwnVec::with_capacity_in(orig_count, shared);
    for _ in 0..orig_count {
        let end = pos.checked_add(32)?;
        let key_bytes: [u8; 32] = body.get(pos..end)?.try_into().ok()?;
        pos = end;
        let orig = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(take_slice(&mut pos)?, shared);
        origins.push((LibKey(ContentId(key_bytes)), orig));
    }
    if pos != body.len() {
        return None;
    }
    Some(OwnArc::new_in(
        CachedDepScope { exports, inner, read, names, items, link_table, files, expansions, origins },
        shared,
    ))
}

fn load_cached_dep_scope_from_disk(
    path: &Path,
    shared: SharedAlloc<'static>,
) -> Option<OwnArc<CachedDepScope, SharedAlloc<'static>>> {
    let bytes = std::fs::read(path).ok()?;
    decode_cached_dep_scope(bytes.as_slice(), shared)
}

fn save_cached_dep_scope_to_disk(
    path: &Path,
    scope: &CachedDepScope,
    shared: SharedAlloc<'static>,
) {
    if path.is_file() {
        return;
    }
    let Some(blob) = encode_cached_dep_scope(scope, shared) else {
        return;
    };
    if let Some(parent) = path.parent()
        && std::fs::create_dir_all(parent).is_err()
    {
        return;
    }
    let tmp = atomic_stage_tmp_path(path, "dep-scope.bin");
    if std::fs::write(&tmp, blob.as_slice()).is_ok() {
        if std::fs::rename(&tmp, path).is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// Wave-scoped thread-safe cache of resolved immutable crates.io host dependency crates,
/// keyed by [`CrateItemKey`] (which already covers host triple, package name/version/checksum,
/// edition, features, dependency build-script outputs, and transitive dependency keys), backed
/// across commands by immutable BLAKE3-verified files under `<store>/native-code-v2/scopes/`.
struct WaveDepScopeCache {
    inner: BlazeLock<
        Map<
            CrateItemKey,
            OwnArc<CachedDepScope, SharedAlloc<'static>>,
            FixedState,
            SharedAlloc<'static>,
        >,
    >,
}

impl WaveDepScopeCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            inner: BlazeLock::new(
                "native_compile.wave.dep_scopes",
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
            ),
        }
    }

    fn get(&self, key: CrateItemKey) -> Option<OwnArc<CachedDepScope, SharedAlloc<'static>>> {
        let guard = self.inner.lock();
        guard.get(&key).map(OwnArc::clone)
    }

    fn insert(&self, key: CrateItemKey, scope: OwnArc<CachedDepScope, SharedAlloc<'static>>) {
        let mut guard = self.inner.lock();
        guard.entry(key).or_insert(scope);
    }
}

/// Composite [`Kept`] adapter layering [`WaveDepScopeCache`] + disk scope shards (for immutable
/// crates.io host dependency crates `0..unit_order.len()`) over
/// [`crate::native_sysroot::ResolvedHostSysrootKept`] (for host toolchain crates `tc_base..`).
struct WaveResolveKept<'a, 's> {
    sysroot: crate::native_sysroot::ResolvedHostSysrootKept<'s>,
    hits: OwnVec<Option<OwnArc<CachedDepScope, SharedAlloc<'static>>>, SharedAlloc<'static>>,
    made_blobs: BlazeLock<
        OwnVec<Option<(SharedEntryBytes, SharedEntryBytes, SharedEntryBytes)>, SharedAlloc<'static>>,
    >,
    shareable_deps: &'a [bool],
    shared: SharedAlloc<'static>,
}

impl<'a, 's> WaveResolveKept<'a, 's> {
    #[expect(clippy::too_many_arguments, reason = "layers wave memory cache and per-dep disk scope cache over sysroot kept records")]
    fn new(
        sysroot: crate::native_sysroot::ResolvedHostSysrootKept<'s>,
        store: &Path,
        producers: &Producers,
        tc_keys: &[CrateItemKey],
        crates: &[CrateInput<'_>],
        unit_count: usize,
        shareable_deps: &'a [bool],
        cache: &WaveDepScopeCache,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let mut hits = OwnVec::with_capacity_in(unit_count, shared);
        let mut made_blobs = OwnVec::with_capacity_in(unit_count, shared);
        for krate in 0..unit_count {
            let hit = if shareable_deps.get(krate).copied().unwrap_or(false)
                && let Some(input) = crates.get(krate)
            {
                if let Some(mem_hit) = cache.get(input.key) {
                    Some(mem_hit)
                } else {
                    let scope_path = native_dep_scope_cache_path(store, producers, tc_keys, input.key);
                    let disk_hit = load_cached_dep_scope_from_disk(&scope_path, shared);
                    if let Some(loaded) = disk_hit.as_ref() {
                        cache.insert(input.key, OwnArc::clone(loaded));
                    }
                    disk_hit
                }
            } else {
                None
            };
            hits.push(hit);
            made_blobs.push(None);
        }
        Self {
            sysroot,
            hits,
            made_blobs: BlazeLock::new("native_compile.wave.resolve_kept_made", made_blobs),
            shareable_deps,
            shared,
        }
    }

    fn hit(&self, krate: usize) -> Option<&CachedDepScope> {
        self.hits.get(krate).and_then(Option::as_deref)
    }

    fn take_made(&self, krate: usize) -> Option<(SharedEntryBytes, SharedEntryBytes, SharedEntryBytes)> {
        let mut guard = self.made_blobs.lock();
        guard.get_mut(krate).and_then(Option::take)
    }
}

impl Kept for WaveResolveKept<'_, '_> {
    fn find(&self, krate: usize) -> Option<(&[u8], &[u8], &[u8])> {
        if let Some(Some(cached)) = self.hits.get(krate) {
            return Some((
                cached.exports.as_ref(),
                cached.inner.as_ref(),
                cached.read.as_ref(),
            ));
        }
        self.sysroot.find(krate)
    }

    fn made(&self, krate: usize, record: &[u8], inner: &[u8], read: &[u8]) {
        if !self.shareable_deps.get(krate).copied().unwrap_or(false) {
            return;
        }
        let mut guard = self.made_blobs.lock();
        if let Some(slot) = guard.get_mut(krate) {
            *slot = Some((
                OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(record, self.shared),
                OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(inner, self.shared),
                OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(read, self.shared),
            ));
        }
    }
}

/// Verified 16-byte-aligned `bzimpl3` impl-tables payload backed by a zero-copy [`blaze_core::Mapping`]
/// (either a 4096B page-aligned `mmap` of `<store>/native-code-v1/impls/<key>.bin` whose trailing
/// 32-byte BLAKE3 digest and `check_framed` proof passed once on open, or a 16B-aligned
/// `Mapping::copy` built in-process).
#[derive(Clone)]
struct VerifiedImplTables {
    mapping: blaze_core::Mapping,
    payload_len: usize,
}

impl VerifiedImplTables {
    #[inline]
    fn bytes(&self) -> &[u8] {
        self.mapping.bytes().get(..self.payload_len).unwrap_or(&[])
    }
}

fn impl_tables_trailer(crate_key: CrateItemKey, payload: &[u8]) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(NATIVE_IMPL_TABLES_CACHE_DOMAIN);
    h.id(&crate_key.0);
    h.part(payload);
    h.finish().0
}

fn load_verified_impl_tables_from_disk(
    path: &Path,
    crate_key: CrateItemKey,
) -> Option<VerifiedImplTables> {
    let mapping = blaze_core::Mapping::map_file(path).ok()?;
    let raw = mapping.bytes();
    if raw.len() < 32 + 16 || raw.len() > MAX_NATIVE_IMPL_TABLES_BYTES {
        return None;
    }
    let payload_len = raw.len().checked_sub(32)?;
    let (payload, trailer) = raw.split_at(payload_len);
    // Verify full BLAKE3 integrity + bzimpl3 frame structure & 16-byte alignment ONCE on load (Rule 74).
    if trailer != impl_tables_trailer(crate_key, payload).as_slice() {
        return None;
    }
    if check_framed(crate_key, payload).is_err() {
        return None;
    }
    Some(VerifiedImplTables { mapping, payload_len })
}

fn save_verified_impl_tables_to_disk(
    path: &Path,
    crate_key: CrateItemKey,
    payload: &[u8],
    shared: SharedAlloc<'static>,
) {
    if path.is_file() || payload.len().saturating_add(32) > MAX_NATIVE_IMPL_TABLES_BYTES {
        return;
    }
    if let Some(parent) = path.parent()
        && fs::create_dir_all(parent).is_err()
    {
        return;
    }
    let mut blob: OwnVec<u8, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(payload.len().saturating_add(32), shared);
    blob.extend_from_slice(payload);
    blob.extend_from_slice(&impl_tables_trailer(crate_key, payload));
    let tmp = atomic_stage_tmp_path(path, "impl-tables.bin");
    if fs::write(&tmp, blob.as_slice()).is_ok() {
        if fs::rename(&tmp, path).is_err() {
            let _ = fs::remove_file(&tmp);
        }
    } else {
        let _ = fs::remove_file(&tmp);
    }
}

/// Wave-scoped thread-safe cache of verified `bzimpl3` impl tables for immutable host-toolchain
/// crates (`core`/`alloc`/`std`/`proc_macro`) and shareable crates.io host dependencies (`syn`/
/// `quote`/`proc-macro2`/...) backed across commands by zero-copy mmap files under
/// `<store>/native-code-v1/impls/` (Rule 21, Rule 51, Rule 74).
struct WaveImplTablesCache {
    inner: BlazeLock<Map<CrateItemKey, VerifiedImplTables, FixedState, SharedAlloc<'static>>>,
}

impl WaveImplTablesCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            inner: BlazeLock::new(
                "native_compile.wave.impl_tables",
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
            ),
        }
    }

    fn get(&self, key: CrateItemKey) -> Option<VerifiedImplTables> {
        self.inner.lock().get(&key).cloned()
    }

    fn insert(&self, key: CrateItemKey, tables: VerifiedImplTables) {
        self.inner.lock().entry(key).or_insert(tables);
    }
}

/// Persistence shard for immutable resolved source positions (`(ItemKey, site) -> (line, col)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
enum PosShard {
    Toolchain,
    Dep(CrateItemKey),
}

struct WaveNativePosPersistInner {
    entries_by_shard: Map<PosShard, Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>,
    loaded_paths: OwnVec<PathBuf, SharedAlloc<'static>>,
    dirty_gens: Map<PosShard, u64, FixedState, SharedAlloc<'static>>,
    saved_path_gens: OwnVec<(PathBuf, u64), SharedAlloc<'static>>,
}

/// Wave-scoped + disk-persisted cache of immutable resolved `(ItemKey, site) -> (line, col)`
/// source positions for host-toolchain crates (`core`/`alloc`/`std`/`proc_macro`) and shareable
/// crates.io host dependencies (`<store>/native-code-v1/pos/`, magic `BZNPOS01` + BLAKE3 trailer).
struct WaveNativePosCache {
    fast: SharedNativePosCache,
    persist: BlazeLock<WaveNativePosPersistInner>,
    save_lock: BlazeLock<()>,
    shared: SharedAlloc<'static>,
    hits: core::sync::atomic::AtomicUsize,
    disk_loaded: core::sync::atomic::AtomicUsize,
}

fn encode_pos_shard(
    entries: &[((ItemKey, u32), (u32, u32))],
    shared: SharedAlloc<'static>,
) -> Option<OwnVec<u8, SharedAlloc<'static>>> {
    if entries.len() > MAX_NATIVE_POS_CACHE_ENTRIES {
        return None;
    }
    let mut sorted: OwnVec<((ItemKey, u32), (u32, u32)), SharedAlloc<'static>> =
        OwnVec::with_capacity_in(entries.len(), shared);
    sorted.extend_from_slice(entries);
    sorted.sort_unstable_by_key(|&((item, site), _)| (item.0, site));
    let body_len = 12usize.checked_add(sorted.len().checked_mul(28)?)?;
    let total_len = body_len.checked_add(32)?;
    if total_len > MAX_NATIVE_POS_CACHE_BYTES {
        return None;
    }
    let mut out: OwnVec<u8, SharedAlloc<'static>> = OwnVec::with_capacity_in(total_len, shared);
    out.extend_from_slice(&NATIVE_POS_CACHE_MAGIC);
    out.extend_from_slice(&u32::try_from(sorted.len()).ok()?.to_le_bytes());
    for ((item, site), (line, col)) in sorted {
        out.extend_from_slice(&item.0.to_le_bytes());
        out.extend_from_slice(&site.to_le_bytes());
        out.extend_from_slice(&line.to_le_bytes());
        out.extend_from_slice(&col.to_le_bytes());
    }
    let digest = blaze_blake3::hash(out.as_slice());
    out.extend_from_slice(&digest);
    Some(out)
}

fn decode_pos_shard(
    bytes: &[u8],
    shared: SharedAlloc<'static>,
) -> Option<OwnVec<((ItemKey, u32), (u32, u32)), SharedAlloc<'static>>> {
    if bytes.len() < 12 + 32 || bytes.len() > MAX_NATIVE_POS_CACHE_BYTES {
        return None;
    }
    let body_len = bytes.len().checked_sub(32)?;
    let (body, trailer) = bytes.split_at(body_len);
    if body.get(..8)? != &NATIVE_POS_CACHE_MAGIC {
        return None;
    }
    // Verify BLAKE3 checksum ONCE before decoding any row (Rule 74 & Trust rule).
    if trailer != blaze_blake3::hash(body).as_slice() {
        return None;
    }
    let count = usize::try_from(u32::from_le_bytes(body.get(8..12)?.try_into().ok()?)).ok()?;
    if count > MAX_NATIVE_POS_CACHE_ENTRIES {
        return None;
    }
    let expected = 12usize.checked_add(count.checked_mul(28)?)?;
    if body.len() != expected {
        return None;
    }
    let mut out = OwnVec::with_capacity_in(count, shared);
    let mut pos = 12usize;
    for _ in 0..count {
        let item = ItemKey(u128::from_le_bytes(body.get(pos..pos + 16)?.try_into().ok()?));
        let site = u32::from_le_bytes(body.get(pos + 16..pos + 20)?.try_into().ok()?);
        let line = u32::from_le_bytes(body.get(pos + 20..pos + 24)?.try_into().ok()?);
        let col = u32::from_le_bytes(body.get(pos + 24..pos + 28)?.try_into().ok()?);
        pos += 28;
        out.push(((item, site), (line, col)));
    }
    Some(out)
}

impl WaveNativePosCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            fast: SharedNativePosCache::new_in(shared),
            persist: BlazeLock::new(
                "native_compile.wave.pos_cache",
                WaveNativePosPersistInner {
                    entries_by_shard: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    loaded_paths: OwnVec::new_in(shared),
                    dirty_gens: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                    saved_path_gens: OwnVec::new_in(shared),
                },
            ),
            save_lock: BlazeLock::new("native_compile.wave.pos_cache.save", ()),
            shared,
            hits: core::sync::atomic::AtomicUsize::new(0),
            disk_loaded: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    #[inline]
    fn get(&self, item: ItemKey, site: u32) -> Option<(u32, u32)> {
        let hit = self.fast.get(item, site)?;
        self.hits.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        Some(hit)
    }

    fn insert(&self, shard: PosShard, item: ItemKey, site: u32, pos: (u32, u32)) {
        self.fast.insert(item, site, pos);
        let mut guard = self.persist.lock();
        let inserted = {
            let shard_map = guard.entries_by_shard.entry(shard).or_insert_with(|| {
                Map::new(MapOpts { hasher: FixedState, alloc: self.shared, capacity: None })
            });
            shard_map.insert((item, site), pos).is_none()
        };
        if inserted {
            let generation = guard.dirty_gens.entry(shard).or_insert(0);
            *generation = generation.wrapping_add(1);
        }
    }

    fn load_shard_from_disk_once(&self, shard: PosShard, path: &Path) -> bool {
        let _save_guard = self.save_lock.lock();
        {
            let guard = self.persist.lock();
            if guard.loaded_paths.iter().any(|p| p == path) {
                return false;
            }
        }
        let Ok(bytes) = fs::read(path) else {
            return false;
        };
        let Some(rows) = decode_pos_shard(bytes.as_slice(), self.shared) else {
            return false;
        };
        let loaded_count = rows.len();
        for &((item, site), pos) in rows.iter() {
            self.fast.insert(item, site, pos);
        }
        let mut guard = self.persist.lock();
        if !guard.loaded_paths.iter().any(|p| p == path) {
            guard.loaded_paths.push(path.to_path_buf());
        }
        let shard_map = guard.entries_by_shard.entry(shard).or_insert_with(|| {
            Map::new(MapOpts { hasher: FixedState, alloc: self.shared, capacity: None })
        });
        for ((item, site), pos) in rows {
            shard_map.entry((item, site)).or_insert(pos);
        }
        let cur_gen = guard.dirty_gens.get(&shard).copied().unwrap_or(0);
        if let Some((_, saved)) = guard.saved_path_gens.iter_mut().find(|(p, _)| p == path) {
            *saved = cur_gen;
        } else {
            guard.saved_path_gens.push((path.to_path_buf(), cur_gen));
        }
        self.disk_loaded.fetch_add(loaded_count, core::sync::atomic::Ordering::Relaxed);
        loaded_count > 0
    }

    fn save_shard_to_disk_if_dirty(&self, shard: PosShard, path: &Path) {
        let _save_guard = self.save_lock.lock();
        let (snapshot, cur_gen) = {
            let guard = self.persist.lock();
            let cur_gen = guard.dirty_gens.get(&shard).copied().unwrap_or(0);
            let saved_gen = guard
                .saved_path_gens
                .iter()
                .find(|(p, _)| p == path)
                .map_or(0, |(_, g)| *g);
            if cur_gen == 0 || cur_gen == saved_gen {
                return;
            }
            let Some(shard_map) = guard.entries_by_shard.get(&shard) else {
                return;
            };
            let mut snap = OwnVec::with_capacity_in(shard_map.len(), self.shared);
            for (&k, &v) in shard_map.iter() {
                snap.push((k, v));
            }
            (snap, cur_gen)
        };
        if snapshot.is_empty() {
            return;
        }
        let Some(blob) = encode_pos_shard(snapshot.as_slice(), self.shared) else {
            return;
        };
        if let Some(parent) = path.parent()
            && fs::create_dir_all(parent).is_err()
        {
            return;
        }
        let tmp = atomic_stage_tmp_path(path, "pos-cache.bin");
        if fs::write(&tmp, blob.as_slice()).is_ok() {
            if fs::rename(&tmp, path).is_ok() {
                let mut guard = self.persist.lock();
                if let Some((_, saved)) = guard.saved_path_gens.iter_mut().find(|(p, _)| p == path) {
                    *saved = cur_gen;
                } else {
                    guard.saved_path_gens.push((path.to_path_buf(), cur_gen));
                }
            } else {
                let _ = fs::remove_file(&tmp);
            }
        } else {
            let _ = fs::remove_file(&tmp);
        }
    }

    #[cfg(test)]
    fn hit_count(&self) -> usize {
        self.hits.load(core::sync::atomic::Ordering::Acquire)
    }

    #[cfg(test)]
    fn disk_loaded_count(&self) -> usize {
        self.disk_loaded.load(core::sync::atomic::Ordering::Acquire)
    }
}

/// Active-wave shared front-end handle held via `Weak` ONLY while at least one
/// `native_module_compile` call in the same command wave is running (Rule 51, Rule 70): when the
/// last concurrent build-script / proc-macro compile finishes, strong count hits 0 and 100% of
/// memory is reclaimed immediately before `Stage::Names` begins.
struct NativeWaveCache {
    toolchain: SharedNativeCodeCache,
    shared_front: [SharedLazyFrontHandle; 2],
    shared_code: [SharedNativeCodeCache; 2],
    /// Wave-shared resolved scope records for immutable crates.io host dependency crates (`syn`,
    /// `quote`, `proc-macro2`, `unicode-ident`, ...) reused across `resolve_kept` calls in this
    /// active command wave (Rule 21, Rule 51).
    dep_scopes: WaveDepScopeCache,
    /// Wave-shared + zero-copy mmap persisted `bzimpl3` impl tables for immutable host-toolchain
    /// crates and shareable crates.io host dependencies (eliminates per-worker whole-crate
    /// `Buckets::admit` during closure walks).
    impl_tables: WaveImplTablesCache,
    /// Wave-shared + persisted source-position cache for immutable host-toolchain crates and
    /// shareable crates.io host dependencies (eliminates repeated `local_position::in_source`
    /// full-crate scans during `assemble_native_rows`).
    pos_cache: WaveNativePosCache,
    /// One cold leader for both modes, then a shared worker budget.
    compile_gate: CompileGate,
    /// Wave-scoped bounded singleflight for unified host sysroot resolution/mapping (replaces
    /// global `SYSROOT_INIT_LOCK`, Rule 18 & Rule 30).
    sysroot: crate::native_sysroot::HostSysrootSingleflight,
    /// Command-scoped lease keeping the shared host-sysroot bridge alive across overlapping
    /// `Stage::Scripts` and `Stage::Names` work (dropped when the wave ends, Rule 70).
    _sysroot_lease: crate::native_sysroot::HostSysrootLease,
    /// Lazily initialized [`ScriptRuntime`] reused across all dependency build-script runs in this
    /// active command wave (dropped when the wave ends; zero cross-command state, Rule 51).
    script_runtime: BlazeLock<Option<(PathBuf, Arc<ScriptRuntime>)>>,
    /// Lazily initialized wave-scoped Linux host native runner used ONLY when a cold proc-macro
    /// dependency build script runs on Linux and the command deferred `env.linux_sysroot` (Rule 51).
    linux_native_run: bstd::sync::Once<
        Result<OwnArc<DepLinuxNativeRun, SharedAlloc<'static>>, DepLinuxNativeRunError>,
    >,
    /// Lightweight clang-free Linux host native runner for pure-Rust `VerifiedSafe` dependency
    /// build scripts when the 1.83 GiB clang archive is not yet unpacked on disk (Rule 3, Rule 51).
    safe_linux_native_run: bstd::sync::Once<
        Result<OwnArc<DepLinuxNativeRun, SharedAlloc<'static>>, DepLinuxNativeRunError>,
    >,
    /// Wave-shared scanned host stdlib `staged_api` feature rows so multiple proc-macro compiles
    /// in the same wave do not re-scan every toolchain pack (Rule 77).
    host_feature_rows: bstd::sync::Once<
        Result<OwnArc<[blaze_build_script::probe::Row], SharedAlloc<'static>>, blaze_own::String<SharedAlloc<'static>>>,
    >,
}

const _: fn() = || {
    fn assert_sync<T: Sync>() {}
    assert_sync::<SharedNativeCodeCache>();
    assert_sync::<WaveDepScopeCache>();
    assert_sync::<WaveImplTablesCache>();
    assert_sync::<WaveNativePosCache>();
    assert_sync::<WaveResolveKept<'_, '_>>();
    assert_sync::<CompileGate>();
    assert_sync::<DepLinuxNativeRun>();
    assert_sync::<NativeWaveCache>();
};

impl NativeWaveCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            toolchain: SharedNativeCodeCache::new_in(shared),
            shared_front: core::array::from_fn(|_| Arc::new_in(SharedLazyFront::new_in(shared), shared)),
            shared_code: core::array::from_fn(|_| SharedNativeCodeCache::new_in(shared)),
            dep_scopes: WaveDepScopeCache::new_in(shared),
            impl_tables: WaveImplTablesCache::new_in(shared),
            pos_cache: WaveNativePosCache::new_in(shared),
            compile_gate: CompileGate::new_in(shared),
            sysroot: crate::native_sysroot::HostSysrootSingleflight::new_in(shared),
            _sysroot_lease: crate::native_sysroot::acquire_command_lease(),
            script_runtime: BlazeLock::new("native_compile.wave.script_runtime", None),
            linux_native_run: bstd::sync::Once::new("native_compile.wave.linux_native_run"),
            safe_linux_native_run: bstd::sync::Once::new("native_compile.wave.safe_linux_native_run"),
            host_feature_rows: bstd::sync::Once::new("native_compile.wave.host_feature_rows"),
        }
    }

    #[inline]
    fn shared_front_for(&self, mode: CompileMode) -> &SharedLazyFrontHandle {
        &self.shared_front[mode.index()]
    }

    #[inline]
    fn shared_code_for(&self, mode: CompileMode) -> &SharedNativeCodeCache {
        &self.shared_code[mode.index()]
    }

    #[inline]
    fn dep_scopes(&self) -> &WaveDepScopeCache {
        &self.dep_scopes
    }

    #[inline]
    fn impl_tables(&self) -> &WaveImplTablesCache {
        &self.impl_tables
    }

    #[inline]
    fn pos_cache(&self) -> &WaveNativePosCache {
        &self.pos_cache
    }

    #[inline]
    fn compile_gate(&self) -> &CompileGate {
        &self.compile_gate
    }

    #[inline]
    fn sysroot(&self) -> &crate::native_sysroot::HostSysrootSingleflight {
        &self.sysroot
    }

    fn script_runtime(
        &self,
        store: &Path,
        fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
    ) -> Result<Arc<ScriptRuntime>, blaze_proc_macro::script::RuntimeError> {
        let mut guard = self.script_runtime.lock();
        if let Some((cached_store, rt)) = guard.as_ref()
            && cached_store == store
        {
            return Ok(Arc::clone(rt));
        }
        let rt = Arc::new(ScriptRuntime::new(store, fs_root)?);
        *guard = Some((store.to_path_buf(), Arc::clone(&rt)));
        Ok(rt)
    }

    #[expect(clippy::too_many_arguments, reason = "explicit wave-scoped Linux native runner initialization")]
    fn linux_native_run_for_script(
        &self,
        cx: &bstd::cx::Cx,
        store: &Path,
        host: &str,
        workers: u32,
        fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
        host_env: NativeHostEnv<'_>,
        heap: &'static blaze_own::Heap,
        can_skip_clang_shelf: bool,
    ) -> Result<OwnArc<DepLinuxNativeRun, SharedAlloc<'static>>, SelfCompileError> {
        let shared = heap.shared();
        if let Some(Ok(run)) = self.linux_native_run.get() {
            return Ok(OwnArc::clone(run));
        }
        let use_safe_slot =
            can_skip_clang_shelf && !crate::scripts::clang_shelf_dir_present(store, host);
        let once = if use_safe_slot {
            &self.safe_linux_native_run
        } else {
            &self.linux_native_run
        };
        let require_shelf = !use_safe_slot;
        let slot = once
            .get_or_make(cx, |_init_cx| {
                Ok::<_, core::convert::Infallible>(open_dep_linux_native_run(
                    store,
                    host,
                    workers,
                    fs_root,
                    host_env,
                    heap,
                    shared,
                    require_shelf,
                ))
            })
            .map_err(|error| {
                let msg = blaze_text::text_in(shared, |out| {
                    use blaze_text::{PutDisplay as _, Writes as _};
                    out.str("waiting for wave Linux native runner setup: ").put_display(&error)
                });
                SelfCompileError::TimedOut(msg)
            })?;
        match slot {
            Ok(run) => Ok(OwnArc::clone(run)),
            Err(err) => Err(SelfCompileError::HostToolUnavailable(err.0.as_str().into())),
        }
    }

    /// Scans the host toolchain's `staged_api` feature rows at most once per active wave and
    /// copies them into `alloc` for subsequent proc-macro / build-script compiles (Rule 77).
    #[expect(clippy::too_many_arguments, reason = "wave feature scan takes host toolchain inputs and separate scratch and shared allocators")]
    fn host_feature_rows_once<'a, 'tc>(
        &self,
        cx: &bstd::cx::Cx,
        triple: &str,
        tc: &blaze_world::Toolchain<'tc, ShelfFile>,
        tc_packs: &[PackView<'a>],
        tc_cfg: &[(&str, Option<&str>)],
        arena: &'a Arena,
        alloc: Alloc<'a>,
        shared: SharedAlloc<'static>,
    ) -> Result<AVec<'a, blaze_build_script::probe::Row>, SelfCompileError> {
        let slot = self
            .host_feature_rows
            .get_or_make(cx, |_init_cx| {
                let scanned = scan_host_feature_rows(triple, tc, tc_packs, tc_cfg, arena, alloc);
                Ok::<_, core::convert::Infallible>(match scanned {
                    Ok(rows) => Ok(OwnArc::from_slice_in(rows.as_slice(), shared)),
                    Err(e) => Err(blaze_own::String::from_str_in(e.as_str(), shared)),
                })
            })
            .map_err(|error| {
                let msg = blaze_text::text_in(shared, |out| {
                    use blaze_text::{PutDisplay as _, Writes as _};
                    out.str("waiting for wave host feature-row scan: ").put_display(&error)
                });
                SelfCompileError::TimedOut(msg)
            })?;
        match slot {
            Ok(rows) => Ok(OwnVec::from_slice_in(rows.as_ref(), alloc)),
            Err(err) => Err(SelfCompileError::Failed(err.as_str().into())),
        }
    }

    /// Revalidates any lazily resolved Linux host sysroot before publishing a native module
    /// record (Rule 21 / Rule 25).
    fn verify_linux_native_run_unchanged(
        &self,
        host: &str,
        alloc: Alloc<'_>,
    ) -> Result<(), SelfCompileError> {
        if let Some(Ok(run)) = self.linux_native_run.get() {
            run.verify_unchanged(host, alloc)?;
        }
        if let Some(Ok(run)) = self.safe_linux_native_run.get() {
            run.verify_unchanged(host, alloc)?;
        }
        Ok(())
    }
}

struct ActiveWaveState {
    active: Option<(ContentId, OwnWeak<NativeWaveCache, SharedAlloc<'static>>)>,
    stage_seq: u64,
}

static ACTIVE_WAVE: BlazeLock<ActiveWaveState> = BlazeLock::new(
    "native_compile.active_wave",
    ActiveWaveState { active: None, stage_seq: 0 },
);

fn next_stage_seq() -> u64 {
    let mut guard = ACTIVE_WAVE.lock();
    let seq = guard.stage_seq;
    guard.stage_seq = seq.wrapping_add(1);
    seq
}

fn wave_cache_key(
    tc_id: ToolchainId,
    inputs: CompileInputs<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
) -> ContentId {
    let mut h = blaze_ids::Hasher::new("blaze-cli native module wave cache 1");
    h.part(crate::graph::TRIPLE.as_bytes());
    h.part(&tc_id.0);
    h.id(inputs.producers.get::<blaze_ids::producer::Names>().id());
    h.id(inputs.producers.get::<blaze_ids::producer::Expander>().id());
    h.id(inputs.producers.get::<blaze_ids::producer::Lowering>().id());
    h.id(inputs.producers.get::<blaze_ids::producer::CodeBuilder>().id());
    h.id(inputs.producers.get::<blaze_ids::producer::Whole>().id());
    h.part(&blaze_blake3::hash(inputs.graph));
    h.part(&blaze_blake3::hash(inputs.lock));
    h.part(checkout.path().as_os_str().as_encoded_bytes());
    h.finish()
}

/// Command-scoped strong lease holding [`NativeWaveCache`] alive across sequential and
/// concurrent cold native compiles in `Stage::Scripts` so the isolated warmup leader's
/// `SharedNativeCodeCache`, `WaveDepScopeCache`, and `SharedLazyFront` survive hand-off to all
/// subsequent proc-macros and build scripts, then reclaim 100% of memory when `ScriptQueue` drops
/// (Rule 51, Rule 70).
pub(crate) struct NativeWaveLease {
    _wave: OwnArc<NativeWaveCache, SharedAlloc<'static>>,
}

/// Acquires a command-scoped strong [`NativeWaveLease`] for `inputs` when compiling against an
/// on-disk checkout.
pub(crate) fn acquire_wave_lease(inputs: CompileInputs<'_>) -> Option<NativeWaveLease> {
    let checkout = inputs.checkout?;
    let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
    Some(NativeWaveLease { _wave: wave })
}

fn acquire_wave_cache(
    key: ContentId,
    heap: &'static blaze_own::Heap,
) -> OwnArc<NativeWaveCache, SharedAlloc<'static>> {
    let mut guard = ACTIVE_WAVE.lock();
    if let Some((active_key, weak)) = guard.active.as_ref()
        && *active_key == key
        && let Some(existing) = weak.upgrade()
    {
        return existing;
    }
    let shared = heap.shared();
    let created = OwnArc::new_in(NativeWaveCache::new_in(shared), shared);
    guard.active = Some((key, OwnArc::downgrade(&created)));
    created
}

/// Bounded worker epoch budget for nested `native_module_compile` runs (Rule 18): matches
/// `WorkerEpochBudget::EXPORT_DEFAULT` body/type limits while keeping a 512 MiB per-worker frame
/// cap so large proc macros (`serde_derive`) do not thrash `LazyProgram` / `BucketIndex` rebuilds
/// every 512 bodies.
const NATIVE_COMPILE_EPOCH_BUDGET: WorkerEpochBudget = WorkerEpochBudget {
    frame_headroom: 256 << 20,
    frame_hard_reset_at: 512 << 20,
    frame_keep: 32 << 20,
    soft_live_bodies: 2048,
    hard_live_bodies: 4096,
    soft_store_tys: 1_048_576,
    hard_store_tys: 2_097_152,
};

/// Stack-allocated 64-byte lowercase ASCII hex digest (zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Hex64([u8; 64]);

impl Hex64 {
    pub(crate) fn from_bytes(bytes: [u8; 32]) -> Self {
        let mut out = [0u8; 64];
        for (i, byte) in bytes.iter().enumerate() {
            let hi = byte >> 4;
            let lo = byte & 15;
            if let Some(slot) = out.get_mut(2 * i) {
                *slot = if hi < 10 { b'0' + hi } else { b'a' + (hi - 10) };
            }
            if let Some(slot) = out.get_mut(2 * i + 1) {
                *slot = if lo < 10 { b'0' + lo } else { b'a' + (lo - 10) };
            }
        }
        Self(out)
    }

    pub(crate) fn from_hex_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 64 || !bytes.iter().all(u8::is_ascii_hexdigit) {
            return None;
        }
        let mut out = [0u8; 64];
        out.copy_from_slice(bytes);
        Some(Self(out))
    }

    pub(crate) fn as_str(&self) -> &str {
        core::str::from_utf8(&self.0).unwrap_or("")
    }

    /// Decodes this 64-hex digest back into its 32-byte [`ContentId`] representation (zero hash
    /// domains, zero allocations, injective for all valid lowercase hex digests).
    pub(crate) fn to_content_id(self) -> ContentId {
        const fn nibble(b: u8) -> u8 {
            match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => 0,
            }
        }
        let mut out = [0u8; 32];
        for (dst, pair) in out.iter_mut().zip(self.0.chunks_exact(2)) {
            if let [hi, lo] = *pair {
                *dst = (nibble(hi) << 4) | nibble(lo);
            }
        }
        ContentId(out)
    }
}

/// C-probe state observable by a dependency build script during native module self-compilation.
/// Never includes diagnostic prose or machine paths (Rule 21).
#[derive(Clone, Copy)]
enum DepCProbeIdentity<'a> {
    /// No `CProbeSetting` configured (`HOME` unset).
    Disabled,
    /// `CProbeSetting::Unavailable(_)`. Keyed only by a stable unavailability tag plus semantic
    /// clang/SDK/answerer IDs — never by human-readable diagnostic text.
    Unavailable {
        clang_sha256: Option<[u8; 32]>,
        sdk_id: Option<&'a str>,
        answerer_id: ContentId,
    },
    /// `CProbeSetting::Ready(ready)` bound to the live `ready.answerer.id(alloc)`,
    /// `ready.clang_sha256`, and `ready.sdk_id`.
    Ready {
        clang_sha256: [u8; 32],
        sdk_id: &'a str,
        answerer_id: ContentId,
    },
}

/// Deterministic probe/pin inputs that can affect dependency build scripts run during native
/// module self-compilation (`host`, derived-fact `pins`, and live C-probe identity). Folded into
/// the compiled module's identity key whenever a unit's dependency closure contains at least one
/// dependency build script (Rule 21).
#[derive(Clone, Copy)]
struct DepProbeIdentity<'a> {
    host: &'a str,
    pins: Option<&'a blaze_proc_macro::spawn_route::FactPins>,
    c_probe: DepCProbeIdentity<'a>,
}

impl DepProbeIdentity<'_> {
    /// Computes the deterministic 64-hex digest over all probe/pin inputs.
    fn hex(&self) -> Hex64 {
        let mut h = blaze_blake3::Hasher::new();
        let feed_str = |h: &mut blaze_blake3::Hasher, s: &str| {
            let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
            h.update(&len.to_le_bytes());
            h.update(s.as_bytes());
        };
        h.update(b"blaze-native-dep-probes-v1\0");
        feed_str(&mut h, self.host);
        match self.pins {
            Some(pins) => {
                h.update(&[1]);
                feed_str(&mut h, &pins.clang_version_text);
                feed_str(&mut h, &pins.macos_product_version);
                feed_str(&mut h, &pins.macos_build_version);
            }
            None => {
                h.update(&[0]);
            }
        }
        match self.c_probe {
            DepCProbeIdentity::Disabled => {
                h.update(&[0]);
            }
            DepCProbeIdentity::Unavailable { clang_sha256, sdk_id, answerer_id } => {
                h.update(&[1]);
                crate::own_process::compile::optional_digest(&mut h, clang_sha256);
                match sdk_id {
                    Some(sdk) => {
                        h.update(&[1]);
                        feed_str(&mut h, sdk);
                    }
                    None => {
                        h.update(&[0]);
                    }
                }
                h.update(&answerer_id.0);
            }
            DepCProbeIdentity::Ready { clang_sha256, sdk_id, answerer_id } => {
                h.update(&[2]);
                h.update(&clang_sha256);
                feed_str(&mut h, sdk_id);
                h.update(&answerer_id.0);
            }
        }
        Hex64::from_bytes(h.finalize())
    }
}

/// Deterministic 64-hex error tag keyed solely by the semantic failure class (never by diagnostic
/// prose or machine paths, Rule 21).
pub(crate) fn probe_error_hex(kind: crate::scripts::ProbeErrorKind) -> Hex64 {
    let mut h = blaze_blake3::Hasher::new();
    h.update(b"blaze-native-dep-probe-error-v1\0");
    h.update(&[kind.tag()]);
    Hex64::from_bytes(h.finalize())
}

/// Computes the deterministic 64-hex probe/pin identity directly from `spawn` and `c_probes`,
/// bounding any live answerer inspection under `cx`.
pub(crate) fn dep_probe_identity_from_setting(
    cx: &bstd::cx::Cx,
    host: &str,
    spawn: &SpawnSetting,
    c_probes: Option<&blaze_proc_macro::probe_clang::CProbeSetting>,
    env_sdk_id: Option<&str>,
    alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<Hex64, crate::scripts::ProbeSetupError> {
    let c_probe = match c_probes {
        None => DepCProbeIdentity::Disabled,
        Some(blaze_proc_macro::probe_clang::CProbeSetting::Unavailable(_)) => {
            DepCProbeIdentity::Unavailable {
                clang_sha256: blaze_proc_macro::probe_clang::active_clang_pin(host),
                sdk_id: env_sdk_id,
                answerer_id: blaze_proc_macro::probe_clang::default_answerer_strategy_id(),
            }
        }
        Some(blaze_proc_macro::probe_clang::CProbeSetting::Ready(ready)) => {
            let answerer_id = ready.answerer_id_in_cx(cx, alloc).map_err(|error| {
                let mut msg = blaze_own::String::new_in(shared);
                let _ = write!(msg, "computing live C-probe answerer identity: {error}");
                crate::scripts::ProbeSetupError::new(crate::scripts::ProbeErrorKind::AnswererIdentity, msg)
            })?;
            DepCProbeIdentity::Ready {
                clang_sha256: ready.clang_sha256,
                sdk_id: ready.sdk_id.as_ref(),
                answerer_id,
            }
        }
    };
    Ok(DepProbeIdentity { host, pins: spawn.pins.as_ref(), c_probe }.hex())
}

fn verify_dep_probe_unchanged(
    expected: Hex64,
    current: Hex64,
    unit_name: &str,
    alloc: Alloc<'_>,
) -> Result<(), SelfCompileError> {
    if current == expected {
        return Ok(());
    }
    let mut msg = blaze_own::String::new_in(alloc);
    let _ = write!(
        msg,
        "live C-probe answerer or derived-fact pin identity changed during native self-compilation of {unit_name} (keyed {}, now {}); refusing to publish under stale key",
        expected.as_str(),
        current.as_str()
    );
    Err(SelfCompileError::HostToolUnavailable(msg.as_str().into()))
}

fn revalidate_dep_probes(
    cx: &bstd::cx::Cx,
    probes: crate::scripts::CommandProbes<'_>,
    expected: Hex64,
    unit_name: &str,
    alloc: Alloc<'_>,
) -> Result<(), SelfCompileError> {
    let current = probes.dep_probe_identity_hex(cx).map_err(|e| {
        let mut msg = blaze_own::String::new_in(alloc);
        let _ = write!(msg, "revalidating live C-probe identity of {unit_name}: {e}");
        SelfCompileError::HostToolUnavailable(msg.as_str().into())
    })?;
    verify_dep_probe_unchanged(expected, current, unit_name, alloc)
}

/// Folds `probes_hex` into an existing 64-hex `deps_hex` digest (Rule 21).
fn fold_dep_probes_hex(deps_hex: &str, probes_hex: &str) -> Hex64 {
    let mut h = blaze_blake3::Hasher::new();
    h.update(deps_hex.as_bytes());
    h.update(b"\ndep-probes ");
    h.update(probes_hex.as_bytes());
    Hex64::from_bytes(h.finalize())
}

/// Folds `probes_hex` into an optional build-script `deps` digest, allocating the result in `frame`.
pub(crate) fn fold_dep_probes_opt<'f>(
    deps: Option<&str>,
    probes_hex: &str,
    frame: &'f bstd::mem::Frame,
) -> &'f str {
    let base = deps.unwrap_or("");
    let folded = fold_dep_probes_hex(base, probes_hex);
    frame.alloc_str(folded.as_str())
}

/// Returns whether `root_unit`'s host-unit dependency closure executes at least one dependency
/// build script (`run_dep_build_script`).
pub(crate) fn unit_has_dep_build_scripts(
    graph: &UnitGraph<'_>,
    root_unit: UnitId,
    is_proc_macro: bool,
    shared: SharedAlloc<'static>,
) -> Result<bool, crate::scripts::ProbeSetupError> {
    if graph.units.get(root_unit.index()).is_none() {
        let mut msg = blaze_own::String::new_in(shared);
        let _ = write!(msg, "root unit {} out of range in UnitGraph (len {})", root_unit.0, graph.units.len());
        return Err(crate::scripts::ProbeSetupError::new(
            crate::scripts::ProbeErrorKind::RootUnitMissing,
            msg,
        ));
    }
    let frame = Frame::new(Tag::Other).map_err(|_| {
        crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::FrameReserve,
            "failed to reserve frame for dependency build-script scan",
            shared,
        )
    })?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut visited = crate::guarded::Scratch::with_capacity(graph.units.len());
        visited.resize(graph.units.len(), false);
        let mut stack = crate::guarded::Scratch::new();
        stack.push(root_unit);
        while let Some(uid) = stack.pop() {
            let Some(slot) = visited.get_mut(uid.index()) else {
                continue;
            };
            if *slot {
                continue;
            }
            *slot = true;
            let Some(u) = graph.units.get(uid.index()) else {
                continue;
            };
            if !(uid == root_unit && !is_proc_macro) && u.build_script.is_some() {
                return Ok(true);
            }
            for dep in u.deps.iter() {
                if graph
                    .units
                    .get(dep.unit.index())
                    .is_some_and(|du| matches!(du.kind, UnitKind::Lib | UnitKind::ProcMacro))
                {
                    stack.push(dep.unit);
                }
            }
        }
        Ok(false)
    }
}

/// Recorded safety classification published as `<module_dir>/safety` alongside `script.bin` /
/// `module.dylib` so runtime loaders (`blaze-proc-macro` `native_unit.rs` / `host.rs`) route each
/// module automatically to the right execution tier:
/// - `VerifiedSafe`: fast in-process execution (`InProcVerifiedSafe`).
/// - `MemUnsafeOnly`: OS-confined zero-ambient-FS worker / traced child (`ConfinedWorker` / `TracedConfinedChild`).
/// - `NativeFfi`: OS-confined worker / hermetic native jail (`ConfinedWorker` / `HermeticNative`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PublishedSafety {
    VerifiedSafe { closure_proof: ContentId },
    MemUnsafeOnly,
    NativeFfi,
}

impl PublishedSafety {
    fn from_proof(safety: &blaze_build_script::safety::ScriptSafety) -> Self {
        match *safety {
            blaze_build_script::safety::ScriptSafety::VerifiedSafe { closure_proof, .. } => {
                PublishedSafety::VerifiedSafe { closure_proof }
            }
            blaze_build_script::safety::ScriptSafety::MemUnsafeOnly { .. } => {
                PublishedSafety::MemUnsafeOnly
            }
            blaze_build_script::safety::ScriptSafety::NativeFfi { .. } => PublishedSafety::NativeFfi,
        }
    }

    fn format_marker(&self) -> std::string::String {
        match self {
            PublishedSafety::VerifiedSafe { closure_proof } => {
                let hex_buf = crate::native_sysroot::hex_bytes_buf(&closure_proof.0);
                let hex = core::str::from_utf8(&hex_buf).unwrap_or("");
                std::format!("verified-safe {hex}\n")
            }
            PublishedSafety::MemUnsafeOnly => std::string::String::from("mem-unsafe-only\n"),
            PublishedSafety::NativeFfi => std::string::String::from("native-ffi\n"),
        }
    }
}

/// Edge-read host environment values threaded from `FetchEnv` into native module self-compilation
/// (Rule 75: zero ambient `env::var` or `current_exe` reads inside worker tasks).
#[derive(Clone, Copy)]
pub(crate) struct NativeHostEnv<'a> {
    pub exe_dir: Result<&'a str, crate::fetch::ExeDirWhy>,
    pub shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode,
    pub cert_file: Option<&'a str>,
    pub cert_dir: Option<&'a str>,
    pub linux_sysroot_env: crate::sdk::LinuxSysrootEnv<'a>,
}

impl Default for NativeHostEnv<'_> {
    fn default() -> Self {
        Self {
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
            cert_file: None,
            cert_dir: None,
            linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
        }
    }
}

/// Immutable inputs borrowed from the coordinator for on-demand native self-compilation.
#[derive(Clone, Copy)]
pub(crate) struct CompileInputs<'a> {
    pub reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    /// Decodable host `UnitGraph` section bytes (`graph_payload::sections(payload)?.graph`).
    pub graph: &'a [u8],
    /// Raw `Cargo.lock` bytes, alive for the duration of the command.
    pub lock: &'a [u8],
    /// Resolved checkout root on disk; `None` in simulated test worlds (no on-disk self-compile).
    pub checkout: Option<&'a blaze_proc_macro::script_sandbox::RealRoot>,
    /// Workspace members and external path packages by lock id.
    pub members: &'a [(LockId, &'a str, blaze_world::PathKind)],
    /// Running binary's producer identities (Rule 21, Rule 52): keys `<store>/native-sysroot-v1/`
    /// and the internal LIR/native code builder.
    pub producers: Producers,
    /// Monotonic command clock for bounded channel waits and live progress throttling (Rule 75).
    pub clock: &'a bstd::clock::Clock,
    /// Process heap for `Maker` tables (reclaimed when `Maker` drops).
    pub heap: &'static blaze_own::Heap,
    /// Shared command-level lazy C-probe and derived-fact pin holder.
    pub probes: Option<crate::scripts::CommandProbes<'a>>,
    /// Edge-read host executable dir, offline policy, and TLS cert locations (Rule 75).
    pub host_env: NativeHostEnv<'a>,
    /// Optional pool-slot budget reserved by `engine_scripts` (`1` coordinator thread +
    /// `reserved.saturating_sub(1)` `CodePool` workers). `None` uses `cx.workers()`.
    pub worker_budget: Option<usize>,
}

#[derive(Clone, Copy)]
struct DepScriptProbes<'a> {
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    shared: Option<crate::scripts::CommandProbes<'a>>,
    expected_probes: Option<Hex64>,
    wave: &'a NativeWaveCache,
    host_env: NativeHostEnv<'a>,
    worker_budget: Option<usize>,
}

impl<'a> DepScriptProbes<'a> {
    fn from_inputs(inputs: CompileInputs<'a>, wave: &'a NativeWaveCache) -> Self {
        Self {
            reflect_patches: inputs.reflect_patches,
            shared: inputs.probes,
            expected_probes: None,
            wave,
            host_env: inputs.host_env,
            worker_budget: inputs.worker_budget,
        }
    }

    fn with_expected(self, expected_probes: Option<Hex64>) -> Self {
        Self { expected_probes, ..self }
    }
}

/// Builds a strictly hermetic [`SpawnSetting`] carrying only the derived-fact pins from `spawn`
/// (never `hvbox_allowed`, ambient `tools`, or `userland`), or [`SpawnSetting::off`] when absent.
pub(crate) fn dep_script_spawn_setting(spawn: Option<&SpawnSetting>) -> SpawnSetting {
    match spawn.and_then(|s| s.pins.as_ref()) {
        Some(pins) => SpawnSetting::facts_only(blaze_proc_macro::spawn_route::FactPins {
            clang_version_text: pins.clang_version_text.as_str().into(),
            macos_product_version: pins.macos_product_version.as_str().into(),
            macos_build_version: pins.macos_build_version.as_str().into(),
        }),
        None => SpawnSetting::off(),
    }
}

/// Native proc-macro shim compiled into each dylib before the host toolchain crates.
///
/// Implements the exact `BlazePmHostCallbacks` ABI consumed by `blaze_proc_macro::host::Runtime`:
/// - `CURRENT_HOST` is stored in a `std::thread_local!` cell guarded by a RAII `HostGuard`, so
///   concurrent worker threads invoking the same `dlopen`'d shared library never race.
/// - `getenv` overrides `libc::getenv` inside the dylib (via `export_override_crates = &[shim_crate]`)
///   and routes every `std::env::var` read through `CURRENT_HOST -> env_var` so individual env reads
///   are tracked for incremental keys. When `CURRENT_HOST` is null, returns null (Rule 3: no ambient
///   fallback to host `libc::getenv`).
/// - `blaze_proc_macro_expand` wraps expansion in `panic::catch_unwind` so a panicking proc macro
///   never unwinds across the `extern "C"` FFI boundary.
const NATIVE_PROC_MACRO_SHIM: &str = r#"use std::{
    cell::{Cell, RefCell},
    ffi::CStr,
    mem::ManuallyDrop,
    panic::{self, AssertUnwindSafe},
    ptr,
};

#[repr(C)]
pub struct BlazePmHostCallbacks {
    pub ctx: *mut u8,
    pub dispatch: unsafe extern "C" fn(ctx: *mut u8, request: *const u8, len: usize) -> usize,
    pub reply: unsafe extern "C" fn(ctx: *mut u8, into: *mut u8),
    pub output: unsafe extern "C" fn(ctx: *mut u8, bytes: *const u8, len: usize),
    pub env_var: unsafe extern "C" fn(
        ctx: *mut u8,
        name: *const u8,
        len: usize,
        into: *mut u8,
        capacity: usize,
    ) -> isize,
    pub current_dir: unsafe extern "C" fn(
        ctx: *mut u8,
        into: *mut u8,
        capacity: usize,
    ) -> isize,
}

std::thread_local! {
    static CURRENT_HOST: Cell<*const BlazePmHostCallbacks> = const { Cell::new(ptr::null()) };
    static GETENV_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

struct HostGuard {
    prev: *const BlazePmHostCallbacks,
}

impl HostGuard {
    fn enter(host: *const BlazePmHostCallbacks) -> Self {
        let prev = CURRENT_HOST.with(|cell| cell.replace(host));
        Self { prev }
    }
}

impl Drop for HostGuard {
    fn drop(&mut self) {
        CURRENT_HOST.with(|cell| cell.set(self.prev));
    }
}

fn answer(ask: impl Fn(*mut u8, usize) -> isize) -> Option<Vec<u8>> {
    let mut bytes = Vec::<u8>::new();
    loop {
        let len = ask(bytes.as_mut_ptr(), bytes.capacity());
        let len = usize::try_from(len).ok()?;
        if len <= bytes.capacity() {
            unsafe { bytes.set_len(len) };
            return Some(bytes);
        }
        bytes.reserve_exact(len);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn getenv(name: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    if name.is_null() {
        return ptr::null_mut();
    }
    let host_ptr = CURRENT_HOST.with(|cell| cell.get());
    if host_ptr.is_null() {
        return ptr::null_mut();
    }
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    let Some(mut value) = answer(|into, capacity| unsafe {
        let host = &*host_ptr;
        (host.env_var)(host.ctx, name_bytes.as_ptr(), name_bytes.len(), into, capacity)
    }) else {
        return ptr::null_mut();
    };
    value.push(0);
    GETENV_BUF.with(|cell| {
        let Ok(mut slot) = cell.try_borrow_mut() else {
            return ptr::null_mut();
        };
        *slot = value;
        slot.as_mut_ptr().cast()
    })
}

#[repr(C)]
struct Buffer {
    data: *mut u8,
    len: usize,
    capacity: usize,
    reserve: extern "C" fn(Buffer, usize) -> Buffer,
    drop: extern "C" fn(Buffer),
}

impl Buffer {
    fn of(bytes: Vec<u8>) -> Buffer {
        let mut bytes = ManuallyDrop::new(bytes);
        Buffer {
            data: bytes.as_mut_ptr(),
            len: bytes.len(),
            capacity: bytes.capacity(),
            reserve,
            drop: drop_buf,
        }
    }

    unsafe fn into_vec(self) -> Vec<u8> {
        let this = ManuallyDrop::new(self);
        unsafe { Vec::from_raw_parts(this.data, this.len, this.capacity) }
    }
}

extern "C" fn reserve(buffer: Buffer, additional: usize) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    bytes.reserve(additional);
    Buffer::of(bytes)
}

extern "C" fn drop_buf(buffer: Buffer) {
    std::mem::drop(unsafe { buffer.into_vec() });
}

#[repr(C)]
struct Closure {
    call: extern "C" fn(*mut u8, Buffer) -> Buffer,
    env: *mut u8,
}

#[repr(C)]
struct Config {
    input: Buffer,
    dispatch: Closure,
    force_show_panics: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Client {
    run: extern "C" fn(Config) -> Buffer,
}

extern "C" fn call(env: *mut u8, buffer: Buffer) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    if env.is_null() {
        bytes.clear();
        return Buffer::of(bytes);
    }
    let host = unsafe { &*env.cast::<BlazePmHostCallbacks>() };
    let len = unsafe { (host.dispatch)(host.ctx, bytes.as_ptr(), bytes.len()) };
    bytes.clear();
    if len > 0 {
        bytes.reserve(len);
        unsafe {
            (host.reply)(host.ctx, bytes.as_mut_ptr());
            bytes.set_len(len);
        }
    }
    Buffer::of(bytes)
}

fn panicked(message: &str) -> Vec<u8> {
    let len_u64 = u64::try_from(message.len()).unwrap_or(u64::MAX);
    let mut bytes = Vec::with_capacity(10 + message.len());
    bytes.extend_from_slice(&[1, 0]);
    bytes.extend_from_slice(&len_u64.to_le_bytes());
    bytes.extend_from_slice(message.as_bytes());
    bytes
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn blaze_proc_macro_expand(
    host: *const BlazePmHostCallbacks,
    decls: *const &'static [Client],
    index: u32,
    input: *const u8,
    len: usize,
) -> u32 {
    if host.is_null() || decls.is_null() {
        return 1;
    }
    let decls: &'static [Client] = unsafe { *decls };
    let Ok(idx) = usize::try_from(index) else {
        return 1;
    };
    let Some(client) = decls.get(idx).copied() else {
        return 1;
    };
    let input_vec = if len == 0 {
        Vec::new()
    } else {
        if input.is_null() {
            return 1;
        }
        unsafe { std::slice::from_raw_parts(input, len) }.to_vec()
    };
    let _guard = HostGuard::enter(host);
    let env_ptr = host.cast_mut().cast::<u8>();
    let config = Config {
        input: Buffer::of(input_vec),
        dispatch: Closure { call, env: env_ptr },
        force_show_panics: true,
    };
    let res = panic::catch_unwind(AssertUnwindSafe(move || {
        let out_buf = (client.run)(config);
        unsafe { out_buf.into_vec() }
    }));
    let host_ref = unsafe { &*host };
    match res {
        Ok(out) => {
            unsafe { (host_ref.output)(host_ref.ctx, out.as_ptr(), out.len()) };
        }
        Err(payload) => {
            let message = match (payload.downcast_ref::<&str>(), payload.downcast_ref::<String>()) {
                (Some(it), _) => *it,
                (_, Some(it)) => it.as_str(),
                (None, None) => "a payload that is not a string",
            };
            let bytes = panicked(message);
            unsafe { (host_ref.output)(host_ref.ctx, bytes.as_ptr(), bytes.len()) };
        }
    }
    0
}
"#;

#[derive(Clone, Copy)]
struct SelfCompileGrant;

/// Maps fetched package records from `<store>/sources/<hex>` into a `Frame`.
struct PackDir<'f> {
    folder: PathBuf,
    frame: &'f Frame,
}

impl<'f> SourceRecords<'f> for PackDir<'f> {
    fn record(&mut self, source: &blaze_fetch::SourceId<'_>) -> Option<&'f [u8]> {
        let hex = crate::fetch::key_hex(&source.key());
        let hex_str = core::str::from_utf8(&hex).ok()?;
        let path = self.folder.join(hex_str);
        let mapping = blaze_core::Mapping::map_file(&path).ok()?;
        let held: &'f blaze_core::Mapping =
            blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(mapping, self.frame));
        Some(held.bytes())
    }
}

/// `Par` for `resolve_kept` during native module compilation: parallelizes pure `outline_files`
/// across `cx.scope()` via [`crate::native_sysroot::outline_files_parallel`] (accelerating large
/// host deps like `syn` with 100+ files without racing `!Sync` `WorkerNativeSources` in `map`),
/// while keeping macro-expansion (`call_scratch`) and cell-solver (`solve_scratch`) working graphs
/// in dedicated resettable frames with `Tables::by_place` disabled.
struct CompilePar<'c> {
    cx: &'c bstd::cx::Cx,
    workers: core::num::NonZeroU32,
    shared: SharedAlloc<'static>,
    call_frame: RefCell<Frame>,
    solve_frame: RefCell<Frame>,
}

impl<'c> CompilePar<'c> {
    fn new(
        cx: &'c bstd::cx::Cx,
        workers: core::num::NonZeroU32,
        shared: SharedAlloc<'static>,
    ) -> Result<Self, SelfCompileError> {
        let call_frame = Frame::new(Tag::Expand).map_err(|_| {
            SelfCompileError::StoreError("failed to reserve native call scratch frame".into())
        })?;
        let solve_frame = Frame::new(Tag::Nameres).map_err(|_| {
            SelfCompileError::StoreError("failed to reserve native solve scratch frame".into())
        })?;
        Ok(Self {
            cx,
            workers,
            shared,
            call_frame: RefCell::new(call_frame),
            solve_frame: RefCell::new(solve_frame),
        })
    }
}

impl Par for CompilePar<'_> {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
        Serial.map(n, f, out);
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        defaults: blaze_zir::Extensions,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, blaze_zir::file_items::Outline<'a>>,
    ) -> Result<(), blaze_scope::resolve::NamesError<'a>> {
        crate::native_sysroot::outline_files_parallel(
            self.cx,
            self.workers,
            self.shared,
            krate,
            files,
            edition,
            defaults,
            alloc,
            out,
        )
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> Scratch {
        let mut frame = self.call_frame.borrow_mut();
        frame.scope(|f| {
            let erased = Erased::new(f);
            work(erased.arena());
        });
        frame.trim(COMPILE_CALL_SCRATCH_KEEP);
        Scratch::Reset
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let mut solve = self.solve_frame.borrow_mut();
        solve.scope(|f| {
            let erased = Erased::new(f);
            work(erased.handle());
        });
        solve.trim(0);
        self.call_frame.borrow_mut().trim(0);
        Scratch::Reset
    }

    fn track_by_place(&self) -> bool {
        false
    }
}

struct WorkspaceMember<'a> {
    ws_dir: PathBuf,
    ws_prefix: &'a str,
    rel_dir: &'a str,
}

enum CrateOrigin<'a> {
    Virtual { root: &'a str, text: &'a str },
    Checkout { pkg_dir: PathBuf, prefix: &'a str, workspace_member: Option<WorkspaceMember<'a>> },
    Pack { view: PackView<'a>, prefix: &'a str, dir: &'a str },
    Toolchain { view: PackView<'a>, prefix: &'a str },
}

fn is_safe_checkout_rel(rel: &str) -> bool {
    !rel.is_empty()
        && !rel.starts_with('/')
        && !rel.contains('\\')
        && !rel.split('/').any(|seg| seg == "..")
}

/// Immutable, `Sync` source table shared safely across parallel native codegen workers.
struct FrozenNativeSources<'a, 'p> {
    origins: &'a [CrateOrigin<'a>],
    env_facts: &'a [Option<EnvFacts<'a>>],
    editions: &'a [Edition],
    proc_keys: &'a [(usize, CrateItemKey)],
    procs: Option<&'p blaze_proc_macro::hook::ProcMacros<'p>>,
    heap: &'static blaze_own::Heap,
}

struct WorkerNativeSources<'a, 'p, 'w> {
    shared: &'a FrozenNativeSources<'a, 'p>,
    frame: &'w Frame,
    alloc: Alloc<'w>,
    envs: &'w [core::cell::OnceCell<Option<CrateEnv<'w>>>],
}

impl<'a, 'p, 'w> WorkerNativeSources<'a, 'p, 'w>
where
    'a: 'w,
{
    fn new_in(shared: &'a FrozenNativeSources<'a, 'p>, frame: &'w Frame) -> &'w Self {
        let erased: &'w Erased<&'w Frame> = frame.alloc(Erased::new(frame));
        let alloc = erased.handle();
        let mut env_cells: OwnVec<core::cell::OnceCell<Option<CrateEnv<'w>>>, &'w Frame> =
            OwnVec::with_capacity_in(shared.env_facts.len(), frame);
        for _ in 0..shared.env_facts.len() {
            env_cells.push(core::cell::OnceCell::new());
        }
        let envs: &'w [core::cell::OnceCell<Option<CrateEnv<'w>>>] = env_cells.into_bump_slice();
        frame.alloc(Self { shared, frame, alloc, envs })
    }

    fn read_bytes_raw(&self, krate: usize, path: &str) -> Option<&'w [u8]> {
        let origin = self.shared.origins.get(krate)?;
        match origin {
            CrateOrigin::Virtual { root, text } => (path == *root).then_some(text.as_bytes()),
            CrateOrigin::Checkout { pkg_dir, prefix, workspace_member } => {
                let full = if let Some(rel) = path.strip_prefix(*prefix) {
                    if !is_safe_checkout_rel(rel) {
                        return None;
                    }
                    pkg_dir.join(rel)
                } else if let Some(member) = workspace_member
                    && let Some(ws_rel) = path.strip_prefix(member.ws_prefix)
                {
                    if !is_safe_checkout_rel(ws_rel) {
                        return None;
                    }
                    member.ws_dir.join(ws_rel)
                } else {
                    return None;
                };
                let bytes = std::fs::read(&full).ok()?;
                Some(self.frame.alloc_slice_copy(&bytes))
            }
            CrateOrigin::Pack { view, prefix, dir } => {
                let rel = path.strip_prefix(*prefix)?;
                let full_rel = if dir.is_empty() {
                    std::string::String::from(rel)
                } else {
                    std::format!("{dir}/{rel}")
                };
                let entry = view.find_entry(&full_rel)?;
                match entry.read_in(self.frame).ok()? {
                    FileBytes::Borrowed(b) => Some(b),
                    FileBytes::Owned(b) => Some(self.frame.alloc_slice_copy(b.as_slice())),
                }
            }
            CrateOrigin::Toolchain { view, prefix } => {
                let rel = path.strip_prefix(*prefix)?;
                let entry = view.find_entry(rel)?;
                match entry.read_in(self.frame).ok()? {
                    FileBytes::Borrowed(b) => Some(b),
                    FileBytes::Owned(b) => Some(self.frame.alloc_slice_copy(b.as_slice())),
                }
            }
        }
    }

    fn caller_package(&self, krate: usize) -> Option<Arc<blaze_proc_macro::sandbox::Package>> {
        use blaze_proc_macro::package_env::PackageEnv;
        use blaze_proc_macro::sandbox::{Files, ListedBytes, Package};

        let files = match self.shared.origins.get(krate)? {
            CrateOrigin::Checkout { pkg_dir, workspace_member, .. } => match workspace_member {
                Some(member) => Files::Member {
                    workspace: member.ws_dir.clone(),
                    root: ScriptRoot::member(member.rel_dir).ok()?,
                },
                None => Files::Folder(pkg_dir.clone()),
            },
            CrateOrigin::Pack { view, dir, .. } => {
                let shared_alloc = self.shared.heap.shared();
                let mut listed: std::vec::Vec<(std::string::String, ListedBytes)> = std::vec::Vec::new();
                let prefix = if dir.is_empty() { std::string::String::new() } else { std::format!("{dir}/") };
                for entry in view.entries() {
                    let rel = if prefix.is_empty() {
                        entry.path
                    } else if let Some(rest) = entry.path.strip_prefix(&prefix) {
                        rest
                    } else {
                        continue;
                    };
                    if let Ok(fb) = entry.read_in(self.frame) {
                        let slice = fb.as_slice();
                        let mut owned: OwnVec<u8, SharedAlloc<'static>> =
                            OwnVec::with_capacity_in(slice.len(), shared_alloc);
                        owned.extend_from_slice(slice);
                        listed.push((rel.to_owned(), ListedBytes::Owned(owned)));
                    }
                }
                listed.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                Files::Listed(Arc::from(listed))
            }
            CrateOrigin::Virtual { .. } | CrateOrigin::Toolchain { .. } => {
                Files::Listed(Arc::from(std::vec::Vec::new()))
            }
        };
        let pkg = match self.crate_env(krate) {
            Some(env) => crate::proc_env::unit_package(env, files).ok()?,
            None => Package::new(files, PackageEnv::default()).ok()?,
        };
        Some(Arc::new(pkg))
    }
}

impl<'a, 'p, 'w> SourceTexts<'w> for WorkerNativeSources<'a, 'p, 'w>
where
    'a: 'w,
{
    fn read(&self, krate: usize, path: &str) -> Option<&'w str> {
        let bytes = self.read_bytes_raw(krate, path)?;
        core::str::from_utf8(bytes).ok()
    }

    fn read_data(&self, krate: usize, _from: &str, path: &str) -> Option<&'w [u8]> {
        self.read_bytes_raw(krate, path)
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'w>> {
        let cell = self.envs.get(krate)?;
        cell.get_or_init(|| {
            let facts = (*self.shared.env_facts.get(krate)?)?;
            CrateEnv::of(facts, self.alloc).ok()
        })
        .as_ref()
    }

    fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
        self.shared
            .proc_keys
            .iter()
            .find(|(idx, _)| *idx == krate)
            .map(|(_, key)| *key)
    }

    fn run_proc_macro<'b>(
        &self,
        krate: usize,
        def: &blaze_expand::MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        let Some(procs) = self.shared.procs else {
            return Err(blaze_expand::HostError {
                ask: blaze_expand::HostAsk::ProcMacro,
                why: blaze_expand::HostWhy::Refused,
            });
        };
        let edition = self.shared.editions.get(krate).copied().unwrap_or(Edition::E2021);
        let Some(package) = self.caller_package(krate) else {
            return Err(blaze_expand::HostError {
                ask: blaze_expand::HostAsk::ProcMacro,
                why: blaze_expand::HostWhy::Refused,
            });
        };
        procs.run(def, &call, edition, &package, alloc)
    }
}

fn toolchain_env_facts<'a>(crate_name: &'a str, read_folder: &'a str) -> EnvFacts<'a> {
    EnvFacts {
        crate_name,
        package: None,
        bin: None,
        seen: SeenRoot::Package,
        read_folder,
        build_script: false,
        script: None,
        test_or_bench: false,
        bin_exes: BinNames::NONE,
        meta: None,
    }
}

/// Immutable, `Sync` frozen resolved crate records shared across parallel native codegen workers
/// (pre-verified `NamesRecord`/`ItemsRecord` proofs per Rule 74, zero-copy `mmap` expansion tables
/// per Rule 51).
struct FrozenKeptRecords<'a> {
    names: &'a [&'a [u8]],
    names_proofs: &'a [Option<blaze_scope::names_record::Verified<'a>>],
    items: &'a [&'a [u8]],
    items_proofs: &'a [Option<blaze_scope::items_record::VerifiedItems<'a>>],
    proc_macros: &'a [bool],
    files: &'a [&'a [(&'a str, &'a str)]],
    tc_packs: &'a [Option<PackView<'a>>],
    expansions: &'a [&'a [(LibKey, &'a str)]],
    origins: &'a [&'a [(LibKey, &'a [u8])]],
    mapped_expansions: &'a [Option<&'a [u8]>],
}

const _: fn() = || {
    fn assert_sync<T: Sync>() {}
    assert_sync::<FrozenKeptRecords<'_>>();
    assert_sync::<FrozenNativeSources<'_, '_>>();
};

struct WorkerKeptRecords<'a, 'w> {
    shared: &'a FrozenKeptRecords<'a>,
    frame: &'w Frame,
}

impl<'a, 'w> Load<'w> for WorkerKeptRecords<'a, 'w>
where
    'a: 'w,
{
    fn names(&self, krate: usize) -> Option<&'w [u8]> {
        self.shared.names.get(krate).copied()
    }

    fn names_verified(&self, krate: usize) -> Option<blaze_scope::names_record::Verified<'w>> {
        self.shared.names_proofs.get(krate).copied().flatten()
    }

    fn items(&self, krate: usize) -> Option<&'w [u8]> {
        self.shared.items.get(krate).copied()
    }

    fn items_verified(&self, krate: usize) -> Option<blaze_scope::items_record::VerifiedItems<'w>> {
        self.shared.items_proofs.get(krate).copied().flatten()
    }

    fn proc_macro(&self, krate: usize) -> Option<bool> {
        self.shared.proc_macros.get(krate).copied()
    }

    fn file(
        &self,
        krate: usize,
        path: blaze_scope::package_path::PackagePath<'_>,
    ) -> Option<&'w str> {
        if let Some(table) = self.shared.files.get(krate)
            && let Ok(idx) = table.binary_search_by_key(&path.as_str(), |(p, _)| *p)
            && let Some(&(_, text)) = table.get(idx)
        {
            return Some(text);
        }
        let pack = self.shared.tc_packs.get(krate).copied().flatten()?;
        let entry = pack.find_entry(path.as_str())?;
        let bytes: &'w [u8] = match entry.read_in(self.frame).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => self.frame.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }

    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'w>> {
        if let Some(mapped) = self.shared.mapped_expansions.get(krate).copied().flatten() {
            return crate::native_sysroot::lookup_mapped_expansion_v2(mapped, call);
        }
        let exp_table = self.shared.expansions.get(krate)?;
        let idx = exp_table.binary_search_by_key(&call, |(k, _)| *k).ok()?;
        let &(_, text) = exp_table.get(idx)?;
        let origins = self
            .shared
            .origins
            .get(krate)
            .and_then(|ot| {
                let oidx = ot.binary_search_by_key(&call, |(k, _)| *k).ok()?;
                ot.get(oidx).map(|&(_, b)| b)
            })
            .map(|bytes| {
                if bytes.is_empty() {
                    (&[][..], &[][..])
                } else {
                    blaze_scope::expansion_origins::split(bytes).unwrap_or((&[][..], &[][..]))
                }
            });
        Some(LoadedExpansion { text, origins })
    }
}

/// Per-crate singleflight slot for [`NativeImplShelf`]: lock-free read once published via
/// `bstd::sync::PublishOnce`, serialized on first miss via a named `BlazeLock`.
struct ImplShelfSlot {
    value: bstd::sync::PublishOnce<Option<VerifiedImplTables>>,
    build_lock: BlazeLock<()>,
}

/// On-demand, lock-free-on-hit [`ShelfSource`] serving verified 16-byte-aligned `bzimpl3` impl
/// tables to every `NativeCompileFactory` worker epoch and `coord_nr` (eliminating per-worker,
/// per-epoch whole-crate `Buckets::admit` scans across `core`/`alloc`/`std`/`syn`/`quote`).
///
/// Each crate slot uses [`ImplShelfSlot`] for per-crate singleflight:
/// 1. Only crates actually probed by a compiled body ever load or build their impl tables.
/// 2. Shareable crates (host toolchain crates + immutable crates.io host dependencies) hit
///    `WaveImplTablesCache` in O(1), else zero-copy mmap `<store>/native-code-v1/impls/<key>.bin`
///    (verified once by BLAKE3 + `check_framed`), else build once via `impl_tables_task` and
///    publish to both RAM and disk.
/// 3. Non-shareable crates (workspace root/member crates and injected shims) build once per
///    compile in memory and never persist across commands.
struct NativeImplShelf<'a, 'w> {
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    kept: &'a FrozenKeptRecords<'a>,
    shareable: OwnVec<bool, SharedAlloc<'static>>,
    disk_paths: OwnVec<Option<PathBuf>, SharedAlloc<'static>>,
    wave_cache: Option<&'w WaveImplTablesCache>,
    slots: OwnVec<ImplShelfSlot, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
    mem_hits: core::sync::atomic::AtomicUsize,
    disk_hits: core::sync::atomic::AtomicUsize,
    builds: core::sync::atomic::AtomicUsize,
}

impl<'a, 'w> NativeImplShelf<'a, 'w> {
    #[expect(clippy::too_many_arguments, reason = "explicit shelf dependencies over immutable keys, kept records, and optional wave cache")]
    fn new(
        store: &Path,
        producers: &Producers,
        keys: &'a [CrateItemKey],
        crate_names: &'a [&'a str],
        kept: &'a FrozenKeptRecords<'a>,
        shareable_deps: &[bool],
        untrusted_count: usize,
        shim_idx: Option<usize>,
        wave_cache: Option<&'w WaveImplTablesCache>,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let mut tc_keys: OwnVec<CrateItemKey, SharedAlloc<'static>> = OwnVec::new_in(shared);
        for (idx, &k) in keys.iter().enumerate() {
            if idx >= untrusted_count && Some(idx) != shim_idx {
                tc_keys.push(k);
            }
        }
        let mut shareable = OwnVec::with_capacity_in(keys.len(), shared);
        let mut disk_paths = OwnVec::with_capacity_in(keys.len(), shared);
        let mut slots = OwnVec::with_capacity_in(keys.len(), shared);
        for (idx, &k) in keys.iter().enumerate() {
            let is_tc = idx >= untrusted_count && Some(idx) != shim_idx;
            let is_dep = idx < untrusted_count && shareable_deps.get(idx).copied().unwrap_or(false);
            let is_shareable = is_tc || is_dep;
            shareable.push(is_shareable);
            if is_shareable {
                disk_paths.push(Some(native_impl_tables_cache_path(
                    store,
                    producers,
                    tc_keys.as_slice(),
                    k,
                )));
            } else {
                disk_paths.push(None);
            }
            slots.push(ImplShelfSlot {
                value: bstd::sync::PublishOnce::new(),
                build_lock: BlazeLock::new("native_compile.impl_shelf.slot", ()),
            });
        }
        Self {
            keys,
            crate_names,
            kept,
            shareable,
            disk_paths,
            wave_cache,
            slots,
            shared,
            mem_hits: core::sync::atomic::AtomicUsize::new(0),
            disk_hits: core::sync::atomic::AtomicUsize::new(0),
            builds: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    fn load_or_build(&self, ci: usize, krate: CrateItemKey) -> Option<VerifiedImplTables> {
        let is_shareable = self.shareable.get(ci).copied().unwrap_or(false);
        if is_shareable {
            if let Some(hit) = self.wave_cache.and_then(|c| c.get(krate)) {
                self.mem_hits.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                return Some(hit);
            }
            if let Some(path) = self.disk_paths.get(ci).and_then(Option::as_deref)
                && let Some(loaded) = load_verified_impl_tables_from_disk(path, krate)
            {
                self.disk_hits.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                if let Some(c) = self.wave_cache {
                    c.insert(krate, loaded.clone());
                }
                return Some(loaded);
            }
        }
        let frame = Frame::with_reserve(256 << 20, Tag::Infer).ok()?;
        let erased: &Erased<&Frame> = frame.alloc(Erased::new(&frame));
        let alloc = erased.handle();
        let worker_load: &WorkerKeptRecords<'a, '_> =
            frame.alloc(WorkerKeptRecords { shared: self.kept, frame: &frame });
        let log: &Log<'_> = frame.alloc(Log::new(self.crate_names, alloc));
        let records: &Records<'_> =
            frame.alloc(Records::new(self.keys, worker_load, log, &frame, alloc));
        let mut rows = OwnVec::new_in(alloc);
        if !NamesSource::each_impl_row(records, ci, &mut |row| rows.push(row)) {
            return None;
        }
        let done = impl_tables_task(records, ci, rows.as_slice(), alloc);
        if done.failed.is_some() || done.name != impl_tables_name(krate) {
            return None;
        }
        let tables = done.records?;
        let row_idx = ImplTables::row_index_of(&tables, rows.as_slice(), alloc);
        let raw = ImplTables::framed_with_rows(&tables, row_idx.as_slice(), alloc);
        if !raw.len().is_multiple_of(16) {
            return None;
        }
        let mapping = blaze_core::Mapping::copy(raw.as_slice());
        if check_framed(krate, mapping.bytes()).is_err() {
            return None;
        }
        let payload_len = mapping.bytes().len();
        let built = VerifiedImplTables { mapping, payload_len };
        self.builds.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        if is_shareable {
            if let Some(c) = self.wave_cache {
                c.insert(krate, built.clone());
            }
            if let Some(path) = self.disk_paths.get(ci).and_then(Option::as_deref) {
                save_verified_impl_tables_to_disk(path, krate, built.bytes(), self.shared);
            }
        }
        Some(built)
    }
}

impl ShelfSource for NativeImplShelf<'_, '_> {
    fn framed(&self, krate: CrateItemKey) -> Option<&[u8]> {
        let ci = self.keys.iter().position(|&k| k == krate)?;
        let slot = self.slots.get(ci)?;
        if let Some(ready) = slot.value.get() {
            return ready.as_ref().map(VerifiedImplTables::bytes);
        }
        let _guard = slot.build_lock.lock();
        if let Some(ready) = slot.value.get() {
            return ready.as_ref().map(VerifiedImplTables::bytes);
        }
        let built = self.load_or_build(ci, krate);
        let _ = slot.value.set(built);
        slot.value.get().and_then(|opt| opt.as_ref().map(VerifiedImplTables::bytes))
    }
}

struct NativeCompileFactory<'a, 'p, 's, 'c> {
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    lang_crates: &'a [usize],
    kept: &'a FrozenKeptRecords<'a>,
    sources: &'a FrozenNativeSources<'a, 'p>,
    impl_shelf: &'s NativeImplShelf<'a, 'c>,
    builder: Builder,
    maker_entry: Option<ItemKey>,
    maker_start: MakerStart,
    shim_override: Option<usize>,
    heap: &'static blaze_own::Heap,
}

impl<'a, 'p, 's, 'c> crate::code_pool::WorkerSource for NativeCompileFactory<'a, 'p, 's, 'c> {
    type Grant = SelfCompileGrant;
    type Typing<'w> = SharedTyping<AlwaysCheck>
    where
        Self: 'w;
    type PendingBatch = ();

    fn open_epoch<'w>(
        &'w self,
        _worker: usize,
        _wcx: &'w bstd::cx::Cx,
        frame: &'w Frame,
        shared_front: &SharedLazyFrontHandle,
        _procs: crate::job_texts::Procs<'w>,
    ) -> Result<
        crate::code_pool::WorkerEpochParts<'w, Self::Typing<'w>>,
        crate::code_pool::WorkerInitError,
    > {
        let erased: &'w Erased<&'w Frame> = frame.alloc(Erased::new(frame));
        let alloc = erased.handle();
        let worker_load: &'w WorkerKeptRecords<'a, 'w> =
            frame.alloc(WorkerKeptRecords { shared: self.kept, frame });
        let log: &'w Log<'w> = frame.alloc(Log::new(self.crate_names, alloc));
        let records: &'w Records<'w> =
            frame.alloc(Records::new(self.keys, worker_load, log, frame, alloc));
        let worker_sources = WorkerNativeSources::new_in(self.sources, frame);
        let body_sources: &'w Sourced<'w, WorkerNativeSources<'a, 'p, 'w>> =
            frame.alloc(Sourced(worker_sources));
        let names = NamesRecords {
            records,
            frame,
            lang_crates: self.lang_crates,
            body_sources: Some(body_sources),
            impl_shelf: Some(self.impl_shelf),
        };
        let typing = SharedTyping::new(AlwaysCheck, shared_front, self.heap.alloc());
        Ok(crate::code_pool::WorkerEpochParts { names, typing })
    }

    fn builder(&self) -> &Builder {
        &self.builder
    }

    fn maker_entry(&self) -> Option<ItemKey> {
        self.maker_entry
    }

    fn maker_start(&self) -> MakerStart {
        self.maker_start
    }

    fn make_watch(&self) -> Option<blaze_ladder::run::make_one::MakeWatch<'static>> {
        Some(crate::run_parent::command_make_watch())
    }

    fn export_override_crates(&self) -> Option<&[usize]> {
        // Register the injected native proc-macro shim crate as an export-override crate on
        // EVERY worker epoch so `libc::getenv` binds to `blaze_native_pm_shim::getenv` ->
        // `CURRENT_HOST -> env_var` regardless of which worker compiles a body.
        self.shim_override.as_ref().map(core::slice::from_ref)
    }

    fn epoch_budget(&self) -> WorkerEpochBudget {
        NATIVE_COMPILE_EPOCH_BUDGET
    }
}

fn syntax_edition(e: edition::PackageEdition) -> Edition {
    match e.syntax {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        edition::Edition::Edition2024 => Edition::E2024,
    }
}

fn host_platform() -> Option<Platform> {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        Some(Platform::MacosArm64)
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        Some(Platform::LinuxArm64)
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        Some(Platform::LinuxX86_64)
    }
    #[cfg(not(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64")
    )))]
    {
        None
    }
}

fn native_builder(producers: &Producers) -> Result<Builder, SelfCompileError> {
    crate::run_parent::isa()
        .and_then(|isa| crate::run_parent::builder_for(
            "2024",
            OverflowChecks::Off,
            blaze_ladder::run::Panic::Unwind,
            producers.get::<CodeBuilder>(),
            isa,
        ))
        .map_err(|e| SelfCompileError::Failed(std::format!("building native host code: {e}")))
}

fn sorted_features_match(unit: &Unit<'_>, want_sorted: &[&str]) -> bool {
    if unit.features.len() != want_sorted.len() {
        return false;
    }
    let mut got: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    got.sort_unstable();
    got.as_slice() == want_sorted
}

/// Typed self-compilation failure so callers can distinguish unsupported native/host requirements
/// from transient store errors and general compiler failures.
#[derive(Debug)]
pub(crate) enum SelfCompileError {
    /// Unsupported native/host feature (e.g., external native C archive or tool dependency not
    /// linked by pure-Rust self-compilation).
    Tier2Unsupported {
        module: std::string::String,
        symbol: std::string::String,
        detail: std::string::String,
    },
    /// Transient filesystem or allocation error outside the task's key. Callers return
    /// `Did::Hole` and never persist it as a cached module failure.
    StoreError(std::string::String),
    /// Missing host tool or host environment setup failure (e.g. `blaze-fact-shim` missing beside
    /// `blaze`, clang/SDK shelf unavailable, jobserver/probe setup failure): outside the crate's
    /// deterministic inputs, so callers return `Did::Hole` and NEVER persist it as a cached
    /// `MacroModule` / `ScriptModule` refusal record (Issue #3075, Rule 21).
    HostToolUnavailable(std::string::String),
    /// Transient timeout or cancellation waiting on a concurrency gate, singleflight leader, or
    /// worker deadline: a property of machine load/scheduling rather than crate inputs, so callers
    /// return `Did::Hole` and NEVER persist it as a cached refusal record (Issue #3379, Rule 21).
    TimedOut(blaze_own::String<SharedAlloc<'static>>),
    /// A module lease failed before compilation. Keep cancellation and wait-limit
    /// failures distinguishable from lock-file I/O without parsing diagnostics.
    Flight(crate::single_flight::FlightError),
    /// Any compilation, resolution, linking, validation, or publication failure.
    Failed(std::string::String),
}

pub(crate) fn single_flight_proc_macro<T>(
    store: &Path,
    key: &str,
    probe: impl FnMut() -> Result<Option<T>, SelfCompileError>,
    compile: impl FnOnce() -> Result<T, SelfCompileError>,
) -> Result<T, SelfCompileError> {
    native_module_flight(store, CompileMode::ProcMacro, key, probe, compile)
}

// OsSingleFlight probes before trying the lock and again while holding it.
fn native_module_flight<T>(
    store: &Path,
    mode: CompileMode,
    key: &str,
    mut probe: impl FnMut() -> Result<Option<T>, SelfCompileError>,
    compile: impl FnOnce() -> Result<T, SelfCompileError>,
) -> Result<T, SelfCompileError> {
    use crate::single_flight::{FlightKey, FlightKind, FlightRunError, OsSingleFlight};
    let (kind, domain) = match mode {
        CompileMode::BuildScript => (FlightKind::ScriptKey, "blaze-cli build script flight 1"),
        CompileMode::ProcMacro => (FlightKind::ProcMacroKey, "blaze-cli proc macro flight 1"),
    };
    let flight = OsSingleFlight::new(store.to_path_buf(), Default::default());
    let flight_key = FlightKey { kind, digest: ContentId::of(domain, key.as_bytes()).0 };
    flight.execute_or_wait(
        flight_key,
        || probe().map_err(FlightRunError::Compile),
        || compile().map_err(FlightRunError::Compile),
    ).map_err(|error| match error {
        FlightRunError::Compile(error) => error,
        FlightRunError::Flight(error) => SelfCompileError::Flight(error),
    })
}

impl SelfCompileError {
    fn unsupported_host(module: &str, detail: std::string::String) -> Self {
        Self::Tier2Unsupported { module: module.into(), symbol: std::string::String::new(), detail }
    }

    fn export(module: &str, context: &str, error: blaze_export::ExportError) -> Self {
        use blaze_export::ExportError;
        let detail = std::format!("{context} export failed: {error}");
        match error {
            ExportError::UnsupportedPlatform | ExportError::Hosted { .. } => Self::unsupported_host(module, detail),
            ExportError::IncompleteWorker { .. } => Self::StoreError(detail),
            _ => Self::Failed(detail),
        }
    }

    pub(crate) fn is_tier2(&self) -> bool {
        matches!(self, SelfCompileError::Tier2Unsupported { .. })
    }

    pub(crate) fn is_timed_out(&self) -> bool {
        use crate::single_flight::FlightError;
        matches!(self, Self::TimedOut(_) | Self::Flight(FlightError::Cancelled | FlightError::WaitLimit { .. }))
    }

    pub(crate) fn is_hole(&self) -> bool {
        matches!(
            self,
            SelfCompileError::StoreError(_)
                | SelfCompileError::Flight(_)
                | SelfCompileError::HostToolUnavailable(_)
                | SelfCompileError::TimedOut(_)
        )
    }
}

impl core::fmt::Display for SelfCompileError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SelfCompileError::Tier2Unsupported { module, symbol, detail } => {
                if symbol.is_empty() {
                    write!(
                        f,
                        "unsupported native/host feature in `{module}` ({detail}; no rustc fallback, rules 1 & 3)"
                    )
                } else {
                    write!(
                        f,
                        "unsupported native symbol `{symbol}` in `{module}` ({detail}; no rustc fallback, rules 1 & 3)"
                    )
                }
            }
            SelfCompileError::TimedOut(msg) => f.write_str(msg.as_str()),
            SelfCompileError::Flight(error) => core::fmt::Display::fmt(error, f),
            SelfCompileError::StoreError(msg)
            | SelfCompileError::HostToolUnavailable(msg)
            | SelfCompileError::Failed(msg) => f.write_str(msg),
        }
    }
}

impl From<std::string::String> for SelfCompileError {
    fn from(value: std::string::String) -> Self {
        SelfCompileError::Failed(value)
    }
}

fn with_native_inputs<T>(
    inputs: CompileInputs<'_>,
    run: impl FnOnce(&Frame, &UnitGraph<'_>, &Lock<'_>) -> Result<T, SelfCompileError>,
) -> Result<T, SelfCompileError> {
    let frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError(std::string::String::from("failed to reserve native compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let lock = Lock::read(inputs.lock, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("Cargo.lock parse failed: {e}")))?;
    run(&frame, &decoded.graph, &lock)
}

fn select_build_script_unit(
    graph: &UnitGraph<'_>,
    script_id: UnitId,
    package: &str,
    version: &str,
    want_sorted: &[&str],
    frame: &Frame,
) -> Result<UnitId, SelfCompileError> {
    if let Some(u) = graph.units.get(script_id.index())
        && u.kind == UnitKind::BuildScript
        && u.name.as_str() == package
        && u.version.as_str() == version
        && sorted_features_match(u, want_sorted)
    {
        return Ok(script_id);
    }
    Err(SelfCompileError::Failed(
        bstd::mem::format_in!(
            frame,
            "unit graph unit {} does not match BuildScript {package} {version} with features [{}]",
            script_id.0,
            want_sorted.join(",")
        )
        .as_str()
        .into(),
    ))
}

/// Ensures the build-script unit `script_id` (`package version features`) has a compiled native
/// host executable (`script.bin`) in `<store>/build-script/modules/` and returns its `bin-sha256`
/// hex digest.
#[expect(clippy::too_many_arguments, reason = "top-level native build-script entry takes cx, store, compile inputs, unit id, metadata, files/deps, frozen probes, and live slot")]
pub(crate) fn compile_build_script(
    cx: &bstd::cx::Cx,
    store: &Path,
    inputs: CompileInputs<'_>,
    script_id: UnitId,
    package: &str,
    version: &str,
    features: &[&str],
    files_digest: Option<&str>,
    expected_deps: Option<&str>,
    expected_probes: Option<Hex64>,
    slot: crate::engine_status::SlotHandle<'_>,
) -> Result<std::string::String, SelfCompileError> {
    let Some(checkout) = inputs.checkout else {
        return Err(SelfCompileError::Failed(std::format!(
            "cannot self-compile build script {package} {version}: no on-disk checkout"
        )));
    };
    with_native_inputs(inputs, |frame, graph, lock| {
        let mut want_sorted: std::vec::Vec<&str> = features.to_vec();
        want_sorted.sort_unstable();
        let script_id = select_build_script_unit(graph, script_id, package, version, &want_sorted, frame)?;
        let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
        ensure_build_script_unit(
            cx,
            inputs.clock,
            store,
            graph,
            lock,
            checkout,
            inputs.members,
            &inputs.producers,
            inputs.heap,
            DepScriptProbes::from_inputs(inputs, &wave).with_expected(expected_probes),
            slot,
            script_id,
            files_digest,
            expected_deps,
            0,
        ).map(|script| script.bin_sha256)
    })
}

fn path_pkg_files_digest(
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    pkg_id: LockId,
) -> Result<std::string::String, SelfCompileError> {
    let (_, dir, _) = members.iter().find(|(id, _, _)| *id == pkg_id)
        .ok_or_else(|| SelfCompileError::Failed(std::format!("no checkout directory for path dependency {pkg_id:?}")))?;
    let pkg_dir = checkout.path().join(dir);
    let scratch = Frame::new(Tag::Other)
        .map_err(|e| SelfCompileError::StoreError(std::format!("allocating digest scratch for {}: {e}", pkg_dir.display())))?;
    let hex = blaze_proc_macro::module::package_files_digest_in(&pkg_dir, &scratch)
        .map_err(|e| SelfCompileError::StoreError(std::format!("reading path dependency {}: {e}", pkg_dir.display())))?;
    Ok(std::string::String::from(hex.as_str()))
}

fn script_deps_error(
    unit_name: &str,
    err: script_unit::DepsDigestError<SelfCompileError>,
) -> SelfCompileError {
    use blaze_proc_macro::script_unit::DepsDigestError;
    let msg = std::format!("build-script deps digest of {unit_name}: {err}");
    match err {
        DepsDigestError::Frame(_)
        | DepsDigestError::Path { error: SelfCompileError::StoreError(_), .. } => SelfCompileError::StoreError(msg),
        DepsDigestError::Path { error, .. } => error,
        DepsDigestError::InvalidPackage(_) => SelfCompileError::Failed(msg),
    }
}

fn member_script_files_digest(
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    pkg_id: LockId,
    unit_root: &str,
    unit_name: &str,
) -> Result<Option<std::string::String>, SelfCompileError> {
    let package = lock.packages.get(pkg_id.index()).ok_or_else(|| {
        SelfCompileError::Failed(std::format!("build script of {unit_name} has invalid lock package {pkg_id:?}"))
    })?;
    let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
        if matches!(package.source, LockSource::Path) {
            return Err(SelfCompileError::Failed(std::format!("no checkout directory for build script of {unit_name}")));
        }
        return Ok(None);
    };
    script_unit::script_files_digest(&checkout.path().join(dir), unit_root)
        .map(Some)
        .map_err(|e| SelfCompileError::StoreError(std::format!("reading build script files of {unit_name}: {e}")))
}

struct EnsuredScript {
    bin_sha256: std::string::String,
    files_digest: Option<std::string::String>,
    deps_digest: Option<std::string::String>,
    producer: std::string::String,
}

fn probe_script(record: &Path, identity: &str) -> Result<Option<std::string::String>, SelfCompileError> {
    let failure = |e| SelfCompileError::StoreError(std::format!("reading build-script record {}: {e}", record.display()));
    if !record.try_exists().map_err(failure)? {
        return Ok(None);
    }
    let held = fs::read_to_string(record.join("identity")).map_err(failure)?;
    if held != identity {
        return Err(SelfCompileError::StoreError(std::format!("invalid build-script record {}", record.display())));
    }
    let digest = fs::read_to_string(record.join("bin-sha256")).map_err(failure)?;
    let hex = digest.trim();
    let binary = record.join("script.bin");
    if !fs::metadata(&binary).map_err(failure)?.is_file()
        || sha256_hex(&fs::read(binary).map_err(failure)?) != hex
    {
        return Err(SelfCompileError::StoreError(std::format!("invalid bin-sha256 in {}", record.display())));
    }
    Ok(Some(hex.to_owned()))
}

impl DepScriptProbes<'_> {
    fn freeze(
        self,
        cx: &bstd::cx::Cx,
        graph: &UnitGraph<'_>,
        id: UnitId,
        mode: CompileMode,
        heap: &'static blaze_own::Heap,
    ) -> Result<Option<Hex64>, SelfCompileError> {
        let name = graph.units[id.index()].name.as_str();
        let needs_probes = unit_has_dep_build_scripts(graph, id, mode == CompileMode::ProcMacro, heap.shared())
            .map_err(|e| SelfCompileError::HostToolUnavailable(std::format!("{mode:?} dep lookup of {name}: {e}")))?;
        if !needs_probes {
            return Ok(None);
        }
        let shared = self.shared.ok_or_else(|| SelfCompileError::HostToolUnavailable(
            std::format!("{mode:?} dependency probes unavailable for {name}"),
        ))?;
        let hex = shared.dep_probe_identity_hex(cx)
            .map_err(|e| SelfCompileError::HostToolUnavailable(std::format!("{mode:?} dep probe identity of {name}: {e}")))?;
        if let Some(expected) = self.expected_probes {
            verify_dep_probe_unchanged(expected, hex, name, heap.alloc())?;
        }
        Ok(Some(hex))
    }

    fn verify_before_publish(self, cx: &bstd::cx::Cx, name: &str, alloc: Alloc<'_>) -> Result<(), SelfCompileError> {
        if let (Some(shared), Some(expected)) = (self.shared, self.expected_probes) {
            revalidate_dep_probes(cx, shared, expected, name, alloc)?;
        }
        self.wave.verify_linux_native_run_unchanged(crate::graph::TRIPLE, alloc)
    }
}

#[expect(clippy::too_many_arguments, reason = "recursive native build-script compilation over graph, lock, checkout, members, probes, and depth")]
fn ensure_build_script_unit(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    script_id: UnitId,
    caller_files_digest: Option<&str>,
    expected_deps: Option<&str>,
    depth: u8,
) -> Result<EnsuredScript, SelfCompileError> {
    if depth > 8 {
        return Err(SelfCompileError::Failed(std::string::String::from(
            "build-script self-compilation recursion limit exceeded",
        )));
    }
    let Some(unit) = graph.units.get(script_id.index()) else {
        return Err(SelfCompileError::Failed(std::format!(
            "build-script unit {} out of range",
            script_id.0
        )));
    };
    if unit.kind != UnitKind::BuildScript {
        return Err(SelfCompileError::Failed(std::format!("unit {} is not a build script", script_id.0)));
    }
    let frozen = dep_probes.freeze(cx, graph, script_id, CompileMode::BuildScript, heap)?;
    if depth == 0 && frozen != dep_probes.expected_probes {
        return Err(SelfCompileError::HostToolUnavailable(std::format!(
            "dependency probe requirements changed for build script {}", unit.name.as_str()
        )));
    }
    let digest_inputs = || {
        let files = member_script_files_digest(
            lock, checkout, members, unit.package, unit.root.as_str(), unit.name.as_str(),
        )?;
        let deps = script_unit::script_deps_digest_with(graph, None, lock, script_id, |dep_pkg| {
            path_pkg_files_digest(checkout, members, dep_pkg)
        }, heap.alloc())
        .map_err(|e| script_deps_error(unit.name.as_str(), e))?;
        let deps = match frozen {
            Some(hex) => Some(fold_dep_probes_hex(deps.as_deref().unwrap_or(""), hex.as_str()).as_str().to_owned()),
            None => deps.map(|hex| hex.as_str().to_owned()),
        };
        Ok::<_, SelfCompileError>((files, deps))
    };
    let inputs = digest_inputs()?;
    let (files_digest, deps_digest) = &inputs;
    if depth == 0 && (files_digest.as_deref() != caller_files_digest || deps_digest.as_deref() != expected_deps)
    {
        return Err(SelfCompileError::StoreError(std::format!(
            "build-script unit {} ({}) inputs changed since planning: files {files_digest:?} vs {caller_files_digest:?}, build-deps {deps_digest:?} vs {expected_deps:?}",
            script_id.0, unit.name.as_str()
        )));
    }

    let producer_id = crate::producers::proc_macro_compiler_id(
        producers.get::<blaze_ids::producer::Scripts>(),
    );

    let mut feats: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    feats.sort_unstable();
    let identity = script_identity(
        unit.name.as_str(), unit.version.as_str(), &feats, files_digest.as_deref(), deps_digest.as_deref(), &producer_id,
    );
    let probes = dep_probes.with_expected(frozen);
    let validate = || {
        if digest_inputs()? != inputs {
            return Err(SelfCompileError::StoreError(std::format!(
                "build-script inputs changed during native compilation of {}", unit.name.as_str()
            )));
        }
        probes.verify_before_publish(cx, unit.name.as_str(), heap.alloc())
    };
    let mut compiled = false;
    let bin_sha256 = ensure_script_record(store, &identity, || {
        let built = compile_unit_to_native(
            cx, clock, store, graph, lock, checkout, members, producers, heap,
            probes, slot, probes.worker_budget, script_id, CompileMode::BuildScript, depth,
        )?;
        validate()?;
        compiled = true;
        Ok(built)
    })?;
    // A follower may have waited while a leader compiled against different live files or probes.
    if !compiled {
        validate()?;
    }
    let (files_digest, deps_digest) = inputs;
    Ok(EnsuredScript { bin_sha256, files_digest, deps_digest, producer: producer_id })
}

fn script_identity(
    name: &str,
    version: &str,
    sorted_features: &[&str],
    files: Option<&str>,
    deps: Option<&str>,
    producer: &str,
) -> std::string::String {
    let mut text = std::format!(
        "{}\nname {name}\nversion {version}\nfeatures {}\ntarget {}\n",
        script_unit::NATIVE_BOOTSTRAP_HEADER, sorted_features.join(","), crate::graph::TRIPLE,
    );
    if let Some(hex) = files {
        let _ = writeln!(text, "files {hex}");
    }
    if let Some(hex) = deps {
        let _ = writeln!(text, "build-deps {hex}");
    }
    let _ = writeln!(text, "toolchain {}", blaze_toolchain::PINNED);
    let _ = writeln!(text, "{}{producer}", script_unit::PRODUCED_ID_PREFIX);
    let _ = writeln!(text, "{}", script_unit::NATIVE_SELF_LINE);
    text
}

fn ensure_script_record(
    store: &Path,
    identity: &str,
    compile: impl FnOnce() -> Result<CompiledNative, SelfCompileError>,
) -> Result<std::string::String, SelfCompileError> {
    let key = sha256_hex(identity.as_bytes());
    let record = store.join("build-script/modules").join(&key);
    native_module_flight(
        store,
        CompileMode::BuildScript,
        &key,
        || probe_script(&record, identity),
        || {
            let built = compile()?;
            let digest = sha256_hex(&built.bytes);
            publish_build_script_module(store, &key, identity, &built.bytes, &digest, built.safety)
                .map_err(|e| SelfCompileError::StoreError(std::format!("{e}")))?;
            Ok(digest)
        },
    )
}

#[expect(clippy::too_many_arguments, reason = "recursive native proc-macro dependency compilation")]
fn ensure_proc_macro_unit(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    pm_id: UnitId,
    depth: u8,
) -> Result<
    (
        CrateItemKey,
        blaze_proc_macro::module::ModuleRecord,
        std::string::String,
        std::string::String,
    ),
    SelfCompileError,
> {
    if depth > 8 {
        return Err(SelfCompileError::Failed(std::string::String::from(
            "proc-macro self-compilation recursion limit exceeded",
        )));
    }
    let Some(unit) = graph.units.get(pm_id.index()) else {
        return Err(SelfCompileError::Failed(std::format!(
            "proc-macro unit {} out of range",
            pm_id.0
        )));
    };
    let locked = blaze_proc_macro::module::LockedPackages::of(lock);
    let folders = blaze_world::procs::git_folders(store)
        .map_err(|e| SelfCompileError::StoreError(std::format!("listing proc-macro git folders: {e}")))?;
    let compiler_id = crate::producers::proc_macro_compiler_id(
        producers.get::<blaze_ids::producer::Scripts>(),
    );
    let identity = blaze_world::procs::identify(
        lock,
        &locked,
        &folders,
        graph,
        unit,
        compiler_id.as_str(),
        |pkg_id| {
            let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
                return Ok(None);
            };
            let pkg_dir = if dir.is_empty() {
                checkout.path().to_path_buf()
            } else {
                checkout.path().join(dir)
            };
            let digest = blaze_proc_macro::module::package_files_digest_in(&pkg_dir, heap.alloc())
                .map_err(|e| blaze_world::procs::ProcsError::Files { at: pkg_dir, error: e })?;
            Ok(Some(digest))
        },
        heap.alloc(),
    )
    .map_err(|e| SelfCompileError::StoreError(std::format!("identifying proc-macro dep {} {}: {e}", unit.name.as_str(), unit.version.as_str())))?
    .map_err(|e| std::format!("proc-macro dep {} {} not identified: {e}", unit.name.as_str(), unit.version.as_str()))?;
    // The feature walker rejects a missing pin. Keep the underlying read failure as well.
    let mut read_error = None;
    let identity = identity.with_unit_features(lock, graph, unit.package, |dep_id| {
        match path_pkg_files_digest(checkout, members, dep_id) {
            Ok(hex) => Some(hex),
            Err(error) => {
                read_error = Some(error);
                None
            }
        }
    }, heap.alloc());
    if let Some(error) = read_error {
        return Err(error);
    }
    let identity = identity.map_err(|e| {
        let mut msg = blaze_own::String::new_in(heap.alloc());
        let _ = write!(msg, "proc-macro dep {} {} features not identified: {e}", unit.name.as_str(), unit.version.as_str());
        SelfCompileError::Failed(msg.as_str().into())
    })?;
    let frozen = dep_probes.freeze(cx, graph, pm_id, CompileMode::ProcMacro, heap)?;
    let identity = match frozen {
        Some(hex) => identity.with_dep_probes(hex.as_str()),
        None => identity,
    };
    let id_text = identity.with_id(blaze_proc_macro::module::identity);
    let mod_key = sha256_hex(id_text.as_bytes());
    let pm_key = blaze_proc_macro::hook::crate_key(&mod_key);
    let probe = || match blaze_proc_macro::module::read_module_by_key(
        store, mod_key.clone(), &identity.package, &identity.version,
    ) {
        Ok(record) => Ok(Some(record)),
        Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => Ok(None),
        Err(error) => Err(SelfCompileError::StoreError(std::format!("reading proc-macro dep {mod_key}: {error}"))),
    };
    let record = single_flight_proc_macro(store, &mod_key, probe, || {
        let probes = dep_probes.with_expected(frozen);
        let built = compile_unit_to_native(
            cx, clock, store, graph, lock, checkout, members, producers, heap,
            probes, slot, probes.worker_budget, pm_id, CompileMode::ProcMacro, depth,
        )?;
        probes.verify_before_publish(cx, unit.name.as_str(), heap.alloc())?;
        built.publish_macro(store, &mod_key, &id_text)?;
        probe()?.ok_or_else(|| SelfCompileError::StoreError(std::format!("missing published proc-macro dep {mod_key}")))
    })?;
    Ok((pm_key, record, identity.package, identity.version))
}

/// Compiles the proc-macro crate named by `identity` directly to a signed native host shared
/// library (`module.dylib` on macOS / `module.so` on Linux), atomically publishes
/// `<store>/proc-macro/modules/<key>`, and returns its `module-sha256` digest.
pub(crate) fn compile_proc_macro(
    cx: &bstd::cx::Cx,
    store: &Path,
    inputs: CompileInputs<'_>,
    identity: &blaze_world::procs::MacroIdentity,
    expected_probes: Option<Hex64>,
    slot: crate::engine_status::SlotHandle<'_>,
) -> Result<std::string::String, SelfCompileError> {
    let Some(checkout) = inputs.checkout else {
        return Err(SelfCompileError::Failed(std::format!(
            "cannot self-compile proc-macro {} {}: no on-disk checkout",
            identity.package, identity.version
        )));
    };
    with_native_inputs(inputs, |_, graph, lock| {
        // Equal package names, versions and features can still name different
        // sources. Never publish a different source under the caller's key.
        let unit_idx = identity.with_id(|id| {
            use blaze_proc_macro::module::Source;
            if let Source::Git { path, .. } = id.source {
                let folders = blaze_world::procs::git_folders(store)
                    .map_err(|e| SelfCompileError::StoreError(std::format!("listing proc-macro git folders: {e}")))?;
                let package = std::format!("{} {}", id.name, id.version);
                if folders.get(&package).map(std::string::String::as_str) != Some(path) {
                    return Err(SelfCompileError::StoreError(std::format!("proc-macro git folder changed for {package}")));
                }
            }
            let mut want_refs = id.features.to_vec();
            want_refs.sort_unstable();
            let mut selected = None;
            for (idx, unit) in graph.units.iter().enumerate() {
                if unit.kind != UnitKind::ProcMacro || unit.name.as_str() != id.name
                    || unit.version.as_str() != id.version || !sorted_features_match(unit, &want_refs)
                {
                    continue;
                }
                let package = lock.packages.get(unit.package.index()).ok_or_else(|| {
                    SelfCompileError::Failed(std::format!("invalid proc-macro lock package {:?}", unit.package))
                })?;
                let same_source = match (id.source, &package.source) {
                    (Source::Path { files_sha256 }, LockSource::Path) => {
                        path_pkg_files_digest(checkout, inputs.members, unit.package)? == files_sha256
                    }
                    (Source::Registry { checksum }, LockSource::Registry { .. }) => {
                        matches!(&package.checksum, Checksum::Sha256(hex) if hex.as_str() == checksum)
                    }
                    (Source::Git { commit, .. }, LockSource::Git { commit: pinned, .. }) => pinned.as_str() == commit,
                    _ => false,
                };
                if same_source && selected.replace(idx).is_some() {
                    return Err(SelfCompileError::Failed(std::format!(
                        "ambiguous proc-macro source for {} {}", id.name, id.version
                    )));
                }
            }
            selected.ok_or_else(|| SelfCompileError::StoreError(std::format!(
                "no matching proc-macro source for {} {} with features [{}]", id.name, id.version, want_refs.join(",")
            )))
        })?;
        let pm_raw = u32::try_from(unit_idx).map_err(|_| {
            SelfCompileError::Failed(std::string::String::from("proc-macro unit index exceeds u32"))
        })?;
        let pm_id = UnitId(pm_raw);
        let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
        let probes = DepScriptProbes::from_inputs(inputs, &wave).with_expected(expected_probes);
        if probes.freeze(cx, graph, pm_id, CompileMode::ProcMacro, inputs.heap)? != expected_probes {
            return Err(SelfCompileError::HostToolUnavailable(std::format!(
                "dependency probe requirements changed for proc-macro {}", identity.package
            )));
        }
        let built = compile_unit_to_native(
            cx, inputs.clock, store, graph, lock, checkout, inputs.members, &inputs.producers, inputs.heap,
            probes, slot, inputs.worker_budget, pm_id, CompileMode::ProcMacro, 0,
        )?;
        identity.with_id(|id| {
            if let blaze_proc_macro::module::Source::Path { files_sha256 } = id.source
                && path_pkg_files_digest(checkout, inputs.members, graph.units[unit_idx].package)? != files_sha256
            {
                return Err(SelfCompileError::StoreError(std::format!(
                    "proc-macro files changed during compilation of {} {}", id.name, id.version
                )));
            }
            Ok(())
        })?;
        probes.verify_before_publish(cx, &identity.package, inputs.heap.alloc())?;
        let id_text = identity.with_id(blaze_proc_macro::module::identity);
        built.publish_macro(store, &sha256_hex(id_text.as_bytes()), &id_text)
    })
}

impl CompiledNative {
    fn publish_macro(self, store: &Path, key: &str, identity: &str) -> Result<std::string::String, SelfCompileError> {
        let digest = sha256_hex(&self.bytes);
        publish_proc_macro_module(
            store, key, identity, &self.bytes, &digest, &self.macros, PROC_MACRO_DECLS_GLOBAL, self.safety,
        )
        .map_err(|e| SelfCompileError::StoreError(std::format!("{e}")))?;
        Ok(digest)
    }
}

struct CompiledNative {
    bytes: std::vec::Vec<u8>,
    macros: std::vec::Vec<Exported>,
    safety: PublishedSafety,
}

struct TcPackTexts<'a, 'tc, 'u> {
    crates: &'u [blaze_world::ToolchainCrate<'tc>],
    packs: &'u [PackView<'a>],
    arena: &'a Arena,
}

impl<'a> SourceTexts<'a> for TcPackTexts<'a, '_, '_> {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        let unit = self.crates.get(krate)?;
        let pack = self.packs.get(krate)?;
        let rel = path.strip_prefix(unit.shown_from)?;
        let entry = pack.find_entry(rel)?;
        let local = self.arena.local();
        let bytes: &'a [u8] = match entry.read_in(&local).ok()? {
            FileBytes::Borrowed(b) => b,
            FileBytes::Owned(b) => local.alloc_slice_copy(b.as_slice()),
        };
        core::str::from_utf8(bytes).ok()
    }
}

fn scan_host_feature_rows<'a, 'tc>(
    triple: &str,
    tc: &blaze_world::Toolchain<'tc, ShelfFile>,
    tc_packs: &[PackView<'a>],
    tc_cfg: &[(&str, Option<&str>)],
    arena: &'a Arena,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, blaze_build_script::probe::Row>, blaze_own::AString<'a>> {
    use blaze_build_script::probe_ask::{Needs, feature_rows};
    use blaze_scope::lib_features::{LibFeatures, LibFeaturesOpts};

    let tc_crates = tc.crates();
    let texts = TcPackTexts { crates: tc_crates, packs: tc_packs, arena };
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    let mut seen: AVec<'a, bool> = OwnVec::new_in(alloc);
    seen.resize(tc_crates.len(), false);
    let mut rows: AVec<'a, blaze_build_script::probe::Row> = OwnVec::new_in(alloc);

    for (needs, role_root) in [(Needs::Core, tc.core()), (Needs::Std, tc.std())] {
        let Some(root_idx) = role_root
            .or_else(|| tc_crates.iter().position(|u| u.name == needs.krate()))
        else {
            continue;
        };
        let mut stack: AVec<'a, usize> = OwnVec::new_in(alloc);
        let mut phase_crates: AVec<'a, usize> = OwnVec::new_in(alloc);
        stack.push(root_idx);
        while let Some(at) = stack.pop() {
            let Some(slot) = seen.get_mut(at) else {
                continue;
            };
            if core::mem::replace(slot, true) {
                continue;
            }
            phase_crates.push(at);
            if let Some(unit) = tc_crates.get(at) {
                for &(_, dep_idx) in unit.deps {
                    stack.push(dep_idx);
                }
            }
        }
        for &at in phase_crates.iter() {
            let Some(unit) = tc_crates.get(at) else {
                continue;
            };
            let staged = texts
                .read(at, unit.root)
                .is_some_and(|text| text.contains("staged_api"));
            if !staged {
                continue;
            }
            let mut atoms: AVec<'a, (&str, Option<&str>)> =
                OwnVec::with_capacity_in(tc_cfg.len() + unit.features.len(), alloc);
            atoms.extend_from_slice(tc_cfg);
            for &feat in unit.features {
                atoms.push(("feature", Some(feat)));
            }
            let cfg = blaze_scope::task::Cfg::from_atoms(atoms.as_slice(), alloc);
            if let Err(why) = features.scan(&texts, at, unit.root, &cfg) {
                let mut msg = blaze_own::String::new_in(alloc);
                let _ = write!(msg, "scan library features of `{}` for {triple}: {why}", unit.name);
                return Err(msg);
            }
        }
        let listed = features.listed(alloc);
        rows.extend_from_slice(&feature_rows(
            triple,
            needs,
            listed.declared.as_slice(),
            listed.mentioned.as_slice(),
            alloc,
        ));
    }
    Ok(rows)
}

/// Orders `(served_unit, build_script_unit)` pairs from `unit_order` so every upstream `links`
/// producer's build script runs strictly before any downstream build script that reads its
/// `DEP_<LINKS>_*` metadata (Issue #2894). Also pulls in any transitive `links_closure` producer
/// scripts whose served unit is in `graph`.
fn order_dep_build_scripts(
    graph: &UnitGraph<'_>,
    unit_order: &[UnitId],
    root_unit: UnitId,
    mode: CompileMode,
) -> Result<std::vec::Vec<(UnitId, UnitId)>, SelfCompileError> {
    let mut dep_scripts: std::vec::Vec<(UnitId, UnitId)> = std::vec::Vec::new();
    let mut seen_scripts: std::collections::HashSet<UnitId> = std::collections::HashSet::new();
    for &uid in unit_order.iter().rev() {
        if uid == root_unit && mode == CompileMode::BuildScript {
            continue;
        }
        if let Some(bs_id) = graph.units.get(uid.index()).and_then(|u| u.build_script) {
            dep_scripts.push((uid, bs_id));
            seen_scripts.insert(bs_id);
        }
    }
    if dep_scripts.is_empty() {
        return Ok(dep_scripts);
    }
    // Pull in any transitive `links_closure` producer build scripts not already listed.
    let initial_len = dep_scripts.len();
    for i in 0..initial_len {
        let bs_id = dep_scripts[i].1;
        for (up_bs, _, _) in script_unit::links_closure(graph, bs_id) {
            if seen_scripts.insert(up_bs)
                && let Some(serves) = script_unit::served(graph, up_bs)
            {
                dep_scripts.push((serves, up_bs));
            }
        }
    }
    if dep_scripts.len() <= 1 {
        return Ok(dep_scripts);
    }
    let topo = script_unit::links_order(graph)
        .map_err(|e| SelfCompileError::Failed(std::format!("dep build-script links order: {e}")))?;
    let mut rank: HashMap<UnitId, usize> = HashMap::with_capacity(topo.len());
    for (pos, bs_id) in topo.into_iter().enumerate() {
        rank.insert(bs_id, pos);
    }
    dep_scripts.sort_by_key(|&(_, bs_id)| rank.get(&bs_id).copied().unwrap_or(usize::MAX));
    Ok(dep_scripts)
}

/// Runs a dependency crate's native build script on the host target so crates like `proc-macro2`
/// under `serde_derive` receive their exact `rustc-cfg` atoms, `OUT_DIR` files, and upstream
/// `DEP_<LINKS>_*` metadata during compilation.
#[expect(clippy::too_many_arguments, reason = "dependency build-script execution on host target")]
fn run_dep_build_script(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    bs_id: UnitId,
    tc_cfg: &[(std::string::String, Option<std::string::String>)],
    tc_names: &[std::string::String],
    tc_feature_rows: &[blaze_build_script::probe::Row],
    given: &[script_unit::GivenRun<'_>],
    depth: u8,
) -> Result<(std::vec::Vec<u8>, Tree, ScriptRoot), SelfCompileError> {
    let host = crate::graph::TRIPLE;
    let ensured = ensure_build_script_unit(
        cx,
        clock,
        store,
        graph,
        lock,
        checkout,
        members,
        producers,
        heap,
        dep_probes,
        slot,
        bs_id,
        None,
        None,
        depth + 1,
    )?;
    let frame = Frame::with_reserve(128 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError(std::string::String::from("failed to reserve dep build-script frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let Some(unit) = graph.units.get(bs_id.index()) else {
        return Err(SelfCompileError::Failed(std::format!(
            "dep build-script unit {} out of range",
            bs_id.0
        )));
    };
    let (tree, root) = if let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == unit.package) {
        let sr = ScriptRoot::member(dir)
            .map_err(|e| std::format!("member root for {}: {e}", unit.name.as_str()))?;
        (dir_tree(checkout), sr)
    } else {
        let pack_dir = PackDir { folder: store.join("sources"), frame: &frame };
        let mut store_sources = StoreSources::new(lock, pack_dir, PackView::open_source_put, alloc)
            .map_err(|e| SelfCompileError::StoreError(std::format!("opening fetched sources for dep build script {}: {e}", unit.name.as_str())))?;
        let (view, dir) = store_sources
            .files(unit.package)
            .map_err(|e| SelfCompileError::StoreError(std::format!("locating fetched package for dep build script {}: {e}", unit.name.as_str())))?;
        let git = match &lock.packages[unit.package.index()].source {
            LockSource::Git { commit, .. } => {
                blaze_build_script::git::Oid::parse_hex(commit.as_bytes())
            }
            _ => None,
        };
        let mut decoded: OwnVec<(&str, FileBytes<'_, &Frame>), &Frame> =
            OwnVec::with_capacity_in(view.len(), &frame);
        let mut submodules: OwnVec<(&str, [u8; 20]), &Frame> = OwnVec::new_in(&frame);
        for entry in view.entries() {
            if entry.mode == blaze_fetch::Mode::Submodule {
                if let Some(commit) = entry.submodule_commit() {
                    submodules.push((entry.path, commit));
                }
                continue;
            }
            let bytes = entry
                .read_in(&frame)
                .map_err(|e| SelfCompileError::StoreError(std::format!("decode {} in {}: {}", entry.path, unit.name.as_str(), blaze_text::Shown(&e))))?;
            decoded.push((entry.path, bytes));
        }
        (
            mem_tree_with_submodules(
                decoded.iter().map(|(p, b)| (*p, b.as_slice())),
                submodules.iter().copied(),
                dir.as_str(),
                git,
            ),
            ScriptRoot::package(),
        )
    };

    let shared = dep_probes.shared.ok_or_else(|| SelfCompileError::HostToolUnavailable(
        "dep build-script lacks command fs capability".into(),
    ))?;
    let fs_root = shared.fs_root(cx).map_err(|e| SelfCompileError::HostToolUnavailable(e.detail.as_str().into()))?;
    let linux_fs_root = blaze_own::Share::share(&fs_root);
    let rt = dep_probes.wave.script_runtime(store, fs_root).map_err(|e| {
        let msg = blaze_text::text_in(&frame, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("ScriptRuntime init: ").put_display(&e)
        });
        SelfCompileError::HostToolUnavailable(msg.as_str().into())
    })?;
    let shipped = tc_names.iter().map(std::string::String::as_str);
    let rows = blaze_world::script_setting::pinned_table(host, shipped, alloc);
    let mut table: std::vec::Vec<blaze_build_script::probe::Row> = rows.as_slice().to_vec();
    table.extend_from_slice(tc_feature_rows);
    table.sort_unstable_by_key(|r| r.key);
    let can_skip_clang_shelf = blaze_proc_macro::native_unit::script_can_skip_clang_shelf(
        store, graph, bs_id, host, ensured.files_digest.as_deref(), Some(ensured.producer.as_str()), alloc,
    );
    let failure = |what: &str, e: crate::scripts::ProbeSetupError| {
        SelfCompileError::HostToolUnavailable(std::format!("dep build-script {what} for {}: {e}", unit.name.as_str()))
    };
    let c_probes = shared.c_probes(cx).map_err(|e| failure("C probes", e))?;
    let rustc_probes = shared.rustc_probes(cx, Some(producers)).map_err(|e| failure("rustc probes", e))?;
    let spawn_setting = dep_script_spawn_setting(Some(shared.spawn_setting(cx).map_err(|e| failure("spawn pins", e))?));
    let workers = cx.workers().max(1);
    let (shared_native_run, wave_linux_native_run) = match shared.native_run_for_script(cx, workers, can_skip_clang_shelf) {
        Ok(run) => (Some(run), None),
        Err(e) if is_deferred_linux_sysroot_error(host, &e) => {
            let run = dep_probes.wave.linux_native_run_for_script(
                cx, store, host, workers, linux_fs_root, dep_probes.host_env, heap, can_skip_clang_shelf,
            )?;
            (None, Some(run))
        }
        Err(e) => return Err(failure("native setting", e)),
    };
    let setting = Setting {
        store,
        target: host,
        host,
        table: Arc::new(table),
        probes: rustc_probes,
        c_probes: c_probes.map(|cp| cp.with_cx(cx)),
        c_mode: CMode::Deferred,
        mode: Mode::Check,
        native: shared_native_run
            .as_deref()
            .map(crate::scripts::SharedNativeRun::setting)
            .or_else(|| wave_linux_native_run.as_deref().map(DepLinuxNativeRun::setting)),
        spawn_setting: Arc::new(spawn_setting),
        files_digest: ensured.files_digest.as_deref(),
        deps_digest: ensured.deps_digest.as_deref(),
        producer: Some(ensured.producer.as_str()),
    };
    let mut side_cfg: AVec<'_, CfgAtom<'_>> = OwnVec::with_capacity_in(tc_cfg.len(), alloc);
    for (k, v) in tc_cfg {
        side_cfg.push(match v {
            Some(val) => CfgAtom::pair(k.as_str(), val.as_str(), alloc),
            None => CfgAtom::flag(k.as_str(), alloc),
        });
    }
    side_cfg.sort();
    side_cfg.dedup();
    let kept_tree = blaze_own::Share::share(&tree);
    let kept_root = blaze_own::Share::share(&root);
    // Run through the unified `script_unit::outputs_given` -> `native_unit::native_outputs` path
    // (exact same runner as normal `[dependencies]` build scripts in `scripts.rs`, Issue #2988)
    // so `[build-dependencies]` and proc-macro `[dependencies]` with C/asm `build.rs` (e.g.
    // `ring`, `cc`, `blake3`) receive the pinned clang `CC`/`CXX`/`AR` shelf, SDK sysroot,
    // Step-A deterministic env (`LANG=C`/`LC_ALL=C`/`TZ=UTC0`/`ZERO_AR_DATE=1`), fact shim,
    // jobserver, and `<store>/build-script/files` archive storage.
    let ran = script_unit::outputs_given(
        &rt,
        &setting,
        graph,
        bs_id,
        Some(side_cfg.as_slice()),
        tree,
        root,
        given,
        alloc,
    )
    .map_err(|e| {
        let msg = std::format!("run dep build script {}: {e}", unit.name.as_str());
        if e.is_host_environment_failure() {
            SelfCompileError::HostToolUnavailable(msg)
        } else {
            SelfCompileError::Failed(msg)
        }
    })?;
    if let Some(error) = ran.outputs.errors.first() {
        return Err(SelfCompileError::Failed(std::format!(
            "dep build script {} printed cargo::error={}",
            unit.name.as_str(),
            error.as_str()
        )));
    }
    if let Some(expected) = dep_probes.expected_probes {
        revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
    }
    if let Some(ref lr) = wave_linux_native_run {
        lr.verify_unchanged(host, heap.alloc())?;
    }
    let mut encoded: AVec<'_, u8> = OwnVec::new_in(alloc);
    ran.outputs.encode(&mut encoded);
    Ok((encoded.as_slice().to_vec(), kept_tree, kept_root))
}

#[expect(clippy::too_many_arguments, reason = "compile closure driver over host graph, lock, checkout, members, probes, and mode")]
fn compile_unit_to_native(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    worker_budget_override: Option<usize>,
    root_unit: UnitId,
    mode: CompileMode,
    depth: u8,
) -> Result<CompiledNative, SelfCompileError> {
    let resolve_frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError("failed to reserve native resolve frame".into()))?;
    let resolve_erased = Erased::new(&resolve_frame);
    let resolve_alloc = resolve_erased.handle();

    // Collect `root_unit` + transitive host dependency closure in deterministic sorted order (Rule 25).
    let (unit_order, unit_to_pos) = with alloc = resolve_alloc {
        let mut unit_order = crate::guarded::Scratch::new();
        let mut unit_to_pos = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), resolve_alloc);
        let mut stack = crate::guarded::Scratch::new();
        stack.push(root_unit);
        while let Some(uid) = stack.pop() {
            if unit_to_pos.0.contains_key(&uid) {
                continue;
            }
            let pos = unit_order.len();
            unit_to_pos.0.insert(uid, pos);
            unit_order.push(uid);
            let Some(u) = graph.units.get(uid.index()) else {
                continue;
            };
            let mut child_deps = crate::guarded::Scratch::new();
            for dep in u.deps.iter() {
                let Some(du) = graph.units.get(dep.unit.index()) else {
                    continue;
                };
                if matches!(du.kind, UnitKind::Lib | UnitKind::ProcMacro) {
                    let kind_ord = match du.kind {
                        UnitKind::Lib => 0u8,
                        UnitKind::ProcMacro => 1u8,
                        _ => 2u8,
                    };
                    child_deps.push((
                        dep.name.as_str(),
                        du.name.as_str(),
                        du.version.as_str(),
                        du.crate_name.as_str(),
                        kind_ord,
                        dep.unit,
                    ));
                }
            }
            child_deps.sort_unstable_by(|a, b| (a.0, a.1, a.2, a.3, a.4).cmp(&(b.0, b.1, b.2, b.3, b.4)));
            for &(_, _, _, _, _, dep_unit) in child_deps.iter().rev() {
                stack.push(dep_unit);
            }
        }
        (unit_order, unit_to_pos)
    };

    // Ensure any dependency proc-macro crates are compiled and loaded into a per-compile `ProcMacros` runner.
    let mut dep_pm_records: AVec<
        '_,
        (
            UnitId,
            CrateItemKey,
            blaze_proc_macro::module::ModuleRecord,
            std::string::String,
            std::string::String,
        ),
    > = OwnVec::new_in(resolve_alloc);
    for &uid in unit_order.iter() {
        if uid == root_unit {
            continue;
        }
        if graph.units.get(uid.index()).is_some_and(|u| u.kind == UnitKind::ProcMacro) {
            let (pm_key, record, pkg, ver) = ensure_proc_macro_unit(
                cx,
                clock,
                store,
                graph,
                lock,
                checkout,
                members,
                producers,
                heap,
                dep_probes,
                crate::engine_status::SlotHandle::NONE,
                uid,
                depth + 1,
            )?;
            dep_pm_records.push((uid, pm_key, record, pkg, ver));
        }
    }

    let pm_runtime = if dep_pm_records.is_empty() {
        None
    } else {
        Some(
            blaze_proc_macro::host::Runtime::new(heap)
                .map_err(|e| SelfCompileError::HostToolUnavailable(std::format!("proc-macro runtime init: {e}")))?,
        )
    };
    let pm_dir_store = if dep_pm_records.is_empty() {
        None
    } else {
        let shared = dep_probes.shared.ok_or_else(|| {
            SelfCompileError::HostToolUnavailable(
                "proc-macro expansion store lacks command fs capability".into(),
            )
        })?;
        let fs_root = shared.fs_root(cx).map_err(|e| {
            SelfCompileError::HostToolUnavailable(e.detail.as_str().into())
        })?;
        let expansions_path = store.join("proc-macro/expansions");
        let expansions_str = expansions_path.to_str().ok_or_else(|| {
            SelfCompileError::StoreError("proc-macro expansions path is not UTF-8".into())
        })?;
        let ds = blaze_proc_macro::record::DirStore::expansions_under(&fs_root, expansions_str)
            .map_err(|e| SelfCompileError::StoreError(blaze_proc_macro::record::home_why_str(&e.why).into()))?;
        Some(ds)
    };
    let mut pm_hook = match (&pm_runtime, &pm_dir_store) {
        (Some(rt), Some(ds)) => Some(blaze_proc_macro::hook::ProcMacros::new(
            blaze_proc_macro::hook::ProcMacrosOpts {
                runtime: rt,
                store: ds,
                limits: blaze_proc_macro::host::Limits::STANDARD,
                comptime_patch: dep_probes.reflect_patches,
            },
        )),
        _ => None,
    };
    let mut dep_pm_keys_by_unit: blaze_own::BTreeMap<UnitId, CrateItemKey, Alloc<'_>> =
        blaze_own::BTreeMap::new_in(resolve_alloc);
    if let Some(hook) = pm_hook.as_mut() {
        for (uid, pm_key, record, pkg, ver) in dep_pm_records {
            hook.add_crate_from_store(store, pm_key, &pkg, &ver, Ok(record));
            dep_pm_keys_by_unit.insert(uid, pm_key);
        }
    }

    // Open the host toolchain via `blaze_world::toolchain::Toolchain::open` (Rule 30) and obtain
    // the wave-shared `OwnArc<ResolvedHostSysroot>` via bounded singleflight (no `SYSROOT_INIT_LOCK`).
    let host_triple = crate::graph::TRIPLE;
    let tc_id = blaze_toolchain::PINNED;
    let needs_bstd = unit_closure_needs_bstd(graph, unit_order.as_slice());
    let tc = crate::native_sysroot::open_host_toolchain(
        store,
        tc_id,
        host_triple,
        needs_bstd,
        resolve_erased.bump(),
    )?;
    let resolved_sysroot = crate::native_sysroot::resolve_or_load_host_sysroot(
        cx,
        clock,
        store,
        host_triple,
        tc_id,
        needs_bstd,
        &tc,
        producers,
        Some(dep_probes.wave.sysroot()),
        worker_budget_override,
        heap,
    )
    .map_err(|msg| {
        if msg.contains("timed out") {
            SelfCompileError::TimedOut(blaze_own::String::from_str_in(msg.as_str(), heap.shared()))
        } else {
            SelfCompileError::Failed(msg)
        }
    })?;

    let frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError("failed to reserve native compile frame".into()))?;
    let infer_frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Infer)
        .map_err(|_| SelfCompileError::StoreError("failed to reserve native infer frame".into()))?;
    let arena = Arena::new(Tag::Other);
    let erased = Erased::new(&frame);
    let bump = erased.bump();

    let result = compile_unit_in(
        cx,
        clock,
        store,
        graph,
        lock,
        checkout,
        members,
        producers,
        heap,
        dep_probes,
        slot,
        worker_budget_override,
        root_unit,
        unit_order.as_slice(),
        &unit_to_pos.0,
        pm_hook.as_ref(),
        &dep_pm_keys_by_unit,
        mode,
        depth,
        tc_id,
        &tc,
        &resolved_sysroot,
        &frame,
        &infer_frame,
        &arena,
        bump,
    )?;

    if let Some(hook) = pm_hook.as_ref() {
        let _ = hook.keep_all();
    }
    Ok(result)
}

fn unit_closure_needs_bstd(graph: &UnitGraph<'_>, unit_order: &[UnitId]) -> bool {
    unit_order.iter().any(|uid| {
        graph.units.get(uid.index()).is_some_and(|u| {
            u.name.as_str() == "bstd"
                || u.crate_name.as_str() == "bstd"
                || u.deps.iter().any(|d| d.name.as_str() == "bstd")
        })
    })
}

/// Canonical position-independent virtual pack prefix for a crates.io / registry package so
/// `root`, `shown_from`, `file!()`, and `#[track_caller]` locations are identical across every
/// proc-macro / build-script closure regardless of DFS order `pos` (Rule 21, Rule 25).
fn canonical_pack_prefix<'a>(crate_key: CrateItemKey, bump: Bump<'a>) -> &'a str {
    let hex = Hex64::from_bytes(crate_key.0.0);
    let prefix_hex = hex.as_str().get(..32).unwrap_or(hex.as_str());
    bump.alloc_str(&std::format!("/pack/{prefix_hex}/"))
}

struct NativeUnitKeyInputs<'i, 'g, 'l> {
    host_triple: &'i str,
    tc_id: ToolchainId,
    tc_cfg: &'i [(std::string::String, Option<std::string::String>)],
    graph: &'i UnitGraph<'g>,
    lock: &'i Lock<'l>,
    members: &'i [(LockId, &'i str, blaze_world::PathKind)],
    unit_order: &'i [UnitId],
    unit_to_pos: &'i blaze_own::cap::BTreeMap<UnitId, usize>,
    dep_script_bytes: &'i HashMap<UnitId, &'i [u8]>,
}

fn compute_native_unit_keys<'a>(
    inputs: &NativeUnitKeyInputs<'_, '_, '_>,
    alloc: Alloc<'a>,
) -> Result<(crate::guarded::Scratch<'a, CrateItemKey>, crate::guarded::Scratch<'a, bool>), SelfCompileError> {
    let NativeUnitKeyInputs {
        host_triple,
        tc_id,
        tc_cfg,
        graph,
        lock,
        members,
        unit_order,
        unit_to_pos,
        dep_script_bytes,
    } = *inputs;
    with alloc = alloc {
        let n = unit_order.len();
        let mut keys = crate::guarded::Scratch::<Option<CrateItemKey>>::with_capacity(n);
        keys.resize(n, None);
        let mut shareable = crate::guarded::Scratch::with_capacity(n);
        shareable.resize(n, false);
        let mut visited = crate::guarded::Scratch::with_capacity(n);
        visited.resize(n, 0u8);
        let mut stack = crate::guarded::Scratch::new();

        let tc_cfg_digest = {
            let mut h = blaze_ids::Hasher::new("blaze native unit tc cfg 1");
            h.part(&tc_id.0);
            for (k, v) in tc_cfg {
                h.part(k.as_bytes());
                match v {
                    Some(val) => {
                        h.part(&[1]);
                        h.part(val.as_bytes());
                    }
                    None => {
                        h.part(&[0]);
                    }
                }
            }
            h.finish()
        };

        for root_pos in 0..n {
            if visited.get(root_pos) == Some(&2) {
                continue;
            }
            stack.push((root_pos, false));
            while let Some((pos, expanded)) = stack.pop() {
                let uid = *unit_order.get(pos).ok_or_else(|| std::format!("missing native unit at position {pos}"))?;
                let u = graph.units.get(uid.index()).ok_or_else(|| std::format!("missing native unit {}", uid.0))?;
                if expanded {
                    let pkg = lock.packages.get(u.package.index());
                    let is_member = members.iter().any(|(id, _, _)| *id == u.package);
                    let mut key_buf = crate::guarded::Scratch::new();
                    key_buf.extend_from_slice(host_triple.as_bytes());
                    key_buf.push(0);
                    key_buf.extend_from_slice(&tc_cfg_digest.0);
                    key_buf.extend_from_slice(u.name.as_str().as_bytes());
                    key_buf.push(0);
                    key_buf.extend_from_slice(u.version.as_str().as_bytes());
                    key_buf.push(0);
                    key_buf.extend_from_slice(u.crate_name.as_str().as_bytes());
                    key_buf.push(0);
                    let kind_byte: u8 = match u.kind {
                        UnitKind::Lib => 1,
                        UnitKind::ProcMacro => 2,
                        UnitKind::BuildScript => 3,
                        UnitKind::Bin(_) => 4,
                        UnitKind::Test { .. } => 5,
                        UnitKind::Example(_) => 6,
                        UnitKind::Bench(_) => 7,
                        UnitKind::IntegrationTest(_) => 8,
                    };
                    key_buf.push(kind_byte);
                    key_buf.push(u.edition.syntax as u8);
                    let blaze_ed = match u.edition.blaze {
                        None => 0u8,
                        Some(ed) => 1u8.saturating_add(ed as u8),
                    };
                    key_buf.push(blaze_ed);
                    key_buf.push(u8::from(u.build_script.is_some()));
                    key_buf.extend_from_slice(u.root.as_str().as_bytes());
                    key_buf.push(0);
                    if let Some(meta) = graph.meta_of(u.package) {
                        key_buf.push(1);
                        for (mk, mv) in meta.vars().pairs() {
                            key_buf.extend_from_slice(mk.as_bytes());
                            key_buf.push(0);
                            key_buf.extend_from_slice(mv.as_bytes());
                            key_buf.push(0);
                        }
                    } else {
                        key_buf.push(0);
                    }
                    let registry_sha256 = pkg.and_then(|p| {
                        if p.source.is_crates_io() {
                            match &p.checksum {
                                Checksum::Sha256(hex) => Some(hex.as_str()),
                                Checksum::Absent => None,
                            }
                        } else {
                            None
                        }
                    });
                    if let Some(hex) = registry_sha256 {
                        key_buf.push(1);
                        key_buf.extend_from_slice(hex.as_bytes());
                        key_buf.push(0);
                    } else {
                        key_buf.push(0);
                    }
                    let mut sorted_feats = crate::guarded::Scratch::with_capacity(u.features.len());
                    for f in u.features.iter() {
                        sorted_feats.push(f.as_str());
                    }
                    sorted_feats.sort_unstable();
                    crate::guarded::dedup_sorted(&mut sorted_feats);
                    for &f in sorted_feats.iter() {
                        key_buf.push(0);
                        key_buf.extend_from_slice(f.as_bytes());
                    }
                    if let Some(&script_bytes) = dep_script_bytes.get(&uid) {
                        key_buf.push(1);
                        key_buf.extend_from_slice(&blaze_blake3::hash(script_bytes));
                    } else {
                        key_buf.push(0);
                    }
                    let mut dep_entries = crate::guarded::Scratch::<(&str, [u8; 32])>::with_capacity(u.deps.len());
                    let mut all_deps_shareable = true;
                    for dep in u.deps.iter() {
                        if let Some(&dep_pos) = unit_to_pos.get(&dep.unit) {
                            let dep_key = keys.get(dep_pos).copied().flatten().ok_or_else(|| {
                                std::format!("missing or cyclic native dependency {} of {}", dep.unit.0, uid.0)
                            })?;
                            all_deps_shareable &= shareable[dep_pos];
                            dep_entries.push((dep.name.as_str(), dep_key.0.0));
                        }
                    }
                    dep_entries.sort_unstable();
                    for &(dep_name, dep_id) in dep_entries.iter() {
                        key_buf.push(0xfe);
                        key_buf.extend_from_slice(dep_name.as_bytes());
                        key_buf.push(0);
                        key_buf.extend_from_slice(&dep_id);
                    }
                    let is_shareable_dep = pos > 0
                        && u.kind == UnitKind::Lib
                        && !is_member
                        && registry_sha256.is_some()
                        && all_deps_shareable;
                    shareable[pos] = is_shareable_dep;
                    keys[pos] = Some(CrateItemKey(ContentId::of("blaze native unit 2", key_buf.as_slice())));
                    visited[pos] = 2;
                    continue;
                }
                if visited[pos] != 0 {
                    continue;
                }
                visited[pos] = 1;
                stack.push((pos, true));
                for dep in u.deps.iter() {
                    if let Some(&dep_pos) = unit_to_pos.get(&dep.unit)
                        && visited.get(dep_pos) == Some(&0)
                    {
                        stack.push((dep_pos, false));
                    }
                }
            }
        }

        let mut out = crate::guarded::Scratch::with_capacity(n);
        for (pos, &key) in keys.iter().enumerate() {
            out.push(key.ok_or_else(|| std::format!("missing native crate key at position {pos}"))?);
        }
        Ok((out, shareable))
    }
}

/// A proc-macro export needs both its root's key and the synthetic override crate.
#[derive(Clone, Copy)]
enum NativeArtifact {
    BuildScript,
    ProcMacro { shim: usize, crate_key: CrateItemKey },
}

impl NativeArtifact {
    fn mode(self) -> CompileMode {
        match self {
            Self::BuildScript => CompileMode::BuildScript,
            Self::ProcMacro { .. } => CompileMode::ProcMacro,
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "core native compile pipeline over graph, lock, checkout, unified sysroot, frames, and bump")]
fn compile_unit_in<'a, 'tc: 'a>(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    graph: &'a UnitGraph<'a>,
    lock: &'a Lock<'a>,
    checkout: &'a blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    worker_budget_override: Option<usize>,
    root_unit: UnitId,
    unit_order: &[UnitId],
    unit_to_pos: &blaze_own::cap::BTreeMap<UnitId, usize>,
    pm_hook: Option<&'a blaze_proc_macro::hook::ProcMacros<'a>>,
    dep_pm_keys_by_unit: &blaze_own::BTreeMap<UnitId, CrateItemKey, Alloc<'_>>,
    mode: CompileMode,
    depth: u8,
    tc_id: ToolchainId,
    tc: &'a blaze_world::Toolchain<'tc, ShelfFile>,
    resolved_sysroot: &'a crate::native_sysroot::ResolvedHostSysroot,
    frame: &'a Frame,
    infer_frame: &'a Frame,
    arena: &'a Arena,
    bump: Bump<'a>,
) -> Result<CompiledNative, SelfCompileError> {
    let alloc = bump.alloc();
    let host_triple = crate::graph::TRIPLE;

    // 1. Open verified pack views from the unified `Toolchain::open` host sysroot (Rule 30).
    let tc_crates = tc.crates();
    let mut tc_packs: OwnVec<PackView<'a>, Bump<'a>> = OwnVec::with_capacity_in(tc_crates.len(), bump);
    let mut tc_names: std::vec::Vec<std::string::String> = std::vec::Vec::with_capacity(tc_crates.len());
    for c in tc_crates {
        let pack = PackView::open_verified(tc.pack(c))
            .map_err(|_| std::format!("invalid toolchain pack `{}`", c.name))?;
        tc_packs.push(pack);
        tc_names.push(c.name.to_owned());
    }
    let tc_cfg_owned: std::vec::Vec<(std::string::String, Option<std::string::String>)> =
        resolved_sysroot
            .target_cfg()
            .iter()
            .map(|(n, v)| (n.as_str().to_owned(), v.as_ref().map(|s| s.as_str().to_owned())))
            .collect();

    // 2. Run dependency build scripts on the host target.
    let needs_dep_scripts = unit_order.iter().any(|&uid| {
        !(uid == root_unit && mode == CompileMode::BuildScript)
            && graph.units.get(uid.index()).and_then(|u| u.build_script).is_some()
    });
    let tc_feature_rows = if needs_dep_scripts {
        let mut cfg_refs: AVec<'_, (&str, Option<&str>)> =
            OwnVec::with_capacity_in(tc_cfg_owned.len(), alloc);
        for (n, v) in &tc_cfg_owned {
            cfg_refs.push((n.as_str(), v.as_deref()));
        }
        dep_probes.wave.host_feature_rows_once(
            cx,
            host_triple,
            tc,
            tc_packs.as_slice(),
            cfg_refs.as_slice(),
            arena,
            alloc,
            heap.shared(),
        )?
    } else {
        OwnVec::new_in(alloc)
    };
    let mut dep_script_bytes: HashMap<UnitId, &[u8]> = HashMap::new();
    let mut ran_by_script: HashMap<UnitId, (&[u8], Tree, ScriptRoot)> = HashMap::new();
    let ordered_dep_scripts = order_dep_build_scripts(graph, unit_order, root_unit, mode)?;
    for (uid, bs_id) in ordered_dep_scripts {
        if let Some((slice, _, _)) = ran_by_script.get(&bs_id) {
            dep_script_bytes.insert(uid, *slice);
            continue;
        }
        let closure = script_unit::links_closure(graph, bs_id);
        let mut given: std::vec::Vec<script_unit::GivenRun<'_>> = std::vec::Vec::with_capacity(closure.len());
        for (input_bs, links, direct) in &closure {
            let Some((bytes, up_tree, up_root)) = ran_by_script.get(input_bs) else {
                let reader_pkg = graph.units.get(bs_id.index()).map_or("?", |u| u.name.as_str());
                let up_pkg = graph.units.get(input_bs.index()).map_or("?", |u| u.name.as_str());
                return Err(SelfCompileError::Failed(std::format!(
                    "dep build script {reader_pkg} missing upstream links producer {up_pkg} (links = {links})"
                )));
            };
            let outputs = OutputsRef::open(bytes).map_err(|e| {
                SelfCompileError::Failed(std::format!(
                    "open upstream dep build-script record for links `{links}`: {e:?}"
                ))
            })?;
            given.push(script_unit::GivenRun {
                script: *input_bs,
                links,
                outputs,
                tree: blaze_own::Share::share(up_tree),
                root: blaze_own::Share::share(up_root),
                direct: *direct,
            });
        }
        let (encoded, kept_tree, kept_root) = run_dep_build_script(
            cx,
            clock,
            store,
            graph,
            lock,
            checkout,
            members,
            producers,
            heap,
            dep_probes,
            crate::engine_status::SlotHandle::NONE,
            bs_id,
            &tc_cfg_owned,
            &tc_names,
            tc_feature_rows.as_slice(),
            &given,
            depth,
        )?;
        let slice: &[u8] = bump.alloc_slice_copy(&encoded);
        ran_by_script.insert(bs_id, (slice, kept_tree, kept_root));
        dep_script_bytes.insert(uid, slice);
    }

    // 3. Open fetched package packs for non-member crates in `unit_order`.
    let pack_dir = PackDir { folder: store.join("sources"), frame };
    let mut store_sources = StoreSources::new(lock, pack_dir, PackView::open_source_put, alloc)
        .map_err(|e| std::format!("opening fetched sources store: {e}"))?;

    let (unit_keys, shareable_deps) = compute_native_unit_keys(
        &NativeUnitKeyInputs {
            host_triple,
            tc_id,
            tc_cfg: &tc_cfg_owned,
            graph,
            lock,
            members,
            unit_order,
            unit_to_pos,
            dep_script_bytes: &dep_script_bytes,
        },
        alloc,
    )?;
    // Crate 0 is the root, followed by dependencies, any proc-macro shim, then host crates.
    let (artifact, tc_base) = match mode {
        CompileMode::BuildScript => (NativeArtifact::BuildScript, unit_order.len()),
        CompileMode::ProcMacro => {
            let shim = unit_order.len();
            let crate_key = unit_keys.first().copied()
                .ok_or_else(|| static_compile_err("missing proc-macro root key"))?;
            (NativeArtifact::ProcMacro { shim, crate_key }, shim + 1)
        }
    };
    let total_crates = tc_base + tc_crates.len();

    let mut crates: AVec<'_, CrateInput<'_>> = OwnVec::with_capacity_in(total_crates, alloc);
    let mut origins: OwnVec<CrateOrigin<'a>, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut env_facts: OwnVec<Option<EnvFacts<'a>>, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut editions: OwnVec<Edition, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut proc_keys: OwnVec<(usize, CrateItemKey), Bump<'a>> = OwnVec::new_in(bump);

    let mut base_cfg: AVec<'_, (&str, Option<&str>)> =
        OwnVec::with_capacity_in(tc_cfg_owned.len() + 2, alloc);
    for (n, v) in &tc_cfg_owned {
        base_cfg.push((&*bump.alloc_str(n), v.as_deref().map(|s| &*bump.alloc_str(s))));
    }
    base_cfg.push(("debug_assertions", None));

    let pm_tc_crate_idx = tc.proc_macro().map(|i| tc_base + i);

    let file_area_dir = store.join(blaze_build_script::outputs::FILE_AREA);
    let mut unit_script_entries: OwnVec<Option<(ContentId, OutputsRef<'a>)>, Bump<'a>> =
        OwnVec::with_capacity_in(unit_order.len(), bump);

    for (pos, &uid) in unit_order.iter().enumerate() {
        let Some(u) = graph.units.get(uid.index()) else {
            return Err(SelfCompileError::Failed(std::format!("unit {} out of range", uid.0)));
        };
        let crate_key = unit_keys.get(pos).copied().ok_or_else(|| static_compile_err("missing native unit key"))?;

        let (prefix_str, origin, seen_root) =
            if let Some((_, dir, kind)) = members.iter().find(|(id, _, _)| *id == u.package) {
                let pkg_dir = if dir.is_empty() {
                    checkout.path().to_path_buf()
                } else {
                    checkout.path().join(dir)
                };
                let ws_prefix: &'a str = bump.alloc_str(&std::format!("/checkout/{pos}/"));
                let (prefix, seen, workspace_member) = match kind {
                    blaze_world::PathKind::Member => {
                        let rel_dir: &'a str = if dir.is_empty() { "" } else { bump.alloc_str(dir) };
                        let seen = SeenRoot::member(rel_dir).map_err(|e| {
                            SelfCompileError::Failed(std::format!(
                                "member directory for `{}`: {e}",
                                u.name.as_str()
                            ))
                        })?;
                        let prefix: &'a str = if rel_dir.is_empty() {
                            ws_prefix
                        } else {
                            bump.alloc_str(&std::format!("{ws_prefix}{rel_dir}/"))
                        };
                        (
                            prefix,
                            seen,
                            Some(WorkspaceMember {
                                ws_dir: checkout.path().to_path_buf(),
                                ws_prefix,
                                rel_dir,
                            }),
                        )
                    }
                    blaze_world::PathKind::External => (ws_prefix, SeenRoot::Package, None),
                };
                (prefix, CrateOrigin::Checkout { pkg_dir, prefix, workspace_member }, seen)
            } else {
                let (view, dir) = store_sources.files(u.package).map_err(|e| {
                    std::format!("locating fetched package {} {}: {e}", u.name.as_str(), u.version.as_str())
                })?;
                let prefix: &'a str = canonical_pack_prefix(crate_key, bump);
                let dir_s: &'a str = bump.alloc_str(dir.as_str());
                (prefix, CrateOrigin::Pack { view, prefix, dir: dir_s }, SeenRoot::Package)
            };

        let root_path = bump.alloc_str(&std::format!("{prefix_str}{}", u.root.as_str()));

        let mut feats: OwnVec<&str, Bump<'_>> = OwnVec::with_capacity_in(u.features.len(), bump);
        for f in u.features.iter() {
            feats.push(bump.alloc_str(f.as_str()));
        }
        feats.sort_unstable();
        feats.dedup();
        let feats_slice: &[&str] = feats.into_bump_slice();

        let script_entry: Option<(ContentId, OutputsRef<'a>)> = dep_script_bytes
            .get(&uid)
            .and_then(|bytes| {
                let opened = OutputsRef::open(bytes).ok()?;
                let area: &'a blaze_world::StoredFiles = frame.alloc(blaze_world::StoredFiles::new(
                    Some(file_area_dir.clone()),
                    opened.stored().map(|file| *file.sha256),
                ));
                let out_id = ContentId::of("blaze-cli dep script outputs 1", bytes);
                Some((out_id, opened.with_area(area)))
            });
        let script_ref: Option<OutputsRef<'a>> = script_entry.map(|(_, r)| r);
        unit_script_entries.push(script_entry);

        let mut cfg: OwnVec<(&str, Option<&str>), Bump<'_>> =
            OwnVec::with_capacity_in(base_cfg.len() + feats_slice.len() + 4, bump);
        cfg.extend_from_slice(base_cfg.as_slice());
        for &f in feats_slice {
            cfg.push(("feature", Some(f)));
        }
        if let Some(ref outputs) = script_ref {
            for (k, v) in outputs.cfgs() {
                cfg.push((bump.alloc_str(k), v.map(|val| &*bump.alloc_str(val))));
            }
        }
        cfg.sort_unstable();
        cfg.dedup();

        let mut deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(u.deps.len() + 1, bump);
        for dep in u.deps.iter() {
            if let Some(&dep_pos) = unit_to_pos.get(&dep.unit) {
                deps.push((bump.alloc_str(dep.name.as_str()), dep_pos));
            }
        }
        let unit_implicit = implicit(u.edition, &u.kind);
        if unit_implicit.proc_macro
            && !deps.iter().any(|(name, _)| *name == "proc_macro")
            && let Some(pm_idx) = pm_tc_crate_idx
        {
            deps.push(("proc_macro", pm_idx));
        }

        let facts = EnvFacts {
            crate_name: bump.alloc_str(u.crate_name.as_str()),
            package: Some((bump.alloc_str(u.name.as_str()), bump.alloc_str(u.version.as_str()))),
            bin: None,
            seen: seen_root,
            read_folder: prefix_str,
            build_script: u.build_script.is_some(),
            script: script_ref,
            test_or_bench: false,
            bin_exes: BinNames::NONE,
            meta: graph.meta_of(u.package).map(|m| m.vars()),
        };

        let unit_edition = syntax_edition(u.edition);
        crates.push(CrateInput {
            name: bump.alloc_str(u.crate_name.as_str()),
            key: crate_key,
            edition: unit_edition,
            implicit: unit_implicit,
            root: root_path,
            shown_from: prefix_str,
            features: feats_slice,
            deps: deps.into_bump_slice(),
            cfg: cfg.into_bump_slice(),
            script: script_ref,
        });
        origins.push(origin);
        env_facts.push(Some(facts));
        editions.push(unit_edition);
        if let Some(&pm_key) = dep_pm_keys_by_unit.get(&uid) {
            proc_keys.push((pos, pm_key));
        }
    }

    // Synthesized native proc-macro shim (strictly before `tc_base` so its `#[no_mangle] getenv`
    // overrides libc `getenv` via `export_override_crates`).
    let rust24 = edition::PackageEdition::of_manifest("2024")
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("missing 2024 edition")))?;
    if let NativeArtifact::ProcMacro { .. } = artifact {
        let shim_root = "/virtual/shim/src/lib.rs";
        let shim_key = CrateItemKey(ContentId::of(
            "blaze native pm shim 1",
            NATIVE_PROC_MACRO_SHIM.as_bytes(),
        ));
        let mut shim_cfg: OwnVec<(&str, Option<&str>), Bump<'_>> =
            OwnVec::with_capacity_in(base_cfg.len(), bump);
        shim_cfg.extend_from_slice(base_cfg.as_slice());
        let mut shim_deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(1, bump);
        if let Some(pm_idx) = pm_tc_crate_idx {
            shim_deps.push(("proc_macro", pm_idx));
        }
        crates.push(CrateInput {
            name: "blaze_native_pm_shim",
            key: shim_key,
            edition: Edition::E2024,
            implicit: implicit(rust24, &UnitKind::Lib),
            root: shim_root,
            shown_from: "/virtual/shim/",
            features: &[],
            deps: shim_deps.into_bump_slice(),
            cfg: shim_cfg.into_bump_slice(),
            script: None,
        });
        origins.push(CrateOrigin::Virtual { root: shim_root, text: NATIVE_PROC_MACRO_SHIM });
        env_facts.push(Some(toolchain_env_facts("blaze_native_pm_shim", "/virtual/shim/")));
        editions.push(Edition::E2024);
    }

    // Host toolchain crates from unified `Toolchain::open` (Rule 30: exact same keys, cfg,
    // edition, implicit, and dependency graph as `Stage::Names`).
    for (tc_idx, u) in tc_crates.iter().enumerate() {
        let mut deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(u.deps.len(), bump);
        for &(name, dep_idx) in u.deps {
            deps.push((name, tc_base + dep_idx));
        }
        crates.push(CrateInput {
            name: u.name,
            key: u.key,
            edition: u.edition,
            implicit: u.implicit,
            root: u.root,
            shown_from: u.shown_from,
            features: u.features,
            deps: deps.into_bump_slice(),
            cfg: u.cfg,
            script: None,
        });
        origins.push(CrateOrigin::Toolchain { view: tc_packs[tc_idx], prefix: u.shown_from });
        env_facts.push(Some(toolchain_env_facts(u.name, u.shown_from)));
        editions.push(u.edition);
    }

    let role_id = |opt: Option<usize>| {
        opt.and_then(|i| u32::try_from(tc_base + i).ok()).map(CrateId)
    };
    let sysroot = Sysroot {
        core: role_id(tc.core()),
        alloc: role_id(tc.alloc()),
        std: role_id(tc.std()),
        proc_macro: role_id(tc.proc_macro()),
        bstd: role_id(tc.bstd()),
    };

    // 4. Resolve user crates with `blaze-scope`, reusing the pre-resolved, wave-shared host
    //    sysroot (`resolved_sysroot`, 0 `SYSROOT_INIT_LOCK`, 0 re-mmaps, Rule 21 & Rule 51).
    let module_name = graph
        .units
        .get(root_unit.index())
        .map_or("<unknown>", |u| u.name.as_str());
    let live_slot = if depth == 0 { slot } else { crate::engine_status::SlotHandle::NONE };
    live_slot.set_label(|dst| {
        let _ = write!(dst, "{module_name} · resolving");
    });
    let frozen_sources: &'a FrozenNativeSources<'a, 'a> = frame.alloc(FrozenNativeSources {
        origins: origins.into_bump_slice(),
        env_facts: env_facts.into_bump_slice(),
        editions: editions.into_bump_slice(),
        proc_keys: proc_keys.into_bump_slice(),
        procs: pm_hook,
        heap,
    });

    let mut exported_macros: std::vec::Vec<Exported> = std::vec::Vec::new();
    let mut kept_names: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_names_proofs: OwnVec<Option<blaze_scope::names_record::Verified<'a>>, Bump<'a>> =
        OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_items: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_items_proofs: OwnVec<Option<blaze_scope::items_record::VerifiedItems<'a>>, Bump<'a>> =
        OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_proc_macros: OwnVec<bool, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_files: OwnVec<&'a [(&'a str, &'a str)], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_tc_packs: OwnVec<Option<PackView<'a>>, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_expansions: OwnVec<&'a [(LibKey, &'a str)], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_origins: OwnVec<&'a [(LibKey, &'a [u8])], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_mapped_expansions: OwnVec<Option<&'a [u8]>, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_link_tables: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(unit_order.len(), bump);

    {
        let scope_frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
            .map_err(|_| SelfCompileError::StoreError("failed to reserve native scope frame".into()))?;
        let scope_erased = Erased::new(&scope_frame);
        let scope_bump = scope_erased.bump();
        let scope_alloc = scope_erased.handle();

        let tc_keys: AVec<'_, CrateItemKey> = {
            let mut ks = OwnVec::with_capacity_in(tc_crates.len(), scope_alloc);
            for c in tc_crates {
                ks.push(c.key);
            }
            ks
        };
        let sysroot_kept = crate::native_sysroot::ResolvedHostSysrootKept::new(tc_base, resolved_sysroot);
        let wave_kept = WaveResolveKept::new(
            sysroot_kept,
            store,
            producers,
            tc_keys.as_slice(),
            crates.as_slice(),
            unit_order.len(),
            shareable_deps.as_slice(),
            dep_probes.wave.dep_scopes(),
            heap.shared(),
        );

        let solved = {
            let _resolve_span = cx.span("native compile: resolve_kept");
            let scope_sources = WorkerNativeSources::new_in(frozen_sources, &scope_frame);
            let pool_workers = usize::try_from(cx.workers()).unwrap_or(1).max(1);
            let outline_cap = worker_budget_override
                .map_or(pool_workers, |ov| ov.max(1).min(pool_workers))
                .min(crate::code_pool::MAX_WORKERS);
            let outline_workers = core::num::NonZeroU32::new(
                u32::try_from(outline_cap).unwrap_or(1).max(1),
            )
            .unwrap_or(core::num::NonZeroU32::MIN);
            let par = CompilePar::new(cx, outline_workers, heap.shared())?;
            let ready = Ready::serial(core::time::Duration::from_secs(120));
            let (solved, _) = resolve_kept(
                crates.as_slice(),
                sysroot,
                scope_sources,
                &par,
                &ready,
                &wave_kept,
                scope_bump,
            )
            .map_err(|(at, e)| {
                let name = crates.get(at).map_or("<unknown>", |c| c.name);
                classify_scope_resolve_error(name, &e)
            })?;
            drop(par);
            solved
        };

        if let Some(Solved::Solved(root_scope)) = solved.first()
            && mode == CompileMode::ProcMacro
        {
            for (idx, entry) in root_scope.names.proc_exports.iter().enumerate() {
                let helper_list: std::vec::Vec<std::string::String> = entry
                    .helpers
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned)
                    .collect();
                exported_macros.push(Exported {
                    index: u32::try_from(idx).map_err(|_| static_compile_err("proc-macro export index exceeds u32"))?,
                    kind: match entry.kind {
                        blaze_surface::ProcKind::Derive => ProcKind::Derive,
                        blaze_surface::ProcKind::Attr => ProcKind::Attr,
                        blaze_surface::ProcKind::FnLike => ProcKind::FnLike,
                    },
                    name: entry.macro_name.to_owned(),
                    helpers: helper_list,
                });
            }
        }

        // Freeze records into `frame` so `scope_frame` drops cleanly before native codegen.
        let _freeze_span = cx.span("native compile: freeze records");
        let shared_alloc = heap.shared();
        for (krate, entry) in solved.iter().enumerate() {
            let tc_pack = (krate >= tc_base).then(|| tc_packs[krate - tc_base]);
            kept_tc_packs.push(tc_pack);
            let is_pm = crates.get(krate).is_some_and(|c| c.implicit.proc_macro);
            kept_proc_macros.push(is_pm);
            match entry {
                Solved::Solved(scope) => {
                    let c = scope.names;
                    let nr = names_record::encode(scope_erased.arena(), c)
                        .map_err(|e| std::format!("names_record encode for `{}`: {e:?}", c.name))?;
                    let ir = items_record::encode(c, scope_alloc)
                        .map_err(|e| std::format!("items_record encode for `{}`: {e:?}", c.name))?;
                    let (names_bytes, items_bytes): (&'a [u8], &'a [u8]) =
                        (aligned(&nr, bump), aligned(&ir, bump));
                    kept_names.push(names_bytes);
                    kept_names_proofs.push(
                        blaze_scope::names_record::Verified::check_header(names_bytes)
                            .ok()
                            .map(|v| v.bind_bump_cache(bump)),
                    );
                    kept_items.push(items_bytes);
                    kept_items_proofs.push(
                        blaze_scope::items_record::VerifiedItems::check_header(items_bytes).ok(),
                    );
                    let link_table_slice: Option<&'a [u8]> = if krate < unit_order.len() {
                        let mut lt_buf: AVec<'_, u8> = OwnVec::new_in(scope_alloc);
                        blaze_ladder::native_links::scope_table(c, &mut lt_buf, scope_bump)
                            .map_err(|e| SelfCompileError::Failed(std::format!("native link table for `{}`: {e:?}", c.name)))?;
                        let lt = bump.alloc_slice_copy(lt_buf.as_slice());
                        kept_link_tables.push(lt);
                        Some(lt)
                    } else {
                        None
                    };
                    let files_slice: &'a [(&'a str, &'a str)] = if krate >= tc_base {
                        &[]
                    } else {
                        let mut f_vec: OwnVec<(&'a str, &'a str), Bump<'a>> =
                            OwnVec::with_capacity_in(c.files.len(), bump);
                        for f in c.files.iter() {
                            f_vec.push((&*bump.alloc_str(f.package.as_str()), bump.alloc_str(f.text)));
                        }
                        f_vec.sort_unstable_by_key(|(p, _)| *p);
                        f_vec.dedup_by_key(|(p, _)| *p);
                        f_vec.into_bump_slice()
                    };
                    kept_files.push(files_slice);

                    let mut e_map = blaze_own::BTreeMap::new_in(scope_alloc);
                    let mut o_map = blaze_own::BTreeMap::new_in(scope_alloc);
                    for (call, e) in c.expansions.iter() {
                        if let Some(m) = e.made.as_ref() {
                            e_map.insert(*call, m.text);
                            let bytes: &[u8] = match &m.origins {
                                Ok(b) => b,
                                Err(_) => &[],
                            };
                            o_map.insert(*call, bytes);
                        }
                    }
                    let mut e_vec: OwnVec<(LibKey, &'a str), Bump<'a>> =
                        OwnVec::with_capacity_in(e_map.len(), bump);
                    for (&call, &text) in e_map.iter() {
                        e_vec.push((call, bump.alloc_str(text)));
                    }
                    let mut o_vec: OwnVec<(LibKey, &'a [u8]), Bump<'a>> =
                        OwnVec::with_capacity_in(o_map.len(), bump);
                    for (&call, &bytes) in o_map.iter() {
                        o_vec.push((call, bump.alloc_slice_copy(bytes)));
                    }
                    let exp_slice: &'a [(LibKey, &'a str)] = e_vec.into_bump_slice();
                    let orig_slice: &'a [(LibKey, &'a [u8])] = o_vec.into_bump_slice();
                    kept_expansions.push(exp_slice);
                    kept_origins.push(orig_slice);
                    kept_mapped_expansions.push(None);

                    if krate < unit_order.len()
                        && shareable_deps.get(krate).copied().unwrap_or(false)
                        && let Some(lt) = link_table_slice
                        && let Some((exports, inner, read)) = wave_kept.take_made(krate)
                        && let Some(input) = crates.get(krate)
                    {
                        let mut cached_files = OwnVec::with_capacity_in(files_slice.len(), shared_alloc);
                        for &(p, text) in files_slice {
                            cached_files.push((
                                blaze_own::String::from_str_in(p, shared_alloc),
                                blaze_own::String::from_str_in(text, shared_alloc),
                            ));
                        }
                        let mut cached_exps = OwnVec::with_capacity_in(exp_slice.len(), shared_alloc);
                        for &(call, text) in exp_slice {
                            cached_exps.push((call, blaze_own::String::from_str_in(text, shared_alloc)));
                        }
                        let mut cached_origs = OwnVec::with_capacity_in(orig_slice.len(), shared_alloc);
                        for &(call, bytes) in orig_slice {
                            cached_origs.push((
                                call,
                                OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(bytes, shared_alloc),
                            ));
                        }
                        let cached = OwnArc::new_in(
                            CachedDepScope {
                                exports,
                                inner,
                                read,
                                names: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(names_bytes, shared_alloc),
                                items: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(items_bytes, shared_alloc),
                                link_table: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(lt, shared_alloc),
                                files: cached_files,
                                expansions: cached_exps,
                                origins: cached_origs,
                            },
                            shared_alloc,
                        );
                        let scope_path = native_dep_scope_cache_path(
                            store,
                            producers,
                            tc_keys.as_slice(),
                            input.key,
                        );
                        save_cached_dep_scope_to_disk(&scope_path, &cached, shared_alloc);
                        dep_probes.wave.dep_scopes().insert(input.key, cached);
                    }
                }
                Solved::Found { .. } => {
                    if krate < unit_order.len()
                        && let Some(cached) = wave_kept.hit(krate)
                    {
                        let names_bytes = aligned(cached.names.as_ref(), bump);
                        let items_bytes = aligned(cached.items.as_ref(), bump);
                        kept_names.push(names_bytes);
                        kept_names_proofs.push(
                            blaze_scope::names_record::Verified::check_header(names_bytes)
                                .ok()
                                .map(|v| v.bind_bump_cache(bump)),
                        );
                        kept_items.push(items_bytes);
                        kept_items_proofs.push(
                            blaze_scope::items_record::VerifiedItems::check_header(items_bytes).ok(),
                        );
                        kept_link_tables.push(bump.alloc_slice_copy(cached.link_table.as_ref()));
                        let mut f_vec: OwnVec<(&'a str, &'a str), Bump<'a>> =
                            OwnVec::with_capacity_in(cached.files.len(), bump);
                        for (p, text) in cached.files.iter() {
                            f_vec.push((bump.alloc_str(p.as_str()), bump.alloc_str(text.as_str())));
                        }
                        kept_files.push(f_vec.into_bump_slice());
                        let mut e_vec: OwnVec<(LibKey, &'a str), Bump<'a>> =
                            OwnVec::with_capacity_in(cached.expansions.len(), bump);
                        for (call, text) in cached.expansions.iter() {
                            e_vec.push((*call, bump.alloc_str(text.as_str())));
                        }
                        kept_expansions.push(e_vec.into_bump_slice());
                        let mut o_vec: OwnVec<(LibKey, &'a [u8]), Bump<'a>> =
                            OwnVec::with_capacity_in(cached.origins.len(), bump);
                        for (call, bytes) in cached.origins.iter() {
                            o_vec.push((*call, bump.alloc_slice_copy(bytes.as_ref())));
                        }
                        kept_origins.push(o_vec.into_bump_slice());
                        kept_mapped_expansions.push(None);
                        continue;
                    }
                    let Some(cached) = krate
                        .checked_sub(tc_base)
                        .and_then(|tc_idx| resolved_sysroot.crate_at(tc_idx))
                    else {
                        let name = crates.get(krate).map_or("<unknown>", |c| c.name);
                        return Err(SelfCompileError::StoreError(std::format!(
                            "sysroot crate `{name}` resolved as Kept without cached record"
                        )));
                    };
                    let names_bytes = cached.names.bytes();
                    let items_bytes = cached.items.bytes();
                    let Some(exp_v2) = cached.expansions_v2() else {
                        let name = crates.get(krate).map_or("<unknown>", |c| c.name);
                        return Err(SelfCompileError::StoreError(std::format!(
                            "sysroot crate `{name}` missing decoded expansions_v2 table"
                        )));
                    };
                    kept_names.push(names_bytes);
                    kept_names_proofs.push(
                        blaze_scope::names_record::Verified::check_header(names_bytes)
                            .ok()
                            .map(|v| v.bind_bump_cache(bump)),
                    );
                    kept_items.push(items_bytes);
                    kept_items_proofs.push(
                        blaze_scope::items_record::VerifiedItems::check_header(items_bytes).ok(),
                    );
                    kept_files.push(&[]);
                    kept_expansions.push(&[]);
                    kept_origins.push(&[]);
                    kept_mapped_expansions.push(Some(exp_v2));
                }
            }
        }
    }

    let mut keys: OwnVec<CrateItemKey, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut crate_names: OwnVec<&'a str, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut lang_crates: OwnVec<usize, Bump<'a>> = OwnVec::new_in(bump);
    for (idx, c) in crates.iter().enumerate() {
        keys.push(c.key);
        crate_names.push(bump.alloc_str(c.name));
        if idx >= tc_base {
            lang_crates.push(idx);
        }
    }
    let keys_slice: &'a [CrateItemKey] = keys.into_bump_slice();
    let crate_names_slice: &'a [&'a str] = crate_names.into_bump_slice();
    let lang_crates_slice: &'a [usize] = lang_crates.into_bump_slice();

    // 4b. Static safety tier classification across all untrusted crates `0..unit_order.len()`
    //     (Rules 9, 73, 74): selects `VerifiedSafe` (in-process fast path), `MemUnsafeOnly`
    //     (OS-confined worker / traced child), or `NativeFfi` (OS-confined worker / hermetic jail).
    let target_kind = match mode {
        CompileMode::BuildScript => blaze_build_script::safety::TargetKind::BuildScript,
        CompileMode::ProcMacro => blaze_build_script::safety::TargetKind::ProcMacro,
    };
    let root_package = graph.units.get(root_unit.index()).map(|u| u.package);
    let (script_package, script_version) = graph
        .units
        .get(root_unit.index())
        .map_or(("<unknown>", "0.0.0"), |u| (u.name.as_str(), u.version.as_str()));
    let mut closure_crates: OwnVec<blaze_build_script::safety::ClosureCrate<'_>, Bump<'_>> =
        OwnVec::with_capacity_in(unit_order.len(), bump);
    for (pos, &uid) in unit_order.iter().enumerate() {
        let Some(u) = graph.units.get(uid.index()) else {
            continue;
        };
        // When classifying a `BuildScript`, scan ONLY the build-script root unit (`build.rs` & its
        // resolved `mod` files) plus actual `build-dependencies` — never a runtime `Lib` unit of
        // the root package (e.g., `pcre2-sys`'s `src/lib.rs` / `src/bindings.rs`).
        if mode == CompileMode::BuildScript
            && uid != root_unit
            && root_package == Some(u.package)
            && u.kind != UnitKind::BuildScript
        {
            continue;
        }
        let src_files = kept_files.get(pos).copied()
            .ok_or_else(|| std::format!("missing safety inputs for native unit {}", uid.0))?;
        let mut cfiles: OwnVec<blaze_build_script::safety::ClosureFile<'_>, Bump<'_>> =
            OwnVec::with_capacity_in(src_files.len(), bump);
        for &(path, source) in src_files {
            cfiles.push(blaze_build_script::safety::ClosureFile { path, source });
        }
        closure_crates.push(blaze_build_script::safety::ClosureCrate {
            package: u.name.as_str(),
            version: u.version.as_str(),
            crate_name: u.crate_name.as_str(),
            files: cfiles.into_bump_slice(),
        });
    }
    let safety_input = blaze_build_script::safety::ClosureSafetyInput {
        target_kind,
        script_package,
        script_version,
        crates: closure_crates.as_slice(),
        untrusted_count: closure_crates.len(),
    };
    let safety_proof = blaze_build_script::safety::verify_closure_safety(&safety_input);
    let is_verified_safe = safety_proof.is_verified_safe();
    let published_safety = PublishedSafety::from_proof(&safety_proof);

    let frozen_kept: &'a FrozenKeptRecords<'a> = frame.alloc(FrozenKeptRecords {
        names: kept_names.into_bump_slice(),
        names_proofs: kept_names_proofs.into_bump_slice(),
        items: kept_items.into_bump_slice(),
        items_proofs: kept_items_proofs.into_bump_slice(),
        proc_macros: kept_proc_macros.into_bump_slice(),
        files: kept_files.into_bump_slice(),
        tc_packs: kept_tc_packs.into_bump_slice(),
        expansions: kept_expansions.into_bump_slice(),
        origins: kept_origins.into_bump_slice(),
        mapped_expansions: kept_mapped_expansions.into_bump_slice(),
    });
    let worker_load: &'a WorkerKeptRecords<'a, 'a> =
        frame.alloc(WorkerKeptRecords { shared: frozen_kept, frame });
    let log: &'a Log<'a> = frame.alloc(Log::new(crate_names_slice, alloc));
    let records: &'a Records<'a> =
        frame.alloc(Records::new(keys_slice, worker_load, log, frame, alloc));

    // Lay out any native C static archives, system libraries, Rust C exports, and initializer
    // statics produced by dependency build scripts in link order (dependent before dependency,
    // Issue #2988). Fast-paths to `None` when every crate has no dep build script and an empty
    // link table.
    let native_export: Option<crate::engine_native::ExportNative<'a>> =
        if let Some(link_platform) = crate::native_image::platform() {
            let link_order = native_module_link_order(graph, unit_order, unit_to_pos, alloc);
            let mut layout_crates: OwnVec<crate::engine_native::NativeModuleCrate<'a>, Bump<'a>> =
                OwnVec::with_capacity_in(link_order.len(), bump);
            for &pos in link_order.iter() {
                if let (Some(&table), Some(&outputs), Some(&name)) = (
                    kept_link_tables.get(pos),
                    unit_script_entries.get(pos),
                    crate_names_slice.get(pos),
                ) {
                    layout_crates.push(crate::engine_native::NativeModuleCrate {
                        package: name,
                        table,
                        outputs,
                    });
                }
            }
            let sdk = dep_probes.shared.map(|s| s.sdk());
            let fs = dep_probes.shared.map(|s| s.fs());
            crate::engine_native::layout_native_module_crates(
                cx,
                link_platform,
                producers.get::<blaze_ids::producer::Native>(),
                layout_crates.as_slice(),
                sdk,
                fs,
                frame,
                bump,
            )
            .map_err(SelfCompileError::Failed)?
        } else {
            None
        };

    let mut shareable_dep_edges: AVec<'_, (usize, usize)> = OwnVec::new_in(alloc);
    for (pos, &uid) in unit_order.iter().enumerate() {
        if !shareable_deps.get(pos).copied().unwrap_or(false) {
            continue;
        }
        if let Some(u) = graph.units.get(uid.index()) {
            for dep in u.deps.iter() {
                if let Some(&dep_pos) = unit_to_pos.get(&dep.unit)
                    && shareable_deps.get(dep_pos).copied().unwrap_or(false)
                {
                    shareable_dep_edges.push((pos, dep_pos));
                }
            }
        }
    }

    let bytes = emit_native_from_records(
        cx,
        clock,
        store,
        records,
        keys_slice,
        crate_names_slice,
        lang_crates_slice,
        shareable_deps.as_slice(),
        shareable_dep_edges.as_slice(),
        unit_order.len(),
        is_verified_safe,
        frozen_kept,
        frozen_sources,
        infer_frame,
        tc_id,
        producers,
        artifact,
        module_name,
        native_export.as_ref(),
        worker_budget_override,
        dep_probes.wave,
        live_slot,
        frame,
        bump,
        alloc,
        heap,
    )?;

    Ok(CompiledNative { bytes, macros: exported_macros, safety: published_safety })
}

/// Computes deterministic link order (reverse post-order DFS: every dependent crate strictly before
/// every dependency it links against, matching `native_image::closure`) over `0..unit_order.len()`.
fn native_module_link_order<'a>(
    graph: &UnitGraph<'_>,
    unit_order: &[UnitId],
    unit_to_pos: &blaze_own::cap::BTreeMap<UnitId, usize>,
    alloc: Alloc<'a>,
) -> crate::guarded::Scratch<'a, usize> {
    with alloc = alloc {
        let n = unit_order.len();
        let mut seen = crate::guarded::Scratch::with_capacity(n);
        seen.resize(n, false);
        let mut order = crate::guarded::Scratch::with_capacity(n);
        let mut stack = crate::guarded::Scratch::with_capacity(n.saturating_mul(2));
        if n > 0 {
            stack.push((0, false));
        }
        while let Some((pos, finished)) = stack.pop() {
            if finished {
                order.push(pos);
                continue;
            }
            if seen.get(pos).copied().unwrap_or(true) {
                continue;
            }
            if let Some(slot) = seen.get_mut(pos) {
                *slot = true;
            }
            stack.push((pos, true));
            if let Some(&uid) = unit_order.get(pos)
                && let Some(u) = graph.units.get(uid.index())
            {
                for dep in u.deps.iter() {
                    if let Some(&dep_pos) = unit_to_pos.get(&dep.unit)
                        && !seen.get(dep_pos).copied().unwrap_or(true)
                    {
                        stack.push((dep_pos, false));
                    }
                }
            }
        }
        order.reverse();
        order
    }
}

const NATIVE_TC_FACT_DOMAIN: &str = "blaze-cli native wave toolchain fact 1";
const NATIVE_TC_DIGEST_DOMAIN: &str = "blaze-cli native wave toolchain digest 3";
const NATIVE_TC_BODY_DOMAIN: &str = "blaze-cli native wave toolchain body 1";
const NATIVE_PROG_CRATE_FACT_DOMAIN: &str = "blaze-cli native wave program crate fact 1";

#[inline]
fn item_crate_prefix(item: ItemKey) -> [u8; 8] {
    let b = item.0.to_be_bytes();
    [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]
}

const NO_SHAREABLE_SLOT: u16 = u16::MAX;

/// Pure host keys are identical in both modes. Mode-sensitive records use the
/// requesting mode's overlay, including immutable registry dependencies.
struct NativeToolchainBodyIds<'a> {
    /// Sorted by 8-byte crate prefix:
    /// `(prefix, crate_key, is_shareable, is_strict_toolchain, shareable_slot)`.
    crates: crate::guarded::Scratch<'a, ([u8; 8], CrateItemKey, bool, bool, u16)>,
    /// Shareable dep crate keys indexed by `shareable_slot` (`0..shareable_keys.len()`).
    shareable_keys: crate::guarded::Scratch<'a, CrateItemKey>,
    /// Transitive dependency reachability bitset over `0..shareable_keys.len()`:
    /// bit `dep_slot` is set in row `src_slot` iff `src_slot` equals or transitively depends on
    /// `dep_slot`. Flat `[num_shareable * reach_words]` slab (`reach_words = num.div_ceil(64)`).
    shareable_reach: crate::guarded::Scratch<'a, u64>,
    reach_words: usize,
    mode: CompileMode,
    tc_id: ToolchainId,
    producers_digest: ContentId,
    toolchain_read: BodyRead,
}

struct NativeBodyIdsConfig<'c> {
    keys: &'c [CrateItemKey],
    lang_crates: &'c [usize],
    shareable_deps: &'c [bool],
    /// Direct `(dependent_crate_idx, dependency_crate_idx)` edges among `shareable_deps`.
    shareable_dep_edges: &'c [(usize, usize)],
    tc_id: ToolchainId,
    producers: &'c Producers,
    builder: &'c Builder,
    mode: CompileMode,
}

impl<'a> NativeToolchainBodyIds<'a> {
    #[cfg(test)]
    fn new(
        keys: &[CrateItemKey],
        lang_crates: &[usize],
        tc_id: ToolchainId,
        producers: &Producers,
        builder: &Builder,
        mode: CompileMode,
        alloc: Alloc<'a>,
    ) -> Self {
        Self::new_with_config(
            &NativeBodyIdsConfig {
                keys,
                lang_crates,
                shareable_deps: &[],
                shareable_dep_edges: &[],
                tc_id,
                producers,
                builder,
                mode,
            },
            alloc,
        )
    }

    fn new_with_config(cfg: &NativeBodyIdsConfig<'_>, alloc: Alloc<'a>) -> Self {
        let NativeBodyIdsConfig {
            keys,
            lang_crates,
            shareable_deps,
            shareable_dep_edges,
            tc_id,
            producers,
            builder,
            mode,
        } = *cfg;
        let (mut crates, shareable_keys, shareable_reach, reach_words) = with alloc = alloc {
            let mut idx_to_slot = crate::guarded::Scratch::with_capacity(keys.len());
            let mut shareable_keys = crate::guarded::Scratch::new();
            let mut crates = crate::guarded::Scratch::with_capacity(keys.len());
            for (idx, &key) in keys.iter().enumerate() {
                let is_tc = lang_crates.contains(&idx);
                let is_dep = !is_tc && shareable_deps.get(idx).copied().unwrap_or(false);
                let slot = if is_dep {
                    let s = u16::try_from(shareable_keys.len()).unwrap_or(NO_SHAREABLE_SLOT);
                    if s != NO_SHAREABLE_SLOT {
                        shareable_keys.push(key);
                    }
                    s
                } else {
                    NO_SHAREABLE_SLOT
                };
                idx_to_slot.push(slot);
                crates.push((key.prefix(), key, is_tc || is_dep, is_tc, slot));
            }
            let num_shareable = shareable_keys.len();
            let reach_words = num_shareable.div_ceil(64);
            let mut shareable_reach =
                crate::guarded::Scratch::with_capacity(num_shareable.saturating_mul(reach_words));
            shareable_reach.resize(num_shareable.saturating_mul(reach_words), 0u64);
            for s in 0..num_shareable {
                if let Some(word) = shareable_reach.get_mut(s * reach_words + (s / 64)) {
                    *word |= 1u64 << (s % 64);
                }
            }
            for &(from_idx, to_idx) in shareable_dep_edges {
                let from_slot = idx_to_slot.get(from_idx).copied().unwrap_or(NO_SHAREABLE_SLOT);
                let to_slot = idx_to_slot.get(to_idx).copied().unwrap_or(NO_SHAREABLE_SLOT);
                if from_slot != NO_SHAREABLE_SLOT && to_slot != NO_SHAREABLE_SLOT {
                    let f = usize::from(from_slot);
                    let t = usize::from(to_slot);
                    if let Some(word) = shareable_reach.get_mut(f * reach_words + (t / 64)) {
                        *word |= 1u64 << (t % 64);
                    }
                }
            }
            // Floyd-Warshall transitive closure over the tiny shareable dep DAG.
            for k in 0..num_shareable {
                let kw = k / 64;
                let kbit = 1u64 << (k % 64);
                for i in 0..num_shareable {
                    let reaches_k = shareable_reach
                        .get(i * reach_words + kw)
                        .is_some_and(|w| (*w & kbit) != 0);
                    if reaches_k && i != k {
                        for w in 0..reach_words {
                            let bits = shareable_reach.get(k * reach_words + w).copied().unwrap_or(0);
                            if let Some(dst) = shareable_reach.get_mut(i * reach_words + w) {
                                *dst |= bits;
                            }
                        }
                    }
                }
            }
            (crates, shareable_keys, shareable_reach, reach_words)
        };
        crates.sort_unstable_by_key(|&(prefix, _, _, _, _)| prefix);

        let mut prod_h = blaze_ids::Hasher::new(NATIVE_TC_DIGEST_DOMAIN);
        prod_h.part(crate::graph::TRIPLE.as_bytes());
        prod_h.part(&tc_id.0);
        prod_h.id(producers.get::<blaze_ids::producer::Names>().id());
        prod_h.id(producers.get::<blaze_ids::producer::Expander>().id());
        prod_h.id(producers.get::<blaze_ids::producer::Lowering>().id());
        prod_h.id(producers.get::<CodeBuilder>().id());
        prod_h.id(producers.get::<blaze_ids::producer::Whole>().id());
        let blaze_ed = match builder.edition.blaze {
            None => 0u8,
            Some(ed) => 1u8.saturating_add(ed as u8),
        };
        prod_h.part(&[builder.edition.syntax as u8, blaze_ed]);
        let producers_digest = prod_h.finish();

        let toolchain_read = BodyRead {
            fact: ContentId::of(NATIVE_TC_FACT_DOMAIN, b"native host toolchain").0,
            digest: producers_digest.0,
        };
        Self {
            mode,
            crates,
            shareable_keys,
            shareable_reach,
            reach_words,
            tc_id,
            producers_digest,
            toolchain_read,
        }
    }

    #[inline]
    fn crate_row(&self, item: ItemKey) -> Option<(CrateItemKey, bool, bool, u16)> {
        let prefix = item_crate_prefix(item);
        let idx = self.crates.binary_search_by_key(&prefix, |&(p, _, _, _, _)| p).ok()?;
        // An ambiguous prefix cannot establish toolchain ownership.
        if self.crates.get(idx + 1).is_some_and(|r| r.0 == prefix)
            || (idx > 0 && self.crates[idx - 1].0 == prefix)
        {
            return None;
        }
        let &(_, key, is_shareable, is_tc, slot) = self.crates.get(idx)?;
        Some((key, is_shareable, is_tc, slot))
    }

    #[inline]
    fn reaches_slot(&self, from: u16, target: u16) -> bool {
        let f = usize::from(from);
        let t = usize::from(target);
        if self.reach_words == 0 {
            return from == target;
        }
        self.shareable_reach
            .get(f * self.reach_words + (t / 64))
            .is_some_and(|w| (*w & (1u64 << (t % 64))) != 0)
    }

    /// Returns the unique dominating shareable dep [`CrateItemKey`] when one dep in `touched`
    /// transitively depends on every other dep in `touched`, or `None` if incomparable sibling
    /// shareable deps were referenced.
    fn dominator_of_shareable_slots(&self, touched: &[u16]) -> Option<CrateItemKey> {
        let first = *touched.first()?;
        if touched.len() == 1 {
            return self.shareable_keys.get(usize::from(first)).copied();
        }
        for &candidate in touched {
            if touched.iter().all(|&other| self.reaches_slot(candidate, other)) {
                return self.shareable_keys.get(usize::from(candidate)).copied();
            }
        }
        None
    }
}

impl BodyIds for NativeToolchainBodyIds<'_> {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        if let Some((crate_key, true, _, _)) = self.crate_row(item) {
            let mut h = blaze_ids::Hasher::new(NATIVE_TC_BODY_DOMAIN);
            h.id(&self.producers_digest);
            h.part(&self.tc_id.0);
            h.id(&crate_key.0);
            h.part(&item.0.to_be_bytes());
            return Some(BodyId {
                key: h.finish(),
                reads: core::slice::from_ref(&self.toolchain_read),
            });
        }
        let mut key = [0u8; 32];
        key[..16].copy_from_slice(&item.0.to_be_bytes());
        Some(BodyId { key: blaze_ids::ContentId(key), reads: &[] })
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == self.toolchain_read.fact).then_some(self.toolchain_read.digest)
    }

    fn crate_fact(&self, item: ItemKey) -> Option<BodyRead> {
        if is_synthetic_item_key(item) {
            return None;
        }
        match self.crate_row(item) {
            Some((_, true, _, _)) => Some(self.toolchain_read),
            Some((crate_key, false, _, _)) => Some(BodyRead {
                fact: ContentId::of(NATIVE_PROG_CRATE_FACT_DOMAIN, &crate_key.0.0).0,
                digest: crate_key.0.0,
            }),
            None => {
                let prefix = item_crate_prefix(item);
                Some(BodyRead {
                    fact: ContentId::of(NATIVE_PROG_CRATE_FACT_DOMAIN, &prefix).0,
                    digest: ContentId::of(NATIVE_PROG_CRATE_FACT_DOMAIN, &item.0.to_be_bytes()).0,
                })
            }
        }
    }

    fn class(&self, item: ItemKey) -> CodeClass {
        match self.crate_row(item) {
            Some((_, true, _, _)) => CodeClass::Toolchain,
            _ => CodeClass::Program,
        }
    }
}

/// Returns `true` iff `name` is a pure compiler-emitted codegen routine (never a user `extern`
/// FFI call or OS syscall) that safe Rust codegen (`blaze-emit`) legitimately emits as a
/// `Space::Outside` target (`blaze_poll_page`, `blaze_emit::Routine` memory/arithmetic/unwind
/// helpers, or `blaze_lir::legalize::quad::SoftFloat` compiler-rt helpers).
fn is_compiler_emitted_outside_symbol(name: &str) -> bool {
    if name == "blaze_poll_page" {
        return true;
    }
    const ROUTINES: [blaze_emit::Routine; 19] = [
        blaze_emit::Routine::Memcpy,
        blaze_emit::Routine::Memmove,
        blaze_emit::Routine::Memset,
        blaze_emit::Routine::Memcmp,
        blaze_emit::Routine::Fmod,
        blaze_emit::Routine::Fmodf,
        blaze_emit::Routine::Udivti3,
        blaze_emit::Routine::Umodti3,
        blaze_emit::Routine::Divti3,
        blaze_emit::Routine::Modti3,
        blaze_emit::Routine::Floattidf,
        blaze_emit::Routine::Floatuntidf,
        blaze_emit::Routine::Floattisf,
        blaze_emit::Routine::Floatuntisf,
        blaze_emit::Routine::Fixdfti,
        blaze_emit::Routine::Fixunsdfti,
        blaze_emit::Routine::Fixsfti,
        blaze_emit::Routine::Fixunssfti,
        blaze_emit::Routine::UnwindResume,
    ];
    if ROUTINES.iter().any(|r| r.symbol() == name) {
        return true;
    }
    blaze_lir::legalize::SoftFloat::ALL.iter().any(|sf| sf.symbol() == name)
}

/// Check every untrusted row at assembly, including hits from either cache.
fn verify_outside_targets<'a>(
    crate_name: &str,
    module_name: &str,
    targets: impl Iterator<Item = Target>,
    name: impl Fn(CodeSymbol) -> Option<&'a str>,
) -> Result<(), SelfCompileError> {
    for target in targets.filter(|t| t.space.is_outside()) {
        let symbol = name(target.symbol);
        if symbol.is_none_or(|s| !is_compiler_emitted_outside_symbol(s)) {
            return Err(SelfCompileError::Failed(std::format!(
                "VerifiedSafe Layer-3 check refused `{module_name}`: untrusted crate `{crate_name}` directly references outside C symbol `{}`",
                symbol.unwrap_or("<unnamed>")
            )));
        }
    }
    Ok(())
}

fn verify_untrusted_code_no_outside(
    crate_name: &str,
    module_name: &str,
    view: &RecordView<'_>,
) -> Result<(), SelfCompileError> {
    verify_outside_targets(crate_name, module_name, (0..view.targets()).map(|i| view.target(i)), |s| view.name(s))
}

/// Layer-3 safety check for static/TLS datums owned by untrusted crates (`0..unit_order.len()`).
fn verify_untrusted_datum_no_outside(
    crate_name: &str,
    module_name: &str,
    datum: &DatumView<'_>,
) -> Result<(), SelfCompileError> {
    verify_outside_targets(crate_name, module_name, (0..datum.targets()).map(|i| datum.target(i)), |s| datum.name(s))
}

/// Only the strict toolchain shard crosses modes. A read answer is a digest,
/// so its kind must prove that it cannot hide an instance, type or binding.
fn classify_entry_shard(
    owner: ItemKey,
    owner_name: &[u8],
    entry: &[u8],
    ids: &NativeToolchainBodyIds<'_>,
) -> Option<CodeShard> {
    use blaze_ladder::code_records::reads::ReadKind;
    use blaze_ladder::symbols::{tls_symbol, witness_call_context};
    use blaze_tier::record::DeclaredKind;

    struct Classifier<'a, 'b> {
        ids: &'a NativeToolchainBodyIds<'b>,
        touched_slots: [u16; 32],
        touched_len: usize,
        overflowed_slots: bool,
        all_shareable: bool,
        contextual: bool,
    }
    impl Classifier<'_, '_> {
        fn visit(&mut self, item: ItemKey) {
            if !self.all_shareable {
                return;
            }
            match self.ids.crate_row(item) {
                Some((_, true, true, _)) => {}
                Some((_, true, false, slot)) => {
                    if slot == NO_SHAREABLE_SLOT {
                        self.overflowed_slots = true;
                    } else if !self.touched_slots[..self.touched_len].contains(&slot) {
                        if let Some(dst) = self.touched_slots.get_mut(self.touched_len) {
                            *dst = slot;
                            self.touched_len += 1;
                        } else {
                            self.overflowed_slots = true;
                        }
                    }
                }
                _ => {
                    self.all_shareable = false;
                }
            }
        }

        fn name(&mut self, name: &[u8]) -> Result<(), ()> {
            // each_item skips crate-less keys and strips witness context.
            // A synthetic head cannot by itself certify a toolchain owner.
            let head = name.get(..16).ok_or(())?.try_into().map_err(|_| ())?;
            self.contextual |= is_synthetic_item_key(ItemKey(u128::from_le_bytes(head)))
                || witness_call_context(name).is_some();
            each_item(name, |key| self.visit(key)).map_err(|_| ())
        }

        fn declared(&mut self, decl: blaze_ladder::code_records::Declared<'_>) -> Result<(), ()> {
            self.visit(decl.tabled);
            self.name(decl.name)
        }
    }

    let mut cls = Classifier {
        ids,
        touched_slots: [0; 32],
        touched_len: 0,
        overflowed_slots: false,
        all_shareable: true,
        contextual: false,
    };
    if is_synthetic_item_key(owner) {
        return None;
    }
    cls.visit(owner);
    cls.name(owner_name).ok()?;
    if !cls.all_shareable {
        return None;
    }

    // Vtable symbols are opaque hashes of their principals and arguments.
    // Even a target-free table cannot prove ownership, so keep all of them
    // (including tables with Outside relocations) in their originating mode.
    let mut carries_vtable = false;
    let mut vtable = |_: CodeSymbol, _: DatumView<'_>| {
        carries_vtable = true;
        Ok::<(), ()>(())
    };
    if entry.starts_with(&statics::STATIC_ENTRY_MAGIC[..]) {
        let view = statics::StaticEntryView::read(entry).ok()?;
        // Datum targets have no keyed declaration section. This excludes
        // every external relocation, including weak C symbols. OWN_DATUM
        // self-references do not have a target row.
        cls.contextual |= view.datum.targets() != 0;
        view.each_vtable(&mut vtable, |_| ()).ok()?;
        view.each_declared(|decl| cls.declared(decl), |_| ()).ok()?;
        view.each_static(|item| cls.visit(item));
    } else {
        let view = EntryView::read(entry).ok()?;
        view.each_vtable(&mut vtable, |_| ()).ok()?;
        view.each_declared(|decl| cls.declared(decl), |_| ()).ok()?;
        view.each_static(|item| cls.visit(item));
        view.each_thread_local(|item| cls.visit(item));

        // The sealed record has its own declarations and opaque fact rows,
        // separate from the ladder entry. Its reader requires a declaration
        // for every internal target. Check the symbol preimage as well.
        let record = &view.record;
        cls.contextual |= record.reads() != 0 || record.names() != 0 || record.inline_frames() != 0
            || (0..record.targets()).any(|i| record.target(i).space.is_outside());
        for i in 0..record.position_slots() {
            cls.visit(ItemKey(record.position_slot(i).item));
        }
        for i in 0..record.declared_count() {
            let decl = record.declared(i);
            let item = ItemKey(decl.item);
            match decl.kind {
                DeclaredKind::Instance if decl.item != 0 => {
                    cls.visit(item);
                    cls.name(decl.name).ok()?;
                    cls.contextual |= decl.symbol != fn_symbol_of_name(decl.name);
                }
                DeclaredKind::Static | DeclaredKind::ThreadLocal => {
                    cls.visit(item);
                    let symbol = if decl.kind == DeclaredKind::Static {
                        static_symbol(item)
                    } else {
                        tls_symbol(item)
                    };
                    cls.contextual |= decl.symbol != symbol;
                }
                DeclaredKind::Instance | DeclaredKind::Vtable | DeclaredKind::TlsGetter
                | DeclaredKind::TlsDescriptor | DeclaredKind::Bound => cls.contextual = true,
            }
        }
        for row in view.reads() {
            let (question, _) = row.ok()?;
            let kind = ReadKind::of(*question.first()?)?;
            let name = question.get(9..)?;
            cls.contextual |= match kind {
                ReadKind::Repr | ReadKind::Discriminant | ReadKind::ValidRange
                | ReadKind::Static | ReadKind::Abi | ReadKind::Nounwind | ReadKind::TrackCaller
                | ReadKind::CVariadic | ReadKind::LegacyConstGenerics | ReadKind::CoroutineState
                | ReadKind::CoroutineNiche => false,
                ReadKind::ForeignFn | ReadKind::ForeignStatic | ReadKind::Resolve
                | ReadKind::DropImpl | ReadKind::DropWithImpl | ReadKind::Normalize
                | ReadKind::OpaqueHidden | ReadKind::Const | ReadKind::ConstBlock
                | ReadKind::Promoted | ReadKind::ObjectTrait | ReadKind::Adt
                | ReadKind::PolyBodyText | ReadKind::Laid => true,
            };
            cls.name(name).ok()?;
        }
    }
    if !cls.all_shareable {
        return None;
    }
    if cls.overflowed_slots {
        return Some(CodeShard::WaveOnly);
    }
    if cls.touched_len == 0 {
        return Some(if carries_vtable || cls.contextual { CodeShard::Context } else { CodeShard::Toolchain });
    }
    match ids.dominator_of_shareable_slots(&cls.touched_slots[..cls.touched_len]) {
        Some(dom) => Some(CodeShard::Dep(dom)),
        None => Some(CodeShard::WaveOnly),
    }
}

/// Walk::end emits an optional poly pair, then an ordinary put and point.
/// Only the ordinary put can authorize a new shared pointer.
enum Publication {
    Idle,
    Poly(ItemKey),
    Ordinary(ItemKey),
    Pointer(CodeKey, Option<CodeShard>),
}

/// Per-compile [`CodeStore`] layering a private `MemoryStore` (for `CodeClass::Program` /
/// non-shareable entries) over the wave's [`SharedNativeCodeCache`] (for pure host-toolchain
/// and immutable crates.io host-dependency entries), pinning shared hits into `frame` so
/// [`CodeStore::get`] returns `&[u8]` with zero `unsafe`.
struct WaveCodeStore<'s, 'a> {
    local: MemoryStore<'static>,
    toolchain: &'s SharedNativeCodeCache,
    overlay: &'s SharedNativeCodeCache,
    ids: &'s NativeToolchainBodyIds<'a>,
    pinned: RefCell<Map<CodeKey, &'a [u8], FixedState, Alloc<'a>>>,
    frame: &'a Frame,
    publication: Publication,
    owner_name: AVec<'static, u8>,
}

impl<'s, 'a> WaveCodeStore<'s, 'a> {
    fn new(
        wave: &'s NativeWaveCache,
        ids: &'s NativeToolchainBodyIds<'a>,
        frame: &'a Frame,
        alloc: Alloc<'a>,
        heap_alloc: Alloc<'static>,
    ) -> Self {
        Self {
            local: MemoryStore::new_in(heap_alloc),
            toolchain: &wave.toolchain,
            overlay: wave.shared_code_for(ids.mode),
            ids,
            pinned: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })),
            frame,
            publication: Publication::Idle,
            owner_name: OwnVec::new_in(heap_alloc),
        }
    }

    // Both Publish and Retain finish with point(), but Retain can skip put().
    // Poly bytes have no independently proven owner. Keep that pair local.
    fn set_next_put_owner(&mut self, owner: ItemKey, name: &[u8], poly: Option<&PolyCanonicalArtifact>) {
        self.publication = if poly.is_some() { Publication::Poly(owner) } else { Publication::Ordinary(owner) };
        self.owner_name.clear();
        self.owner_name.extend_from_slice(name);
    }

    fn cache(&self, shard: CodeShard) -> &SharedNativeCodeCache {
        if shard == CodeShard::Toolchain { self.toolchain } else { self.overlay }
    }

    #[inline]
    fn get_pinned(&self, key: CodeKey) -> Option<&'a [u8]> {
        self.pinned.borrow().get(&key).copied()
    }
}

impl CodeStore for WaveCodeStore<'_, '_> {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
        if let Some(&bytes) = self.pinned.borrow().get(&key) {
            return Ok(Some(bytes));
        }
        if let Some(bytes) = self.local.get(key)? {
            return Ok(Some(bytes));
        }
        if let Some(arc) = self.overlay.get_entry(key).or_else(|| self.toolchain.get_entry(key))
        {
            let slice = self.frame.alloc_slice_copy(arc.as_ref());
            self.pinned.borrow_mut().insert(key, slice);
            return Ok(Some(slice));
        }
        Ok(None)
    }

    fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        let shard = match core::mem::replace(&mut self.publication, Publication::Idle) {
            Publication::Poly(owner) => {
                self.local.put(class, key, bytes)?;
                self.publication = Publication::Poly(owner);
                return Ok(());
            }
            Publication::Ordinary(owner) if class == CodeClass::Toolchain => {
                classify_entry_shard(owner, self.owner_name.as_slice(), bytes, self.ids)
            }
            Publication::Ordinary(_) | Publication::Idle | Publication::Pointer(..) => None,
        };
        match shard {
            Some(s) => self.cache(s).put_in_shard(key, bytes, s)?,
            None => self.local.put(class, key, bytes)?,
        }
        // Identical content can have different owners. Route the pointer by this
        // admission decision, never by whether those bytes happen to be shared.
        self.publication = Publication::Pointer(key, shard);
        Ok(())
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
        Ok(self.local.pointed(key)?
            .or_else(|| self.overlay.pointed(key))
            .or_else(|| self.toolchain.pointed(key)))
    }

    fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
        let shard = match core::mem::replace(&mut self.publication, Publication::Idle) {
            Publication::Poly(owner) => {
                self.local.point(class, key, content)?;
                self.publication = Publication::Ordinary(owner);
                return Ok(());
            }
            Publication::Pointer(target, shard) if target == content => shard,
            // Re-pointing an existing dependency hit may skip put entirely.
            Publication::Idle if class == CodeClass::Toolchain && self.local.get(content)?.is_none() => {
                self.overlay.shard_of_entry(content).filter(|s| matches!(s, CodeShard::Dep(_)))
            }
            Publication::Idle | Publication::Ordinary(_) | Publication::Pointer(..) => None,
        };
        if class == CodeClass::Toolchain && let Some(shard) = shard {
            self.cache(shard).point_in_shard(key, content, shard);
            return Ok(());
        }
        self.local.point(class, key, content)
    }
}

/// `Cx::scope`-backed parallel [`ExportRunner`] for self-compiled native build-script executables
/// (`export_par`) and proc-macro shared libraries (`export_dylib_par`): fans out fold hashing,
/// text copy + ARM64 relocation patching, segment writes, and Mach-O ad-hoc SHA-256 page signing
/// with zero `unsafe` and bit-for-bit deterministic output (Rule 25).
struct NativeExportRunner<'c> {
    cx: &'c bstd::cx::Cx,
    workers: core::num::NonZeroU32,
    shared: SharedAlloc<'static>,
    // ExportRunner has no error return. A failed chunk invalidates the entire image.
    join_failed: core::sync::atomic::AtomicBool,
}

impl NativeExportRunner<'_> {
    fn note_join(&self, result: Result<(), bstd::task::TaskError>) {
        if result.is_err() {
            self.join_failed.store(true, core::sync::atomic::Ordering::Relaxed);
        }
    }
}

impl ExportRunner for NativeExportRunner<'_> {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        let min_chunk = min_chunk.max(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if active <= 1 || out.len() <= min_chunk {
            if !out.is_empty() {
                f(0, out);
            }
            return;
        }
        let max_chunks = (out.len() / min_chunk).max(1);
        let num_chunks = active.min(max_chunks);
        if num_chunks <= 1 {
            f(0, out);
            return;
        }
        let chunk_len = out.len().div_ceil(num_chunks);
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = OwnVec::with_capacity_in(num_chunks, self.shared);
        let mut rest = out;
        let mut start = 0usize;
        while !rest.is_empty() {
            let take = chunk_len.min(rest.len());
            let (head, tail) = rest.split_at_mut(take);
            let chunk_start = start;
            handles.push(scope.may_overlap(
                "native export: link chunk worker",
                1 << 20,
                move |_worker_cx: &bstd::cx::Cx| -> Result<(), core::convert::Infallible> {
                    f_ref(chunk_start, head);
                    Ok(())
                },
            ));
            start = start.saturating_add(take);
            rest = tail;
        }
        for handle in handles {
            self.note_join(handle.join(self.cx));
        }
        self.note_join(scope.join(self.cx));
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        let num_parts = splits.len().saturating_sub(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if active <= 1 || num_parts <= 1 {
            SequentialExportRunner.map_splits_mut(buf, splits, results, f);
            return;
        }
        let num_workers = active.min(num_parts);
        let parts_per_worker = num_parts.div_ceil(num_workers);
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = OwnVec::with_capacity_in(num_workers, self.shared);
        let mut rest_buf = buf;
        let mut rest_res = results;
        let mut w_start = 0usize;
        while w_start < num_parts {
            let w_end = w_start.saturating_add(parts_per_worker).min(num_parts);
            let byte_start = splits.get(w_start).copied().unwrap_or(0);
            let byte_end = splits.get(w_end).copied().unwrap_or(byte_start);
            let byte_len = byte_end.saturating_sub(byte_start);
            let res_len = w_end.saturating_sub(w_start);
            let (buf_head, buf_tail) = rest_buf.split_at_mut(byte_len);
            let (res_head, res_tail) = rest_res.split_at_mut(res_len);
            let part_splits = &splits[w_start..=w_end];
            let base_part = w_start;
            handles.push(scope.may_overlap(
                "native export: link reloc worker",
                1 << 20,
                move |_worker_cx: &bstd::cx::Cx| -> Result<(), core::convert::Infallible> {
                    let mut cur_buf = buf_head;
                    let mut prev = part_splits.first().copied().unwrap_or(0);
                    for (local_i, &end) in part_splits.iter().skip(1).enumerate() {
                        let len = end.saturating_sub(prev);
                        let (part_slice, tail) = cur_buf.split_at_mut(len);
                        let val = f_ref(base_part + local_i, part_slice);
                        if let Some(slot) = res_head.get_mut(local_i) {
                            *slot = Some(val);
                        }
                        cur_buf = tail;
                        prev = end;
                    }
                    Ok(())
                },
            ));
            rest_buf = buf_tail;
            rest_res = res_tail;
            w_start = w_end;
        }
        for handle in handles {
            self.note_join(handle.join(self.cx));
        }
        self.note_join(scope.join(self.cx));
    }
}

fn entry_of_roots(roots: &Roots<'_>) -> Entry {
    if let Some(shim) = roots.shim() {
        return Entry::LangStart { lang_start: shim.lang_start.symbol, main: shim.main.symbol };
    }
    match roots.form {
        SpecialEntryForm::Unit => Entry::RustMain { main: roots.entry },
        SpecialEntryForm::CMain | SpecialEntryForm::Comptime => Entry::CMain { main: roots.entry },
        SpecialEntryForm::Hosted => Entry::Hosted { start: roots.entry },
    }
}

fn encode_bare_instance<'a>(
    item: ItemKey,
    alloc: Alloc<'a>,
) -> Result<(CodeSymbol, AVec<'a, u8>), SelfCompileError> {
    let empty = PortableTys::new_in(alloc);
    let mut name: AVec<'a, u8> = OwnVec::with_capacity_in(20, alloc);
    encode_instance(item, List::EMPTY, empty.view(), alloc, &mut name)
        .map_err(|e| SelfCompileError::Failed(std::format!("encode instance name: {e}")))?;
    let sym = fn_symbol_of_name(name.as_slice());
    Ok((sym, name))
}

fn code_touches_tls(view: &RecordView<'_>, getter: CodeSymbol, descriptor: CodeSymbol) -> bool {
    for i in 0..view.targets() {
        let t = view.target(i);
        match t.space {
            Space::Tls => return true,
            Space::Func if t.symbol == getter => return true,
            Space::Static if t.symbol == descriptor => return true,
            _ => {}
        }
    }
    false
}

/// Minimum row count to fan out native module row assembly/materialization across parallel workers.
const NATIVE_ASSEMBLE_PAR_MIN_ROWS: usize = 64;
/// Contiguous rows claimed per work-stealing chunk during parallel native module row assembly.
const NATIVE_ASSEMBLE_CHUNK_SIZE: usize = 32;
/// Virtual reservation for each parallel native-assemble worker's `Records` frame (untouched pages
/// cost zero RSS; reset whenever used bytes pass [`NATIVE_ASSEMBLE_WORKER_RESET`]; Rule 18).
const NATIVE_ASSEMBLE_WORKER_FRAME: usize = 1 << 30;
const NATIVE_ASSEMBLE_WORKER_RESET: usize = 128 << 20;
const NATIVE_ASSEMBLE_WORKER_KEEP: usize = 8 << 20;
/// Virtual reservation for each parallel native-assemble worker's per-row scratch frame (reset
/// and trimmed to [`NATIVE_ASSEMBLE_ROW_KEEP`] on scope exit via [`with_item_frame`]; Rule 18).
const NATIVE_ASSEMBLE_ROW_FRAME: usize = 256 << 20;
const NATIVE_ASSEMBLE_ROW_KEEP: usize = 2 << 20;

/// Runs one per-item scratch step borrowing `frame` and deterministically resets + trims
/// committed pages to [`NATIVE_ASSEMBLE_ROW_KEEP`] on scope exit (including early returns, `?`
/// error paths, and unwinds) via [`Frame::with_reset`].
fn with_item_frame<R>(frame: &mut Frame, body: impl FnOnce(&Frame) -> R) -> R {
    frame.with_reset(NATIVE_ASSEMBLE_ROW_KEEP, body)
}

/// Runs one worker batch borrowing `worker_frame` (so worker state such as `P::Worker<'_>`
/// cannot escape the batch), then deterministically resets and trims the frame to
/// [`NATIVE_ASSEMBLE_WORKER_KEEP`] on drop via [`Frame::with_reset`].
fn with_worker_frame_batch<R>(
    frame: Option<&mut Frame>,
    body: impl FnOnce(Option<&Frame>) -> R,
) -> R {
    match frame {
        Some(frame) => frame.with_reset(NATIVE_ASSEMBLE_WORKER_KEEP, |wf| body(Some(wf))),
        None => body(None),
    }
}
/// Number of independent lock shards in [`SharedNativePosCache`] (power of two).
const NATIVE_POS_CACHE_SHARDS: usize = 16;

#[cold]
fn static_compile_err(msg: &str) -> SelfCompileError {
    SelfCompileError::Failed(msg.into())
}

#[cold]
fn compile_err_with(
    shared: SharedAlloc<'static>,
    write_msg: impl for<'o> FnOnce(
        &'o mut blaze_own::String<SharedAlloc<'static>>,
    ) -> &'o mut blaze_own::String<SharedAlloc<'static>>,
) -> SelfCompileError {
    let msg = blaze_text::text_in(shared, write_msg);
    SelfCompileError::Failed(msg.as_str().into())
}

macro_rules! compile_err_display {
    ($shared:expr, $prefix:expr, $err:expr) => {
        compile_err_with($shared, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str($prefix).put_display($err)
        })
    };
}

/// 16-way sharded cross-worker L2 cache of resolved `(ItemKey, site) -> (line, col)` source
/// positions during parallel native module row assembly. Each worker checks its lock-free L1 map
/// first and falls back here on miss before invoking `Records::source_position` (which is a pure
/// function of immutable `FrozenKeptRecords`, keeping output 100% deterministic; Rule 25).
struct SharedNativePosCache {
    shards: [BlazeLock<Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>>;
        NATIVE_POS_CACHE_SHARDS],
}

impl SharedNativePosCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            shards: core::array::from_fn(|_| {
                BlazeLock::new(
                    "native_compile.assemble.pos_cache",
                    Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
                )
            }),
        }
    }

    #[inline]
    fn shard_index(item: ItemKey, site: u32) -> usize {
        let mixed =
            (item.0 ^ (item.0 >> 64)) ^ u128::from(site).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let [lo, ..] = mixed.to_le_bytes();
        usize::from(lo & 0x0f)
    }

    #[inline]
    fn get(&self, item: ItemKey, site: u32) -> Option<(u32, u32)> {
        let shard = self.shards.get(Self::shard_index(item, site))?;
        shard.lock().get(&(item, site)).copied()
    }

    #[inline]
    fn insert(&self, item: ItemKey, site: u32, pos: (u32, u32)) {
        if let Some(shard) = self.shards.get(Self::shard_index(item, site)) {
            shard.lock().insert((item, site), pos);
        }
    }
}

#[derive(Clone, Copy)]
struct NativeAssembleInput<'r, 'a> {
    symbol: CodeSymbol,
    tabled: ItemKey,
    encloser: Option<ItemKey>,
    kind: RowKind,
    untrusted_owner: Option<&'a str>,
    payload: &'r [u8],
    has_positions: bool,
}

enum NativeAssembledRecord<'r> {
    Borrowed(RecordView<'r>),
    Materialized(OwnVec<u8, SharedAlloc<'static>>),
}

struct NativeAssembledDatum<'r> {
    target: Target,
    bytes: &'r [u8],
    align: u32,
    words: OwnVec<DataWord, SharedAlloc<'static>>,
    outside: OwnVec<(CodeSymbol, &'r str), SharedAlloc<'static>>,
    place: DataPlace,
}

struct NativeAssembledRow<'r> {
    func: Option<(CodeSymbol, NativeAssembledRecord<'r>)>,
    datums: OwnVec<NativeAssembledDatum<'r>, SharedAlloc<'static>>,
    touches_tls: bool,
}

/// Per-worker position resolver seam for parallel native module row assembly (`FrozenKeptRecords`
/// in production, synthetic position source in causal tests).
trait NativePosSource: Sync {
    type Worker<'w>
    where
        Self: 'w;

    fn open_worker<'w>(&'w self, frame: &'w Frame) -> Self::Worker<'w>;

    fn resolve_position<'w>(
        &'w self,
        worker: &mut Self::Worker<'w>,
        item: ItemKey,
        site: u32,
        encloser: Option<ItemKey>,
        row_alloc: Alloc<'_>,
    ) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>;
}

struct FrozenNativePosSource<'a> {
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    kept: &'a FrozenKeptRecords<'a>,
}

impl<'a> NativePosSource for FrozenNativePosSource<'a> {
    type Worker<'w>
        = &'w Records<'w>
    where
        Self: 'w;

    fn open_worker<'w>(&'w self, frame: &'w Frame) -> Self::Worker<'w> {
        let erased: &'w Erased<&'w Frame> = frame.alloc(Erased::new(frame));
        let alloc = erased.handle();
        let worker_load: &'w WorkerKeptRecords<'a, 'w> =
            frame.alloc(WorkerKeptRecords { shared: self.kept, frame });
        let log: &'w Log<'w> = frame.alloc(Log::new(self.crate_names, alloc));
        frame.alloc(Records::new(self.keys, worker_load, log, frame, alloc))
    }

    fn resolve_position<'w>(
        &'w self,
        worker: &mut Self::Worker<'w>,
        item: ItemKey,
        site: u32,
        encloser: Option<ItemKey>,
        row_alloc: Alloc<'_>,
    ) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
        worker.source_position_with_encloser(item, site, encloser, row_alloc)
    }
}

/// Routes immutable host-toolchain and shareable crates.io dependency source positions through
/// [`WaveNativePosCache`] (RAM + disk-persisted across commands) while keeping workspace/root
/// positions strictly per-compile local.
#[derive(Clone, Copy)]
struct PosCacheRouting<'w> {
    wave: Option<&'w WaveNativePosCache>,
    immutable_prefixes: &'w [([u8; 8], PosShard)],
}

impl PosCacheRouting<'_> {
    const LOCAL_ONLY: Self = Self { wave: None, immutable_prefixes: &[] };

    #[inline]
    fn shard_of(self, item: ItemKey) -> Option<PosShard> {
        let prefix = item_crate_prefix(item);
        self.immutable_prefixes
            .binary_search_by_key(&prefix, |&(p, _)| p)
            .ok()
            .and_then(|at| self.immutable_prefixes.get(at))
            .map(|&(_, shard)| shard)
    }
}

#[expect(clippy::too_many_arguments, reason = "shared L1/L2/wave cached position lookup used identically by serial and parallel assembly paths")]
fn resolve_native_pos_cached<'w, P: NativePosSource>(
    item: ItemKey,
    site: u32,
    encloser: Option<ItemKey>,
    pos_source: &'w P,
    worker_frame: Option<&'w Frame>,
    worker_state: &mut Option<P::Worker<'w>>,
    row_alloc: Alloc<'_>,
    local_pos_cache: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
    local_shared_pos: Option<&SharedNativePosCache>,
    routing: PosCacheRouting<'_>,
) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
    if let Some(&pos) = local_pos_cache.get(&(item, site)) {
        return Ok(pos);
    }
    let shard = routing.wave.and_then(|_| routing.shard_of(item));
    if let (Some(wave), Some(_)) = (routing.wave, shard) {
        if let Some(pos) = wave.get(item, site) {
            local_pos_cache.insert((item, site), pos);
            return Ok(pos);
        }
    } else if let Some(shared_pos) = local_shared_pos
        && let Some(pos) = shared_pos.get(item, site)
    {
        local_pos_cache.insert((item, site), pos);
        return Ok(pos);
    }
    let wf = worker_frame.ok_or(blaze_ladder::seam::PositionGap::Unanswered)?;
    let worker = worker_state.get_or_insert_with(|| pos_source.open_worker(wf));
    let pos = pos_source.resolve_position(worker, item, site, encloser, row_alloc)?;
    if let (Some(wave), Some(s)) = (routing.wave, shard) {
        wave.insert(s, item, site, pos);
    } else if let Some(shared_pos) = local_shared_pos {
        shared_pos.insert(item, site, pos);
    }
    local_pos_cache.insert((item, site), pos);
    Ok(pos)
}

fn native_datum_to_export<'r>(
    target: Target,
    view: &DatumView<'r>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledDatum<'r>, SelfCompileError> {
    let place = match view.place() {
        DatumPlace::ReadOnly => DataPlace::ReadOnly,
        DatumPlace::Writable => DataPlace::Writable,
        DatumPlace::Zeroed { len } => DataPlace::Zeroed { len },
    };
    let align = u32::try_from(view.align())
        .map_err(|_| static_compile_err("datum alignment exceeds u32"))?;
    let word_count = view.words();
    let mut words: OwnVec<DataWord, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(word_count, shared);
    let mut outside: OwnVec<(CodeSymbol, &'r str), SharedAlloc<'static>> = OwnVec::new_in(shared);
    for w in 0..word_count {
        let word = view.word(w);
        let word_target = if word.target == OWN_DATUM {
            None
        } else {
            let idx = usize::try_from(word.target)
                .map_err(|_| static_compile_err("word target index exceeds usize"))?;
            let t = view.target(idx);
            if t.space.is_outside()
                && let Some(name) = view.name(t.symbol)
                && !outside.iter().any(|(s, _)| *s == t.symbol)
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(NativeAssembledDatum { target, bytes: view.bytes(), align, words, outside, place })
}

fn materialize_native_record<'r>(
    bytes: &'r [u8],
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledRecord<'r>, SelfCompileError> {
    let mut encoded_tmp: AVec<'_, u8> = OwnVec::new_in(scratch);
    let out = materialize_record_bytes(
        bytes,
        |item, site| source(ItemKey(item), site),
        &mut encoded_tmp,
        scratch,
    )
    .map_err(|err| match err {
        MaterializeRecordError::Decode(why) => {
            compile_err_display!(shared, "decode code record: ", &why)
        }
        MaterializeRecordError::Source { row, error } => compile_err_with(shared, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("position at=")
                .put_display(&row.at)
                .str(" site=")
                .put_display(&row.site)
                .str(": ")
                .put_display(&error)
        }),
        MaterializeRecordError::ZeroPosition { row } => compile_err_with(shared, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("position at=")
                .put_display(&row.at)
                .str(" site=")
                .put_display(&row.site)
                .str(" resolved to 0")
        }),
        MaterializeRecordError::PositionOutOfBounds { at } => compile_err_with(shared, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("position offset ").put_display(&at).str(" out of bounds")
        }),
        MaterializeRecordError::Seal(why) => {
            compile_err_display!(shared, "materialize code record seal: ", &why)
        }
    })?;
    match out {
        MaterializedRecord::Borrowed(view) => Ok(NativeAssembledRecord::Borrowed(view)),
        MaterializedRecord::Encoded => {
            let mut encoded: OwnVec<u8, SharedAlloc<'static>> =
                OwnVec::with_capacity_in(encoded_tmp.len(), shared);
            encoded.extend_from_slice(encoded_tmp.as_slice());
            Ok(NativeAssembledRecord::Materialized(encoded))
        }
    }
}

/// Deterministic locality + LPT dispatch order for parallel native module assembly:
/// 1. Position-bearing rows launch first at `t = 0 ms` (eliminating tail stragglers),
/// 2. Grouped by `(crate_prefix, tabled)` so monomorphizations of the same item share L1
///    `pos_cache` hits and `Records::file_now` text inside each 32-row chunk,
/// 3. Tie-broken by payload length descending, then ascending `row_idx` (Rule 25).
fn native_assemble_dispatch_order(
    inputs: &[NativeAssembleInput<'_, '_>],
    shared: SharedAlloc<'static>,
) -> OwnVec<usize, SharedAlloc<'static>> {
    let mut order: OwnVec<usize, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(inputs.len(), shared);
    for idx in 0..inputs.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        match (inputs.get(a), inputs.get(b)) {
            (Some(ia), Some(ib)) => ib
                .has_positions
                .cmp(&ia.has_positions)
                .then_with(|| item_crate_prefix(ia.tabled).cmp(&item_crate_prefix(ib.tabled)))
                .then_with(|| ia.tabled.cmp(&ib.tabled))
                .then_with(|| ib.payload.len().cmp(&ia.payload.len()))
                .then_with(|| a.cmp(&b)),
            _ => a.cmp(&b),
        }
    });
    order
}

/// Decodes, materializes, verifies Layer-3 safety, checks TLS references, and extracts static/TLS/
/// vtable datums for one walked row. Shared verbatim by both serial and parallel assembly paths.
fn assemble_one_native_row<'r>(
    input: &NativeAssembleInput<'r, '_>,
    module_name: &str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    resolve_pos: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    row_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledRow<'r>, SelfCompileError> {
    let symbol = input.symbol;
    let entry_bytes = input.payload;
    let rec_bytes = statics::entry_record(entry_bytes)
        .map_err(|why| compile_err_display!(shared, "decode entry record: ", &why))?;
    let mut datums: OwnVec<NativeAssembledDatum<'r>, SharedAlloc<'static>> = OwnVec::new_in(shared);
    let mut decode_datum = |target, bytes: &'r [u8]| -> Result<(), SelfCompileError> {
        let view = DatumView::read(bytes)
            .map_err(|why| compile_err_display!(shared, "decode datum record: ", &why))?;
        if let Some(owner) = input.untrusted_owner {
            verify_untrusted_datum_no_outside(owner, module_name, &view)?;
        }
        datums.push(native_datum_to_export(target, &view, shared)?);
        Ok(())
    };
    let (func, touches_tls) = match input.kind {
        RowKind::Instance => {
            let rec = materialize_native_record(rec_bytes, resolve_pos, row_alloc, shared)?;
            let decoded;
            let view = match &rec {
                NativeAssembledRecord::Borrowed(view) => view,
                NativeAssembledRecord::Materialized(bytes) => {
                    decoded = read_record(bytes.as_slice()).map_err(|why| {
                        compile_err_display!(shared, "materialize code record read back: ", &why)
                    })?;
                    &decoded
                }
            };
            if let Some(owner) = input.untrusted_owner {
                verify_untrusted_code_no_outside(owner, module_name, view)?;
            }
            let touches_tls = code_touches_tls(view, tls_getter_sym, tls_desc_sym);
            (Some((symbol, rec)), touches_tls)
        }
        RowKind::Static | RowKind::ThreadLocal => {
            let space = if input.kind == RowKind::ThreadLocal { Space::Tls } else { Space::Static };
            decode_datum(Target { space, symbol }, rec_bytes)?;
            (None, input.kind == RowKind::ThreadLocal)
        }
    };
    statics::each_vtable_datum(
        entry_bytes,
        |symbol, bytes| decode_datum(Target { space: Space::Vtable, symbol }, bytes),
        |why| compile_err_display!(shared, "decode vtable entry: ", &why),
    )?;
    Ok(NativeAssembledRow { func, datums, touches_tls })
}

type NativeRowResult<'r> = Result<NativeAssembledRow<'r>, SelfCompileError>;
type NativeRowPart<'r> = OwnVec<(usize, NativeRowResult<'r>), SharedAlloc<'static>>;

/// Serial assembly visits rows in order and emits directly. Only parallel workers need a
/// dispatch permutation, shared L2 cache and scatter pass.
struct NativeAssembly<'s, 'r, 'a, P> {
    inputs: &'s [NativeAssembleInput<'r, 'a>],
    module_name: &'s str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    pos_source: &'s P,
    pos_routing: PosCacheRouting<'s>,
    shared: SharedAlloc<'static>,
    has_positions: bool,
    parallel: Option<(&'s [usize], &'s SharedNativePosCache)>,
    next: bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
}

impl<'r, P: NativePosSource> NativeAssembly<'_, 'r, '_, P> {
    fn run_worker(
        &self,
        cx: &bstd::cx::Cx,
        mut emit: impl FnMut(usize, NativeRowResult<'r>),
    ) -> Result<(), SelfCompileError> {
        let reserve = |size, message: &str| {
            self.has_positions
                .then(|| Frame::with_reserve(size, Tag::Other))
                .transpose()
                .map_err(|err| SelfCompileError::StoreError(std::format!("{message}{err}")))
        };
        let mut worker_frame = reserve(
            NATIVE_ASSEMBLE_WORKER_FRAME,
            "failed to reserve native assemble worker frame: ",
        )?;
        let mut row_frame = reserve(
            NATIVE_ASSEMBLE_ROW_FRAME,
            "failed to reserve native assemble row frame: ",
        )?;
        let mut local = Map::new(MapOpts { hasher: FixedState, alloc: self.shared, capacity: None });
        loop {
            let done = with_worker_frame_batch(worker_frame.as_mut(), |wf| {
                let mut worker = None;
                while self.step_chunk(wf, &mut worker, row_frame.as_mut(), &mut local, &mut emit) {
                    if cx.check().is_err() {
                        return Err(SelfCompileError::TimedOut(blaze_own::String::from_str_in(
                            "native assemble worker cancelled or timed out",
                            self.shared,
                        )));
                    }
                    if wf.is_some_and(|f| f.used() > NATIVE_ASSEMBLE_WORKER_RESET) {
                        return Ok(false);
                    }
                }
                Ok(true)
            })?;
            if done {
                return Ok(());
            }
        }
    }
    fn step_chunk<'w>(
        &'w self,
        worker_frame: Option<&'w Frame>,
        worker: &mut Option<P::Worker<'w>>,
        mut row_frame: Option<&mut Frame>,
        local: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
        mut emit: impl FnMut(usize, NativeRowResult<'r>),
    ) -> bool {
        let start = self.next.fetch_add(
            NATIVE_ASSEMBLE_CHUNK_SIZE,
            core::sync::atomic::Ordering::Relaxed,
        );
        let end = start.saturating_add(NATIVE_ASSEMBLE_CHUNK_SIZE).min(self.inputs.len());
        for slot in start..end {
            let idx = self.parallel.map_or(slot, |(order, _)| order[slot]);
            let input = &self.inputs[idx];
            let mut assemble = |scratch: Alloc<'_>| {
                assemble_one_native_row(
                    input,
                    self.module_name,
                    self.tls_getter_sym,
                    self.tls_desc_sym,
                    |item, site| {
                        resolve_native_pos_cached(
                            item,
                            site,
                            input.encloser,
                            self.pos_source,
                            worker_frame,
                            worker,
                            scratch,
                            local,
                            self.parallel.map(|(_, l2)| l2),
                            self.pos_routing,
                        )
                    },
                    scratch,
                    self.shared,
                )
            };
            let res = match row_frame.as_deref_mut() {
                Some(frame) => with_item_frame(frame, |rf| assemble(Erased::new(rf).handle())),
                None => assemble(self.shared.local()),
            };
            emit(idx, res);
        }
        start < end
    }
}

/// Scatters per-worker `(row_idx, result)` outputs into exact ascending `0..row_count` order,
/// refusing any out-of-range, duplicated, or missing row index (Rule 25).
fn scatter_native_assembled_parts<'r>(
    row_count: usize,
    parts: OwnVec<NativeRowPart<'r>, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> Result<OwnVec<NativeRowResult<'r>, SharedAlloc<'static>>, SelfCompileError> {
    let mut slots = OwnVec::with_capacity_in(row_count, shared);
    for _ in 0..row_count {
        slots.push(None);
    }
    for part in parts {
        for (row_idx, res) in part {
            let Some(slot) = slots.get_mut(row_idx) else {
                return Err(static_compile_err("native assemble worker row index out of range"));
            };
            if slot.is_some() {
                return Err(static_compile_err("native assemble worker duplicated row index"));
            }
            *slot = Some(res);
        }
    }
    let mut out = OwnVec::with_capacity_in(row_count, shared);
    for slot in slots {
        let Some(res) = slot else {
            return Err(static_compile_err("native assemble worker missed row"));
        };
        out.push(res);
    }
    Ok(out)
}

/// Assembles all walked rows in parallel across `Cx::scope` workers with lock-free work stealing,
/// per-worker L1 + sharded L2 source-position caching, bounded resettable frames, and exact
/// ascending `0..N` output ordering (Rule 25, Rule 100).
#[expect(clippy::too_many_arguments, reason = "parallel native row assembly driver over immutable inputs, worker budget, position source, and wave cache routing")]
fn assemble_native_rows<'r, 'a, P: NativePosSource>(
    cx: &bstd::cx::Cx,
    workers: core::num::NonZeroU32,
    inputs: &[NativeAssembleInput<'r, 'a>],
    module_name: &str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    pos_source: &P,
    pos_routing: PosCacheRouting<'_>,
    shared: SharedAlloc<'static>,
) -> Result<OwnVec<NativeRowResult<'r>, SharedAlloc<'static>>, SelfCompileError> {
    let _assemble_span = cx.span("native compile: assemble records");
    let row_count = inputs.len();
    if row_count == 0 {
        return Ok(OwnVec::new_in(shared));
    }
    let any_has_positions = inputs.iter().any(|i| i.has_positions);
    let active = usize::try_from(workers.get().min(cx.workers()))
        .map_err(|_| static_compile_err("native assembly worker count exceeds usize"))?;
    let num_chunks = row_count.div_ceil(NATIVE_ASSEMBLE_CHUNK_SIZE);
    let worker_count = active.min(num_chunks).max(1);

    let parallel = worker_count > 1 && row_count >= NATIVE_ASSEMBLE_PAR_MIN_ROWS;
    let dispatch = parallel.then(|| (
        native_assemble_dispatch_order(inputs, shared),
        SharedNativePosCache::new_in(shared),
    ));
    let assembly = NativeAssembly {
        inputs,
        module_name,
        tls_getter_sym,
        tls_desc_sym,
        pos_source,
        pos_routing,
        shared,
        has_positions: any_has_positions,
        parallel: dispatch.as_ref().map(|(order, cache)| (order.as_slice(), cache)),
        next: bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0)),
    };
    if !parallel {
        let mut out = OwnVec::with_capacity_in(row_count, shared);
        assembly.run_worker(cx, |_, row| out.push(row))?;
        return Ok(out);
    }

    let assembly = &assembly;
    let est_per_worker = (row_count / worker_count).saturating_add(NATIVE_ASSEMBLE_CHUNK_SIZE);
    let scope = cx.scope();
    scope.narrow_workers(workers, bstd::task::Class::Foreground);
    let mut handles = OwnVec::with_capacity_in(worker_count, shared);
    for _ in 0..worker_count {
        handles.push(scope.may_overlap(
            "native compile: assemble worker",
            4 << 20,
            move |wcx| {
                let mut part = OwnVec::with_capacity_in(est_per_worker, shared);
                let result = assembly.run_worker(wcx, |idx, row| part.push((idx, row)));
                Ok::<_, core::convert::Infallible>(result.map(|()| part))
            },
        ));
    }

    let mut parts = OwnVec::with_capacity_in(worker_count, shared);
    let mut infra_err: Option<SelfCompileError> = None;
    for handle in handles {
        match handle.join(cx) {
            Ok(Ok(part)) => parts.push(part),
            Ok(Err(err)) => {
                if infra_err.is_none() {
                    infra_err = Some(err);
                }
            }
            Err(err) => {
                infra_err.get_or_insert_with(|| {
                    SelfCompileError::StoreError(std::format!("native assemble worker task failed: {err}"))
                });
            }
        }
    }
    if let Err(err) = scope.join(cx) {
        infra_err.get_or_insert_with(|| {
            SelfCompileError::StoreError(std::format!("native assemble worker scope join failed: {err}"))
        });
    }
    if cx.check().is_err() {
        return Err(SelfCompileError::TimedOut(blaze_own::String::from_str_in(
            "native assembly cancelled or timed out", shared,
        )));
    }
    if let Some(err) = infra_err {
        return Err(err);
    }
    scatter_native_assembled_parts(row_count, parts, shared)
}

enum WalkRowResult<'a> {
    Entry(OwnVec<u8, SharedAlloc<'static>>),
    Pinned(&'a [u8]),
}

struct NativeSelfWalkHost<'w, 's, 'r, 'a> {
    walk: &'w mut Walk<'static>,
    records: &'r Records<'r>,
    ids: &'s NativeToolchainBodyIds<'a>,
    codes: &'w mut WaveCodeStore<'s, 'a>,
    builder: &'w Builder,
    maker: &'w mut crate::code_pool::SerialMaker<'r, SelfCompileGrant, SharedTyping<AlwaysCheck>>,
    shared_front: &'w SharedLazyFrontHandle,
    scratch: &'w mut WalkScratch<'static>,
    done: usize,
    pending: OwnVec<Option<Pending>, SharedAlloc<'static>>,
    results: OwnVec<Option<WalkRowResult<'a>>, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
    heap: &'static blaze_own::Heap,
}

impl<'a> NativeSelfWalkHost<'_, '_, '_, 'a> {
    fn ensure_row_slots(&mut self) {
        let total = self.walk.len();
        while self.pending.len() < total {
            self.pending.push(None);
        }
        while self.results.len() < total {
            self.results.push(None);
        }
    }

    fn record(&mut self, row: usize, result: WalkRowResult<'a>) -> Result<(), SelfCompileError> {
        let slot = self.results.get_mut(row)
            .ok_or_else(|| std::format!("missing native result slot for row {row}"))?;
        if slot.is_some() {
            return Err(std::format!("duplicate native result for row {row}").into());
        }
        *slot = Some(result);
        self.done += 1;
        Ok(())
    }

    fn record_found(&mut self, row: usize, key: CodeKey) -> Result<(), SelfCompileError> {
        let result = if let Some(pinned) = self.codes.get_pinned(key) {
            WalkRowResult::Pinned(pinned)
        } else {
            let bytes = self.codes.get(key)
                .map_err(|e| SelfCompileError::StoreError(std::format!("native walk row {row} cache read: {e}")))?
                .ok_or_else(|| SelfCompileError::StoreError(std::format!("native walk row {row} lost cached entry {key}")))?;
            WalkRowResult::Entry(OwnVec::from_slice_in(bytes, self.shared))
        };
        self.record(row, result)
    }

    fn walk_error(row: usize, phase: &str, err: blaze_ladder::body_ids::WalkError<RunError>) -> SelfCompileError {
        use blaze_ladder::body_ids::WalkError;
        let message = std::format!("native walk {phase} row {row}: {err}");
        if matches!(err, WalkError::Store(_) | WalkError::Entry { found: true, .. }) {
            SelfCompileError::StoreError(message)
        } else {
            SelfCompileError::Failed(message)
        }
    }

    fn begin(
        &mut self,
        row: usize,
    ) -> Result<Option<(Pending, blaze_ladder::body_ids::LocalEnclosers)>, SelfCompileError> {
        self.ensure_row_slots();
        let enclosers = blaze_ladder::body_ids::local_enclosers_of(self.walk, row, self.walk.tabled(row));
        self.maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        if let Some(prog) = self.maker.program() {
            prog.attach_shared(self.shared_front);
        }
        let begun = self.walk.begin(
            row, self.ids, self.codes, self.builder, &self.builder.producer,
            self.maker, &EntryForm, WALK_MOST, self.scratch,
        ).map_err(|e| Self::walk_error(row, "begin", e))?;
        match begun {
            Begun::Stepped(one) => {
                let Stepped::Found(key) = one.stepped else {
                    return Err(std::format!("native walk began completed row {row} twice").into());
                };
                self.record_found(row, key)?;
                Ok(None)
            }
            Begun::Make(pending) => Ok(Some((pending, enclosers))),
        }
    }

    fn finish(
        &mut self,
        pending: Pending,
        result: Result<OwnVec<u8, SharedAlloc<'static>>, SelfCompileError>,
        poly: Option<&PolyCanonicalArtifact>,
    ) -> Result<(), SelfCompileError> {
        let row = pending.row();
        let entry = match result {
            Ok(entry) => entry,
            Err(why) => {
                self.walk.abandon::<RunError>(pending)
                    .map_err(|e| std::format!("native walk abandon row {row} after {why}: {e}"))?;
                return Err(why);
            }
        };
        if pending.key().is_some() {
            self.codes.set_next_put_owner(pending.order().tabled, self.walk.name(row), poly);
        }
        self.walk.finish_with_poly::<RunError>(
            pending, entry.as_slice(), poly, self.ids, self.codes, &EntryForm, WALK_MOST, self.scratch,
        ).map_err(|e| {
            self.codes.publication = Publication::Idle;
            Self::walk_error(row, "finish", e)
        })?;
        self.record(row, WalkRowResult::Entry(entry))
    }
}

impl crate::code_pool::BatchWalkHost<SelfCompileGrant, ()> for NativeSelfWalkHost<'_, '_, '_, '_> {
    type Error = SelfCompileError;

    fn total_rows(&self) -> usize {
        self.walk.len()
    }

    fn done_rows(&self) -> usize {
        self.done
    }

    fn run_serial_row(&mut self, row: usize) -> Result<(), SelfCompileError> {
        let Some((pending, _)) = self.begin(row)? else { return Ok(()) };
        let mut entry = OwnVec::new_in(self.heap.alloc());
        let result = self.maker.make_order(pending.order(), &SelfCompileGrant, self.walk.name(row), &mut entry)
            .map(|()| OwnVec::from_slice_in(entry.as_slice(), self.shared))
            .map_err(|why| SelfCompileError::Failed(std::format!("native compile row {row}: {why}")));
        let poly = self.maker.take_poly_artifact();
        self.finish(pending, result, poly.as_ref())
    }

    fn begin_row(&mut self, row: usize) -> Result<crate::code_pool::BatchWalkBegin<SelfCompileGrant>, SelfCompileError> {
        use crate::code_pool::{BatchWalkBegin, WorkerVerify};
        let Some((pending, enclosers)) = self.begin(row)? else { return Ok(BatchWalkBegin::Done) };
        let request = crate::own_process::compile::baseline_request(
            row,
            self.walk.symbol(row).0,
            pending.order(),
            SelfCompileGrant,
            OwnVec::from_slice_in(self.walk.name(row), self.shared),
            enclosers,
            WorkerVerify::CacheMiss,
        );
        let slot = self.pending.get_mut(row)
            .ok_or_else(|| std::format!("missing native pending slot for row {row}"))?;
        *slot = Some(pending);
        Ok(BatchWalkBegin::Dispatch(request))
    }

    fn finish_row(&mut self, done: crate::code_pool::CompileOutcome<()>) -> Result<(), SelfCompileError> {
        use crate::code_pool::{CompileError, CompileSuccess};
        let row = done.row;
        let pending = self.pending.get_mut(row).and_then(Option::take)
            .ok_or_else(|| std::format!("missing pending native row {row}"))?;
        let result = match done.result {
            Ok(CompileSuccess::Made(entry)) => Ok(entry),
            Ok(CompileSuccess::VerifiedHit { .. }) => Err(SelfCompileError::Failed(std::format!(
                "native row {row}: cache-miss worker unexpectedly returned VerifiedHit"
            ))),
            Err(CompileError::Refused(refusal)) => Err(SelfCompileError::Failed(refusal.walk.as_str().into())),
            Err(CompileError::Fatal(msg) | CompileError::Panicked(msg)) => Err(SelfCompileError::Failed(msg.as_str().into())),
        };
        self.finish(pending, result, done.poly_artifact.as_ref())
    }

    fn format_row_label(&self, row: usize, out: &mut crate::engine_status::Label) {
        let tabled = self.walk.tabled(row);
        crate::code_pool::format_item_short_label(self.records, tabled, 36, out);
    }

    fn infra_error(&self, msg: core::fmt::Arguments<'_>) -> SelfCompileError {
        SelfCompileError::StoreError(std::format!("{msg}"))
    }

    fn cancelled(&self, by: bstd::procs::By) -> SelfCompileError {
        SelfCompileError::TimedOut(blaze_text::text_in(self.shared, |out| {
            use blaze_text::Writes as _;
            out.str("native walk interrupted by ").str(by.name())
        }))
    }
}

#[expect(clippy::too_many_arguments, reason = "native ARM64 codegen walk and dylib/exe export over resolved records")]
fn emit_native_from_records<'a, 'p>(
    cx: &bstd::cx::Cx,
    clock: &bstd::clock::Clock,
    store: &Path,
    records: &'a Records<'a>,
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    lang_crates: &'a [usize],
    shareable_deps: &'a [bool],
    shareable_dep_edges: &'a [(usize, usize)],
    untrusted_count: usize,
    is_verified_safe: bool,
    frozen_kept: &'a FrozenKeptRecords<'a>,
    frozen_sources: &'a FrozenNativeSources<'a, 'p>,
    infer_frame: &'a Frame,
    tc_id: ToolchainId,
    producers: &Producers,
    artifact: NativeArtifact,
    module_name: &str,
    native_export: Option<&crate::engine_native::ExportNative<'a>>,
    worker_budget_override: Option<usize>,
    wave: &NativeWaveCache,
    slot: crate::engine_status::SlotHandle<'_>,
    frame: &'a Frame,
    bump: Bump<'a>,
    alloc: Alloc<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<std::vec::Vec<u8>, SelfCompileError> {
    let platform = host_platform().ok_or_else(|| {
        SelfCompileError::unsupported_host(module_name, std::format!(
            "unsupported host platform {}-{} for native proc-macro/build-script compilation (only arm64 macOS, arm64 Linux, and x86_64 Linux are supported)",
            std::env::consts::ARCH,
            std::env::consts::OS
        ))
    })?;
    let heap_alloc = heap.alloc();
    let shared_alloc = heap.shared();
    let builder = native_builder(producers)?;
    let mode = artifact.mode();
    let shared_front = wave.shared_front_for(mode);

    let mut walk = Walk::new_in(heap_alloc);
    let ids = NativeToolchainBodyIds::new_with_config(
        &NativeBodyIdsConfig {
            keys,
            lang_crates,
            shareable_deps,
            shareable_dep_edges,
            tc_id,
            producers,
            builder: &builder,
            mode,
        },
        alloc,
    );
    let mut codes = WaveCodeStore::new(wave, &ids, frame, alloc, heap_alloc);
    let mut walk_scratch = WalkScratch::new_in(heap_alloc);

    let native_export_items: &[blaze_id::ItemKey] =
        native_export.map_or(&[], |n| n.items.as_slice());
    let (entry, personality, maker_entry, maker_start, shim_override, dylib_exports) = match artifact {
        NativeArtifact::BuildScript => {
            let roots = {
                let _span = cx.span("native compile: run_roots");
                run_roots(records, lang_crates, builder.settings.panic, native_export_items, infer_frame, heap_alloc, alloc)
                    .map_err(|e| std::format!("build-script run_roots failed: {e}"))?
            };
            for i in 0..roots.len() {
                let (tabled, name) = roots.row(i);
                walk.root::<RunError>((tabled, name), WALK_MOST)
                    .map_err(|e| SelfCompileError::Failed(std::format!("build-script root row: {e}")))?;
            }
            let maker_entry = match roots.shim() {
                Some(shim) => Some(shim.main.tabled),
                None => (!roots.is_empty()).then(|| roots.root(0).tabled),
            };
            let entry = entry_of_roots(&roots);
            let personality = roots.head().personality;
            (entry, personality, maker_entry, roots.maker_start, None, None)
        }
        NativeArtifact::ProcMacro { shim: shim_crate, crate_key } => {
            let mut found_expand = None;
            records.each_item(shim_crate, &mut |key, _| {
                if found_expand.is_none()
                    && records.kind_of_item(key) == Some(ItemKind::Function)
                    && records.name_of(key) == Some("blaze_proc_macro_expand")
                {
                    found_expand = Some((key, checker_of(key)));
                }
            });
            let (expand_lib, expand_item) = found_expand.ok_or_else(|| {
                SelfCompileError::Failed(std::string::String::from(
                    "native proc-macro shim missing fn `blaze_proc_macro_expand`",
                ))
            })?;
            let (expand_sym, expand_name) = encode_bare_instance(expand_item, alloc)?;
            let decls_lib_key = proc_macro_decls_key(crate_key);
            let decls_item = checker_of(decls_lib_key);
            let decls_sym = static_symbol(decls_item);

            walk.root::<RunError>((expand_item, expand_name.as_slice()), WALK_MOST)
                .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro expand root: {e}")))?;
            walk.root_static::<RunError>(decls_item, WALK_MOST)
                .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro decls root: {e}")))?;
            for &export_lib_item in native_export_items {
                let export_item = checker_of(export_lib_item);
                let (_, export_name) = encode_bare_instance(export_item, alloc)?;
                walk.root::<RunError>((export_item, export_name.as_slice()), WALK_MOST)
                    .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro native export root: {e}")))?;
            }

            let personality = match blaze_ladder::personality::personality_of(records, lang_crates, builder.settings.panic)
                .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro personality routine: {e}")))?
            {
                Some(pers_lib) => {
                    let pers_item = checker_of(pers_lib);
                    let (pers_sym, pers_name) = encode_bare_instance(pers_item, alloc)?;
                    walk.root::<RunError>((pers_item, pers_name.as_slice()), WALK_MOST)
                        .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro personality root: {e}")))?;
                    Some(pers_sym)
                }
                None => None,
            };

            (
                Entry::Hosted { start: expand_sym },
                personality,
                Some(expand_item),
                MakerStart::Direct(expand_lib),
                Some(shim_crate),
                Some([("blaze_proc_macro_expand", expand_sym), (PROC_MACRO_DECLS_GLOBAL, decls_sym)]),
            )
        }
    };

    let mut rust_inits: AVec<'a, blaze_export::InitStatic> = OwnVec::new_in(alloc);
    if let Some(native) = native_export {
        for &(init_lib_item, priority) in native.inits.iter() {
            let init_item = checker_of(init_lib_item);
            walk.root_static::<RunError>(init_item, WALK_MOST)
                .map_err(|e| SelfCompileError::Failed(std::format!("native module init static root: {e}")))?;
            rust_inits.push(blaze_export::InitStatic { symbol: static_symbol(init_item), priority });
        }
    }

    let shim_idx = shim_override;
    let native_impl_shelf = NativeImplShelf::new(
        store,
        producers,
        keys,
        crate_names,
        frozen_kept,
        shareable_deps,
        untrusted_count,
        shim_idx,
        Some(wave.impl_tables()),
        shared_alloc,
    );
    let factory = NativeCompileFactory {
        keys,
        crate_names,
        lang_crates,
        kept: frozen_kept,
        sources: frozen_sources,
        impl_shelf: &native_impl_shelf,
        builder,
        maker_entry,
        maker_start,
        shim_override,
        heap,
    };

    let coord_frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError("failed to reserve native coord frame".into()))?;
    let coord_erased = coord_frame.alloc(Erased::new(&coord_frame));
    let coord_alloc = coord_erased.handle();
    let coord_load = coord_frame.alloc(WorkerKeptRecords { shared: frozen_kept, frame: &coord_frame });
    let coord_log = coord_frame.alloc(Log::new(crate_names, coord_alloc));
    let coord_records = coord_frame.alloc(Records::new(
        keys,
        coord_load,
        coord_log,
        &coord_frame,
        coord_alloc,
    ));
    let coord_sources =
        coord_frame.alloc(Sourced(WorkerNativeSources::new_in(frozen_sources, &coord_frame)));
    let coord_nr = NamesRecords {
        records: coord_records,
        frame: &coord_frame,
        lang_crates,
        body_sources: Some(coord_sources),
        impl_shelf: Some(&native_impl_shelf),
    };
    let mut coord_maker = crate::code_pool::CodePool::serial_maker::<SelfCompileGrant, _>(
        coord_nr,
        maker_entry,
        maker_start,
        SharedTyping::new(AlwaysCheck, shared_front, heap_alloc),
        &builder,
        Some(crate::run_parent::command_make_watch()),
        Some(shared_front),
        None,
        shim_override.as_ref().map(core::slice::from_ref),
        heap_alloc,
    );

    let mut host = NativeSelfWalkHost {
        walk: &mut walk,
        records: coord_records,
        ids: &ids,
        codes: &mut codes,
        builder: &builder,
        maker: &mut coord_maker,
        shared_front,
        scratch: &mut walk_scratch,
        done: 0,
        pending: OwnVec::new_in(shared_alloc),
        results: OwnVec::new_in(shared_alloc),
        shared: shared_alloc,
        heap,
    };

    let cache_path = native_code_cache_path(store, &ids.producers_digest, keys, lang_crates);
    if wave.toolchain.load_shard_from_disk_once(CodeShard::Toolchain, &cache_path)? {
        wave.compile_gate().mark_warmed();
    }
    let overlay = wave.shared_code_for(mode);
    let mut dep_shard_paths: AVec<'_, (CrateItemKey, PathBuf)> = OwnVec::new_in(alloc);
    for &dep_key in ids.shareable_keys.iter() {
        let path = native_dep_code_cache_path(store, &ids.producers_digest, mode, keys, lang_crates, dep_key);
        overlay.load_shard_from_disk_once(CodeShard::Dep(dep_key), &path)?;
        dep_shard_paths.push((dep_key, path));
    }

    let total_workers = usize::try_from(cx.workers())
        .map_err(|_| static_compile_err("native compile worker count exceeds usize"))?
        .clamp(1, crate::code_pool::MAX_WORKERS);
    let mut next_row = 0usize;
    let effective_worker_budget = {
        let mut gate_guard = wave.compile_gate().acquire_capped(
            cx,
            clock,
            total_workers,
            worker_budget_override,
        )?;
        let reserved_threads = gate_guard.worker_budget();
        // Reserve 1 thread for this outer `MacroModule` coordinator; spawn up to
        // `reserved_threads - 1` `must_overlap` walk workers on genuinely idle pool threads
        // (`1 + (reserved_threads - 1) == reserved_threads`, zero oversubscription and zero
        // `Pool::reserve` starvation back to single-threaded serial compilation).
        let walk_workers = reserved_threads.saturating_sub(1);
        let _walk_span = cx.span("native compile: closure walk");
        crate::code_pool::CodePool::run_walk(
            cx,
            clock,
            &factory,
            shared_front,
            crate::job_texts::Procs::None,
            crate::code_pool::BatchWalkConfig::for_workers(walk_workers, false),
            &mut next_row,
            crate::code_pool::WalkProgress::Slot { handle: slot, prefix: module_name, phase: "compiling" },
            &mut host,
            heap_alloc,
            heap,
        )?;
        gate_guard.mark_warmed();
        reserved_threads
    };
    wave.toolchain.save_shard_to_disk_if_dirty(CodeShard::Toolchain, &cache_path)?;
    for (dep_key, path) in &dep_shard_paths {
        overlay.save_shard_to_disk_if_dirty(CodeShard::Dep(*dep_key), path)?;
    }
    // Keep assembly + export fan-out within the reserved thread budget (1 outer thread +
    // `reserved_threads - 1` child tasks = `reserved_threads`, at least 1).
    let worker_budget = effective_worker_budget.saturating_sub(1).max(1);

    let results = host.results;
    drop(coord_maker);

    // Assemble native `Function`s and `Data`s in parallel across `Cx::scope` workers, then merge
    // deterministically in exact ascending `0..N` row order (Rule 25, Rule 100).
    slot.set_label(|dst| {
        let _ = write!(dst, "{module_name} · linking");
    });
    let export_workers = u32::try_from(worker_budget).ok().and_then(core::num::NonZeroU32::new)
        .ok_or_else(|| static_compile_err("invalid native export worker budget"))?;
    let tls_getter_sym = tls_getter_symbol();
    let tls_desc_sym = tls_desc_symbol();
    let tls_ender_sym = tls_ender_symbol();
    let mut has_tls = false;

    let mut untrusted_prefixes: AVec<'_, ([u8; 8], usize)> =
        OwnVec::with_capacity_in(if is_verified_safe { untrusted_count } else { 0 }, alloc);
    if is_verified_safe {
        for (idx, key) in keys.iter().take(untrusted_count).enumerate() {
            untrusted_prefixes.push((key.prefix(), idx));
        }
        untrusted_prefixes.sort_unstable_by_key(|&(prefix, _)| prefix);
    }

    let mut assemble_inputs: OwnVec<NativeAssembleInput<'_, 'a>, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(results.len(), shared_alloc);
    for (row, maybe_res) in results.iter().enumerate() {
        let Some(res) = maybe_res else {
            return Err(SelfCompileError::Failed(std::format!(
                "missing compiled record for walked row {row}"
            )));
        };
        let symbol = walk.symbol(row);
        let tabled = walk.tabled(row);
        let kind = walk.kind(row);
        let untrusted_owner: Option<&'a str> = if is_verified_safe {
            let prefix = item_crate_prefix(tabled);
            match untrusted_prefixes.binary_search_by_key(&prefix, |&(p, _)| p) {
                Ok(at) => {
                    let (_, krate_idx) = untrusted_prefixes[at];
                    Some(*crate_names.get(krate_idx).ok_or_else(|| {
                        std::format!("missing untrusted crate name at index {krate_idx} for native row {row}")
                    })?)
                }
                Err(_) => None,
            }
        } else {
            None
        };
        let payload = match res {
            WalkRowResult::Entry(bytes) => bytes.as_slice(),
            WalkRowResult::Pinned(bytes) => *bytes,
        };
        let has_positions = if kind == RowKind::Instance {
            let rec = statics::entry_record(payload)
                .map_err(|e| std::format!("native walk row {row} record: {e}"))?;
            read_record(rec).map_err(|e| std::format!("native walk row {row} positions: {e}"))?.position_slots() > 0
        } else {
            false
        };
        let encloser = if has_positions {
            let enc = crate::test_drive::suite_cache::local_enclosers_of(&walk, row, tabled);
            enc.enclosers().first().copied().or(Some(tabled))
        } else {
            None
        };
        assemble_inputs.push(NativeAssembleInput {
            symbol,
            tabled,
            encloser,
            kind,
            untrusted_owner,
            payload,
            has_positions,
        });
    }

    let mut tc_pos_keys: OwnVec<CrateItemKey, SharedAlloc<'static>> = OwnVec::new_in(shared_alloc);
    let mut immutable_pos_prefixes: OwnVec<([u8; 8], PosShard), SharedAlloc<'static>> =
        OwnVec::new_in(shared_alloc);
    for (idx, &k) in keys.iter().enumerate() {
        if idx >= untrusted_count && Some(idx) != shim_idx {
            tc_pos_keys.push(k);
            immutable_pos_prefixes.push((k.prefix(), PosShard::Toolchain));
        } else if idx < untrusted_count && shareable_deps.get(idx).copied().unwrap_or(false) {
            immutable_pos_prefixes.push((k.prefix(), PosShard::Dep(k)));
        }
    }
    immutable_pos_prefixes.sort_unstable_by_key(|&(p, _)| p);
    let tc_pos_path = native_pos_cache_path(store, producers, tc_pos_keys.as_slice(), None);
    let mut dep_pos_paths: AVec<'_, (CrateItemKey, PathBuf)> = OwnVec::new_in(alloc);
    for (idx, &is_shareable) in shareable_deps.iter().enumerate() {
        if is_shareable && let Some(&dep_key) = keys.get(idx) {
            dep_pos_paths.push((
                dep_key,
                native_pos_cache_path(store, producers, tc_pos_keys.as_slice(), Some(dep_key)),
            ));
        }
    }
    let wave_pos = wave.pos_cache();
    let _ = wave_pos.load_shard_from_disk_once(PosShard::Toolchain, &tc_pos_path);
    for (dep_key, dep_path) in &dep_pos_paths {
        let _ = wave_pos.load_shard_from_disk_once(PosShard::Dep(*dep_key), dep_path);
    }

    let pos_source = FrozenNativePosSource { keys, crate_names, kept: frozen_kept };
    let pos_routing = PosCacheRouting {
        wave: Some(wave_pos),
        immutable_prefixes: immutable_pos_prefixes.as_slice(),
    };
    let assembled_rows = assemble_native_rows(
        cx,
        export_workers,
        assemble_inputs.as_slice(),
        module_name,
        tls_getter_sym,
        tls_desc_sym,
        &pos_source,
        pos_routing,
        shared_alloc,
    )?;
    wave_pos.save_shard_to_disk_if_dirty(PosShard::Toolchain, &tc_pos_path);
    for (dep_key, dep_path) in &dep_pos_paths {
        wave_pos.save_shard_to_disk_if_dirty(PosShard::Dep(*dep_key), dep_path);
    }

    let mut ok_rows: OwnVec<NativeAssembledRow<'_>, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(assembled_rows.len(), shared_alloc);
    for row_res in assembled_rows {
        ok_rows.push(row_res?);
    }

    let mut functions: OwnVec<RecordFunction<'_>, Alloc<'a>> =
        OwnVec::with_capacity_in(results.len() + 2, alloc);
    let mut data: OwnVec<Data<'_>, Alloc<'a>> = OwnVec::new_in(alloc);
    let mut seen_data: Set<Target, FixedState, Alloc<'a>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(results.len() / 4 + 8) });

    for assembled in &ok_rows {
        if assembled.touches_tls {
            has_tls = true;
        }
        if let Some((symbol, rec)) = &assembled.func {
            let view = match rec {
                NativeAssembledRecord::Borrowed(view) => *view,
                NativeAssembledRecord::Materialized(bytes) => read_record(bytes.as_slice())
                    .map_err(|_| static_compile_err("materialize code record read back"))?,
            };
            functions.push(RecordFunction { symbol: *symbol, record: view, tier: Tier::Fast });
        }
        for d in &assembled.datums {
            if seen_data.insert(d.target) {
                data.push(Data {
                    target: d.target,
                    bytes: d.bytes,
                    align: d.align,
                    words: d.words.as_slice(),
                    outside: d.outside.as_slice(),
                    place: d.place,
                });
            }
        }
    }

    let tls_runtime = if has_tls {
        for (name, symbol, entry) in [
            ("getter", tls_getter_sym, make_getter_entry(builder.isa, alloc)),
            ("ender", tls_ender_sym, make_ender_entry(builder.isa, alloc)),
        ] {
            let bytes = entry.map_err(|why| std::format!("make TLS {name}: {why:?}"))?;
            let copy: &'a [u8] = bump.alloc_slice_copy(bytes.as_slice());
            let rec = statics::entry_record(copy).map_err(|why| std::format!("decode TLS {name} entry: {why}"))?;
            let record = read_record(rec).map_err(|why| std::format!("decode TLS {name} record: {why}"))?;
            functions.push(RecordFunction { symbol, record, tier: Tier::Fast });
        }
        Some(TlsRuntime { descriptor: tls_desc_sym, ender: tls_ender_sym })
    } else {
        None
    };

    let program_in = RecordsProgramIn {
        name: module_name,
        functions: functions.as_slice(),
        data: data.as_slice(),
        entry,
        panic: ExportPanic::Unwind,
        personality,
        tls: tls_runtime,
        profile: None,
        natives: native_export.and_then(|n| n.image.as_ref()),
        exports: native_export.map_or(&[], |n| n.exports.as_slice()),
        inits: rust_inits.as_slice(),
        bootstrap_init: None,
        symbol_names: &[],
        producer: Some(MODULE_PRODUCER),
    };

    let export_runner = NativeExportRunner {
        cx,
        workers: export_workers,
        shared: shared_alloc,
        join_failed: core::sync::atomic::AtomicBool::new(false),
    };
    let mut out_bytes: AVec<'static, u8> = OwnVec::new_in(heap_alloc);
    let exported = match dylib_exports {
        Some(exports) => {
            let _link_span = cx.span("native compile: blaze_export::export_records_dylib_par");
            let install_name = std::format!("@rpath/{NATIVE_MODULE_FILE}");
            blaze_export::export_records_dylib_par(
                &program_in,
                platform,
                &exports,
                &install_name,
                &mut out_bytes,
                heap_alloc,
                &export_runner,
            )
            .map_err(|e| SelfCompileError::export(module_name, "proc-macro native dylib", e))
        }
        None => {
            let _link_span = cx.span("native compile: blaze_export::export_records_par");
            blaze_export::export_records_par(
                &program_in,
                platform,
                &mut out_bytes,
                heap_alloc,
                &export_runner,
            )
            .map_err(|e| SelfCompileError::export(module_name, "build-script native executable", e))
        }
    };
    if cx.check().is_err() {
        return Err(SelfCompileError::TimedOut(blaze_own::String::from_str_in(
            "native export cancelled or timed out", shared_alloc,
        )));
    }
    if export_runner.join_failed.load(core::sync::atomic::Ordering::Relaxed) {
        return Err(SelfCompileError::StoreError(std::format!(
            "native export worker join failed for {module_name}"
        )));
    }
    exported?;

    Ok(out_bytes.as_slice().to_vec())
}

#[derive(Debug)]
enum PublishModuleOp {
    CreateDir(PathBuf),
    WriteFile(&'static str),
    Chmod(&'static str),
    Publish(PathBuf),
}

#[derive(Debug)]
struct PublishModuleError {
    op: PublishModuleOp,
    source: std::io::Error,
}

impl core::fmt::Display for PublishModuleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match &self.op {
            PublishModuleOp::CreateDir(path) => write!(f, "create {}: {}", path.display(), self.source),
            PublishModuleOp::WriteFile(name) => write!(f, "write {name}: {}", self.source),
            PublishModuleOp::Chmod(name) => write!(f, "chmod {name}: {}", self.source),
            PublishModuleOp::Publish(path) => write!(f, "publish {}: {}", path.display(), self.source),
        }
    }
}

fn ensure_module_dir(path: PathBuf) -> Result<PathBuf, PublishModuleError> {
    match std::fs::create_dir_all(&path) {
        Ok(()) => Ok(path),
        Err(source) => Err(PublishModuleError { op: PublishModuleOp::CreateDir(path), source }),
    }
}

/// Atomically publishes a module folder into `<store>/<subdir>/modules/<key>/` with explicit
/// non-group/other-writable permissions (`0o755` on dir and executable/dylib files, `0o644` on
/// metadata files) so `blaze_proc_macro::{host, script}::private_dir` always accepts it (Rule 9).
fn publish_staged_module(
    store: &Path,
    subdir: &str,
    key: &str,
    marker_file: &'static str,
    files: &[(&'static str, &[u8], u32)],
) -> Result<(), PublishModuleError> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt as _;

    let base = ensure_module_dir(store.join(subdir).join("modules"))?;
    let stage_root = ensure_module_dir(store.join(subdir).join(".stage"))?;
    let final_dir = base.join(key);
    // A concurrently committed module wins only if it is the same artifact.
    // Reporting our own digest for another publisher's bytes would give the
    // task a result that the runner cannot reproduce.
    let verify_winner = || {
        for &(name, bytes, _) in files {
            let path = final_dir.join(name);
            let held = fs::read(&path).map_err(|source| PublishModuleError {
                op: PublishModuleOp::Publish(path.clone()), source,
            })?;
            if held.as_slice() != bytes {
                return Err(PublishModuleError {
                    op: PublishModuleOp::Publish(path),
                    source: std::io::Error::new(std::io::ErrorKind::InvalidData, "conflicting native module content"),
                });
            }
        }
        Ok(())
    };
    if final_dir.join(marker_file).try_exists().map_err(|source| PublishModuleError {
        op: PublishModuleOp::Publish(final_dir.clone()), source,
    })? {
        return verify_winner();
    }
    // A crashed process can leave staging directories behind after its pid is reused.
    let mut retries = 16;
    let stage = loop {
        let seq = next_stage_seq();
        let stage = stage_root.join(std::format!("{key}.{}.{seq}", std::process::id()));
        match fs::create_dir(&stage) {
            Ok(()) => break stage,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && retries > 0 => retries -= 1,
            Err(source) => return Err(PublishModuleError { op: PublishModuleOp::CreateDir(stage), source }),
        }
    };
    #[cfg(unix)]
    std::fs::set_permissions(&stage, std::fs::Permissions::from_mode(0o755))
        .map_err(|source| PublishModuleError { op: PublishModuleOp::Chmod("stage_dir"), source })?;
    for &(name, bytes, mode) in files {
        let dest = stage.join(name);
        std::fs::write(&dest, bytes)
            .map_err(|source| PublishModuleError { op: PublishModuleOp::WriteFile(name), source })?;
        #[cfg(unix)]
        std::fs::set_permissions(&dest, std::fs::Permissions::from_mode(mode))
            .map_err(|source| PublishModuleError { op: PublishModuleOp::Chmod(name), source })?;
        #[cfg(not(unix))]
        let _ = mode;
    }
    if let Err(source) = std::fs::rename(&stage, &final_dir) {
        let published = final_dir.join(marker_file).is_file();
        let _ = std::fs::remove_dir_all(&stage);
        if published {
            return verify_winner();
        }
        return Err(PublishModuleError { op: PublishModuleOp::Publish(final_dir), source });
    }
    Ok(())
}

fn publish_build_script_module(
    store: &Path,
    key: &str,
    identity: &str,
    bin_bytes: &[u8],
    bin_sha256: &str,
    safety: PublishedSafety,
) -> Result<(), PublishModuleError> {
    let digest_line = std::format!("{bin_sha256}\n");
    let safety_line = safety.format_marker();
    publish_staged_module(
        store,
        "build-script",
        key,
        "bin-sha256",
        &[
            ("identity", identity.as_bytes(), 0o644),
            ("script.bin", bin_bytes, 0o755),
            ("bin-sha256", digest_line.as_bytes(), 0o644),
            (SAFETY_MARKER_FILE, safety_line.as_bytes(), 0o644),
        ],
    )
}

#[expect(clippy::too_many_arguments, reason = "publish the dylib with its exact identity, digest, exports, and safety marker")]
fn publish_proc_macro_module(
    store: &Path,
    key: &str,
    identity: &str,
    dylib_bytes: &[u8],
    module_sha256: &str,
    macros: &[Exported],
    decls_global: &str,
    safety: PublishedSafety,
) -> Result<(), PublishModuleError> {
    let mut macros_text = std::string::String::new();
    for m in macros {
        let kind_word = match m.kind {
            ProcKind::Derive => "derive",
            ProcKind::Attr => "attr",
            ProcKind::FnLike => "bang",
        };
        if m.helpers.is_empty() {
            let _ = writeln!(macros_text, "{} {kind_word} {}", m.index, m.name);
        } else {
            let _ = writeln!(
                macros_text,
                "{} {kind_word} {} {}",
                m.index,
                m.name,
                m.helpers.join(",")
            );
        }
    }
    let digest_line = std::format!("{module_sha256}\n");
    let decls_line = std::format!("{decls_global}\n");
    let safety_line = safety.format_marker();
    publish_staged_module(
        store,
        "proc-macro",
        key,
        "module-sha256",
        &[
            ("identity", identity.as_bytes(), 0o644),
            (NATIVE_MODULE_FILE, dylib_bytes, 0o755),
            ("module-sha256", digest_line.as_bytes(), 0o644),
            ("macros", macros_text.as_bytes(), 0o644),
            ("decls", decls_line.as_bytes(), 0o644),
            (SAFETY_MARKER_FILE, safety_line.as_bytes(), 0o644),
        ],
    )
}

fn classify_scope_resolve_error(
    crate_name: &str,
    err: &blaze_scope::crate_scope::CrateScopeError<'_>,
) -> SelfCompileError {
    let msg = std::format!("resolving crate `{crate_name}` for native module compilation: {err:?}");
    match err {
        blaze_scope::crate_scope::CrateScopeError::Record { .. }
        | blaze_scope::crate_scope::CrateScopeError::OwnRecord { .. }
        | blaze_scope::crate_scope::CrateScopeError::ReadList { .. } => SelfCompileError::StoreError(msg),
        _ => SelfCompileError::Failed(msg),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CompileMode, NativeToolchainBodyIds, NativeWaveCache, PublishedSafety,
        WaveCodeStore, encode_bare_instance, is_compiler_emitted_outside_symbol,
        verify_untrusted_code_no_outside,
    };
    use blaze_tier::record::{Emitted, Reloc, RelocKind, encode as encode_record, read as read_record, seal};
    use blaze_emit::{Isa, Os};
    use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
    use blaze_ladder::body_ids::BodyIds;
    use blaze_ladder::code_records::{
        Builder, CodeClass, CodeKey, CodeStore, ENTRY_FORM, ENTRY_MAGIC, EntryView, Settings,
        TierName,
    };
    use blaze_ladder::run::OverflowChecks;
    use blaze_manifest::lock::LockId;
    use blaze_mem::{Frame, Tag};
    use blaze_own::{AVec, Alloc, Erased, Vec as OwnVec};
    use blaze_typeck::ItemKey;
    use blaze_unit_graph::{HostFeatureSide, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

    #[test]
    fn exact_script_flight_separates_build_dependencies() {
        use super::{CompiledNative, ensure_script_record, script_identity, sha256_hex};

        let store = blaze_core::temp::TempDir::for_test("blaze-script-deps-");
        let identity = |deps| script_identity("pkg", "1", &["feature"], Some("files"), Some(deps), "compiler");
        let first = identity("a");
        let second = identity("b");
        for (id, bytes) in [(&first, b"one"), (&second, b"two")] {
            let digest = ensure_script_record(store.path(), id, || Ok(CompiledNative {
                bytes: bytes.to_vec(),
                macros: std::vec::Vec::new(),
                safety: PublishedSafety::NativeFfi,
            })).expect("publish distinct script");
            assert_eq!(digest, sha256_hex(bytes));
        }
        let digest = ensure_script_record(store.path(), &first, || panic!("exact module should still be cached"))
            .expect("exact hit");
        assert_eq!(digest, sha256_hex(b"one"));
        let record = store.path().join("build-script/modules").join(sha256_hex(first.as_bytes()));
        std::fs::write(record.join("script.bin"), b"two").expect("replace bytes without changing digest");
        let err = ensure_script_record(store.path(), &first, || panic!("corruption is not a miss"))
            .expect_err("same-length corruption must fail the exact probe");
        assert!(matches!(err, super::SelfCompileError::StoreError(_)) && err.is_hole());
    }

    #[test]
    fn script_digest_errors_preserve_transient_failures() {
        use super::{SelfCompileError, script_deps_error};
        use crate::single_flight::FlightError;
        use blaze_proc_macro::script_unit::DepsDigestError;

        let frame = blaze_mem::MemError::Exhausted { tag: Tag::Other, reserved: 1, wanted: 2 };
        assert!(script_deps_error("example", DepsDigestError::Frame(frame)).is_hole());
        let read = DepsDigestError::Path {
            package: LockId(0),
            error: SelfCompileError::StoreError("read interrupted".into()),
        };
        assert!(script_deps_error("example", read).is_hole());
        for flight in [FlightError::WaitLimit { polls: 1 }, FlightError::Cancelled] {
            let err = script_deps_error("example", DepsDigestError::Path {
                package: LockId(0),
                error: SelfCompileError::Flight(flight),
            });
            assert!(err.is_hole() && err.is_timed_out() && !err.is_tier2());
        }
        let unsupported = script_deps_error("example", DepsDigestError::Path {
            package: LockId(0),
            error: SelfCompileError::Tier2Unsupported {
                module: "example".into(),
                symbol: "foreign".into(),
                detail: "missing native archive".into(),
            },
        });
        assert!(unsupported.is_tier2() && !unsupported.is_hole() && !unsupported.is_timed_out());
        assert!(!script_deps_error("example", DepsDigestError::InvalidPackage(LockId(1))).is_hole());
    }

    fn static_entry<'a>(byte: u8, outside: Option<&str>, alloc: Alloc<'a>) -> AVec<'a, u8> {
        use blaze_ladder::code_records::statics;
        let mut datum = blaze_code::datum::Datum::new_in(super::DatumPlace::ReadOnly, 3, alloc);
        datum.bytes.extend_from_slice(&[byte; 8]);
        if let Some(name) = outside {
            let target = datum.weak_outside(name);
            datum.words.push(blaze_code::record::Word { at: 0, target, addend: 0 });
        }
        let mut bytes = OwnVec::new_in(alloc);
        datum.seal().expect("seal static datum").encode(&mut bytes);
        let mut out = OwnVec::new_in(alloc);
        out.extend_from_slice(&statics::STATIC_ENTRY_MAGIC);
        out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
        out.extend_from_slice(&u32::try_from(bytes.len()).expect("datum length").to_le_bytes());
        out.extend_from_slice(bytes.as_slice());
        out.extend_from_slice(&[0; 12]); // no declared instances, statics or vtables
        statics::StaticEntryView::read(out.as_slice()).expect("static entry");
        out
    }

    fn make_plain_code_record<'a>(alloc: Alloc<'a>) -> AVec<'a, u8> {
        let mut rec = Emitted::new_in(alloc);
        for inst in [0xD503_201Fu32, 0xD503_201F, 0xD503_201F, 0xD65F_03C0] {
            rec.code.extend_from_slice(&inst.to_le_bytes());
        }
        let mut bytes = OwnVec::new_in(alloc);
        encode_record(&seal(rec).expect("valid plain record"), &mut bytes);
        bytes
    }

    fn make_outside_code_record<'a>(sym: &str, alloc: Alloc<'a>) -> AVec<'a, u8> {
        let mut rec = Emitted::new_in(alloc);
        let insts: [u32; 4] = [
            0x9000_0010, // adrp x16, sym
            0xF940_0210, // ldr x16, [x16, #0]
            0xD63F_0200, // blr x16
            0xD65F_03C0, // ret
        ];
        for inst in insts {
            rec.code.extend_from_slice(&inst.to_le_bytes());
        }
        let target = rec.outside(sym);
        rec.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
        rec.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        let sealed = seal(rec).expect("valid outside call record");
        let mut out = OwnVec::new_in(alloc);
        encode_record(&sealed, &mut out);
        out
    }

    fn wrap_as_code_entry<'a>(record_bytes: &[u8], alloc: Alloc<'a>) -> AVec<'a, u8> {
        wrap_as_code_entry_with_reads(record_bytes, &[], alloc)
    }

    fn wrap_as_code_entry_with_reads<'a>(
        record_bytes: &[u8],
        read_items: &[ItemKey],
        alloc: Alloc<'a>,
    ) -> AVec<'a, u8> {
        entry_with_reads(record_bytes, blaze_ladder::code_records::reads::ReadKind::Repr, read_items, alloc)
    }

    fn entry_with_reads<'a>(
        record_bytes: &[u8],
        kind: blaze_ladder::code_records::reads::ReadKind,
        read_items: &[ItemKey],
        alloc: Alloc<'a>,
    ) -> AVec<'a, u8> {
        let mut out = OwnVec::new_in(alloc);
        out.extend_from_slice(&ENTRY_MAGIC);
        out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
        out.extend_from_slice(&16u32.to_le_bytes()); // insts
        let rec_len = u32::try_from(record_bytes.len()).expect("record fits u32");
        out.extend_from_slice(&rec_len.to_le_bytes());
        out.extend_from_slice(record_bytes);
        out.extend_from_slice(&0u32.to_le_bytes()); // declared
        out.extend_from_slice(&0u32.to_le_bytes()); // statics
        out.extend_from_slice(&0u32.to_le_bytes()); // thread_locals
        out.extend_from_slice(&0u32.to_le_bytes()); // vtables
        let reads_count = u32::try_from(read_items.len()).expect("reads fit u32");
        out.extend_from_slice(&reads_count.to_le_bytes());
        // EntryView requires strict byte order, including the little-endian instance item.
        let mut ordered = OwnVec::from_slice_in(read_items, alloc);
        ordered.sort_unstable_by_key(|item| item.0.to_le_bytes());
        for &item in &ordered {
            let (_, encoded_name) = encode_bare_instance(item, alloc).expect("encode item name");
            let mut question = OwnVec::with_capacity_in(9 + encoded_name.len(), alloc);
            question.push(kind as u8);
            question.extend_from_slice(&[0u8; 8]);
            question.extend_from_slice(encoded_name.as_slice());
            let q_len = u32::try_from(question.len()).expect("question fits u32");
            out.extend_from_slice(&q_len.to_le_bytes());
            out.extend_from_slice(question.as_slice());
            out.extend_from_slice(&[0x55u8; 32]); // answer digest
        }
        EntryView::read(out.as_slice()).expect("wrapped entry decodes cleanly");
        out
    }

    fn item_in_crate(crate_key: CrateItemKey, local_id: u64) -> ItemKey {
        let mut bytes = [0u8; 16];
        bytes[..8].copy_from_slice(&crate_key.prefix());
        bytes[8..].copy_from_slice(&local_id.to_be_bytes());
        ItemKey(u128::from_be_bytes(bytes))
    }

    #[test]
    fn native_toolchain_shares_only_pure_code_in_both_orders_and_after_reload() {
        use blaze_ladder::code_records::{PolyCanonicalArtifact, content_key, reads::ReadKind};
        use CompileMode::{BuildScript, ProcMacro};

        let heap = blaze_own::testing::heap();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let producers = crate::producers::table(b"native-toolchain-sharing");
        let builder = crate::run_parent::builder_for(
            "2024", OverflowChecks::Off, blaze_ladder::run::Panic::Unwind,
            producers.get::<blaze_ids::producer::CodeBuilder>(),
            Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
        ).unwrap_or_else(|why| panic!("ARM64 fixture builder: {why}"));
        let keys = [CrateItemKey(ContentId([0xaa; 32])), CrateItemKey(ContentId([0xbb; 32]))];
        let lang = [1usize];
        let item = item_in_crate(keys[1], 2);
        let (symbol, name) = encode_bare_instance(item, alloc).expect("std instance");
        let ids = |mode| NativeToolchainBodyIds::new(
            &keys, &lang, blaze_toolchain::PINNED, &producers, &builder, mode, alloc,
        );
        let host = ids(BuildScript);
        for &sym in blaze_comptime_sys::EXPORTED_C_NAMES {
            let record = make_outside_code_record(sym, alloc);
            let entry = wrap_as_code_entry(record.as_slice(), alloc);
            assert_eq!(
                super::classify_entry_shard(item, name.as_slice(), entry.as_slice(), &host),
                Some(super::CodeShard::Context),
                "override {sym} must stay mode-local",
            );
        }
        let lookup = |ids: &NativeToolchainBodyIds<'_>| {
            blaze_ladder::body_ids::record_key(
                symbol,
                &ids.body_check(item).expect("std body"),
                &[ids.crate_fact(item).expect("std fact")],
                &builder,
                &builder.producer,
            )
        };
        let plain = make_plain_code_record(alloc);
        let pure = wrap_as_code_entry(plain.as_slice(), alloc);
        let content = content_key(pure.as_slice());
        assert_eq!(super::classify_entry_shard(item, &[], pure.as_slice(), &host), None);
        for (first, second) in [(BuildScript, ProcMacro), (ProcMacro, BuildScript)] {
            let source = ids(first);
            let dest = ids(second);
            assert_eq!(lookup(&source), lookup(&dest));
            let store = blaze_core::temp::TempDir::for_test("blaze-native-shared-");
            let path = super::native_code_cache_path(store.path(), &source.producers_digest, &keys, &lang);
            assert_eq!(path, super::native_code_cache_path(store.path(), &dest.producers_digest, &keys, &lang));
            let wave = NativeWaveCache::new_in(heap.shared());
            let mut writer = WaveCodeStore::new(&wave, &source, &frame, alloc, heap.alloc());
            let same = WaveCodeStore::new(&wave, &source, &frame, alloc, heap.alloc());
            let other = WaveCodeStore::new(&wave, &dest, &frame, alloc, heap.alloc());

            // Walk::end publishes a separate poly artifact before the ordinary instance.
            let poly = wrap_as_code_entry_with_reads(plain.as_slice(), &[item], alloc);
            let poly_key = CodeKey(ContentId([0x1a; 32]));
            let artifact = PolyCanonicalArtifact::Publish {
                key: poly_key,
                bytes: super::OwnArc::new_in(OwnVec::from_slice_in(poly.as_slice(), heap.shared()), heap.shared()),
            };
            writer.set_next_put_owner(item, name.as_slice(), Some(&artifact));
            super::Walk::publish_poly_artifact(&mut writer, CodeClass::Toolchain, &artifact).expect("poly");
            writer.put(CodeClass::Toolchain, content, pure.as_slice()).expect("ordinary put");
            writer.point(CodeClass::Toolchain, lookup(&source), content).expect("ordinary point");
            assert_eq!(other.pointed(poly_key).expect("poly pointer"), None);
            assert_eq!(other.get(content_key(poly.as_slice())).expect("poly bytes"), None);
            assert_eq!(other.pointed(lookup(&dest)).expect("shared pointer"), Some(content));
            assert_eq!(other.get(content).expect("shared bytes"), Some(pure.as_slice()));

            // Retain skips its put on a hit. Its point must still leave the ordinary owner intact.
            let retained = PolyCanonicalArtifact::Retain {
                key: poly_key,
                target: content_key(poly.as_slice()),
                bytes: super::OwnArc::new_in(OwnVec::from_slice_in(poly.as_slice(), heap.shared()), heap.shared()),
            };
            let retained_key = CodeKey(ContentId([0x1c; 32]));
            writer.set_next_put_owner(item, name.as_slice(), Some(&retained));
            super::Walk::publish_poly_artifact(&mut writer, CodeClass::Toolchain, &retained).expect("retain hit");
            writer.put(CodeClass::Toolchain, content, pure.as_slice()).expect("ordinary put after retain");
            writer.point(CodeClass::Toolchain, retained_key, content).expect("ordinary point after retain");
            assert_eq!(other.pointed(retained_key).expect("shared after retain"), Some(content));
            assert_eq!(same.pointed(poly_key).expect("private poly pointer"), None);

            // Identical bytes under a program owner must leave the ordinary pointer private.
            let program = item_in_crate(keys[0], 1);
            let (_, program_name) = encode_bare_instance(program, alloc).expect("program instance");
            let private_key = CodeKey(ContentId([0x1b; 32]));
            writer.set_next_put_owner(program, program_name.as_slice(), Some(&retained));
            super::Walk::publish_poly_artifact(&mut writer, CodeClass::Program, &retained).expect("retain");
            writer.put(CodeClass::Program, content, pure.as_slice()).expect("program put");
            writer.point(CodeClass::Program, private_key, content).expect("private pointer");
            assert_eq!(writer.pointed(private_key).expect("local lookup"), Some(content));
            assert_eq!(same.pointed(private_key).expect("private lookup"), None);

            let getenv = make_outside_code_record("getenv", alloc);
            let memcpy = make_outside_code_record("memcpy", alloc);
            for (tag, entry) in [
                (1u8, wrap_as_code_entry(getenv.as_slice(), alloc)),
                (2, wrap_as_code_entry(memcpy.as_slice(), alloc)),
                (3, entry_with_reads(plain.as_slice(), ReadKind::ForeignFn, &[item], alloc)),
                (4, entry_with_reads(plain.as_slice(), ReadKind::ForeignStatic, &[item], alloc)),
                (5, static_entry(0, Some("getenv"), alloc)),
                (6, entry_with_reads(plain.as_slice(), ReadKind::Resolve, &[item], alloc)),
            ] {
                let key = CodeKey(ContentId([tag; 32]));
                let target = content_key(entry.as_slice());
                writer.set_next_put_owner(item, name.as_slice(), None);
                writer.put(CodeClass::Toolchain, target, entry.as_slice()).expect("overlay put");
                writer.point(CodeClass::Toolchain, key, target).expect("overlay point");
                assert_eq!(same.pointed(key).expect("overlay lookup"), Some(target));
                let hit = same.get(target).expect("overlay get").expect("overlay hit");
                assert_eq!(hit, entry.as_slice());
                assert_eq!(other.pointed(key).expect("cross-mode lookup"), None);
                assert_eq!(other.get(target).expect("cross-mode get"), None);
                if tag == 1 || tag == 5 {
                    let kind = if tag == 5 { super::RowKind::ThreadLocal } else { super::RowKind::Instance };
                    let input = super::NativeAssembleInput {
                        symbol, tabled: item, kind,
                        untrusted_owner: Some("untrusted_dep"), payload: hit, has_positions: false,
                    };
                    let refusal = super::assemble_one_native_row(
                        &input, "my_build", super::tls_getter_symbol(), super::tls_desc_symbol(),
                        |_, _| Err(blaze_ladder::seam::PositionGap::Unanswered), alloc, heap.shared(),
                    ).err().expect("cached getenv must still fail Layer-3");
                    assert!(std::format!("{refusal}").contains("getenv"));
                }
            }
            let private = wrap_as_code_entry_with_reads(plain.as_slice(), &[program], alloc);
            let target = content_key(private.as_slice());
            writer.set_next_put_owner(item, name.as_slice(), None);
            writer.put(CodeClass::Toolchain, target, private.as_slice()).expect("private put");
            assert_eq!(writer.get(target).expect("local get"), Some(private.as_slice()));
            assert_eq!(same.get(target).expect("private lookup"), None);

            let fresh = NativeWaveCache::new_in(heap.shared());
            assert!(!fresh.toolchain.load_from_disk_once(&path).expect("load toolchain"));
            assert!(fresh.toolchain.inner.lock().loaded_paths.is_empty());
            wave.toolchain.save_shard_to_disk_if_dirty(super::CodeShard::Toolchain, &path).expect("save shard");
            assert_eq!(super::has_cached_toolchain_code_on_disk(store.path()), [true; 2]);
            assert!(fresh.toolchain.load_from_disk_once(&path).expect("load toolchain"), "retry miss after publication");
            assert_eq!(fresh.toolchain.disk_loaded_entry_count(), 1);
            let reader = WaveCodeStore::new(&fresh, &dest, &frame, alloc, heap.alloc());
            assert_eq!(reader.pointed(lookup(&dest)).expect("disk pointer"), Some(content));
            assert_eq!(reader.get(content).expect("disk bytes"), Some(pure.as_slice()));
        }
    }

    #[test]
    fn verified_safe_layer3_refuses_untrusted_outside_calls_and_allows_compiler_routines() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        for forbidden in ["open", "stat", "getenv", "custom_c_ffi"] {
            let rec = make_outside_code_record(forbidden, alloc);
            let view = read_record(rec.as_slice()).expect("decode");
            let err = verify_untrusted_code_no_outside("evil_dep", "my_build", &view)
                .expect_err("Layer-3 check must refuse direct outside C symbol in untrusted crate");
            let msg = std::format!("{err}");
            assert!(msg.contains("evil_dep") && msg.contains(forbidden), "unexpected Layer-3 error: {msg}");
        }

        for allowed in ["blaze_poll_page", "memcpy", "memmove", "memset", "_Unwind_Resume", "__udivti3"] {
            assert!(is_compiler_emitted_outside_symbol(allowed));
            let rec = make_outside_code_record(allowed, alloc);
            let view = read_record(rec.as_slice()).expect("decode");
            verify_untrusted_code_no_outside("safe_dep", "my_build", &view)
                .expect("compiler-emitted routine must pass Layer-3 check");
        }
    }

    #[test]
    fn x86_64_native_module_bzcode10_record_and_dylib_export() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let mut emitted = Emitted::new_in(alloc);
        emitted.code.push(0xc3); // ret
        let sealed = blaze_tier::record::seal_x86_64(emitted).expect("seal x86-64 record");
        let mut bytes = OwnVec::new_in(alloc);
        encode_record(&sealed, &mut bytes);
        let record_copy = bump.alloc_slice_copy(bytes.as_slice());
        let mat = super::materialize_native_record(
            record_copy,
            |_, _| Err(blaze_ladder::seam::PositionGap::Unanswered),
            alloc,
            heap.shared(),
        )
        .expect("materialize x86-64 bzcode10 record");
        let super::NativeAssembledRecord::Borrowed(view) = mat else {
            panic!("position-free record must stay zero-copy Borrowed");
        };
        assert!(view.is_x86_64(), "x86-64 record must preserve FLAG_X86_64");

        let sym = blaze_code::record::Symbol([0x11; 32]);
        let fns = [blaze_export::RecordFunction { symbol: sym, record: view, tier: blaze_export::Tier::Fast }];
        let prog = blaze_export::RecordsProgramIn {
            name: "pm_probe_x64",
            functions: &fns,
            data: &[],
            entry: blaze_export::Entry::Hosted { start: sym },
            panic: blaze_export::Panic::Unwind,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: Some("blaze-test"),
        };
        let mut out = blaze_own::Vec::new_in(alloc);
        let (exported, _) = blaze_export::export_records_dylib_par(
            &prog,
            blaze_export::Platform::LinuxX86_64,
            &[("blaze_proc_macro_expand", sym)],
            "@rpath/module.so",
            &mut out,
            alloc,
            &blaze_export::SequentialExportRunner,
        )
        .expect("x86-64 ELF64 proc-macro dylib export must succeed");
        assert!(exported.functions >= 1);
        assert!(out.as_slice().starts_with(b"\x7fELF"), "output must be ELF64");
    }

    #[test]
    fn published_safety_marker_formats_all_tiers_deterministically() {
        let verified = PublishedSafety::VerifiedSafe { closure_proof: ContentId([0xab; 32]) };
        let marker = verified.format_marker();
        assert!(marker.starts_with("verified-safe "));
        assert_eq!(marker.trim().len(), "verified-safe ".len() + 64);

        assert_eq!(PublishedSafety::MemUnsafeOnly.format_marker(), "mem-unsafe-only\n");
        assert_eq!(PublishedSafety::NativeFfi.format_marker(), "native-ffi\n");
    }

    #[test]
    fn compile_gate_serializes_warmup_leader_then_fans_out_without_oversubscription() {
        use super::CompileGate;

        bstd::test::assert_eq!(super::steady_max_compiles(1), 1);
        bstd::test::assert_eq!(super::steady_max_compiles(3), 1);
        bstd::test::assert_eq!(super::steady_max_compiles(4), 2);
        bstd::test::assert_eq!(super::steady_max_compiles(8), 4);
        bstd::test::assert_eq!(super::steady_max_compiles(18), 6);
        bstd::test::assert_eq!(super::steady_max_compiles(24), 6);

        bstd::test::assert_eq!(super::steady_worker_budget(18), 3);
        bstd::test::assert_eq!(super::steady_worker_budget(8), 2);
        bstd::test::assert_eq!(super::steady_worker_budget(4), 2);
        bstd::test::assert_eq!(super::steady_worker_budget(24), 4);
        bstd::test::assert_eq!(super::steady_worker_budget(1), 1);

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let gate = std::sync::Arc::new(CompileGate::new_in(shared));
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(7, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");

        let mut leader = gate.acquire_capped(&cx, &clock, 18, None).expect("leader acquires");
        assert_eq!(leader.worker_budget(), 18);

        let entered = std::sync::Arc::new(core::sync::atomic::AtomicBool::new(false));
        let gate_bg = std::sync::Arc::clone(&gate);
        let entered_bg = std::sync::Arc::clone(&entered);
        let worker = std::thread::spawn(move || {
            let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(8, bstd::io::Limits::USUAL));
            let clock = io.clock().expect("simulated clock");
            let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
            let g = gate_bg.acquire_capped(&cx, &clock, 18, None).expect("follower acquires");
            entered_bg.store(true, core::sync::atomic::Ordering::Release);
            g.worker_budget()
        });

        std::thread::sleep(core::time::Duration::from_millis(20));
        assert!(
            !entered.load(core::sync::atomic::Ordering::Acquire),
            "follower must wait until warmup leader completes"
        );
        leader.mark_warmed();
        drop(leader);

        let follower_budget = worker.join().expect("follower joins");
        bstd::test::assert_eq!(follower_budget, 3);

        // Wave 26A causal proof: on 8 workers, 4 warmed wave-0 compiles acquire concurrently
        // (`4 * 2 == 8` workers, eliminating the previous `1.02x` serialization where `max == 1`).
        let gate8 = CompileGate::new_in(shared);
        gate8.mark_warmed();
        let g1 = gate8.acquire_capped(&cx, &clock, 8, None).expect("slot 1/4");
        let g2 = gate8.acquire_capped(&cx, &clock, 8, None).expect("slot 2/4");
        let g3 = gate8.acquire_capped(&cx, &clock, 8, None).expect("slot 3/4");
        let g4 = gate8.acquire_capped(&cx, &clock, 8, None).expect("slot 4/4");
        bstd::test::assert_eq!([g1.worker_budget(), g2.worker_budget(), g3.worker_budget(), g4.worker_budget()], [2, 2, 2, 2]);
        drop((g1, g2, g3, g4));
    }

    #[test]
    fn order_dep_build_scripts_orders_upstream_links_before_downstream_and_refuses_cycle() {
        use blaze_manifest::lock::LockId;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

        let alloc = blaze_own::testing::heap().alloc();
        let mk_unit = |pkg: u32,
                       name: &str,
                       kind: UnitKind<'static>,
                       deps: &[(&str, u32)],
                       build_script: Option<u32>,
                       links: Option<&str>| {
            let mut d = OwnVec::new_in(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").expect("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: OwnVec::new_in(alloc),
                cfg: OwnVec::new_in(alloc),
                deps: d,
                build_script: build_script.map(UnitId),
                links: links.map(|l| Text::from_str_in(l, alloc)),
            }
        };

        // 0: mac (proc-macro) -> reader (1)
        // 1: reader (lib, bs=2) -> meta (3)
        // 2: reader build.rs
        // 3: meta (lib, links="meta", bs=4)
        // 4: meta build.rs
        let mut units = OwnVec::new_in(alloc);
        units.push(mk_unit(0, "mac", UnitKind::ProcMacro, &[("reader", 1)], None, None));
        units.push(mk_unit(1, "reader", UnitKind::Lib, &[("meta", 3)], Some(2), None));
        units.push(mk_unit(1, "reader", UnitKind::BuildScript, &[], None, None));
        units.push(mk_unit(2, "meta", UnitKind::Lib, &[], Some(4), Some("meta")));
        units.push(mk_unit(2, "meta", UnitKind::BuildScript, &[], None, None));
        let graph = UnitGraph { units, resolver: Resolver::V2, meta: OwnVec::new_in(alloc), left_out: OwnVec::new_in(alloc) };

        // Even when `unit_order` puts `meta` before `reader` (so `unit_order.iter().rev()` visits
        // `reader` first!), `order_dep_build_scripts` must place `meta` (4) strictly before `reader` (2).
        let unit_order = [UnitId(0), UnitId(3), UnitId(1)];
        let ordered = super::order_dep_build_scripts(&graph, &unit_order, UnitId(0), CompileMode::ProcMacro)
            .expect("topological order");
        assert_eq!(ordered, std::vec![(UnitId(3), UnitId(4)), (UnitId(1), UnitId(2))]);

        // Also works when `meta` wasn't directly listed in `unit_order`: transitive `links_closure`
        // pulls `meta` (3, 4) in before `reader` (1, 2).
        let partial_order = [UnitId(0), UnitId(1)];
        let pulled = super::order_dep_build_scripts(&graph, &partial_order, UnitId(0), CompileMode::ProcMacro)
            .expect("pulls transitive links producer");
        assert_eq!(pulled, std::vec![(UnitId(3), UnitId(4)), (UnitId(1), UnitId(2))]);
    }

    #[test]
    fn dep_build_script_links_propagate_dep_meta_version_and_refuse_missing_upstream() {
        use blaze_build_script::env::{Given, PackageFacts};
        use blaze_build_script::instr::OutputLimits;
        use blaze_build_script::{Outputs, OutputsRef};
        use blaze_expand::seen::SeenRoot;
        use blaze_manifest::lock::LockId;
        use blaze_proc_macro::script_sandbox::ScriptRoot;
        use blaze_proc_macro::script_unit;
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

        let alloc = blaze_own::testing::heap().alloc();
        let mk_unit = |pkg: u32,
                       name: &str,
                       kind: UnitKind<'static>,
                       deps: &[(&str, u32)],
                       build_script: Option<u32>,
                       links: Option<&str>| {
            let mut d = OwnVec::new_in(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").expect("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: OwnVec::new_in(alloc),
                cfg: OwnVec::new_in(alloc),
                deps: d,
                build_script: build_script.map(UnitId),
                links: links.map(|l| Text::from_str_in(l, alloc)),
            }
        };

        let mut units = OwnVec::new_in(alloc);
        units.push(mk_unit(0, "mac", UnitKind::ProcMacro, &[("reader", 1)], None, None));
        units.push(mk_unit(1, "reader", UnitKind::Lib, &[("meta", 3)], Some(2), None));
        units.push(mk_unit(1, "reader", UnitKind::BuildScript, &[], None, None));
        units.push(mk_unit(2, "meta", UnitKind::Lib, &[], Some(4), Some("meta")));
        units.push(mk_unit(2, "meta", UnitKind::BuildScript, &[], None, None));
        let graph = UnitGraph { units, resolver: Resolver::V2, meta: OwnVec::new_in(alloc), left_out: OwnVec::new_in(alloc) };

        // Upstream `meta/build.rs` emits `cargo:version=1`.
        let meta_out = Outputs::read(b"cargo:version=1\n", "/out", OutputLimits::DEFAULT, alloc).expect("meta outputs");
        let mut meta_bytes: AVec<'_, u8> = OwnVec::new_in(alloc);
        meta_out.encode(&mut meta_bytes);
        let meta_ref = OutputsRef::open(meta_bytes.as_slice()).expect("open meta record");

        // Missing upstream `links` run must be refused (Rule 3: never silently run with DEP_* unset).
        assert!(
            script_unit::served_links(&graph, UnitId(2), &[]).is_err(),
            "reader build script without upstream meta run must fail served_links"
        );

        let closure = script_unit::links_closure(&graph, UnitId(2));
        assert_eq!(closure, std::vec![(UnitId(4), "meta", true)]);

        let given = [script_unit::GivenRun {
            script: UnitId(4),
            links: "meta",
            outputs: meta_ref,
            tree: blaze_proc_macro::script_sandbox::mem_tree(core::iter::empty(), "meta-0.1.0", None),
            root: ScriptRoot::package(),
            direct: true,
        }];
        let served = script_unit::served_links(&graph, UnitId(2), &given).expect("served_links");
        let env = blaze_build_script::env(
            &Given {
                package: PackageFacts { name: "reader", version: "0.1.0", meta: None, links: None },
                seen: SeenRoot::Package,
                features: &[],
                target_cfg: &[],
                target: crate::graph::TRIPLE,
                host: crate::graph::TRIPLE,
                deps: &served.deps,
            },
            alloc,
        );
        assert_eq!(env.get("DEP_META_VERSION"), Some("1"), "DEP_META_VERSION must propagate into reader build.rs");
    }

    #[test]
    fn compile_gate_retries_failed_leader_and_warms_both_modes() {
        let shared = blaze_own::testing::heap().shared();
        let wave = super::NativeWaveCache::new_in(shared);
        let gate = wave.compile_gate();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(9, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");

        let failed = gate.acquire_capped(&cx, &clock, 18, Some(2)).expect("capped leader");
        assert_eq!(failed.worker_budget(), 2);
        drop(failed);
        let mut retry = gate.acquire_capped(&cx, &clock, 18, None).expect("retry leader");
        assert_eq!(retry.worker_budget(), 18);
        retry.mark_warmed();
        drop(retry);

        // Mode is deliberately absent from the wave gate's API.
        let bs = gate.acquire_capped(&cx, &clock, 18, None).expect("build script");
        let pm = gate.acquire_capped(&cx, &clock, 18, None).expect("proc macro");
        assert_eq!((bs.worker_budget(), pm.worker_budget()), (3, 3));
    }

    #[test]
    fn native_code_cache_roundtrip_and_corruption_rejected() {
        use super::SharedNativeCodeCache;

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let dir = blaze_core::temp::TempDir::for_test("blaze-native-code-cache-");
        let tmp = dir.path().join("shard.bin");

        let key = CodeKey(ContentId::of("test native code cache key", b"ptr"));
        let payload = b"compiled-toolchain-code-record-bytes";

        let content = blaze_ladder::code_records::content_key(payload);
        let writer = SharedNativeCodeCache::new_in(shared);
        writer.put(content, payload).expect("put entry");
        writer.point(key, content);
        writer.save_shard_to_disk_if_dirty(super::CodeShard::Toolchain, &tmp).expect("save shard");
        assert!(tmp.is_file(), "cache file should be written atomically");

        let reader = SharedNativeCodeCache::new_in(shared);
        assert!(reader.load_from_disk_once(&tmp).expect("valid shard"), "valid cache must load");
        assert_eq!(reader.pointed(key), Some(content));
        assert_eq!(
            reader.get_entry(content).as_deref(),
            Some(payload.as_slice())
        );

        // Two commands loaded the first snapshot. The stale reader must keep
        // both the writer's new pointer and its replacement of an old pointer.
        let other = CodeKey(ContentId([2; 32]));
        let late = CodeKey(ContentId([3; 32]));
        let updated = b"updated-toolchain-code-record-bytes";
        let replacement = blaze_ladder::code_records::content_key(updated);
        writer.put(replacement, updated).expect("put replacement");
        writer.point(key, replacement);
        writer.point(other, content);
        reader.point(late, content);
        for cache in [&writer, &reader] {
            cache.save_shard_to_disk_if_dirty(super::CodeShard::Toolchain, &tmp).expect("merge shard");
        }
        let merged = SharedNativeCodeCache::new_in(shared);
        assert!(merged.load_from_disk_once(&tmp).expect("merged shard"));
        assert_eq!(merged.pointed(key), Some(replacement));
        assert_eq!(merged.pointed(other), Some(content));
        assert_eq!(merged.pointed(late), Some(content));

        let mut bad = std::fs::read(&tmp).expect("read written cache");
        assert!(super::decode_native_code_cache(std::path::Path::new("different-shard.bin"), &bad, shared).is_none());
        bad[20] ^= 0xff;
        std::fs::write(&tmp, &bad).expect("write corrupted cache");
        let corrupted_reader = SharedNativeCodeCache::new_in(shared);
        assert!(
            corrupted_reader.load_from_disk_once(&tmp).is_err(),
            "corrupted cache file must be rejected by BLAKE3 verification"
        );
        assert_eq!(corrupted_reader.pointed(key), None);

        // Truncated file must also be rejected cleanly.
        std::fs::write(&tmp, &bad[..24]).expect("write truncated cache");
        let truncated_reader = SharedNativeCodeCache::new_in(shared);
        assert!(truncated_reader.load_from_disk_once(&tmp).is_err());
    }

    #[test]
    fn native_module_link_order_places_dependents_before_dependencies_on_diamond() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let make_unit = |idx: u32, name: &str, deps: &[u32]| -> Unit<'_> {
            let mut dep_vec = OwnVec::with_capacity_in(deps.len(), alloc);
            for &d in deps {
                dep_vec.push(UnitDep {
                    name: Text::from_str_in("dep", alloc),
                    unit: UnitId(d),
                });
            }
            Unit {
                package: LockId(idx),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: if idx == 0 { UnitKind::BuildScript } else { UnitKind::Lib },
                for_host: true,
                feature_side: HostFeatureSide::Host,
                edition,
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: OwnVec::new_in(alloc),
                cfg: OwnVec::new_in(alloc),
                deps: dep_vec,
                build_script: None,
                links: None,
            }
        };
        // Diamond DAG: 0 (root) -> 1 (b), 0 -> 2 (c), 1 -> 3 (d), 2 -> 3 (d).
        // Naive DFS pre-order puts [0, 1, 3, 2] (d BEFORE c — wrong for static archive linking).
        // `native_module_link_order` (reverse post-order) must place BOTH b and c BEFORE d.
        let mut units = OwnVec::with_capacity_in(4, alloc);
        units.push(make_unit(0, "root_bs", &[1, 2]));
        units.push(make_unit(1, "mid_b", &[3]));
        units.push(make_unit(2, "mid_c", &[3]));
        units.push(make_unit(3, "leaf_d", &[]));
        let graph = UnitGraph {
            units,
            resolver: blaze_unit_graph::Resolver::V2,
            meta: OwnVec::new_in(alloc),
            left_out: OwnVec::new_in(alloc),
        };
        let unit_order = [UnitId(0), UnitId(1), UnitId(3), UnitId(2)];
        let unit_to_pos = with alloc = alloc {
            let mut positions = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            for (pos, &uid) in unit_order.iter().enumerate() {
                positions.0.insert(uid, pos);
            }
            positions
        };
        let order = super::native_module_link_order(&graph, &unit_order, &unit_to_pos.0, alloc);
        assert_eq!(order.len(), 4);
        let pos_of = |uid: UnitId| {
            let p = *unit_to_pos.0.get(&uid).expect("unit position");
            order.iter().position(|&x| x == p).expect("present in link order")
        };
        assert_eq!(pos_of(UnitId(0)), 0, "root must come first");
        assert!(pos_of(UnitId(1)) < pos_of(UnitId(3)), "mid_b must precede leaf_d");
        assert!(pos_of(UnitId(2)) < pos_of(UnitId(3)), "mid_c must precede leaf_d");
    }

    /// Rule-23 negative control (Issue #2988): invoking `script_unit::outputs_given` with
    /// `Setting { native: None, .. }` (the pre-fix bug in `run_dep_build_script`) refuses loudly
    /// with `NoNativeSetting` naming the crate rather than running a build script without `cc`.
    #[test]
    fn dep_build_script_without_native_setting_refuses_loudly() {
        use blaze_manifest::lock::LockId;
        use blaze_proc_macro::native_unit::NativeUnitError;
        use blaze_proc_macro::script::ScriptRuntime;
        use blaze_proc_macro::script_sandbox::{ScriptRoot, mem_tree};
        use blaze_proc_macro::script_unit::{self, Setting, UnitScriptError};
        use blaze_proc_macro::spawn_route::SpawnSetting;
        use blaze_unit_graph::{HostFeatureSide, Text, Unit, UnitGraph, UnitId, UnitKind};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let mut units = OwnVec::with_capacity_in(2, alloc);
        units.push(Unit {
            package: LockId(0),
            name: Text::from_str_in("ring", alloc),
            version: Text::from_str_in("0.17.14", alloc),
            kind: UnitKind::Lib,
            for_host: true,
            feature_side: HostFeatureSide::Host,
            edition,
            crate_name: Text::from_str_in("ring", alloc),
            root: Text::from_str_in("src/lib.rs", alloc),
            features: OwnVec::new_in(alloc),
            cfg: OwnVec::new_in(alloc),
            deps: OwnVec::new_in(alloc),
            build_script: Some(UnitId(1)),
            links: None,
        });
        units.push(Unit {
            package: LockId(0),
            name: Text::from_str_in("ring", alloc),
            version: Text::from_str_in("0.17.14", alloc),
            kind: UnitKind::BuildScript,
            for_host: true,
            feature_side: HostFeatureSide::Host,
            edition,
            crate_name: Text::from_str_in("build_script_build", alloc),
            root: Text::from_str_in("build.rs", alloc),
            features: OwnVec::new_in(alloc),
            cfg: OwnVec::new_in(alloc),
            deps: OwnVec::new_in(alloc),
            build_script: None,
            links: None,
        });
        let graph = UnitGraph {
            units,
            resolver: blaze_unit_graph::Resolver::V2,
            meta: OwnVec::new_in(alloc),
            left_out: OwnVec::new_in(alloc),
        };
        let store = std::env::temp_dir().join(std::format!(
            "blaze-issue-2988-neg-ctrl-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&store);
        std::fs::create_dir_all(&store).expect("create temp store");
        let sim_io = bstd::io::Io::sim(1);
        let sim_root = sim_io.need_fs().expect("sim fs").root();
        let rt = ScriptRuntime::new(&store, sim_root).expect("ScriptRuntime");
        let setting = Setting {
            store: &store,
            target: crate::graph::TRIPLE,
            host: crate::graph::TRIPLE,
            table: std::sync::Arc::new(std::vec::Vec::new()),
            probes: None,
            c_probes: None,
            c_mode: blaze_build_script::key::CMode::Deferred,
            mode: blaze_build_script::toolchain::Mode::Check,
            native: None,
            spawn_setting: std::sync::Arc::new(SpawnSetting::off()),
            files_digest: None,
            deps_digest: None,
            producer: None,
        };
        let err = script_unit::outputs_given(
            &rt,
            &setting,
            &graph,
            UnitId(1),
            None,
            mem_tree(core::iter::empty::<(&str, &[u8])>(), "", None),
            ScriptRoot::package(),
            &[],
            alloc,
        )
        .expect_err("outputs_given with native: None must refuse loudly");
        let _ = std::fs::remove_dir_all(&store);
        assert!(
            matches!(err, UnitScriptError::Native(NativeUnitError::NoNativeSetting { ref package, .. }) if package == "ring 0.17.14"),
            "expected NoNativeSetting for ring 0.17.14, got: {err}"
        );
    }

    #[test]
    fn build_script_module_cache_isolates_distinct_scripts_producers() {
        use super::{probe_script, publish_build_script_module, script_identity, sha256_hex};
        let store = blaze_core::temp::TempDir::for_test("blaze-script-producer-");
        let identity = |seed| {
            let producer = crate::producers::proc_macro_compiler_id(
                blaze_ids::producer::Producers::for_tests(seed).get::<blaze_ids::producer::Scripts>(),
            );
            script_identity("serde", "1.0.219", &["default"], None, None, &producer)
        };
        let old = identity(b"blaze-old-v1");
        let new = identity(b"blaze-new-v2");
        assert_ne!(old, new);
        let probe = |text: &str| {
            let path = store.path().join("build-script/modules").join(sha256_hex(text.as_bytes()));
            probe_script(&path, text).expect("probe exact record")
        };
        let publish = |text: &str, bytes: &[u8]| {
            let digest = sha256_hex(bytes);
            publish_build_script_module(
                store.path(), &sha256_hex(text.as_bytes()), text, bytes, &digest, PublishedSafety::NativeFfi,
            ).expect("publish");
            digest
        };
        let old_sha = publish(&old, b"old-script-bin");
        assert_eq!(probe(&new), None);
        let new_sha = publish(&new, b"new-script-bin");
        assert_eq!(probe(&old), Some(old_sha));
        assert_eq!(probe(&new), Some(new_sha));
    }

    /// Causal unit test (Rule 23, Rule 25, Rule 100): verifies that parallel `assemble_native_rows`
    /// over `Cx::scope` workers produces bit-for-bit identical materialized code records, datums,
    /// TLS flags, and deterministic first-error ordering compared to serial (`workers = 1`),
    /// distributes work across multiple workers, and deduplicates repeated `(ItemKey, site)`
    /// position lookups through the L1 + sharded L2 position cache.
    #[test]
    fn parallel_native_assemble_matches_serial_distributes_work_and_caches_positions() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_code::record::{
            PositionField, PositionPart, PositionRow, Symbol as CodeSymbol,
        };
        use blaze_ladder::body_ids::RowKind;
        use blaze_tier::record::read as read_record;
        use super::{
            NativeAssembleInput, NativeAssembly, NativeAssembledRecord, NativePosSource,
            PosCacheRouting, SharedNativePosCache, assemble_native_rows,
            native_assemble_dispatch_order, scatter_native_assembled_parts,
        };

        struct SyntheticPosSource {
            workers_opened: AtomicUsize,
            resolve_calls: AtomicUsize,
            fail_item: Option<ItemKey>,
        }

        impl NativePosSource for SyntheticPosSource {
            type Worker<'w>
                = usize
            where
                Self: 'w;

            fn open_worker<'w>(&'w self, _frame: &'w Frame) -> Self::Worker<'w> {
                self.workers_opened.fetch_add(1, Ordering::AcqRel)
            }

            fn resolve_position<'w>(
                &'w self,
                _worker: &mut Self::Worker<'w>,
                item: ItemKey,
                site: u32,
                _encloser: Option<ItemKey>,
                _row_alloc: Alloc<'_>,
            ) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                self.resolve_calls.fetch_add(1, Ordering::Relaxed);
                if self.fail_item == Some(item) {
                    return Err(blaze_ladder::seam::PositionGap::NoItem);
                }
                let line = u32::try_from((item.0 & 0xfff).saturating_add(1)).unwrap_or(1);
                let col = site.saturating_add(1);
                Ok((line, col))
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        let make_pos_entry = |item: ItemKey, site: u32| -> AVec<'_, u8> {
            let mut rec = Emitted::new_in(alloc);
            for inst in [0xD503_201Fu32, 0xD503_201F, 0xD503_201F, 0xD65F_03C0] {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            rec.relro.extend_from_slice(&[0u8; 8]);
            rec.position_slots.push(PositionRow {
                part: PositionPart::Relro,
                at: 0,
                field: PositionField::Line,
                item: item.0,
                site,
            });
            rec.position_slots.push(PositionRow {
                part: PositionPart::Relro,
                at: 4,
                field: PositionField::Col,
                item: item.0,
                site,
            });
            let sealed = seal(rec).expect("seal position-bearing record");
            let mut rec_bytes = OwnVec::new_in(alloc);
            encode_record(&sealed, &mut rec_bytes);
            wrap_as_code_entry(rec_bytes.as_slice(), alloc)
        };

        let make_plain_entry = || wrap_as_code_entry(make_plain_code_record(alloc).as_slice(), alloc);
        let make_static_entry = |byte| static_entry(byte, None, alloc);

        let row_count = 256usize;
        let unique_keys = 32usize;
        let mut backing: OwnVec<AVec<'_, u8>, Alloc<'_>> =
            OwnVec::with_capacity_in(row_count, alloc);
        let mut metas: OwnVec<(CodeSymbol, ItemKey, RowKind, bool), Alloc<'_>> =
            OwnVec::with_capacity_in(row_count, alloc);

        for row in 0..row_count {
            let row_u64 = u64::try_from(row).expect("row fits u64");
            let mut sym_bytes = [0u8; 32];
            sym_bytes[..8].copy_from_slice(&row_u64.to_be_bytes());
            let sym = CodeSymbol(sym_bytes);
            let crate_idx = u64::try_from(row % 4).expect("crate idx fits u64");
            let local_id = u64::try_from((row % unique_keys) + 1).expect("local id fits u64");
            let mut key_bytes = [0u8; 16];
            key_bytes[..8].copy_from_slice(&crate_idx.to_be_bytes());
            key_bytes[8..].copy_from_slice(&local_id.to_be_bytes());
            let item = ItemKey(u128::from_be_bytes(key_bytes));

            if row % 32 == 30 {
                backing.push(make_static_entry(u8::try_from(row & 0xff).unwrap_or(0)));
                metas.push((sym, item, RowKind::Static, false));
            } else if row % 32 == 31 {
                backing.push(make_static_entry(u8::try_from(row & 0xff).unwrap_or(0)));
                metas.push((sym, item, RowKind::ThreadLocal, false));
            } else if row % 8 == 7 {
                backing.push(make_plain_entry());
                metas.push((sym, item, RowKind::Instance, false));
            } else {
                let site = u32::try_from((row % unique_keys) * 3 + 5).expect("site fits u32");
                backing.push(make_pos_entry(item, site));
                metas.push((sym, item, RowKind::Instance, true));
            }
        }

        let mut inputs: OwnVec<NativeAssembleInput<'_, '_>, Alloc<'_>> =
            OwnVec::with_capacity_in(row_count, alloc);
        for row in 0..row_count {
            let (symbol, tabled, kind, has_positions) = metas[row];
            inputs.push(NativeAssembleInput {
                symbol,
                tabled,
                encloser: if has_positions { Some(tabled) } else { None },
                kind,
                untrusted_owner: None,
                payload: backing[row].as_slice(),
                has_positions,
            });
        }

        let tls_getter = blaze_ladder::symbols::tls_getter_symbol();
        let tls_desc = blaze_ladder::symbols::tls_desc_symbol();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("simulated cx");
        let workers_1 = core::num::NonZeroU32::new(1).expect("1 worker");

        let run_interleaved_4 = |src: &SyntheticPosSource| {
            let dispatch = native_assemble_dispatch_order(inputs.as_slice(), shared);
            let shared_pos = SharedNativePosCache::new_in(shared);
            let assembly = NativeAssembly {
                inputs: inputs.as_slice(),
                module_name: "pm_test",
                tls_getter_sym: tls_getter,
                tls_desc_sym: tls_desc,
                pos_source: src,
                pos_routing: PosCacheRouting::LOCAL_ONLY,
                shared,
                has_positions: true,
                parallel: Some((dispatch.as_slice(), &shared_pos)),
                next: bstd::sync::CachePadded::new(AtomicUsize::new(0)),
            };
            let worker_frames: [Frame; 4] = core::array::from_fn(|_| {
                Frame::with_reserve(4 << 20, Tag::Other).expect("worker frame")
            });
            let mut row_frames: [Frame; 4] = core::array::from_fn(|_| {
                Frame::with_reserve(4 << 20, Tag::Other).expect("row frame")
            });
            let mut worker_states: [Option<usize>; 4] = [None, None, None, None];
            let mut local_caches: [blaze_hash::Map<
                (ItemKey, u32),
                (u32, u32),
                blaze_hash::FixedState,
                blaze_own::SharedAlloc<'static>,
            >; 4] = core::array::from_fn(|_| {
                blaze_hash::Map::new(blaze_hash::MapOpts {
                    hasher: blaze_hash::FixedState,
                    alloc: shared,
                    capacity: None,
                })
            });
            let mut locals: [OwnVec<
                (usize, Result<super::NativeAssembledRow<'_>, super::SelfCompileError>),
                blaze_own::SharedAlloc<'static>,
            >; 4] = core::array::from_fn(|_| OwnVec::new_in(shared));

            loop {
                let mut progressed = false;
                for w in 0..4usize {
                    let stepped = assembly.step_chunk(
                        Some(&worker_frames[w]),
                        &mut worker_states[w],
                        Some(&mut row_frames[w]),
                        &mut local_caches[w],
                        |idx, row| locals[w].push((idx, row)),
                    );
                    if stepped {
                        progressed = true;
                    }
                }
                if !progressed {
                    break;
                }
            }
            let mut parts = OwnVec::with_capacity_in(4, shared);
            for part in locals {
                parts.push(part);
            }
            scatter_native_assembled_parts(row_count, parts, shared)
                .expect("scatter assembled parts succeeds")
        };

        let serial_src = SyntheticPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
            fail_item: None,
        };
        let par_src = SyntheticPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
            fail_item: None,
        };

        let serial_rows = assemble_native_rows(
            &cx,
            workers_1,
            inputs.as_slice(),
            "pm_test",
            tls_getter,
            tls_desc,
            &serial_src,
            PosCacheRouting::LOCAL_ONLY,
            shared,
        )
        .expect("serial native assemble succeeds");
        let par_rows = run_interleaved_4(&par_src);

        bstd::test::assert_eq!(serial_rows.len(), row_count);
        bstd::test::assert_eq!(par_rows.len(), row_count);

        // Causal check 1: serial opened 1 worker; 4-worker chunk stealing distributed work across
        // all 4 independent workers.
        bstd::test::assert_eq!(serial_src.workers_opened.load(Ordering::Acquire), 1);
        bstd::test::assert_eq!(par_src.workers_opened.load(Ordering::Acquire), 4);

        // Causal check 2: L1 + 16-way sharded L2 cache deduplicated position lookups so every
        // unique `(ItemKey, site)` pair was resolved at most once across all 4 workers.
        let total_pos_rows = inputs.iter().filter(|i| i.has_positions).count();
        let serial_calls = serial_src.resolve_calls.load(Ordering::Acquire);
        let par_calls = par_src.resolve_calls.load(Ordering::Acquire);
        assert!(
            serial_calls <= unique_keys,
            "serial L1 pos_cache must resolve at most {unique_keys} unique keys, got {serial_calls}"
        );
        assert!(
            par_calls <= unique_keys && par_calls < total_pos_rows,
            "4-worker L1+L2 pos_cache must resolve at most {unique_keys} unique keys (< {total_pos_rows} pos rows), got {par_calls}"
        );

        // Determinism check: every row matches bit-for-bit in exact ascending 0..N order.
        for idx in 0..row_count {
            let s_row = serial_rows[idx].as_ref().expect("serial row ok");
            let p_row = par_rows[idx].as_ref().expect("par row ok");
            bstd::test::assert_eq!(p_row.touches_tls, s_row.touches_tls);
            bstd::test::assert_eq!(p_row.datums.len(), s_row.datums.len());
            for (sd, pd) in s_row.datums.iter().zip(p_row.datums.iter()) {
                bstd::test::assert_eq!(pd.target, sd.target);
                bstd::test::assert_eq!(pd.bytes, sd.bytes);
                bstd::test::assert_eq!(pd.align, sd.align);
                bstd::test::assert_eq!(pd.place, sd.place);
            }
            match (&s_row.func, &p_row.func) {
                (None, None) => {}
                (Some((ss, sr)), Some((ps, pr))) => {
                    bstd::test::assert_eq!(*ps, *ss);
                    match (sr, pr) {
                        (
                            NativeAssembledRecord::Borrowed(sv),
                            NativeAssembledRecord::Borrowed(pv),
                        ) => {
                            bstd::test::assert_eq!(pv.code(), sv.code());
                            bstd::test::assert_eq!(pv.relro(), sv.relro());
                            bstd::test::assert_eq!(pv.position_slots(), 0);
                        }
                        (
                            NativeAssembledRecord::Materialized(sb),
                            NativeAssembledRecord::Materialized(pb),
                        ) => {
                            bstd::test::assert_eq!(pb.as_slice(), sb.as_slice());
                            let pv = read_record(pb.as_slice()).expect("read materialized");
                            bstd::test::assert_eq!(pv.position_slots(), 0);
                        }
                        _ => panic!("row {idx}: serial/parallel record representation diverged"),
                    }
                }
                _ => panic!("row {idx}: serial/parallel function presence diverged"),
            }
        }

        // Deterministic first-error ordering check: failing on a position key shared across
        // multiple rows must surface the exact same first failing row index in serial & parallel.
        let fail_key = metas[5].1;
        let err_src_1 = SyntheticPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
            fail_item: Some(fail_key),
        };
        let err_src_4 = SyntheticPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
            fail_item: Some(fail_key),
        };
        let err_rows_1 = assemble_native_rows(
            &cx,
            workers_1,
            inputs.as_slice(),
            "pm_test",
            tls_getter,
            tls_desc,
            &err_src_1,
            PosCacheRouting::LOCAL_ONLY,
            shared,
        )
        .expect("returns per-row results");
        let err_rows_4 = run_interleaved_4(&err_src_4);
        let first_err_1 = err_rows_1.iter().position(Result::is_err);
        let first_err_4 = err_rows_4.iter().position(Result::is_err);
        bstd::test::assert_eq!(first_err_1, Some(5));
        bstd::test::assert_eq!(first_err_4, first_err_1);
    }

    #[test]
    fn with_item_frame_and_worker_batch_keep_peak_usage_bounded_across_iterations() {
        use super::{
            NATIVE_ASSEMBLE_ROW_KEEP, NATIVE_ASSEMBLE_WORKER_KEEP, with_item_frame,
            with_worker_frame_batch,
        };

        const ITEMS: usize = 32;
        const WORDS_PER_ITEM: usize = 32 * 1024; // 256 KiB steady item
        const BYTES_PER_ITEM: usize = WORDS_PER_ITEM * core::mem::size_of::<u64>();
        // Spike > NATIVE_ASSEMBLE_ROW_KEEP (2 MiB) so trim() itself is exercised, not just reset().
        const ROW_SPIKE_WORDS: usize = 384 * 1024; // 3 MiB
        // Spike > NATIVE_ASSEMBLE_WORKER_KEEP (8 MiB) so worker trim() is exercised too.
        const WORKER_SPIKE_WORDS: usize = 1280 * 1024; // 10 MiB

        let mut row_frame = Frame::with_reserve(32 << 20, Tag::Other).expect("row frame");
        let mut peak_steady_used = 0usize;
        let mut saw_row_spike_ok = false;
        let mut saw_row_spike_err = false;
        for idx in 0..ITEMS {
            // Exercise >KEEP trim on both Ok (idx % 8 == 0) and Err (idx % 8 == 1) exit paths.
            let is_spike = idx % 8 <= 1;
            let words = if is_spike { ROW_SPIKE_WORDS } else { WORDS_PER_ITEM };
            let res: Result<(usize, usize), (usize, usize)> = with_item_frame(&mut row_frame, |rf| {
                let buf = rf.alloc_slice_fill_with(words, |j| (idx + j) as u64);
                let stats = (rf.used(), rf.committed());
                if idx % 2 == 1 {
                    // Simulate early `?` / error return — guard must still reset & trim.
                    return Err(stats);
                }
                Ok((buf.len() + stats.0, stats.1))
            });
            let is_err = res.is_err();
            let (observed_used, observed_committed) = match res {
                Ok((v, committed)) => (v - words, committed),
                Err((v, committed)) => (v, committed),
            };
            assert!(
                observed_used >= words * core::mem::size_of::<u64>(),
                "iteration {idx} must allocate in row_frame"
            );
            if is_spike {
                assert!(
                    observed_committed > NATIVE_ASSEMBLE_ROW_KEEP,
                    "spike iteration must exceed NATIVE_ASSEMBLE_ROW_KEEP ({observed_committed})"
                );
                if is_err {
                    saw_row_spike_err = true;
                } else {
                    saw_row_spike_ok = true;
                }
            } else {
                peak_steady_used = peak_steady_used.max(observed_used);
            }
            bstd::test::assert_eq!(
                row_frame.used(),
                0,
                "with_item_frame must reset frame to 0 after each iteration"
            );
            assert!(
                row_frame.committed() <= NATIVE_ASSEMBLE_ROW_KEEP,
                "with_item_frame must trim committed bytes <= NATIVE_ASSEMBLE_ROW_KEEP (got {})",
                row_frame.committed()
            );
        }
        assert!(
            saw_row_spike_ok && saw_row_spike_err,
            "test must exercise row trim() above NATIVE_ASSEMBLE_ROW_KEEP on both Ok and Err exits"
        );
        assert!(
            peak_steady_used < BYTES_PER_ITEM * 2,
            "steady peak per-item usage ({peak_steady_used}) must stay bounded by ~1 item, never O(N={ITEMS})"
        );

        // Worker batch guard must also reset + trim cleanly on both normal exit and early Err return.
        let mut worker_frame = Some(Frame::with_reserve(32 << 20, Tag::Other).expect("worker frame"));
        let mut saw_worker_spike_ok = false;
        let mut saw_worker_spike_err = false;
        let mut worker_steady_peak = 0usize;
        for batch in 0..8usize {
            // Exercise >KEEP trim on both Err (batch % 4 == 0) and Ok (batch % 4 == 1) exit paths.
            let is_spike = batch % 4 <= 1;
            let words = if is_spike { WORKER_SPIKE_WORDS } else { WORDS_PER_ITEM };
            let res: Result<(), ()> = with_worker_frame_batch(worker_frame.as_mut(), |wf| {
                let wf = wf.expect("worker frame present");
                let _ = wf.alloc_slice_fill_with(words, |j| (batch + j) as u64);
                if is_spike {
                    assert!(
                        wf.committed() > NATIVE_ASSEMBLE_WORKER_KEEP,
                        "worker spike batch must exceed NATIVE_ASSEMBLE_WORKER_KEEP"
                    );
                } else {
                    worker_steady_peak = worker_steady_peak.max(wf.used());
                }
                if batch % 2 == 0 {
                    return Err(());
                }
                Ok(())
            });
            bstd::test::assert_eq!(res.is_err(), batch % 2 == 0);
            if is_spike {
                if res.is_err() {
                    saw_worker_spike_err = true;
                } else {
                    saw_worker_spike_ok = true;
                }
            }
            let wf = worker_frame.as_ref().expect("worker frame");
            bstd::test::assert_eq!(
                wf.used(),
                0,
                "with_worker_frame_batch must reset frame to 0 after each batch"
            );
            assert!(
                wf.committed() <= NATIVE_ASSEMBLE_WORKER_KEEP,
                "with_worker_frame_batch must trim committed bytes <= NATIVE_ASSEMBLE_WORKER_KEEP (got {})",
                wf.committed()
            );
        }
        assert!(
            saw_worker_spike_ok && saw_worker_spike_err,
            "test must exercise worker frame trim() above NATIVE_ASSEMBLE_WORKER_KEEP on both Ok and Err exits"
        );
        assert!(
            worker_steady_peak < BYTES_PER_ITEM * 2,
            "worker steady batch peak usage ({worker_steady_peak}) must stay bounded across batches"
        );
    }

    /// Regression for the 41-crate Linux Top-1,000 proc-macro cluster (`futures-macro`,
    /// `tracing-attributes`, `displaydoc`, `prost-derive`, `const-random-macro`):
    /// `is_deferred_linux_sysroot_error` triggers wave-scoped lazy Linux native runner setup ONLY
    /// on `Sysroot::LinuxHost` hosts when `scripts.rs` deferred `env.linux_sysroot = Ok(None)`
    /// because zero top-level target `Script` tasks were planned. Real host-environment errors
    /// (broken Nix flags, missing `blaze-fact-shim`, offline clang shelf, macOS SDK) are NEVER
    /// swallowed (Rule 3).
    #[test]
    fn deferred_linux_sysroot_detection_is_strict_and_never_swallows_other_errors() {
        use super::is_deferred_linux_sysroot_error;
        use crate::scripts::{ProbeErrorKind, ProbeSetupError};

        let shared = blaze_own::testing::heap().shared();
        let deferred = ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "the native runner's setting (D112): Linux host sysroot was not resolved for this command (no native build script planned)",
            shared,
        );
        assert!(is_deferred_linux_sysroot_error("aarch64-unknown-linux-gnu", &deferred));
        assert!(is_deferred_linux_sysroot_error("x86_64-unknown-linux-gnu", &deferred));
        assert!(
            !is_deferred_linux_sysroot_error("aarch64-apple-darwin", &deferred),
            "macOS host must never take the deferred Linux sysroot path"
        );

        let wrong_kind = ProbeSetupError::from_str(
            ProbeErrorKind::CProbesOpen,
            "Linux host sysroot was not resolved for this command",
            shared,
        );
        assert!(!is_deferred_linux_sysroot_error("aarch64-unknown-linux-gnu", &wrong_kind));

        let real_nix_err = ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "broken nix-support/libc-cflags",
            shared,
        );
        assert!(!is_deferred_linux_sysroot_error("aarch64-unknown-linux-gnu", &real_nix_err));

        let missing_shim = ProbeSetupError::from_str(
            ProbeErrorKind::NativeRunOpen,
            "the native runner's fact shim (D112, N7): blaze-fact-shim not found",
            shared,
        );
        assert!(!is_deferred_linux_sysroot_error("aarch64-unknown-linux-gnu", &missing_shim));
    }

    /// A timeout is transient, so it must never become a cached refusal (#3379).
    #[test]
    fn compile_gate_timeout_is_a_hole_even_with_spare_workers() {
        use super::CompileGate;
        use core::time::Duration;

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(3379, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let live_cx = io.cx(bstd::test::BUDGET, 1 << 20).expect("live cx");
        let expired_cx = io.cx(Duration::ZERO, 1 << 20).expect("expired cx");

        let gate = CompileGate::new_in(shared);
        let _leader = gate
            .acquire_capped(&live_cx, &clock, 4, Some(1))
            .expect("leader acquires compile gate");
        let err = match gate.acquire_capped(&expired_cx, &clock, 4, None) {
            Ok(_) => panic!("second waiter must not acquire gate while warmup leader holds it"),
            Err(err) => err,
        };
        assert!(err.is_timed_out(), "CompileGate timeout must be SelfCompileError::TimedOut, got {err:?}");
        assert!(err.is_hole(), "CompileGate timeout must be a hole (never cached), got {err:?}");
        assert!(gate.state.lock().waiters.is_empty());
    }

    /// End-to-end causal test for wave-scoped on-demand Linux host native runner resolution
    /// (`NativeWaveCache::linux_native_run`) when FHS `/usr/include/features.h` is present:
    /// - Missing `exe_dir` refuses cleanly with `HostToolUnavailable` (Rule 75: no ambient fallback).
    /// - Valid store clang shelf + `blaze-fact-shim` resolves `DepLinuxNativeRun` once per wave,
    ///   coalesces repeated callers onto the identical `OwnArc`, and passes live revalidation.
    #[test]
    fn wave_linux_native_run_opens_and_coalesces_once_when_fhs_sysroot_present() {
        use super::{NativeHostEnv, NativeWaveCache, OwnArc, Path, SelfCompileError};

        if !Path::new("/usr/include/features.h").is_file() {
            return;
        }
        let host = crate::graph::TRIPLE;
        if blaze_proc_macro::native_setting::host_sysroot(host)
            != Ok(blaze_build_script::toolchain::Sysroot::LinuxHost)
        {
            return;
        }
        let heap = blaze_own::testing::heap();
        let base = blaze_core::temp::TempDir::for_test("blaze-wave-linux-run-");
        let tmp = base.path();
        let tmp_str = tmp.to_str().expect("utf8 tmp");
        let Ok(paths) = blaze_proc_macro::clang_shelf::resolve_shelf_paths(tmp_str, host) else {
            return;
        };
        let io = bstd::test::native(tmp).expect("native io");
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("native cx");
        let root_dir = io.fs().expect("fs").root();
        let ensure_dir = |rel: &str| {
            let mut prefix = blaze_own::String::new_in(heap.alloc());
            for seg in rel.split('/') {
                if seg.is_empty() {
                    continue;
                }
                if !prefix.is_empty() {
                    prefix.push('/');
                }
                prefix.push_str(seg);
                let p = bstd::path::Path::new(prefix.as_str()).expect("valid relative dir path");
                match root_dir.make_dir(&cx, &p, bstd::fs::Durable::No) {
                    Ok(_) => {}
                    Err(err) if err.kind == bstd::fs::FsKind::Exists => {}
                    Err(err) => panic!("create dir `{}`: {err}", prefix.as_str()),
                }
            }
        };
        let write_stub = |rel: &str| {
            if let Some((parent, _)) = rel.rsplit_once('/') {
                ensure_dir(parent);
            }
            let p = bstd::path::Path::new(rel).expect("valid relative file path");
            root_dir
                .publish_unsynced(
                    &cx,
                    &p,
                    bstd::fs::Content::bytes(b"#!/bin/sh\n"),
                    bstd::fs::Unsynced::No,
                )
                .expect("write stub file");
        };

        let store = tmp.join("store");
        let shelf_prefix = blaze_text::text_in(heap.alloc(), |out| {
            use blaze_text::Writes as _;
            out.str("store/toolchain/clang/").str(paths.digest.as_str())
        });
        for member in blaze_build_script::toolchain::shelf_members_for(
            blaze_build_script::toolchain::Sysroot::LinuxHost,
        ) {
            let rel = blaze_text::text_in(heap.alloc(), |out| {
                use blaze_text::Writes as _;
                out.str(shelf_prefix.as_str()).str("/").str(member)
            });
            write_stub(rel.as_str());
        }
        let bin_dir = tmp.join("bin");
        let shim_rel = blaze_text::text_in(heap.alloc(), |out| {
            use blaze_text::Writes as _;
            out.str("bin/").str(blaze_build_script::fact_shim::SHIM_NAME)
        });
        write_stub(shim_rel.as_str());

        let fs_root =
            blaze_proc_macro::record::open_fs_root_from_io(&cx, &io, tmp_str).expect("fs root");

        // (1) Missing exe_dir must fail explicitly as HostToolUnavailable (zero ambient current_exe).
        let wave_no_exe = NativeWaveCache::new_in(heap.shared());
        let err = match wave_no_exe.linux_native_run_for_script(
            &cx,
            &store,
            host,
            2,
            blaze_own::Share::share(&fs_root),
            NativeHostEnv::default(),
            heap,
            false,
        ) {
            Ok(_) => panic!("missing exe_dir must fail"),
            Err(err) => err,
        };
        assert!(
            matches!(err, SelfCompileError::HostToolUnavailable(_)),
            "missing exe_dir must be HostToolUnavailable, got {err:?}"
        );

        // (2) Valid offline shelf + exe_dir opens DepLinuxNativeRun once and coalesces repeat calls.
        let wave = NativeWaveCache::new_in(heap.shared());
        let env = NativeHostEnv {
            exe_dir: Ok(bin_dir.to_str().expect("utf8 bin dir")),
            shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
            cert_file: None,
            cert_dir: None,
            linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
        };
        let run1 = wave
            .linux_native_run_for_script(&cx, &store, host, 2, blaze_own::Share::share(&fs_root), env, heap, false)
            .expect("first wave linux_native_run succeeds");
        let run2 = wave
            .linux_native_run_for_script(&cx, &store, host, 2, fs_root, env, heap, false)
            .expect("second wave linux_native_run coalesces");
        assert!(
            OwnArc::ptr_eq(&run1, &run2),
            "NativeWaveCache::linux_native_run must coalesce concurrent/repeat callers onto one instance"
        );
        bstd::test::assert_eq!(
            run1.setting().sysroot,
            blaze_build_script::toolchain::Sysroot::LinuxHost
        );
        assert!(!run1.setting().sdk_version.is_empty());
        wave.verify_linux_native_run_unchanged(host, heap.alloc())
            .expect("unchanged Linux host sysroot passes live revalidation");

        drop(run2);
        drop(run1);
        drop(wave);
        drop(wave_no_exe);
    }

    #[test]
    fn shareable_deps_classification_and_canonical_pack_prefix() {
        use blaze_manifest::lock::Lock;
        use std::collections::HashMap;

        let heap = blaze_own::testing::heap();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();
        let alloc = erased.handle();
        let edition = edition::PackageEdition::of_manifest("2021").expect("2021 edition");
        let lock_text = b"version = 3\n\
\n\
[[package]]\n\
name = \"serde_derive\"\n\
version = \"1.0.219\"\n\
source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
checksum = \"0000000000000000000000000000000000000000000000000000000000000001\"\n\
\n\
[[package]]\n\
name = \"syn\"\n\
version = \"2.0.100\"\n\
source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
checksum = \"0000000000000000000000000000000000000000000000000000000000000002\"\n\
\n\
[[package]]\n\
name = \"proc-macro2\"\n\
version = \"1.0.94\"\n\
source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
checksum = \"0000000000000000000000000000000000000000000000000000000000000003\"\n\
\n\
[[package]]\n\
name = \"local_helper\"\n\
version = \"0.1.0\"\n\
\n\
[[package]]\n\
name = \"tainted_reg\"\n\
version = \"0.1.0\"\n\
source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
checksum = \"0000000000000000000000000000000000000000000000000000000000000005\"\n";
        let lock = Lock::read(lock_text, alloc).expect("parse Cargo.lock");
        let pkg_id = |name: &str| {
            let idx = lock
                .packages
                .iter()
                .position(|p| p.name.as_str() == name)
                .expect("package in lock");
            LockId(u32::try_from(idx).expect("small lock id"))
        };
        let mk = |name: &str, ver: &str, kind: UnitKind<'static>, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut dep_vec = OwnVec::with_capacity_in(deps.len(), alloc);
            for &(dn, du) in deps {
                dep_vec.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            Unit {
                package: pkg_id(name),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in(ver, alloc),
                kind,
                for_host: true,
                feature_side: HostFeatureSide::Host,
                edition,
                crate_name: Text::from_str_in(&name.replace('-', "_"), alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: OwnVec::new_in(alloc),
                cfg: OwnVec::new_in(alloc),
                deps: dep_vec,
                build_script: None,
                links: None,
            }
        };
        let mut units = OwnVec::with_capacity_in(5, alloc);
        units.push(mk("serde_derive", "1.0.219", UnitKind::ProcMacro, &[("syn", 1), ("local_helper", 3), ("tainted_reg", 4)]));
        units.push(mk("syn", "2.0.100", UnitKind::Lib, &[("proc_macro2", 2)]));
        units.push(mk("proc-macro2", "1.0.94", UnitKind::Lib, &[]));
        units.push(mk("local_helper", "0.1.0", UnitKind::Lib, &[("proc_macro2", 2)]));
        units.push(mk("tainted_reg", "0.1.0", UnitKind::Lib, &[("local_helper", 3)]));
        let graph = UnitGraph {
            units,
            resolver: blaze_unit_graph::Resolver::V2,
            meta: OwnVec::new_in(alloc),
            left_out: OwnVec::new_in(alloc),
        };
        let members = [(pkg_id("local_helper"), "crates/local_helper", blaze_world::PathKind::Member)];
        let order_a = [UnitId(0), UnitId(1), UnitId(2), UnitId(3), UnitId(4)];
        let map_a = with alloc = alloc {
            let mut m = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            for (pos, &uid) in order_a.iter().enumerate() {
                m.0.insert(uid, pos);
            }
            m
        };
        let mut dep_scripts_a = HashMap::new();
        dep_scripts_a.insert(UnitId(2), b"cfg=wrap_proc_macro".as_slice());
        let (keys_a, shareable_a) = super::compute_native_unit_keys(
            &super::NativeUnitKeyInputs {
                host_triple: crate::graph::TRIPLE,
                tc_id: blaze_toolchain::PINNED,
                tc_cfg: &[],
                graph: &graph,
                lock: &lock,
                members: &members,
                unit_order: &order_a,
                unit_to_pos: &map_a.0,
                dep_script_bytes: &dep_scripts_a,
            },
            alloc,
        ).expect("compute native unit keys");
        assert!(!shareable_a[0], "root proc-macro must NEVER be shareable");
        assert!(shareable_a[1], "immutable crates.io lib `syn` must be shareable");
        assert!(shareable_a[2], "immutable crates.io lib `proc-macro2` must be shareable");
        assert!(!shareable_a[3], "workspace member `local_helper` must NEVER be shareable");
        assert!(!shareable_a[4], "registry dep depending on a member must NEVER be shareable");

        // Different DFS order (`syn` at pos 3 instead of pos 1) must yield IDENTICAL key & `/pack/` prefix.
        let order_b = [UnitId(0), UnitId(4), UnitId(3), UnitId(1), UnitId(2)];
        let map_b = with alloc = alloc {
            let mut m = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
            for (pos, &uid) in order_b.iter().enumerate() {
                m.0.insert(uid, pos);
            }
            m
        };
        let (keys_b, _) = super::compute_native_unit_keys(
            &super::NativeUnitKeyInputs {
                host_triple: crate::graph::TRIPLE,
                tc_id: blaze_toolchain::PINNED,
                tc_cfg: &[],
                graph: &graph,
                lock: &lock,
                members: &members,
                unit_order: &order_b,
                unit_to_pos: &map_b.0,
                dep_script_bytes: &dep_scripts_a,
            },
            alloc,
        ).expect("compute native unit keys");
        assert_eq!(keys_a[1], keys_b[3], "`syn` CrateItemKey must be invariant to DFS order");
        assert_eq!(
            super::canonical_pack_prefix(keys_a[1], bump),
            super::canonical_pack_prefix(keys_b[3], bump),
            "`/pack/<key>/` prefix must be invariant to DFS order"
        );

        // Moving `proc-macro2` dep build-script outputs must invalidate BOTH `proc-macro2` and `syn`.
        let mut dep_scripts_b = HashMap::new();
        dep_scripts_b.insert(UnitId(2), b"cfg=fallback".as_slice());
        let (keys_c, _) = super::compute_native_unit_keys(
            &super::NativeUnitKeyInputs {
                host_triple: crate::graph::TRIPLE,
                tc_id: blaze_toolchain::PINNED,
                tc_cfg: &[],
                graph: &graph,
                lock: &lock,
                members: &members,
                unit_order: &order_a,
                unit_to_pos: &map_a.0,
                dep_script_bytes: &dep_scripts_b,
            },
            alloc,
        ).expect("compute native unit keys");
        assert_ne!(keys_a[2], keys_c[2], "changing proc-macro2 build.rs output must move its key");
        assert_ne!(keys_a[1], keys_c[1], "changing proc-macro2 build.rs output must transitively move syn's key");
        let _ = heap;
    }

    #[test]
    fn shareable_dep_code_records_and_wave_dep_scopes_reuse_across_proc_macros() {
        use blaze_own::{Arc as OwnArc, SharedAlloc};

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let wave = NativeWaveCache::new_in(shared);
        let producers = crate::producers::table(b"test-shareable-dep-reuse");
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let builder = Builder {
            isa: Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
            tier: TierName::Fast,
            settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Unwind),
            toolchain: blaze_toolchain::PINNED,
            producer: producers.get::<blaze_ids::producer::CodeBuilder>(),
            edition,
        };
        let pm_a = CrateItemKey(ContentId([0x11; 32]));
        let pm_b = CrateItemKey(ContentId([0x22; 32]));
        let syn_crate = CrateItemKey(ContentId([0x55; 32]));
        let std_crate = CrateItemKey(ContentId([0x99; 32]));
        let syn_item = item_in_crate(syn_crate, 7);
        let pm_a_item = item_in_crate(pm_a, 1);

        let part = CompileMode::ProcMacro;
        let quote_crate = CrateItemKey(ContentId([0x44; 32]));
        let other_crate = CrateItemKey(ContentId([0x66; 32]));
        let quote_item = item_in_crate(quote_crate, 3);
        let other_item = item_in_crate(other_crate, 5);
        let std_item = item_in_crate(std_crate, 9);
        let (_, syn_name) = encode_bare_instance(syn_item, alloc).expect("syn instance");
        let (_, std_name) = encode_bare_instance(std_item, alloc).expect("std instance");
        let (_, pm_name) = encode_bare_instance(pm_a_item, alloc).expect("proc-macro instance");

        // DAG: syn (1) -> quote (2); other (3) is an incomparable sibling dep; std (4) is lang.
        let keys_a = [pm_a, syn_crate, quote_crate, other_crate, std_crate];
        let keys_b = [pm_b, syn_crate, quote_crate, other_crate, std_crate];
        let lang_crates = [4usize];
        let shareable_flags = [false, true, true, true];
        let dep_edges = [(1usize, 2usize)];

        let ids_a = NativeToolchainBodyIds::new_with_config(
            &super::NativeBodyIdsConfig {
                keys: &keys_a,
                lang_crates: &lang_crates,
                shareable_deps: &shareable_flags,
                shareable_dep_edges: &dep_edges,
                tc_id: blaze_toolchain::PINNED,
                producers: &producers,
                builder: &builder,
                mode: part,
            },
            alloc,
        );
        let ids_b = NativeToolchainBodyIds::new_with_config(
            &super::NativeBodyIdsConfig {
                keys: &keys_b,
                lang_crates: &lang_crates,
                shareable_deps: &shareable_flags,
                shareable_dep_edges: &dep_edges,
                tc_id: blaze_toolchain::PINNED,
                producers: &producers,
                builder: &builder,
                mode: part,
            },
            alloc,
        );
        assert_eq!(ids_a.class(syn_item), CodeClass::Toolchain, "shareable dep `syn` classifies as shareable");
        assert_eq!(ids_a.class(pm_a_item), CodeClass::Program, "root proc-macro stays unshared Program");
        assert_eq!(
            ids_a.body_check(syn_item).expect("syn body key").key,
            ids_b.body_check(syn_item).expect("syn body key").key,
            "identical `syn` item must produce identical BodyId across two distinct proc-macros"
        );

        let mut store_a = WaveCodeStore::new(
            &wave,
            &ids_a,
            &frame,
            alloc,
            heap.alloc(),
        );
        let store_b = WaveCodeStore::new(
            &wave,
            &ids_b,
            &frame,
            alloc,
            heap.alloc(),
        );
        let syn_rec = make_plain_code_record(alloc);
        // (1) `syn` body reading `syn` + `quote` + `std` -> uniquely dominated by `CodeShard::Dep(syn)`.
        let syn_entry = wrap_as_code_entry_with_reads(
            syn_rec.as_slice(),
            &[syn_item, quote_item, std_item],
            alloc,
        );
        assert_eq!(
            super::classify_entry_shard(syn_item, syn_name.as_slice(), syn_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Dep(syn_crate)),
            "syn reading quote+std must classify into syn's dep shard"
        );
        // (2) Generic `std` function monomorphized over `syn` (`owner = std`, reads `syn` + `std`)
        //     -> uniquely dominated by `CodeShard::Dep(syn)` (never pollutes toolchain shard!).
        let std_mono_syn_entry = wrap_as_code_entry_with_reads(
            syn_rec.as_slice(),
            &[std_item, syn_item],
            alloc,
        );
        assert_eq!(
            super::classify_entry_shard(std_item, std_name.as_slice(), std_mono_syn_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Dep(syn_crate)),
            "std monomorphization over syn must classify into syn's dep shard"
        );
        // (3) Incomparable sibling deps (`syn` + `other`) -> `CodeShard::WaveOnly`.
        let sibling_entry = wrap_as_code_entry_with_reads(
            syn_rec.as_slice(),
            &[syn_item, other_item],
            alloc,
        );
        assert_eq!(
            super::classify_entry_shard(std_item, std_name.as_slice(), sibling_entry.as_slice(), &ids_a),
            Some(super::CodeShard::WaveOnly),
            "incomparable sibling deps must stay WaveOnly"
        );
        // (4) Pure `std` entry -> `CodeShard::Toolchain`.
        let std_entry = wrap_as_code_entry_with_reads(syn_rec.as_slice(), &[std_item], alloc);
        assert_eq!(
            super::classify_entry_shard(std_item, std_name.as_slice(), std_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Toolchain),
            "pure std entry must classify into Toolchain shard"
        );

        let syn_content_key = blaze_ladder::code_records::content_key(syn_entry.as_slice());
        let syn_ptr_key = CodeKey(ContentId([0x78; 32]));
        let mono_content_key = blaze_ladder::code_records::content_key(std_mono_syn_entry.as_slice());
        let mono_ptr_key = CodeKey(ContentId([0x7a; 32]));
        store_a.set_next_put_owner(syn_item, syn_name.as_slice(), None);
        store_a
            .put(CodeClass::Toolchain, syn_content_key, syn_entry.as_slice())
            .expect("put shareable syn entry");
        store_a
            .point(CodeClass::Toolchain, syn_ptr_key, syn_content_key)
            .expect("point shareable syn entry");
        store_a.set_next_put_owner(std_item, std_name.as_slice(), None);
        store_a
            .put(CodeClass::Toolchain, mono_content_key, std_mono_syn_entry.as_slice())
            .expect("put std-over-syn entry");
        store_a
            .point(CodeClass::Toolchain, mono_ptr_key, mono_content_key)
            .expect("point std-over-syn entry");

        // In-wave Rule-23 hit assertion: second proc-macro hits directly in SharedNativeCodeCache.
        let hits_before = wave.shared_code_for(part).hit_count();
        assert!(
            store_b.get(syn_content_key).expect("cross-proc-macro syn get").is_some(),
            "second proc-macro must hit `syn` CodeRecord directly in SharedNativeCodeCache"
        );
        assert!(
            wave.shared_code_for(part).hit_count() > hits_before,
            "Rule 23: cross-proc-macro get must increment SharedNativeCodeCache hit counter"
        );

        // Cross-command disk persistence: dep entries do NOT pollute the toolchain shard,
        // and DO persist cleanly in `<store>/native-code-v2/deps/<key>.bin` for fresh commands!
        let tmp_dir = blaze_core::temp::TempDir::for_test("blaze-native-dep-shards-");
        let tc_path = super::native_code_cache_path(
            tmp_dir.path(),
            &ids_a.producers_digest,
            &keys_a,
            &lang_crates,
        );
        let syn_dep_path = super::native_dep_code_cache_path(
            tmp_dir.path(),
            &ids_a.producers_digest,
            part,
            &keys_a,
            &lang_crates,
            syn_crate,
        );
        wave.toolchain
            .save_shard_to_disk_if_dirty(super::CodeShard::Toolchain, &tc_path).expect("save shard");
        assert!(
            !tc_path.exists(),
            "third-party dep entries must NOT pollute the strict toolchain shard"
        );
        wave.shared_code_for(part)
            .save_shard_to_disk_if_dirty(super::CodeShard::Dep(syn_crate), &syn_dep_path).expect("save shard");
        assert!(
            syn_dep_path.is_file(),
            "shareable dep `syn` must persist to its own per-dep shard under native-code-v2/deps/"
        );
        assert_eq!(wave.shared_code_for(part).disk_saved_shard_count(), 1);

        // Simulate a second, completely fresh `blaze` command (`wave2`) compiling `pm_b`:
        let wave2 = NativeWaveCache::new_in(shared);
        let loaded = wave2
            .shared_code_for(part)
            .load_shard_from_disk_once(super::CodeShard::Dep(syn_crate), &syn_dep_path).expect("load shard");
        assert!(loaded, "fresh command must load persisted `syn` dep shard from disk");
        assert!(
            wave2.shared_code_for(part).disk_loaded_entry_count() >= 2,
            "fresh command must load both `syn` and `std<syn>` entries from disk"
        );
        let store_cmd2 = WaveCodeStore::new(
            &wave2,
            &ids_b,
            &frame,
            alloc,
            heap.alloc(),
        );
        assert_eq!(
            store_cmd2.pointed(syn_ptr_key).expect("cmd2 syn ptr"),
            Some(syn_content_key),
            "fresh command must resolve `syn` pointer from disk shard"
        );
        assert!(
            store_cmd2.get(syn_content_key).expect("cmd2 syn entry").is_some(),
            "fresh command must hit `syn` CodeRecord from disk shard"
        );
        assert!(
            store_cmd2.get(mono_content_key).expect("cmd2 mono entry").is_some(),
            "fresh command must hit `std<syn>` CodeRecord from disk shard"
        );
        assert!(
            wave2.shared_code_for(part).hit_count() >= 2,
            "Rule 23: fresh command must record >= 2 SharedNativeCodeCache hits"
        );

        // Negative key-isolation control (Rule 21): a mutated `syn` feature/source produces a
        // different CrateItemKey and shard path, yielding 0 stale hits in a fresh command.
        let syn_mutated = CrateItemKey(ContentId([0x56; 32]));
        let syn_mutated_path = super::native_dep_code_cache_path(
            tmp_dir.path(),
            &ids_a.producers_digest,
            part,
            &keys_a,
            &lang_crates,
            syn_mutated,
        );
        assert_ne!(
            syn_dep_path, syn_mutated_path,
            "changing dep CrateItemKey must move its disk shard path"
        );
        let wave3 = NativeWaveCache::new_in(shared);
        assert!(
            !wave3
                .shared_code_for(part)
                .load_shard_from_disk_once(super::CodeShard::Dep(syn_mutated), &syn_mutated_path).expect("load shard"),
            "mutated dep shard path must miss cleanly with zero stale hits"
        );
        assert_eq!(wave3.shared_code_for(part).hit_count(), 0);

        let impure_entry = wrap_as_code_entry_with_reads(syn_rec.as_slice(), &[pm_a_item], alloc);
        let impure_key = blaze_ladder::code_records::content_key(impure_entry.as_slice());
        store_a.set_next_put_owner(pm_a_item, pm_name.as_slice(), None);
        store_a
            .put(CodeClass::Toolchain, impure_key, impure_entry.as_slice())
            .expect("local put for root-tainted entry");
        assert!(
            store_b.get(impure_key).expect("cross-proc-macro impure get").is_none(),
            "entry reading root proc-macro A must NEVER leak to proc-macro B"
        );

        // WaveDepScopeCache + disk persistence round-trip & corruption rejection for `syn`.
        let mut cached_files = OwnVec::new_in(shared);
        cached_files.push((
            blaze_own::String::from_str_in("/pack/deadbeef/src/lib.rs", shared),
            blaze_own::String::from_str_in("pub fn parse() {}", shared),
        ));
        let mut cached_exps = OwnVec::new_in(shared);
        cached_exps.push((LibKey(ContentId([0xaa; 32])), blaze_own::String::from_str_in("expanded!()", shared)));
        let mut cached_origs = OwnVec::new_in(shared);
        cached_origs.push((
            LibKey(ContentId([0xaa; 32])),
            OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"orig", shared),
        ));
        let cached = OwnArc::new_in(
            super::CachedDepScope {
                exports: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"exp", shared),
                inner: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"inn", shared),
                read: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"rd", shared),
                names: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"nm", shared),
                items: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"it", shared),
                link_table: OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(b"lt", shared),
                files: cached_files,
                expansions: cached_exps,
                origins: cached_origs,
            },
            shared,
        );
        let scope_path = super::native_dep_scope_cache_path(
            tmp_dir.path(),
            &producers,
            &[std_crate],
            syn_crate,
        );
        super::save_cached_dep_scope_to_disk(&scope_path, &cached, shared);
        assert!(scope_path.is_file(), "shareable dep scope must persist under native-code-v2/scopes/");
        let disk_loaded_scope = super::load_cached_dep_scope_from_disk(&scope_path, shared)
            .expect("disk-persisted dep scope must round-trip cleanly");
        assert_eq!(disk_loaded_scope.exports.as_ref(), b"exp");
        assert_eq!(disk_loaded_scope.names.as_ref(), b"nm");
        assert_eq!(disk_loaded_scope.files.len(), 1);
        assert_eq!(disk_loaded_scope.files[0].0.as_str(), "/pack/deadbeef/src/lib.rs");
        assert_eq!(disk_loaded_scope.expansions.len(), 1);
        assert_eq!(disk_loaded_scope.origins.len(), 1);

        // Corrupt 1 byte -> BLAKE3 trailer check must reject.
        let mut raw = std::fs::read(&scope_path).expect("read scope blob");
        raw[10] ^= 0xff;
        std::fs::write(&scope_path, &raw).expect("write corrupted scope blob");
        assert!(
            super::load_cached_dep_scope_from_disk(&scope_path, shared).is_none(),
            "corrupted dep scope shard must be rejected by BLAKE3 verification"
        );

        wave.dep_scopes().insert(syn_crate, cached);
        let got = wave.dep_scopes().get(syn_crate).expect("wave dep scope hit");
        assert_eq!(got.exports.as_ref(), b"exp");
        assert_eq!(got.names.as_ref(), b"nm");
    }

    /// Regression for Wave 24C NixOS handoff (Rule 75):
    /// `open_dep_linux_native_run` MUST honor the edge-read `NativeHostEnv.linux_sysroot_env`
    /// (`NIX_CFLAGS_COMPILE`, `NIX_LDFLAGS`, `PATH`) instead of passing `LinuxSysrootEnv::default()`
    /// so non-FHS Linux hosts (NixOS) can resolve glibc headers/libs for deferred proc-macro
    /// dependency build scripts.
    #[test]
    fn open_dep_linux_native_run_threads_edge_linux_sysroot_env() {
        struct NonFhsNixFs;
        impl crate::sdk::LinuxHostFs for NonFhsNixFs {
            fn has_file<'f>(
                &self,
                path: &str,
                _frame: &'f Frame,
            ) -> Result<bool, crate::sdk::LinuxSysrootError<'f>> {
                Ok(matches!(
                    path,
                    "/nix/store/demo-glibc-dev/include/features.h"
                        | "/nix/store/demo-glibc/lib/crt1.o"
                        | "/nix/store/demo-glibc/lib/ld-linux-aarch64.so.1"
                ))
            }
            fn readlink<'f>(
                &self,
                _path: &str,
                _frame: &'f Frame,
            ) -> Result<Option<&'f str>, crate::sdk::LinuxSysrootError<'f>> {
                Ok(None)
            }
            fn read_text<'f>(
                &self,
                _folder: &str,
                _file: &str,
                _frame: &'f Frame,
            ) -> Result<Option<&'f str>, crate::sdk::LinuxSysrootError<'f>> {
                Ok(None)
            }
        }

        let frame = Frame::with_reserve(1 << 20, Tag::Other).expect("frame");
        // Control: the old `LinuxSysrootEnv::default()` returned `Ok(None)` on non-FHS NixOS.
        assert_eq!(
            crate::sdk::resolve_linux_host_sysroot_on(
                &NonFhsNixFs,
                &crate::sdk::LinuxSysrootEnv::default(),
                &frame,
            ),
            Ok(None),
            "empty LinuxSysrootEnv::default() misses on non-FHS Linux hosts"
        );

        let host_env = super::NativeHostEnv {
            linux_sysroot_env: crate::sdk::LinuxSysrootEnv {
                path: None,
                nix_cflags_compile: Some("-isystem /nix/store/demo-glibc-dev/include"),
                nix_ldflags: Some(
                    "-L/nix/store/demo-glibc/lib -rpath /nix/store/demo-glibc/lib -dynamic-linker /nix/store/demo-glibc/lib/ld-linux-aarch64.so.1",
                ),
            },
            ..super::NativeHostEnv::default()
        };
        assert_eq!(
            crate::sdk::resolve_linux_host_sysroot_on(
                &NonFhsNixFs,
                &host_env.linux_sysroot_env,
                &frame,
            ),
            Ok(Some(crate::sdk::LinuxHostSysroot {
                dir: "/nix/store/demo-glibc-dev",
                lib_dir: Some("/nix/store/demo-glibc/lib"),
                dynamic_linker: Some("/nix/store/demo-glibc/lib/ld-linux-aarch64.so.1"),
                rpaths: &["/nix/store/demo-glibc/lib"],
            }))
        );
    }

    #[test]
    fn new_pointers_to_disk_loaded_dep_entries_persist() {
        use super::{CodeShard, SharedNativeCodeCache};

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let tmp_dir = blaze_core::temp::TempDir::for_test("blaze-w26a-point-persist-");

        let producers = crate::producers::table(b"w26a-point-persist");
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024");
        let builder = Builder {
            isa: Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::Linux },
            tier: TierName::Reference,
            settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Unwind),
            toolchain: blaze_toolchain::PINNED,
            producer: producers.get::<blaze_ids::producer::CodeBuilder>(),
            edition,
        };
        let syn_crate = CrateItemKey(ContentId([0x41; 32]));
        let std_crate = CrateItemKey(ContentId([0x42; 32]));
        let keys = [syn_crate, std_crate];
        let lang_crates = [1usize];
        let part = CompileMode::ProcMacro;
        let ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            part,
            alloc,
        );

        let dep_shard = CodeShard::Dep(syn_crate);
        let dep_path = super::native_dep_code_cache_path(
            tmp_dir.path(),
            &ids.producers_digest,
            part,
            &keys,
            &lang_crates,
            syn_crate,
        );
        let call_site_key_1 = CodeKey(ContentId([0x92; 32]));
        let call_site_key_2 = CodeKey(ContentId([0x93; 32]));
        let payload = b"syn-compiled-code-record";

        let content_key = blaze_ladder::code_records::content_key(payload);
        // Command 1 saves `content_key` + `call_site_key_1` to `native-code-v2/deps/`.
        let cmd1 = SharedNativeCodeCache::new_in(shared);
        cmd1.put_in_shard(content_key, payload, dep_shard).expect("put syn entry");
        cmd1.point_in_shard(call_site_key_1, content_key, dep_shard);
        cmd1.save_shard_to_disk_if_dirty(dep_shard, &dep_path).expect("dep shard");
        assert!(dep_path.is_file());

        let wave = NativeWaveCache::new_in(shared);
        let cmd2 = wave.shared_code_for(part);
        assert!(cmd2.load_shard_from_disk_once(dep_shard, &dep_path).expect("dep shard"));
        let mut store2 = WaveCodeStore::new(&wave, &ids, &frame, alloc, heap.alloc());
        store2
            .point(CodeClass::Toolchain, call_site_key_2, content_key)
            .expect("point to disk-loaded entry");
        bstd::test::assert_eq!(cmd2.pointed(call_site_key_2), Some(content_key));
        cmd2.save_shard_to_disk_if_dirty(dep_shard, &dep_path).expect("dep shard");

        // Command 3 reloads from disk and observes `call_site_key_2` immediately!
        let cmd3 = SharedNativeCodeCache::new_in(shared);
        assert!(cmd3.load_shard_from_disk_once(dep_shard, &dep_path).expect("dep shard"));
        bstd::test::assert_eq!(cmd3.pointed(call_site_key_1), Some(content_key));
        bstd::test::assert_eq!(cmd3.pointed(call_site_key_2), Some(content_key));

        assert_eq!(super::has_cached_toolchain_code_on_disk(tmp_dir.path()), [false; 2]);
    }

    /// Rule-23 causal test: `WaveNativePosCache` persists immutable positions with BLAKE3 integrity
    /// (rejecting any corrupted byte) and serves warm `assemble_native_rows` (both serial and
    /// parallel) with `workers_opened == 0` and `resolve_calls == 0`, while keeping non-shareable
    /// root-crate positions strictly local (never leaking into wave or disk shards).
    #[test]
    fn wave_pos_cache_roundtrip_and_zero_worker_warm_assemble() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_tier::record::{
            Emitted, PositionField, PositionPart, PositionRow, encode as encode_record, seal,
        };
        use super::{
            CodeSymbol, NativeAssembleInput, NativePosSource,
            PosCacheRouting, PosShard, RowKind, WaveNativePosCache, assemble_native_rows,
            decode_pos_shard, encode_pos_shard,
        };

        struct CountingPosSource {
            workers_opened: AtomicUsize,
            resolve_calls: AtomicUsize,
        }

        impl NativePosSource for CountingPosSource {
            type Worker<'w> = () where Self: 'w;

            fn open_worker<'w>(&'w self, _frame: &'w Frame) -> Self::Worker<'w> {
                self.workers_opened.fetch_add(1, Ordering::AcqRel);
            }

            fn resolve_position<'w>(
                &'w self,
                _worker: &mut Self::Worker<'w>,
                item: ItemKey,
                site: u32,
                _encloser: Option<ItemKey>,
                _row_alloc: Alloc<'_>,
            ) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                self.resolve_calls.fetch_add(1, Ordering::AcqRel);
                Ok((u32::try_from((item.0 & 0xff) + 10).unwrap_or(10), site + 1))
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        let tc_crate = CrateItemKey(ContentId([0x41; 32]));
        let root_crate = CrateItemKey(ContentId([0x42; 32]));
        let mk_item = |k: CrateItemKey, id: u64| -> ItemKey {
            let mut b = [0u8; 16];
            b[..8].copy_from_slice(&k.prefix());
            b[8..].copy_from_slice(&id.to_be_bytes());
            ItemKey(u128::from_be_bytes(b))
        };
        let tc_item = mk_item(tc_crate, 1);
        let root_item = mk_item(root_crate, 2);

        // 1. Codec round-trip + BLAKE3 corruption rejection (Rule 74).
        let encoded = encode_pos_shard(&[((tc_item, 7), (42, 9))], shared).expect("encode pos");
        let decoded = decode_pos_shard(encoded.as_slice(), shared).expect("decode pos");
        bstd::test::assert_eq!(decoded.as_slice(), &[((tc_item, 7), (42, 9))][..]);
        let mut corrupt = OwnVec::with_capacity_in(encoded.len(), shared);
        corrupt.extend_from_slice(encoded.as_slice());
        corrupt[16] ^= 0x55;
        assert!(decode_pos_shard(corrupt.as_slice(), shared).is_none());

        let mk_entry = |item: ItemKey, site: u32| -> AVec<'_, u8> {
            let mut rec = Emitted::new_in(alloc);
            for inst in [0xD503_201Fu32, 0xD503_201F, 0xD503_201F, 0xD65F_03C0] {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            rec.relro.extend_from_slice(&[0u8; 8]);
            rec.position_slots.push(PositionRow {
                part: PositionPart::Relro,
                at: 0,
                field: PositionField::Line,
                item: item.0,
                site,
            });
            rec.position_slots.push(PositionRow {
                part: PositionPart::Relro,
                at: 4,
                field: PositionField::Col,
                item: item.0,
                site,
            });
            let sealed = seal(rec).expect("seal");
            let mut bytes = OwnVec::new_in(alloc);
            encode_record(&sealed, &mut bytes);
            wrap_as_code_entry(bytes.as_slice(), alloc)
        };

        let tc_entry = mk_entry(tc_item, 7);
        let root_entry = mk_entry(root_item, 9);
        let tc_input = [NativeAssembleInput {
            symbol: CodeSymbol([1; 32]),
            tabled: tc_item,
            encloser: Some(tc_item),
            kind: RowKind::Instance,
            untrusted_owner: None,
            payload: tc_entry.as_slice(),
            has_positions: true,
        }];
        let mixed_inputs = [
            tc_input[0],
            NativeAssembleInput {
                symbol: CodeSymbol([2; 32]),
                tabled: root_item,
                encloser: Some(root_item),
                kind: RowKind::Instance,
                untrusted_owner: None,
                payload: root_entry.as_slice(),
                has_positions: true,
            },
        ];

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(77, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
        let workers_1 = core::num::NonZeroU32::new(1).expect("1");
        let tls_getter = blaze_ladder::symbols::tls_getter_symbol();
        let tls_desc = blaze_ladder::symbols::tls_desc_symbol();
        let immutable = [(tc_crate.prefix(), PosShard::Toolchain)];

        // Command 1 (cold): resolves both `tc_item` and `root_item`, saves only Toolchain shard.
        let tmp = blaze_core::temp::TempDir::for_test("blaze-pos-cache-");
        let tc_pos_path = tmp.path().join("pos").join("tc.bin");
        let wave1 = WaveNativePosCache::new_in(shared);
        let src1 = CountingPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
        };
        let routing1 = PosCacheRouting { wave: Some(&wave1), immutable_prefixes: &immutable };
        let _ = assemble_native_rows(
            &cx,
            workers_1,
            &mixed_inputs,
            "pos_test",
            tls_getter,
            tls_desc,
            &src1,
            routing1,
            shared,
        )
        .expect("cold assemble");
        bstd::test::assert_eq!(src1.resolve_calls.load(Ordering::Acquire), 2);
        wave1.save_shard_to_disk_if_dirty(PosShard::Toolchain, &tc_pos_path);
        assert!(tc_pos_path.is_file());
        // Non-shareable `root_item` must NOT have been inserted into `wave1`.
        assert!(wave1.get(root_item, 9).is_none());

        // Command 2 (warm disk): loads `tc.bin` -> `tc_input` resolves with ZERO workers opened and ZERO resolve calls!
        let wave2 = WaveNativePosCache::new_in(shared);
        assert!(wave2.load_shard_from_disk_once(PosShard::Toolchain, &tc_pos_path));
        bstd::test::assert_eq!(wave2.disk_loaded_count(), 1);
        let src2 = CountingPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
        };
        let routing2 = PosCacheRouting { wave: Some(&wave2), immutable_prefixes: &immutable };
        let warm_rows = assemble_native_rows(
            &cx,
            workers_1,
            &tc_input,
            "pos_test",
            tls_getter,
            tls_desc,
            &src2,
            routing2,
            shared,
        )
        .expect("warm assemble");
        assert!(warm_rows[0].is_ok());
        bstd::test::assert_eq!(src2.workers_opened.load(Ordering::Acquire), 0);
        bstd::test::assert_eq!(src2.resolve_calls.load(Ordering::Acquire), 0);
        assert!(wave2.hit_count() > 0, "Rule 23: warm assemble must hit WaveNativePosCache");
    }

    /// Rule-23 causal test: `save_verified_impl_tables_to_disk` / `load_verified_impl_tables_from_disk`
    /// round-trips a real `bzimpl3` payload as a zero-copy 16B-aligned mmap, passes `check_framed`,
    /// and rejects corrupted bytes or mismatched `CrateItemKey`s cleanly (Rule 74).
    #[test]
    fn impl_tables_disk_cache_verifies_blake3_and_alignment_and_rejects_corruption() {
        use super::{
            ImplTables, check_framed, load_verified_impl_tables_from_disk,
            save_verified_impl_tables_to_disk,
        };

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let krate = CrateItemKey(ContentId([0x61; 32]));
        let wrong_krate = CrateItemKey(ContentId([0x62; 32]));

        let index = blaze_surface::build_impl_index(krate, &[], alloc)
            .expect("build empty CrateImpls");
        let raw = ImplTables::framed_with_rows(&index, &[], alloc);
        assert!(raw.len().is_multiple_of(16));

        let tmp = blaze_core::temp::TempDir::for_test("blaze-impl-tables-");
        let path = tmp.path().join("impls").join("krate.bin");
        save_verified_impl_tables_to_disk(&path, krate, raw.as_slice(), shared);
        assert!(path.is_file());

        let loaded = load_verified_impl_tables_from_disk(&path, krate)
            .expect("valid bzimpl3 impl tables must load zero-copy");
        bstd::test::assert_eq!(loaded.bytes(), raw.as_slice());
        assert!(
            loaded.bytes().as_ptr().addr().is_multiple_of(16),
            "mmapped bzimpl3 payload must preserve 16-byte PAYLOAD_ALIGN"
        );
        check_framed(krate, loaded.bytes()).expect("loaded payload passes check_framed");

        // Wrong CrateItemKey must be rejected cleanly.
        assert!(load_verified_impl_tables_from_disk(&path, wrong_krate).is_none());

        // Single flipped byte must be rejected by BLAKE3 integrity check (Rule 74).
        let corrupt_path = tmp.path().join("impls").join("corrupt.bin");
        let mut disk_bytes = std::fs::read(&path).expect("read saved impls");
        disk_bytes[8] ^= 0xff;
        std::fs::write(&corrupt_path, &disk_bytes).expect("write corrupt impls");
        assert!(load_verified_impl_tables_from_disk(&corrupt_path, krate).is_none());
    }
}
