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
use std::sync::{Arc, OnceLock};

use blaze_build_script::key::CMode;
use blaze_build_script::outputs::OutputsRef;
use blaze_build_script::toolchain::Mode;
use blaze_code::datum::{DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
use blaze_core::lock::Lock as BlazeLock;
use blaze_export::{
    Data, DataPlace, DataWord, Entry, ExportRunner, MaterializeRecordError, MaterializedRecord,
    Panic as ExportPanic, Platform, RecordFunction, RecordsProgramIn, RunnerError, SequentialExportRunner, Tier,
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
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::program::lazy::{SharedLazyFront, SharedLazyFrontHandle};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records, SharedLocalStarts};
use blaze_ladder::run::{OverflowChecks, RunError};
use blaze_ladder::run::closure::{AlwaysCheck, SharedTyping, WorkerEpochBudget};
use blaze_ladder::run::make_one::NamesRecords;
use blaze_ladder::run::special::{EntryForm as SpecialEntryForm, MakerStart, Roots, run_roots};
use blaze_ladder::symbols::{encode_instance_into, fn_symbol_of_name, static_symbol, tls_desc_symbol, tls_getter_symbol};
use blaze_ladder::tls_index::{make_ender_entry, tls_ender_symbol};
use blaze_manifest::lock::{Checksum, Lock, LockId, LockSource};
use blaze_mem::{Arena, Frame, Tag};
use blaze_own::arc::Weak as OwnWeak;
use blaze_own::{Alloc, Arc as OwnArc, Bump, Erased, SharedAlloc, Vec as OwnVec};
use blaze_proc_macro::include_reads::{ReadSet, Scope as ReadScope};
use blaze_proc_macro::module::{NATIVE_MODULE_FILE, sha256_hex};
use blaze_proc_macro::script::ScriptRuntime;
use blaze_proc_macro::script_sandbox::{ScriptRoot, Tree, dir_tree, mem_tree_with_submodules};
use blaze_proc_macro::script_unit::{self, Setting};
use blaze_proc_macro::spawn_route::SpawnSetting;
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{CrateScopeError, Kept, Ready, Solved, resolve_kept};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, SourceTexts, aligned};
use blaze_scope::task::{Par, Scratch, Serial, proc_macro_decls_key};
use blaze_scope::{items_record, names_record};
use blaze_surface::{Edition, ItemKind, ProcKind};
use blaze_toolchain::ToolchainId;
use blaze_typeck::{ItemKey, List, PTys};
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

fn native_edition_bytes(edition: edition::PackageEdition) -> [u8; 2] {
    let blaze = match edition.blaze {
        None => 0,
        Some(edition::BlazeEdition::Blaze2026_11) => 1,
        Some(edition::BlazeEdition::Blaze2027) => 2,
    };
    [crate::units::syntax_of(edition.syntax).byte(), blaze]
}

type SharedEntryBytes = OwnArc<[u8], SharedAlloc<'static>>;

/// Binary magic and safety caps for persisted `<store>/native-code-v2/` pure host-toolchain and
/// per-dep content-addressed code & scope caches (Rule 18, Rule 21, Rule 51, Rule 74).
const NATIVE_CODE_CACHE_MAGIC: [u8; 8] = *b"BZNCOD02";
const NATIVE_CODE_CACHE_DOMAIN: &str = "blaze-cli native host code cache 2";
const NATIVE_DEP_CODE_CACHE_DOMAIN: &str = "blaze-cli native dep host code cache 2";
const NATIVE_DEP_SCOPE_CACHE_MAGIC: [u8; 8] = *b"BZNDSC01";
const NATIVE_DEP_SCOPE_CACHE_DOMAIN: &str = "blaze-cli native dep host scope cache 1";
const MAX_NATIVE_CODE_CACHE_ENTRIES: usize = 65_536;
const MAX_NATIVE_CODE_CACHE_ENTRY_BYTES: usize = 16 << 20;
const MAX_NATIVE_CODE_CACHE_FILE_BYTES: usize = 256 << 20;
const MAX_NATIVE_DEP_SCOPE_CACHE_BYTES: usize = 64 << 20;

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
        // Reserve MAX as an exhausted generation. No path may publish that value.
        *generation = generation.saturating_add(1);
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
        if guard.pointers.get(&key).map_or(false, |prev| prev.content == content && prev.shard == shard) {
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
        let limit = blaze_own::Int::widen_to::<u64>(MAX_NATIVE_CODE_CACHE_FILE_BYTES);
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
            if guard.pointers.get(&key).map_or(true, |p| p.shard == shard && p.changed_at <= saved) {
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
            if dirty == u64::MAX {
                return Err(cache_error(path, "native cache generation exhausted"));
            }
            if dirty == 0 || guard.entries.is_empty() || guard.pointers.is_empty() {
                false
            } else {
                guard
                    .saved_path_gens
                    .iter()
                    .find(|(p, _)| p == path)
                    .map_or(true, |&(_, saved)| saved != dirty)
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
            if dirty == u64::MAX {
                return Err(cache_error(path, "native cache generation exhausted"));
            }
            (dirty, entries, pointers)
        };
        let blob = encode_native_code_cache(path, &entries, &pointers)
            .ok_or_else(|| cache_error(path, "native code shard exceeds format limits"))?;
        let tmp = atomic_stage_tmp_path(path, "native-code.bin");
        if let Err(err) = fs::write(&tmp, &blob).and_then(|()| fs::rename(&tmp, path)) {
            if let Some(cleanup) = fs::remove_file(&tmp).err().filter(|e| e.kind() != std::io::ErrorKind::NotFound) {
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

    let mut out = std::vec::Vec::new();
    out.try_reserve_exact(total).ok()?;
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
    let pointer_bytes = pointer_count.checked_mul(64)?;
    if body.len().checked_sub(pos)?.checked_sub(pointer_bytes)? < entry_count.checked_mul(36)? {
        return None;
    }
    let mut entries: std::vec::Vec<(CodeKey, SharedEntryBytes)> = std::vec::Vec::new();
    entries.try_reserve_exact(entry_count).ok()?;
    for _ in 0..entry_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        if entries.last().map_or(false, |(prev, _)| prev.0.0 >= key_bytes) {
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
    if body.len().checked_sub(pos)? != pointer_bytes {
        return None;
    }
    let mut pointers: std::vec::Vec<(CodeKey, CodeKey)> = std::vec::Vec::new();
    pointers.try_reserve_exact(pointer_count).ok()?;
    for _ in 0..pointer_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        if pointers.last().map_or(false, |(prev, _)| prev.0.0 >= key_bytes) {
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
        if name_str.strip_suffix(".bin").map_or(false, |hex| Hex64::from_hex_bytes(hex.as_bytes()).is_some())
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
        match keys.get(idx) {
            Some(key) => {
                h.id(&key.0);
            }
            // Compilation rejects malformed provider lists before consulting
            // the cache. Keep a missing provider distinct even in path probes.
            None => {
                h.part(b"missing native provider");
                h.part(&u64::try_from(idx).unwrap_or(u64::MAX).to_le_bytes());
            }
        }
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
    h.part(&[u8::from(mode == CompileMode::ProcMacro)]);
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
            Some(_) | None => cap,
        };
        let mut parker: Option<OwnArc<blaze_core::wait::Parker, SharedAlloc<'static>>> = None;
        loop {
            let p = {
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
                p
            };
            let _span = cx.span("native compile: wait compile gate");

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
        let rpaths = with alloc = alloc {
            let mut paths = crate::guarded::Scratch::with_capacity(self.raw_rpaths.len());
            paths.extend_from_iter(self.raw_rpaths.iter().map(|path| path.as_str()));
            paths
        };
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
    fn setup_error(
        shared: SharedAlloc<'static>,
        prefix: &str,
        error: &dyn core::fmt::Display,
    ) -> DepLinuxNativeRunError {
        use blaze_text::PutDisplay as _;
        let mut msg = blaze_own::String::from_str_in(prefix, shared);
        msg.put_display(error);
        DepLinuxNativeRunError(msg)
    }

    const SETTING: &str = "the native runner's setting (D112): ";
    let copy_str = |s: &str| blaze_own::String::from_str_in(s, shared);
    let err_str = |s: &str| DepLinuxNativeRunError(copy_str(s));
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

    let shim_dir = host_env.exe_dir.map_err(|why| {
        setup_error(shared, "the native runner's fact shim (D112, N7): ", &why)
    })?;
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
        .map_err(|error| setup_error(shared, SETTING, &error))?;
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
    .map_err(|error| setup_error(shared, SETTING, &error))?;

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
    .map_err(|error| setup_error(shared, "", &error))?;

    let s = run.setting();
    Ok(OwnArc::new_in(
        DepLinuxNativeRun {
            shelf: copy_str(s.shelf),
            sdk: copy_str(s.sdk),
            sdk_extra: s.sdk_extra.map(copy_str),
            sdk_lib: s.sdk_lib.map(copy_str),
            sdk_gcc_lib: s.sdk_gcc_lib.map(copy_str),
            sdk_dynamic_linker: s.sdk_dynamic_linker.map(copy_str),
            sdk_rpaths_nul: copy_str(s.sdk_rpaths.as_nul()),
            sdk_extra_reads_nul: copy_str(s.sdk_extra_reads.as_nul()),
            sdk_version: copy_str(s.sdk_version),
            sysroot: s.sysroot,
            work: copy_str(s.work),
            deadline: s.deadline,
            shim: copy_str(run.shim.as_str()),
            raw_rpaths: {
                let mut paths = OwnVec::with_capacity_in(resolved.sysroot.rpaths.len(), shared);
                for &rpath in resolved.sysroot.rpaths {
                    paths.push(copy_str(rpath));
                }
                paths
            },
            jobs: run.jobs,
            fs_root: run.fs_root,
            raw_sysroot_dir: copy_str(resolved.sysroot.dir),
            raw_lib_dir: resolved.sysroot.lib_dir.map(copy_str),
            raw_dynamic_linker: resolved.sysroot.dynamic_linker.map(copy_str),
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
    if file_count > MAX_NATIVE_CODE_CACHE_ENTRIES || file_count > body.len().checked_sub(pos)? / 8 {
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
    if exp_count > MAX_NATIVE_CODE_CACHE_ENTRIES || exp_count > body.len().checked_sub(pos)? / 36 {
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
    if orig_count > MAX_NATIVE_CODE_CACHE_ENTRIES || orig_count > body.len().checked_sub(pos)? / 36 {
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
    if path.parent().map_or(false, |parent| std::fs::create_dir_all(parent).is_err()) {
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
            let hit = if let Some(input) = crates.get(krate).filter(|_| shareable_deps.get(krate) == Some(&true)) {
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

/// Active-wave shared front-end handle held via `Weak` ONLY while at least one
/// `native_module_compile` call in the same command wave is running (Rule 51, Rule 70): when the
/// last concurrent build-script / proc-macro compile finishes, strong count hits 0 and 100% of
/// memory is reclaimed immediately before `Stage::Names` begins.
struct NativeWaveCache {
    toolchain: SharedNativeCodeCache,
    /// Only host packs qualify. Toolchain::open folds the verified pack digest, root,
    /// cfg, edition and dependency keys into each full CrateItemKey. Together with the
    /// producer IDs in wave_cache_key this fixes the file and expansion for each item.
    toolchain_positions: SharedNativePosCache,
    shared_front: [SharedLazyFrontHandle; 2],
    shared_code: [SharedNativeCodeCache; 2],
    /// Wave-shared resolved scope records for immutable crates.io host dependency crates (`syn`,
    /// `quote`, `proc-macro2`, `unicode-ident`, ...) reused across `resolve_kept` calls in this
    /// active command wave (Rule 21, Rule 51).
    dep_scopes: WaveDepScopeCache,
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
    assert_sync::<WaveResolveKept<'_, '_>>();
    assert_sync::<CompileGate>();
    assert_sync::<DepLinuxNativeRun>();
    assert_sync::<NativeWaveCache>();
};

impl NativeWaveCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            toolchain: SharedNativeCodeCache::new_in(shared),
            toolchain_positions: SharedNativePosCache::new_in(shared),
            shared_front: core::array::from_fn(|_| Arc::new_in(SharedLazyFront::new_in(shared), shared)),
            shared_code: core::array::from_fn(|_| SharedNativeCodeCache::new_in(shared)),
            dep_scopes: WaveDepScopeCache::new_in(shared),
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
        if let Some((_, rt)) = guard.as_ref().filter(|(cached_store, _)| cached_store == store) {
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
    /// lends the cached rows to subsequent proc-macro / build-script compiles (Rule 77).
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
    ) -> Result<&[blaze_build_script::probe::Row], SelfCompileError> {
        let slot = self
            .host_feature_rows
            .get_or_make(cx, |_init_cx| {
                let scanned = with alloc = alloc {
                    scan_host_feature_rows(triple, tc, tc_packs, tc_cfg, arena)
                };
                Ok::<_, core::convert::Infallible>(match scanned {
                    Ok(rows) => Ok(OwnArc::from_slice_in(rows.as_slice(), shared)),
                    Err(e) => Err(blaze_own::String::from_str_in(e.0.as_str(), shared)),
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
            Ok(rows) => Ok(rows.as_ref()),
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
    if let Some(existing) = guard.active.as_ref()
        .filter(|(active_key, _)| *active_key == key)
        .and_then(|(_, weak)| weak.upgrade())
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
                let msg = blaze_own::text::format(shared, format_args!("computing live C-probe answerer identity: {error}"));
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
    let msg = blaze_own::text::format(alloc, format_args!(
        "live C-probe answerer or derived-fact pin identity changed during native self-compilation of {unit_name} (keyed {}, now {}); refusing to publish under stale key",
        expected.as_str(),
        current.as_str()
    ));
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
        let msg = blaze_own::text::format(alloc, format_args!("revalidating live C-probe identity of {unit_name}: {e}"));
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
        let msg = blaze_own::text::format(shared, format_args!(
            "root unit {} out of range in UnitGraph (len {})", root_unit.0, graph.units.len()
        ));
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
                    .map_or(false, |du| matches!(du.kind, UnitKind::Lib | UnitKind::ProcMacro))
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
/// Implements the six-field prefix of `blaze_proc_macro::host::BlazePmHostCallbacks`:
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
        // Both hosts construct &mut [u8] over the destination before copying.
        let len = ask(bytes.as_mut_ptr(), bytes.len());
        let len = usize::try_from(len).ok()?;
        if len <= bytes.len() {
            bytes.truncate(len);
            return Some(bytes);
        }
        bytes.resize(len, 0);
    }
}

/// # Safety
/// A non-null name must be a readable, unmodified C string in one allocation
/// through the call. The result is read-only until the next getenv or thread exit.
// SAFETY: The dylib binds its getenv imports to this single C ABI override.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn getenv(name: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    if name.is_null() {
        return ptr::null_mut();
    }
    let host_ptr = CURRENT_HOST.with(|cell| cell.get());
    if host_ptr.is_null() {
        return ptr::null_mut();
    }
    // Block recursive getenv while the host exclusively borrows its context.
    let _guard = HostGuard::enter(ptr::null());
    // SAFETY: Non-null above and NUL-terminated by the caller's C contract.
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes();
    // SAFETY: The expansion guard keeps the table live. The name and answer's
    // initialized destination are disjoint and borrowed only for this callback.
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
    reserve: unsafe extern "C" fn(Buffer, usize) -> Buffer,
    drop: unsafe extern "C" fn(Buffer),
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

    /// # Safety
    /// Only our own reserve/drop callbacks may reclaim a Buffer::of allocation.
    unsafe fn into_vec(self) -> Vec<u8> {
        // SAFETY: of suppressed the Vec's drop. The bridge transfers sole
        // ownership back with the original pointer, capacity and initialized prefix.
        unsafe { Vec::from_raw_parts(self.data, self.len, self.capacity) }
    }
}

/// # Safety
/// Pass only the owned buffer carrying this callback, with room to grow by additional.
unsafe extern "C" fn reserve(buffer: Buffer, additional: usize) -> Buffer {
    // SAFETY: Only Buffer::of installs this callback, preserving allocator identity.
    let mut bytes = unsafe { buffer.into_vec() };
    bytes.reserve(additional);
    Buffer::of(bytes)
}

/// # Safety
/// Pass only the owned buffer carrying this callback, exactly once.
unsafe extern "C" fn drop_buf(buffer: Buffer) {
    // SAFETY: Only Buffer::of installs this callback, preserving allocator identity.
    std::mem::drop(unsafe { buffer.into_vec() });
}

#[repr(C)]
struct Closure {
    call: unsafe extern "C" fn(*mut u8, Buffer) -> Buffer,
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

/// # Safety
/// The bridge must pass the active expansion's env unchanged, synchronously
/// on this thread, with sole ownership of a valid bridge buffer.
unsafe extern "C" fn call(env: *mut u8, mut buffer: Buffer) -> Buffer {
    if env.is_null() {
        buffer.len = 0;
        return buffer;
    }
    let _guard = HostGuard::enter(ptr::null());
    // SAFETY: Config supplies the live, aligned host table as env.
    let host = unsafe { &*env.cast::<BlazePmHostCallbacks>() };
    // SAFETY: The request prefix is initialized. The host borrows it only
    // during dispatch, with recursive getenv disabled for this context.
    let len = unsafe { (host.dispatch)(host.ctx, buffer.data, buffer.len) };
    if len > buffer.capacity {
        let additional = len - buffer.len;
        // SAFETY: Grow through the originating allocator with ownership transferred.
        buffer = unsafe { (buffer.reserve)(buffer, additional) };
    }
    if len > buffer.len {
        // SAFETY: The allocation now holds len bytes. Initialize only the
        // missing suffix before reply constructs its mutable byte slice.
        unsafe { buffer.data.add(buffer.len).write_bytes(0, len - buffer.len) };
    }
    buffer.len = len;
    if len != 0 {
        // SAFETY: The preceding dispatch sized this exclusive, initialized buffer.
        unsafe { (host.reply)(host.ctx, buffer.data) };
    }
    buffer
}

fn panicked(message: &str) -> Vec<u8> {
    let len_u64 = u64::try_from(message.len()).unwrap_or(u64::MAX);
    let mut bytes = Vec::with_capacity(10 + message.len());
    bytes.extend_from_slice(&[1, 0]);
    bytes.extend_from_slice(&len_u64.to_le_bytes());
    bytes.extend_from_slice(message.as_bytes());
    bytes
}

/// # Safety
/// Host must supply a live immutable callback table with exclusive context
/// and synchronous callbacks. Decls points to this loaded dylib's _DECLS
/// static with the pinned bridge ABI, including matching buffer callbacks.
/// Nonempty input must be readable in one allocation until copied.
// SAFETY: The exporter selects this unique entry for the host's NativeExpandFn.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn blaze_proc_macro_expand(
    host: *const BlazePmHostCallbacks,
    decls: *const std::ffi::c_void,
    index: u32,
    input: *const u8,
    len: usize,
) -> u32 {
    let decls = decls.cast::<&'static [Client]>();
    if host.is_null() || !host.is_aligned() || decls.is_null() || !decls.is_aligned() {
        return 1;
    }
    // SAFETY: The aligned _DECLS static holds a slice of repr(C) clients
    // whose code and data remain loaded throughout this invocation.
    let decls = unsafe { *decls };
    let Ok(idx) = usize::try_from(index) else {
        return 1;
    };
    let Some(client) = decls.get(idx).copied() else {
        return 1;
    };
    let input_vec = if len == 0 {
        Vec::new()
    } else {
        if input.is_null() || isize::try_from(len).is_err() {
            return 1;
        }
        // SAFETY: Non-null, byte-aligned, bounded above and readable by contract.
        unsafe { std::slice::from_raw_parts(input, len) }.to_vec()
    };
    let env_ptr = host.cast_mut().cast::<u8>();
    let config = Config {
        input: Buffer::of(input_vec),
        dispatch: Closure { call, env: env_ptr },
        force_show_panics: true,
    };
    let res = panic::catch_unwind(AssertUnwindSafe(move || {
        let _guard = HostGuard::enter(host);
        (client.run)(config)
    }));
    // SAFETY: Checked non-null and aligned. The host keeps its table live
    // and immutable until this function returns.
    let host_ref = unsafe { &*host };
    match res {
        Ok(out) => {
            // SAFETY: The bridge transfers its initialized output to us.
            // Borrow it synchronously, then free through its own allocator.
            unsafe {
                (host_ref.output)(host_ref.ctx, out.data, out.len);
                (out.drop)(out);
            }
        }
        Err(payload) => {
            let message = match (payload.downcast_ref::<&str>(), payload.downcast_ref::<String>()) {
                (Some(it), _) => *it,
                (_, Some(it)) => it.as_str(),
                (None, None) => "a payload that is not a string",
            };
            let bytes = panicked(message);
            // SAFETY: The synchronous callback borrows only the live Vec prefix.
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

/// Serial `Par` whose macro-expansion (`call_scratch`) and cell-solver (`solve_scratch`) working
/// graphs run in dedicated resettable frames, disabling `Tables::by_place`.
struct CompilePar {
    call_frame: RefCell<Frame>,
    solve_frame: RefCell<Frame>,
}

impl CompilePar {
    fn new() -> Result<Self, SelfCompileError> {
        let call_frame = Frame::new(Tag::Expand).map_err(|_| {
            SelfCompileError::StoreError("failed to reserve native call scratch frame".into())
        })?;
        let solve_frame = Frame::new(Tag::Nameres).map_err(|_| {
            SelfCompileError::StoreError("failed to reserve native solve scratch frame".into())
        })?;
        Ok(Self {
            call_frame: RefCell::new(call_frame),
            solve_frame: RefCell::new(solve_frame),
        })
    }
}

impl Par for CompilePar {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        Serial.map(n, f, out);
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
    Checkout {
        pkg_dir: PathBuf,
        prefix: &'a str,
        workspace_member: Option<WorkspaceMember<'a>>,
    },
    Pack { view: PackView<'a>, prefix: &'a str, dir: &'a str },
    Toolchain { view: PackView<'a>, prefix: &'a str },
}

/// Match the sidecar verifier's no-follow walk before handing bytes to the compiler.
#[cfg(unix)]
#[expect(unsafe_code, reason = "transfer the owned openat descriptor to std::fs::File")]
fn read_native_input(full: &Path) -> std::io::Result<std::vec::Vec<u8>> {
    use blaze_sys::posix::io::{OpenFlags, openat};
    use std::io::{Error, ErrorKind, Read};
    use std::os::fd::{AsRawFd, FromRawFd};
    use std::os::unix::ffi::OsStrExt;

    let mut file = fs::File::open("/")?;
    let mut parts = full.strip_prefix("/").map_err(|e| Error::new(ErrorKind::InvalidData, e))?
        .components().peekable();
    while let Some(part) = parts.next() {
        let std::path::Component::Normal(name) = part else {
            return Err(Error::new(ErrorKind::InvalidData, "invalid native input component"));
        };
        let name = std::ffi::CString::new(name.as_bytes())?;
        let flags = OpenFlags::READ | OpenFlags::NO_FOLLOW | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NONBLOCK;
        let flags = if parts.peek().is_some() { flags | OpenFlags::DIRECTORY } else { flags };
        let fd = openat(blaze_sys::Fd::new(file.as_raw_fd()), blaze_sys::Path::new(&name), flags, 0)
            .map_err(|errno| Error::from_raw_os_error(i32::from(errno.raw())))?;
        // SAFETY: into_raw transfers ownership of this newly opened descriptor exactly once.
        file = unsafe { fs::File::from_raw_fd(fd.into_raw()) };
    }
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(Error::new(ErrorKind::InvalidData, "expected regular native input"));
    }
    let mut bytes = std::vec::Vec::new();
    file.take(meta.len().saturating_add(1)).read_to_end(&mut bytes)?;
    if u64::try_from(bytes.len()) != Ok(meta.len()) {
        return Err(Error::new(ErrorKind::InvalidData, "native input changed size while reading"));
    }
    Ok(bytes)
}

/// One set per compilation, seeded by the script walk. Pack and toolchain
/// bytes are pinned separately and have no local directory to re-open.
struct NativeReads {
    package: Option<PathBuf>,
    workspace: PathBuf,
    external: OnceLock<PathBuf>,
    set: BlazeLock<ReadSet>,
    // SourceTexts returns Option, so keep the first failure across all epochs.
    failure: OnceLock<std::string::String>,
}

impl NativeReads {
    fn new(package: Option<PathBuf>, workspace: PathBuf, seed: ReadSet) -> Result<Self, SelfCompileError> {
        let canonical = |dir: PathBuf| dir.canonicalize().map_err(|e| {
            SelfCompileError::StoreError(std::format!("native include root {}: {e}", dir.display()))
        });
        Ok(Self {
            package: package.map(canonical).transpose()?,
            workspace: canonical(workspace)?,
            external: OnceLock::new(),
            set: BlazeLock::new("native_compile.include_reads", seed),
            failure: OnceLock::new(),
        })
    }

    /// Choose the deepest common parent before workers race to read sibling dependencies.
    fn bind_external<'a>(&self, dirs: impl IntoIterator<Item = &'a Path>) -> Result<(), SelfCompileError> {
        let mut common: Option<&Path> = None;
        for dir in dirs {
            if dir.starts_with(&self.workspace) || self.package.as_ref().map_or(false, |pkg| dir.starts_with(pkg)) {
                continue;
            }
            let parent = dir.parent().ok_or_else(|| {
                SelfCompileError::StoreError(std::format!("external package has no parent: {}", dir.display()))
            })?;
            let previous = common.unwrap_or(parent);
            common = Some(previous.ancestors().find(|root| parent.starts_with(root) && root.parent().is_some())
                .ok_or_else(|| SelfCompileError::StoreError(std::format!(
                    "no shared non-volume include root for {} and {}", previous.display(), parent.display()
                )))?);
        }
        if let Some(root) = common {
            self.external.set(root.to_path_buf()).map_err(|_| {
                SelfCompileError::StoreError("external include root already bound".into())
            })?;
        }
        Ok(())
    }

    fn read(&self, dir: &Path, rel: &str) -> Option<std::vec::Vec<u8>> {
        match self.try_read(dir, rel) {
            Ok(bytes) => bytes,
            Err(error) => {
                self.failure.get_or_init(|| std::format!("native include {}/{rel}: {error}", dir.display()));
                None
            }
        }
    }

    fn try_read(&self, dir: &Path, rel: &str) -> std::io::Result<Option<std::vec::Vec<u8>>> {
        use std::io::{Error, ErrorKind};
        if !blaze_expand::is_root_relative(rel) || rel.contains(['\0', ':']) {
            return Err(Error::new(ErrorKind::InvalidData, "invalid native input path"));
        }
        let full = dir.join(rel);
        let (scope, path) = if let Some(Ok(path)) = self.package.as_ref().map(|pkg| full.strip_prefix(pkg)) {
            (ReadScope::Package, path)
        } else if let Ok(path) = full.strip_prefix(&self.workspace) {
            (ReadScope::Workspace, path)
        } else {
            // Keep the dependency name in the portable path, even when two
            // external packages both read e.g. src/lib.rs.
            let root = self.external.get().ok_or_else(|| Error::new(ErrorKind::InvalidData, "missing external root"))?;
            (ReadScope::External, full.strip_prefix(root).map_err(|e| Error::new(ErrorKind::InvalidData, e))?)
        };
        let name = path.to_str().ok_or_else(|| Error::new(ErrorKind::InvalidData, "non-UTF-8 native input"))?;
        #[cfg(windows)]
        let normalized = name.replace('\\', "/");
        #[cfg(windows)]
        let name = normalized.as_str();
        if !blaze_expand::is_root_relative(name) || name.contains(['\0', ':']) {
            return Err(Error::new(ErrorKind::InvalidData, "non-canonical native input"));
        }
        #[cfg(unix)]
        let input = read_native_input(&full);
        #[cfg(not(unix))]
        let input = fs::read(&full);
        let bytes = match input {
            Ok(bytes) => Some(bytes),
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        let digest = bytes.as_deref().map(blaze_sha256::digest);
        self.set.lock().record_digest(scope, name, digest)?;
        Ok(bytes)
    }

    fn check_error(&self) -> Result<(), SelfCompileError> {
        match self.failure.get() {
            Some(message) => Err(SelfCompileError::StoreError(message.clone())),
            None => Ok(()),
        }
    }

    fn finish(&self) -> Result<std::vec::Vec<u8>, SelfCompileError> {
        self.check_error()?;
        let set = core::mem::take(&mut *self.set.lock());
        set.sidecar_bytes(|scope| {
            match scope {
                ReadScope::Package => self.package.as_ref(),
                ReadScope::Workspace => Some(&self.workspace),
                ReadScope::External => self.external.get(),
                ReadScope::Pack => None,
            }.cloned().ok_or_else(|| std::io::Error::new(
                std::io::ErrorKind::InvalidData, std::format!("missing native include root for {scope:?}"),
            ))
        }).map_err(|e| SelfCompileError::StoreError(std::format!("validating native includes: {e}")))
    }
}

type CallerPackage = OnceLock<Option<Arc<blaze_proc_macro::sandbox::Package>>>;

/// Shared across resolution and all native codegen workers for one compilation.
struct FrozenNativeSources<'a, 'p> {
    reads: &'a NativeReads,
    origins: &'a [CrateOrigin<'a>],
    packages: &'a [CallerPackage],
    env_facts: &'a [Option<EnvFacts<'a>>],
    editions: &'a [Edition],
    proc_keys: &'a [(usize, CrateItemKey)],
    procs: Option<&'p blaze_proc_macro::hook::ProcMacros<'p>>,
    heap: &'static blaze_own::Heap,
}

fn read_pack_file<'a: 'w, 'w>(pack: &PackView<'a>, path: &str, frame: &'w Frame, reads: &NativeReads) -> Option<&'w [u8]> {
    match pack.find_entry(path)?.read_in(frame) {
        Ok(FileBytes::Borrowed(bytes)) => Some(bytes),
        Ok(FileBytes::Owned(bytes)) => Some(frame.alloc_slice_copy(bytes.as_slice())),
        Err(error) => {
            reads.failure.get_or_init(|| std::format!("reading native pack input {path}: {error:?}"));
            None
        }
    }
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
                let bytes = if let Some(rel) = path.strip_prefix(*prefix) {
                    self.shared.reads.read(pkg_dir, rel)
                } else {
                    let member = workspace_member.as_ref()?;
                    let ws_rel = path.strip_prefix(member.ws_prefix)?;
                    self.shared.reads.read(&member.ws_dir, ws_rel)
                }?;
                Some(self.frame.alloc_slice_copy(&bytes))
            }
            CrateOrigin::Pack { view, prefix, dir } => {
                let rel = path.strip_prefix(*prefix)?;
                let full_rel = if dir.is_empty() {
                    std::string::String::from(rel)
                } else {
                    std::format!("{dir}/{rel}")
                };
                read_pack_file(view, &full_rel, self.frame, self.shared.reads)
            }
            CrateOrigin::Toolchain { view, prefix } => {
                read_pack_file(view, path.strip_prefix(*prefix)?, self.frame, self.shared.reads)
            }
        }
    }

    fn caller_package(&self, krate: usize) -> Option<Arc<blaze_proc_macro::sandbox::Package>> {
        let cell = self.shared.packages.get(krate)?;
        cell.get_or_init(|| self.load_caller_package(krate)).as_ref().map(Arc::clone)
    }

    fn load_caller_package(&self, krate: usize) -> Option<Arc<blaze_proc_macro::sandbox::Package>> {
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
                    let fb = match entry.read_in(self.frame) {
                        Ok(bytes) => bytes,
                        Err(error) => {
                            self.shared.reads.failure.get_or_init(|| {
                                std::format!("reading native pack input {}: {error:?}", entry.path)
                            });
                            return None;
                        }
                    };
                    let slice = fb.as_slice();
                    let mut owned: OwnVec<u8, SharedAlloc<'static>> =
                        OwnVec::with_capacity_in(slice.len(), shared_alloc);
                    owned.extend_from_slice(slice);
                    listed.push((rel.to_owned(), ListedBytes::Owned(owned)));
                }
                listed.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                Files::Listed(Arc::from(listed))
            }
            CrateOrigin::Virtual { .. } | CrateOrigin::Toolchain { .. } => {
                Files::Listed(Arc::from(std::vec::Vec::new()))
            }
        };
        let pkg = match self.crate_env(krate) {
            Some(env) => blaze_cli_core::proc_env::unit_package(env, files).ok()?,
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
    reads: &'a NativeReads,
    /// One immutable file identity per (crate, file) throughout the walk and assembly,
    /// including across worker frame resets.
    outlines: &'a crate::front_load::SharedPackOutlines,
    starts: &'a [SharedLocalStarts],
    names: &'a [&'a [u8]],
    names_proofs: &'a [names_record::Verified<'a>],
    items: &'a [&'a [u8]],
    items_proofs: &'a [items_record::VerifiedItems<'a>],
    proc_macros: &'a [bool],
    files: &'a [&'a [(&'a str, &'a str)]],
    /// In ItemsRecord file order. Fresh solves already parsed these files
    /// before the resolver's scratch frame was released.
    solved_files: &'a [&'a [items_record::CurrentFile<'a>]],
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
        self.shared.names_proofs.get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'w [u8]> {
        self.shared.items.get(krate).copied()
    }

    fn items_verified(&self, krate: usize) -> Option<blaze_scope::items_record::VerifiedItems<'w>> {
        self.shared.items_proofs.get(krate).copied()
    }

    fn proc_macro(&self, krate: usize) -> Option<bool> {
        self.shared.proc_macros.get(krate).copied()
    }

    fn file(
        &self,
        krate: usize,
        path: blaze_scope::package_path::PackagePath<'_>,
    ) -> Option<&'w str> {
        if let Some(&(_, text)) = self.shared.files.get(krate).and_then(|table| {
            let idx = table.binary_search_by_key(&path.as_str(), |(p, _)| *p).ok()?;
            table.get(idx)
        }) {
            return Some(text);
        }
        let pack = self.shared.tc_packs.get(krate).copied().flatten()?;
        let bytes = read_pack_file(&pack, path.as_str(), self.frame, self.shared.reads)?;
        match core::str::from_utf8(bytes) {
            Ok(text) => Some(text),
            Err(error) => {
                self.shared.reads.failure.get_or_init(|| {
                    std::format!("invalid toolchain source {}: {error}", path.as_str())
                });
                None
            }
        }
    }

    fn shared_local_starts(&self, krate: usize) -> Option<&SharedLocalStarts> {
        self.shared.starts.get(krate)
    }

    fn file_items(
        &self,
        krate: usize,
        index: u32,
        path: blaze_scope::package_path::PackagePath<'_>,
        surface: ContentId,
        syntax: Edition,
        blaze: Option<edition::BlazeEdition>,
        bump: Bump<'w>,
    ) -> Result<Option<items_record::CurrentFile<'w>>, items_record::ItemsRecordError> {
        if let Some(files) = self.shared.solved_files.get(krate).filter(|files| !files.is_empty()) {
            // ItemsRecord::snapshot checks the returned surface against this row.
            let at = usize::try_from(index).map_err(|_| items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "native file index exceeds usize",
                why: items_record::OpenRefusal::Found,
            })?;
            return files.get(at).copied().map(Some).ok_or(
                items_record::ItemsRecordError::Short { what: "a frozen native file", at },
            );
        }
        let Some(text) = self.file(krate, path) else { return Ok(None) };
        let edition = crate::work::FileEdition { syntax, blaze }.for_path(path.as_str());
        self.shared.outlines.native_file_items(krate, index, surface, edition, text, bump).map(Some)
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

struct NativeCompileFactory<'a, 'p> {
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    lang_crates: &'a [usize],
    kept: &'a FrozenKeptRecords<'a>,
    sources: &'a FrozenNativeSources<'a, 'p>,
    builder: Builder,
    maker_entry: Option<ItemKey>,
    maker_start: MakerStart,
    shim_override: Option<usize>,
    heap: &'static blaze_own::Heap,
}

impl<'a, 'p> crate::code_pool::WorkerSource for NativeCompileFactory<'a, 'p> {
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
            impl_shelf: None,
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
        .map_err(|e| {
            let failure = SelfCompileError::Failed(std::format!("building native host code: {e}"));
            bstd::error::ignored(e, crate::Ignore::ReturnedAsText);
            failure
        })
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
    ProcMacroNamesLimit,
    ProcMacroBytesLimit,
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
            ExportError::IncompleteWorker { .. } | ExportError::Runner { .. } => Self::StoreError(detail),
            ExportError::Integer { .. }
            | ExportError::Allocation { .. }
            | ExportError::Displacement { .. }
            | ExportError::FunctionOffset { .. }
            | ExportError::MissingSlot { .. }
            | ExportError::DebugLine(_)
            | ExportError::Patch(_)
            | ExportError::TwoRecords { .. }
            | ExportError::TwoData { .. }
            | ExportError::DataSpace { .. }
            | ExportError::DataAlign { .. }
            | ExportError::DataWordOutside { .. }
            | ExportError::ZeroedWithBytes { .. }
            | ExportError::NoEntry { .. }
            | ExportError::OutOfReach { .. }
            | ExportError::DataOutOfReach { .. }
            | ExportError::DataTlsTarget { .. }
            | ExportError::NoTlsRuntime { .. }
            | ExportError::TlsEnderNotPlaced { .. }
            | ExportError::InitNotPlaced { .. }
            | ExportError::InitBadDatum { .. }
            | ExportError::SectionNotPlaced { .. }
            | ExportError::SectionBadDatum { .. }
            | ExportError::BootstrapInitNotPlaced { .. }
            | ExportError::TlsAddress { .. }
            | ExportError::CallOfData { .. }
            | ExportError::OutsideNameMissing { .. }
            | ExportError::OutsideAddend { .. }
            | ExportError::WordOutside { .. }
            | ExportError::UnwindRows { .. }
            | ExportError::Lsda { .. }
            | ExportError::NoPersonality { .. }
            | ExportError::PersonalityNotPlaced { .. }
            | ExportError::EhNoRecord { .. }
            | ExportError::EhRoom { .. }
            | ExportError::Remeasured { .. }
            | ExportError::TooLarge { .. }
            | ExportError::HeaderRoom { .. }
            | ExportError::Record { .. }
            | ExportError::Place(_)
            | ExportError::AddressOfOutside { .. }
            | ExportError::Native(_)
            | ExportError::NativeUnwind { .. }
            | ExportError::ExportNotPlaced { .. }
            | ExportError::InvalidExportName { .. }
            | ExportError::StaticPieUnsupportedPlatform { .. }
            | ExportError::StaticPieUnresolvedImport { .. }
            | ExportError::StaticPieDynamicLibrary { .. }
            | ExportError::StaticPieUnsupportedReloc { .. }
            | ExportError::PeEmit(_)
            | ExportError::WindowsTlsUnsupported { .. } => Self::Failed(detail),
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
            SelfCompileError::ProcMacroNamesLimit => {
                write!(f, "proc-macro catalog exceeds {MAX_PROC_MACRO_NAMES} macro and helper names")
            }
            SelfCompileError::ProcMacroBytesLimit => {
                write!(f, "proc-macro catalog exceeds {MAX_PROC_MACRO_MACROS_BYTES} bytes")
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

/// Command inputs shared by every recursive build script and proc macro.
/// The expected probes and live slot belong to the individual compile.
struct NativeCompile<'a> {
    cx: &'a bstd::cx::Cx,
    clock: &'a bstd::clock::Clock,
    store: &'a Path,
    graph: &'a UnitGraph<'a>,
    lock: &'a Lock<'a>,
    checkout: &'a blaze_proc_macro::script_sandbox::RealRoot,
    members: &'a [(LockId, &'a str, blaze_world::PathKind)],
    producers: &'a Producers,
    heap: &'static blaze_own::Heap,
}

fn with_native_inputs<T>(
    cx: &bstd::cx::Cx,
    store: &Path,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    inputs: CompileInputs<'_>,
    run: impl FnOnce(&Frame, &NativeCompile<'_>) -> Result<T, SelfCompileError>,
) -> Result<T, SelfCompileError> {
    let frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError(std::string::String::from("failed to reserve native compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let lock = Lock::read(inputs.lock, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("Cargo.lock parse failed: {e}")))?;
    let native = NativeCompile {
        cx,
        clock: inputs.clock,
        store,
        graph: &decoded.graph,
        lock: &lock,
        checkout,
        members: inputs.members,
        producers: &inputs.producers,
        heap: inputs.heap,
    };
    run(&frame, &native)
}

fn select_build_script_unit(
    graph: &UnitGraph<'_>,
    script_id: UnitId,
    package: &str,
    version: &str,
    want_sorted: &[&str],
    frame: &Frame,
) -> Result<UnitId, SelfCompileError> {
    if graph.units.get(script_id.index()).map_or(false, |u| {
        u.kind == UnitKind::BuildScript
            && u.name.as_str() == package
            && u.version.as_str() == version
            && sorted_features_match(u, want_sorted)
    }) {
        return Ok(script_id);
    }
    Err(SelfCompileError::Failed(
        blaze_own::text::format(
            frame,
            core::format_args!(
                "unit graph unit {} does not match BuildScript {package} {version} with features [{}]",
                script_id.0,
                want_sorted.join(",")
            ),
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
    with_native_inputs(cx, store, checkout, inputs, |frame, native| {
        let mut want_sorted: std::vec::Vec<&str> = features.to_vec();
        want_sorted.sort_unstable();
        let script_id = select_build_script_unit(native.graph, script_id, package, version, &want_sorted, frame)?;
        let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
        ensure_build_script_unit(
            native,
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
) -> Result<Option<(std::string::String, ReadSet)>, SelfCompileError> {
    let package = lock.packages.get(pkg_id.index()).ok_or_else(|| {
        SelfCompileError::Failed(std::format!("build script of {unit_name} has invalid lock package {pkg_id:?}"))
    })?;
    let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
        if matches!(package.source, LockSource::Path) {
            return Err(SelfCompileError::Failed(std::format!("no checkout directory for build script of {unit_name}")));
        }
        return Ok(None);
    };
    if !matches!(package.source, LockSource::Path) {
        return Err(SelfCompileError::Failed(std::format!("fetched build script of {unit_name} also has a checkout directory")));
    }
    script_unit::script_files_digest_with_reads(&checkout.path().join(dir), unit_root)
        .map(Some)
        .map_err(|e| SelfCompileError::StoreError(std::format!("reading build script files of {unit_name}: {e}")))
}

/// Native lookup matches the files line for every root, including fetched pins.
#[derive(Clone, Copy)]
enum ScriptRootSource<'a> {
    Checkout(&'a str),
    Fetched(&'a str),
}

impl<'a> ScriptRootSource<'a> {
    fn files_selector(self) -> &'a str {
        match self {
            Self::Checkout(hex) | Self::Fetched(hex) => hex,
        }
    }
}

/// The exact `files` selector shared by planning, native publication and execution.
pub(crate) fn fetched_script_digest(lock: &Lock<'_>, unit: &Unit<'_>) -> Result<Hex64, SelfCompileError> {
    let name = unit.name.as_str();
    let package = lock.packages.get(unit.package.index()).ok_or_else(|| {
        SelfCompileError::Failed(std::format!("invalid lock package for build script of {name}"))
    })?;
    let mut hash = blaze_ids::Hasher::new("blaze native build-script fetched root 2");
    // Git locks have no subdirectory field. Name and version identify the
    // package within the pinned tree, independently of its local pack layout.
    hash.part(package.name.as_str().as_bytes());
    hash.part(unit.version.as_str().as_bytes());
    hash.part(unit.root.as_str().as_bytes());
    match &package.source {
        LockSource::Path => {
            return Err(SelfCompileError::Failed(std::format!("no checkout directory for build script of {name}")));
        }
        LockSource::Git { url, commit, .. } => {
            let revision = blaze_build_script::git::Oid::parse_hex(commit.as_bytes())
                .filter(|oid| oid.0 != [0; 20])
                .ok_or_else(|| SelfCompileError::Failed(std::format!("invalid locked git commit for {name}")))?;
            hash.part(b"git");
            hash.part(url.as_str().as_bytes());
            hash.part(&revision.0);
        }
        LockSource::Registry { url, sparse } => {
            let checksum = match &package.checksum {
                Checksum::Sha256(hex) => Hex64::from_hex_bytes(hex.as_bytes()),
                Checksum::Absent => None,
            }.ok_or_else(|| SelfCompileError::Failed(std::format!("missing or invalid registry checksum for {name}")))?;
            hash.part(b"registry");
            hash.part(&[u8::from(*sparse)]);
            hash.part(url.as_str().as_bytes());
            hash.part(checksum.as_str().as_bytes());
        }
    }
    Ok(Hex64::from_bytes(hash.finish().0))
}

struct EnsuredScript {
    bin_sha256: std::string::String,
    files_digest: std::string::String,
    deps_digest: Option<std::string::String>,
    producer: std::string::String,
}

/// ReadSet::verify_with uses InvalidData for both staleness and malformed data.
/// Only a digest/presence mismatch is recoverable by rebuilding the module.
pub(crate) fn stale_include(error: &std::io::Error) -> bool {
    error.kind() == std::io::ErrorKind::InvalidData && error.to_string().starts_with("stale compile-time include ")
}

pub(crate) fn probe_script(record: &Path, identity: &str) -> Result<Option<std::string::String>, SelfCompileError> {
    let failure = |e| SelfCompileError::StoreError(std::format!("reading build-script record {}: {e}", record.display()));
    if !record.try_exists().map_err(failure)? {
        return Ok(None);
    }
    if let Err(error) = blaze_proc_macro::include_reads::verify_sidecar(record) {
        if stale_include(&error) {
            return Ok(None);
        }
        return Err(failure(error));
    }
    let held = fs::read_to_string(record.join("identity")).map_err(failure)?;
    if held != identity {
        return Err(SelfCompileError::StoreError(std::format!("invalid build-script record {}", record.display())));
    }
    // Legacy fetched records omitted the selector and can match an unpinned lookup.
    if let Some(pin) = held.lines().find_map(|line| line.strip_prefix("fetched-root ")) {
        if held.lines().find_map(|line| line.strip_prefix("files ")) != Some(pin) {
            return Ok(None);
        }
    }
    let digest = fs::read_to_string(record.join("bin-sha256")).map_err(failure)?;
    let hex = digest.trim();
    let binary = record.join("script.bin");
    if !fs::symlink_metadata(&binary).map_err(failure)?.is_file()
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
        let name = graph.units.get(id.index())
            .ok_or_else(|| SelfCompileError::Failed(std::format!("dependency unit {} out of range", id.0)))?
            .name.as_str();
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

fn ensure_build_script_unit(
    native: &NativeCompile<'_>,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    script_id: UnitId,
    caller_files_digest: Option<&str>,
    expected_deps: Option<&str>,
    depth: u8,
) -> Result<EnsuredScript, SelfCompileError> {
    let NativeCompile { cx, store, graph, lock, checkout, members, producers, heap, .. } = *native;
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
    let (files, deps_digest) = &inputs;
    let fetched;
    let root = match files {
        Some((hex, _)) => ScriptRootSource::Checkout(hex),
        None => {
            fetched = fetched_script_digest(lock, unit)?;
            ScriptRootSource::Fetched(fetched.as_str())
        }
    };
    let selector = root.files_selector();
    if depth == 0 && caller_files_digest.is_none() {
        return Err(SelfCompileError::StoreError(std::format!(
            "missing planned files selector for build script of {} (expected {selector})", unit.name.as_str()
        )));
    }
    if depth == 0 && (Some(selector) != caller_files_digest || deps_digest.as_deref() != expected_deps) {
        return Err(SelfCompileError::StoreError(std::format!(
            "build-script unit {} ({}) inputs changed since planning: files {selector} vs {caller_files_digest:?}, build-deps {deps_digest:?} vs {expected_deps:?}",
            script_id.0, unit.name.as_str()
        )));
    }

    let producer_id = crate::producers::proc_macro_compiler_id(
        producers.get::<blaze_ids::producer::Scripts>(),
    );

    let mut feats: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    feats.sort_unstable();
    let identity = script_identity(
        unit.name.as_str(), unit.version.as_str(), &feats, root, deps_digest.as_deref(), &producer_id,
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
        // Keep the original scan for revalidation after compilation, including absent candidates.
        let seed = files.as_ref().map(|(_, reads)| reads.clone()).unwrap_or_default();
        let built = compile_unit_to_native(native, probes, slot, script_id, CompileMode::BuildScript, depth, seed)?;
        validate()?;
        compiled = true;
        Ok(built)
    })?;
    // A follower may have waited while a leader compiled against different live files or probes.
    if !compiled {
        validate()?;
    }
    let files_digest = selector.to_owned();
    let (_, deps_digest) = inputs;
    Ok(EnsuredScript { bin_sha256, files_digest, deps_digest, producer: producer_id })
}

fn script_identity(
    name: &str,
    version: &str,
    sorted_features: &[&str],
    root: ScriptRootSource<'_>,
    deps: Option<&str>,
    producer: &str,
) -> std::string::String {
    let mut text = std::format!(
        "{}\nname {name}\nversion {version}\nfeatures {}\ntarget {}\n",
        script_unit::NATIVE_BOOTSTRAP_HEADER, sorted_features.join(","), crate::graph::TRIPLE,
    );
    text.push_str("files ");
    text.push_str(root.files_selector());
    text.push('\n');
    if let ScriptRootSource::Fetched(hex) = root {
        text.push_str("fetched-root ");
        text.push_str(hex);
        text.push('\n');
    }
    if let Some(hex) = deps {
        text.push_str("build-deps ");
        text.push_str(hex);
        text.push('\n');
    }
    text.push_str("toolchain ");
    text.push_str(&blaze_toolchain::PINNED.to_string());
    text.push('\n');
    text.push_str(script_unit::PRODUCED_ID_PREFIX);
    text.push_str(producer);
    text.push('\n');
    text.push_str(script_unit::NATIVE_SELF_LINE);
    text.push('\n');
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
            publish_build_script_module(store, &key, identity, &built.bytes, &digest, built.safety, &built.sidecar)
                .map_err(|e| SelfCompileError::StoreError(std::format!("{e}")))?;
            Ok(digest)
        },
    )
}

fn ensure_proc_macro_unit(
    native: &NativeCompile<'_>,
    dep_probes: DepScriptProbes<'_>,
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
    let NativeCompile { cx, store, graph, lock, checkout, members, producers, heap, .. } = *native;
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
    // Both identity walks must use the same pin per checkout. Retain only the
    // digests so a warm lookup never buffers the contents of the dependency tree.
    let mut checkout_digests = HashMap::<LockId, std::string::String>::new();
    let mut path_files = |pkg_id| -> Result<Option<std::string::String>, blaze_world::procs::ProcsError> {
        if let Some(digest) = checkout_digests.get(&pkg_id) {
            return Ok(Some(digest.clone()));
        }
        let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
            return Ok(None);
        };
        let pkg_dir = checkout.path().join(dir);
        let hex = blaze_proc_macro::module::package_files_digest_in(&pkg_dir, heap.alloc())
            .map_err(|error| blaze_world::procs::ProcsError::Files { at: pkg_dir, error })?;
        let digest = std::string::String::from(hex.as_str());
        checkout_digests.insert(pkg_id, digest.clone());
        Ok(Some(digest))
    };
    let identity = blaze_world::procs::identify(
        lock,
        &locked,
        &folders,
        graph,
        unit,
        compiler_id.as_str(),
        &mut path_files,
        heap.alloc(),
    )
    .map_err(|e| SelfCompileError::StoreError(std::format!("identifying proc-macro dep {} {}: {e}", unit.name.as_str(), unit.version.as_str())))?
    .map_err(|e| std::format!("proc-macro dep {} {} not identified: {e}", unit.name.as_str(), unit.version.as_str()))?;
    // The feature walker rejects a missing pin. Keep the underlying read failure as well.
    let mut read_error = None;
    let identity = identity.with_unit_features(lock, graph, unit.package, |dep_id| {
        match path_files(dep_id) {
            Ok(hex) => hex,
            Err(error) => {
                read_error = Some(SelfCompileError::StoreError(std::format!(
                    "reading proc-macro dependency {dep_id:?}: {error}"
                )));
                None
            }
        }
    }, heap.alloc());
    if let Some(error) = read_error {
        return Err(error);
    }
    let identity = identity.map_err(|e| {
        SelfCompileError::Failed(std::format!(
            "proc-macro dep {} {} features not identified: {e}", unit.name.as_str(), unit.version.as_str()
        ))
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
    ).map_err(|error| crate::macros::module_lookup_error(store, &identity, error)) {
        Ok(record) => Ok(Some(record)),
        Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => Ok(None),
        Err(error) => Err(SelfCompileError::StoreError(std::format!("reading proc-macro dep {mod_key}: {error}"))),
    };
    let record = single_flight_proc_macro(store, &mod_key, probe, || {
        let probes = dep_probes.with_expected(frozen);
        let built = compile_unit_to_native(
            native, probes, crate::engine_status::SlotHandle::NONE, pm_id, CompileMode::ProcMacro, depth,
            ReadSet::default(),
        )?;
        probes.verify_before_publish(cx, unit.name.as_str(), heap.alloc())?;
        // Report the same first changed package regardless of hash-table order.
        let mut pins: std::vec::Vec<_> = checkout_digests.iter().collect();
        pins.sort_unstable_by_key(|(pkg, _)| pkg.0);
        for (&pkg_id, digest) in pins {
            if path_pkg_files_digest(checkout, members, pkg_id)? != digest.as_str() {
                return Err(SelfCompileError::StoreError(std::format!(
                    "checkout package {pkg_id:?} changed during compilation of proc-macro {}, refusing publication",
                    unit.name.as_str()
                )));
            }
        }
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
    with_native_inputs(cx, store, checkout, inputs, |_, native| {
        let NativeCompile { graph, lock, .. } = *native;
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
                    (Source::Path { .. }, LockSource::Registry { .. } | LockSource::Git { .. })
                    | (Source::Registry { .. }, LockSource::Path | LockSource::Git { .. })
                    | (Source::Git { .. }, LockSource::Path | LockSource::Registry { .. }) => false,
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
        let built = compile_unit_to_native(native, probes, slot, pm_id, CompileMode::ProcMacro, 0, ReadSet::default())?;
        identity.with_id(|id| {
            let blaze_proc_macro::module::Source::Path { files_sha256 } = id.source else {
                return Ok(());
            };
            let unit = graph.units.get(unit_idx).ok_or_else(|| SelfCompileError::Failed(
                std::format!("proc-macro unit {unit_idx} out of range")
            ))?;
            if path_pkg_files_digest(checkout, inputs.members, unit.package)? != files_sha256 {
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
            &self.sidecar,
        )
        .map_err(|e| SelfCompileError::StoreError(std::format!("{e}")))?;
        Ok(digest)
    }
}

// Match the reader in blaze-proc-macro/src/module.rs, including helper names.
const MAX_PROC_MACRO_NAMES: usize = 65_536;
const MAX_PROC_MACRO_MACROS_BYTES: usize = 8 * 1024 * 1024;

/// Only a catalog measured from the borrowed exports can reach the staging transaction.
struct MacroCatalog(crate::guarded::Guarded<'static, blaze_own::cap::String>);

impl MacroCatalog {
    fn encode(entries: &[blaze_scope::task::ProcHarnessEntry<'_>], alloc: Alloc<'static>) -> Result<Self, SelfCompileError> {
        struct Budget(usize);

        impl core::fmt::Write for Budget {
            fn write_str(&mut self, text: &str) -> core::fmt::Result {
                self.0 = self.0.checked_sub(text.len()).ok_or(core::fmt::Error)?;
                Ok(())
            }
        }

        let mut budget = Budget(MAX_PROC_MACRO_MACROS_BYTES);
        Self::write(entries, &mut budget)?;
        let bytes = MAX_PROC_MACRO_MACROS_BYTES - budget.0;
        let text = with alloc = alloc { blaze_own::cap::String::try_with_capacity(bytes) }
            .map_err(|why| SelfCompileError::StoreError(std::format!("allocating proc-macro catalog: {why:?}")))?;
        let mut text = crate::guarded::guard(text, alloc);
        Self::write(entries, &mut text)?;
        Ok(Self(text))
    }

    fn write(
        entries: &[blaze_scope::task::ProcHarnessEntry<'_>],
        out: &mut impl core::fmt::Write,
    ) -> Result<(), SelfCompileError> {
        // Each counted name must occupy exactly one field in the module reader.
        let invalid_name = |name: &str| {
            name.is_empty() || name.bytes().any(|b| matches!(b, b' ' | b'\r' | b'\n' | b','))
        };
        let mut helpers_left = MAX_PROC_MACRO_NAMES.checked_sub(entries.len())
            .ok_or(SelfCompileError::ProcMacroNamesLimit)?;
        for (index, entry) in entries.iter().enumerate() {
            if invalid_name(entry.macro_name) {
                return Err(static_compile_err("invalid proc-macro name in export catalog"));
            }
            let kind = match entry.kind {
                ProcKind::Derive => "derive",
                ProcKind::Attr => "attr",
                ProcKind::FnLike => "bang",
            };
            write!(out, "{index} {kind} {}", entry.macro_name).map_err(|core::fmt::Error| SelfCompileError::ProcMacroBytesLimit)?;
            let mut separator = ' ';
            for helper in blaze_scope::task::ProcAttr::helper_names(entry.helpers) {
                if invalid_name(helper) {
                    return Err(static_compile_err("invalid proc-macro helper name in export catalog"));
                }
                helpers_left = helpers_left.checked_sub(1).ok_or(SelfCompileError::ProcMacroNamesLimit)?;
                write!(out, "{separator}{helper}").map_err(|core::fmt::Error| SelfCompileError::ProcMacroBytesLimit)?;
                separator = ',';
            }
            out.write_char('\n').map_err(|core::fmt::Error| SelfCompileError::ProcMacroBytesLimit)?;
        }
        Ok(())
    }
}

struct CompiledNative {
    bytes: std::vec::Vec<u8>,
    sidecar: std::vec::Vec<u8>,
    macros: MacroCatalog,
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
) -> Result<
    crate::guarded::Scratch<'a, blaze_build_script::probe::Row>,
    crate::guarded::Guarded<'a, blaze_own::cap::String>,
> using alloc: Alloc<'a> {
    use blaze_build_script::probe_ask::{Needs, feature_rows};
    use blaze_scope::lib_features::{LibFeatures, LibFeaturesOpts};

    let tc_crates = tc.crates();
    let texts = TcPackTexts { crates: tc_crates, packs: tc_packs, arena };
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    let mut seen = crate::guarded::Scratch::with_capacity(tc_crates.len());
    seen.resize(tc_crates.len(), false);
    let mut rows = crate::guarded::Scratch::new();

    for (needs, role_root) in [(Needs::Core, tc.core()), (Needs::Std, tc.std())] {
        let Some(root_idx) = role_root
            .or_else(|| tc_crates.iter().position(|u| u.name == needs.krate()))
        else {
            continue;
        };
        let mut stack = crate::guarded::Scratch::new();
        let mut phase_crates = crate::guarded::Scratch::new();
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
                .map_or(false, |text| text.contains("staged_api"));
            if !staged {
                continue;
            }
            let mut atoms = crate::guarded::Scratch::with_capacity(tc_cfg.len() + unit.features.len());
            atoms.extend_from_slice(tc_cfg);
            for &feat in unit.features {
                atoms.push(("feature", Some(feat)));
            }
            let cfg = blaze_scope::task::Cfg::from_atoms(atoms.as_slice(), alloc);
            if let Err(why) = features.scan(&texts, at, unit.root, &cfg) {
                return Err(crate::guarded::format_scratch(
                    alloc, format_args!("scan library features of `{}` for {triple}: {why}", unit.name),
                ));
            }
        }
        let listed = features.listed(alloc);
        rows.extend_from_slice(&feature_rows(
            triple,
            needs,
            listed.declared.as_slice(),
            listed.mentioned.as_slice(),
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
            if !seen_scripts.insert(up_bs) {
                continue;
            }
            if let Some(serves) = script_unit::served(graph, up_bs) {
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

/// Runs a dependency crate's build script on the host target so crates like `proc-macro2`
/// under `serde_derive` receive their exact `rustc-cfg` atoms, `OUT_DIR` files, and upstream
/// `DEP_<LINKS>_*` metadata during compilation.
#[expect(clippy::too_many_arguments, reason = "dependency build-script execution on host target")]
fn run_dep_build_script<'rows>(
    native: &NativeCompile<'_>,
    dep_probes: DepScriptProbes<'_>,
    bs_id: UnitId,
    tc_cfg: &[(std::string::String, Option<std::string::String>)],
    tc_names: &[std::string::String],
    tc_feature_rows: impl Fn() -> Result<&'rows [blaze_build_script::probe::Row], SelfCompileError>,
    given: &[script_unit::GivenRun<'_>],
    depth: u8,
) -> Result<(std::vec::Vec<u8>, Tree, ScriptRoot), SelfCompileError> {
    let NativeCompile { cx, store, graph, lock, checkout, members, producers, heap, .. } = *native;
    let host = crate::graph::TRIPLE;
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
    let package = lock.packages.get(unit.package.index()).ok_or_else(|| SelfCompileError::Failed(
        std::format!("build-script package {} out of range for {}", unit.package.index(), unit.name.as_str())
    ))?;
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
        let git = match &package.source {
            LockSource::Git { commit, .. } => Some(
                blaze_build_script::git::Oid::parse_hex(commit.as_bytes()).ok_or_else(|| {
                    SelfCompileError::Failed(std::format!("invalid locked git commit for {}", unit.name.as_str()))
                })?,
            ),
            LockSource::Registry { .. } | LockSource::Path => None,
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
    let side_cfg = with alloc = alloc {
        let mut cfg = crate::guarded::Scratch::with_capacity(tc_cfg.len());
        for (k, v) in tc_cfg {
            cfg.push(match v {
                Some(val) => CfgAtom::pair(k.as_str(), val.as_str(), alloc),
                None => CfgAtom::flag(k.as_str(), alloc),
            });
        }
        cfg.sort_unstable();
        let mut kept = 0;
        for read in 0..cfg.len() {
            if kept == 0 || cfg[read] != cfg[kept - 1] {
                cfg.swap(kept, read);
                kept += 1;
            }
        }
        cfg.truncate(kept);
        cfg
    };
    let failure = |what: &str, e: crate::scripts::ProbeSetupError| {
        SelfCompileError::HostToolUnavailable(std::format!("dep build-script {what} for {}: {e}", unit.name.as_str()))
    };
    // Try source before consulting any native index, including on a warm store.
    let script_files = || member_script_files_digest(
        lock, checkout, members, unit.package, unit.root.as_str(), unit.name.as_str(),
    );
    let features: &[&str] = frame.alloc_slice_fill_with(unit.features.len(), |i| unit.features[i].as_str());
    let spawn_setting = dep_script_spawn_setting(Some(shared.spawn_setting(cx).map_err(|e| failure("spawn pins", e))?));
    let source = if dep_probes.reflect_patches == blaze_proc_macro::hook::ComptimePatch::On
        && depth < 8
        && given.is_empty()
        && unit.kind == UnitKind::BuildScript
        && unit.root.as_str() == "build.rs"
        && unit.deps.is_empty()
        && unit.links.is_none()
    {
        let files = script_files()?;
        let inputs = blaze_proc_macro::native_unit::SourceInputs {
            host, target: host, c_mode: CMode::Deferred, spawn: &spawn_setting,
            deadline: blaze_proc_macro::native_setting::NATIVE_RUN_DEADLINE,
        };
        match blaze_proc_macro::native_unit::source_outputs(
            inputs, graph, bs_id, Some(side_cfg.as_slice()), &tree, &root, alloc,
        ) {
            blaze_proc_macro::patches::inproc_eval::InprocOutcome::Done(run) => {
                if files.is_some() && script_files()? != files {
                    return Err(SelfCompileError::StoreError(std::format!(
                        "build-script inputs changed during evaluation of {}", unit.name.as_str()
                    )));
                }
                Some(run)
            }
            blaze_proc_macro::patches::inproc_eval::InprocOutcome::Bail(_) => None,
        }
    } else {
        None
    };
    let (ran, wave_linux_native_run) = if let Some(run) = source {
        (run, None)
    } else {
        let ensured = ensure_build_script_unit(
            native, dep_probes, crate::engine_status::SlotHandle::NONE, bs_id, None, None, depth + 1,
        )?;
        let wanted = crate::script_modules::Wanted {
            script_unit: bs_id,
            ran_as: crate::scripts::RanAs::Native,
            package: unit.name.as_str(),
            version: unit.version.as_str(),
            features,
            files: Some(ensured.files_digest.as_str()),
            deps: ensured.deps_digest.as_deref(),
            expected_probes: None,
        };
        let selected = crate::script_modules::lookup_digest(store, &wanted, &ensured.producer)
            .map_err(SelfCompileError::StoreError)?;
        if selected.as_deref() != Some(ensured.bin_sha256.as_str()) {
            return Err(SelfCompileError::StoreError(std::format!(
                "selected dependency build script differs from admitted module for {}", unit.name.as_str(),
            )));
        }
        let can_skip_clang_shelf = blaze_proc_macro::native_unit::script_can_skip_clang_shelf(
            store, graph, bs_id, host,
            script_unit::NativeInputs {
                files: Some(ensured.files_digest.as_str()),
                build_deps: ensured.deps_digest.as_deref(),
                producer: ensured.producer.as_str(),
            },
            alloc,
        );
        let fs_root = shared.fs_root(cx).map_err(|e| SelfCompileError::HostToolUnavailable(e.detail.as_str().into()))?;
        let linux_fs_root = blaze_own::Share::share(&fs_root);
        let rt = dep_probes.wave.script_runtime(store, fs_root).map_err(|e| {
            let msg = blaze_text::text_in(&frame, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("ScriptRuntime init: ").put_display(&e)
            });
            SelfCompileError::HostToolUnavailable(msg.as_str().into())
        })?;
        let c_probes = shared.c_probes(cx).map_err(|e| failure("C probes", e))?;
        let rustc_probes = shared.rustc_probes(cx, Some(producers)).map_err(|e| failure("rustc probes", e))?;
        let workers = cx.workers().max(1);
        let (shared_native_run, wave_linux_native_run) = match shared.native_run_for_script(cx, workers, can_skip_clang_shelf) {
            Ok(run) => (Some(run), None),
            Err(e) if is_deferred_linux_sysroot_error(host, &e) => {
                let run = dep_probes.wave.linux_native_run_for_script(
                    cx, store, host, workers, blaze_own::Share::share(&linux_fs_root), dep_probes.host_env, heap, can_skip_clang_shelf,
                )?;
                (None, Some(run))
            }
            Err(e) => return Err(failure("native setting", e)),
        };
        let setting = Setting {
            store,
            target: host,
            host,
            table: {
                let shipped = tc_names.iter().map(std::string::String::as_str);
                let rows = blaze_world::script_setting::pinned_table(host, shipped, alloc);
                let mut table = rows.as_slice().to_vec();
                table.extend_from_slice(tc_feature_rows()?);
                table.sort_unstable_by_key(|row| row.key);
                Arc::new(table)
            },
            probes: rustc_probes,
            c_probes: c_probes.map(|cp| cp.with_cx(cx)),
            c_mode: CMode::Deferred,
            mode: Mode::Check,
            native: shared_native_run
                .as_deref()
                .map(crate::scripts::SharedNativeRun::setting)
                .or_else(|| wave_linux_native_run.as_deref().map(DepLinuxNativeRun::setting)),
            spawn_setting: Arc::new(spawn_setting),
            files_digest: Some(ensured.files_digest.as_str()),
            deps_digest: ensured.deps_digest.as_deref(),
            producer: Some(ensured.producer.as_str()),
        };
        // Run through the unified `script_unit::outputs_given` -> `native_unit::native_outputs` path
        // (exact same runner as normal `[dependencies]` build scripts in `scripts.rs`, Issue #2988)
        // so `[build-dependencies]` and proc-macro `[dependencies]` with C/asm `build.rs` (e.g.
        // `ring`, `cc`, `blake3`) receive the pinned clang `CC`/`CXX`/`AR` shelf, SDK sysroot,
        // Step-A deterministic env (`LANG=C`/`LC_ALL=C`/`TZ=UTC0`/`ZERO_AR_DATE=1`), fact shim,
        // jobserver, and `<store>/build-script/files` archive storage.
        let result = script_unit::outputs_given(
            &rt,
            &setting,
            graph,
            bs_id,
            Some(side_cfg.as_slice()),
            blaze_own::Share::share(&tree),
            blaze_own::Share::share(&root),
            given,
            alloc,
        );
        let ran = result.map_err(|e| {
            let msg = std::format!("run dep build script {}: {e}", unit.name.as_str());
            if e.is_host_environment_failure() {
                SelfCompileError::HostToolUnavailable(msg)
            } else {
                SelfCompileError::Failed(msg)
            }
        })?;
        // This caller folds outputs into a native module without publishing checkout
        // read cells. Preserve ensure's edit-during-compilation check for path scripts.
        if matches!(package.source, LockSource::Path)
            && script_files()?.as_ref().map(|(digest, _)| digest) != Some(&ensured.files_digest)
        {
            return Err(SelfCompileError::StoreError(std::format!(
                "build-script inputs changed during evaluation of {}", unit.name.as_str()
            )));
        }
        (ran, wave_linux_native_run)
    };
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
    let mut encoded = blaze_build_script::guarded::GuardedVec::new_in(alloc);
    ran.outputs.encode_into(&mut encoded);
    Ok((encoded.as_slice().to_vec(), tree, root))
}

fn compile_unit_to_native(
    native: &NativeCompile<'_>,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
    root_unit: UnitId,
    mode: CompileMode,
    depth: u8,
    seed: ReadSet,
) -> Result<CompiledNative, SelfCompileError> {
    let NativeCompile { cx, clock, store, graph, producers, heap, .. } = *native;
    let root = graph.units.get(root_unit.index()).ok_or_else(|| {
        SelfCompileError::Failed(std::format!("native root unit {} out of range", root_unit.0))
    })?;
    let workspace = native.checkout.path();
    let package = native.members.iter().find(|(id, _, _)| *id == root.package)
        .map(|(_, dir, _)| workspace.join(dir));
    let reads = NativeReads::new(package, workspace.to_path_buf(), seed)?;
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
                    let kind_ord = u8::from(du.kind == UnitKind::ProcMacro);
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
    let mut dep_pm_records = with alloc = resolve_alloc { crate::guarded::Scratch::new() };
    for &uid in unit_order.iter() {
        if uid == root_unit {
            continue;
        }
        if graph.units.get(uid.index()).map_or(false, |u| u.kind == UnitKind::ProcMacro) {
            let (pm_key, record, pkg, ver) = ensure_proc_macro_unit(native, dep_probes, uid, depth + 1)?;
            with alloc = resolve_alloc { dep_pm_records.push((uid, pm_key, record, pkg, ver)); }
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
        (None, _) | (_, None) => None,
    };
    let mut dep_pm_keys_by_unit: blaze_own::BTreeMap<UnitId, CrateItemKey, Alloc<'_>> =
        blaze_own::BTreeMap::new_in(resolve_alloc);
    if let Some(hook) = pm_hook.as_mut() {
        dep_pm_records.as_mut_slice().reverse();
        while let Some((uid, pm_key, record, pkg, ver)) = dep_pm_records.pop() {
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

    let outlines = crate::front_load::SharedPackOutlines::new(heap);
    let mut starts = OwnVec::new_in(heap.shared());
    // Keep the owning vector off the bump so dropping it releases the cached Arcs.
    let mut packages = std::vec::Vec::new();
    let result = compile_unit_in(
        native,
        &reads,
        dep_probes,
        slot,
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
        &outlines,
        &mut starts,
        &mut packages,
        &frame,
        &infer_frame,
        &arena,
        bump,
    );
    // The source trait can only return None. Prefer the actual read failure to
    // a downstream missing-module diagnostic, even if compilation failed.
    reads.check_error()?;
    let result = result?;

    if let Some(hook) = pm_hook.as_ref() {
        let _ = hook.keep_all();
    }
    Ok(result)
}

fn unit_closure_needs_bstd(graph: &UnitGraph<'_>, unit_order: &[UnitId]) -> bool {
    unit_order.iter().any(|uid| {
        graph.units.get(uid.index()).map_or(false, |u| {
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
                    key_buf.extend_from_slice(&native_edition_bytes(u.edition));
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
                            all_deps_shareable &= *shareable.get(dep_pos)
                                .ok_or_else(|| static_compile_err("missing native dependency sharing flag"))?;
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
                    *shareable.get_mut(pos).ok_or_else(|| static_compile_err("missing native sharing flag"))? = is_shareable_dep;
                    *keys.get_mut(pos).ok_or_else(|| static_compile_err("missing native key slot"))? =
                        Some(CrateItemKey(ContentId::of("blaze native unit 2", key_buf.as_slice())));
                    *visited.get_mut(pos).ok_or_else(|| static_compile_err("missing native visit slot"))? = 2;
                    continue;
                }
                let visit = visited.get_mut(pos).ok_or_else(|| static_compile_err("missing native visit slot"))?;
                if *visit != 0 {
                    continue;
                }
                *visit = 1;
                stack.push((pos, true));
                for dep in u.deps.iter() {
                    let Some(&dep_pos) = unit_to_pos.get(&dep.unit) else { continue };
                    if visited.get(dep_pos) == Some(&0) {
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
    native: &NativeCompile<'a>,
    reads: &'a NativeReads,
    dep_probes: DepScriptProbes<'_>,
    slot: crate::engine_status::SlotHandle<'_>,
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
    outlines: &'a crate::front_load::SharedPackOutlines,
    starts: &'a mut OwnVec<SharedLocalStarts, SharedAlloc<'static>>,
    packages: &'a mut std::vec::Vec<CallerPackage>,
    frame: &'a Frame,
    infer_frame: &'a Frame,
    arena: &'a Arena,
    bump: Bump<'a>,
) -> Result<CompiledNative, SelfCompileError> {
    let NativeCompile { cx, clock, store, graph, lock, members, producers, heap, .. } = *native;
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
    let tc_feature_rows = || {
        let cfg_refs = with alloc = alloc {
            let mut cfg = crate::guarded::Scratch::with_capacity(tc_cfg_owned.len());
            cfg.extend_from_iter(tc_cfg_owned.iter().map(|(n, v)| (n.as_str(), v.as_deref())));
            cfg
        };
        dep_probes.wave.host_feature_rows_once(
            cx,
            host_triple,
            tc,
            tc_packs.as_slice(),
            cfg_refs.as_slice(),
            arena,
            alloc,
            heap.shared(),
        )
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
            native,
            dep_probes,
            bs_id,
            &tc_cfg_owned,
            &tc_names,
            &tc_feature_rows,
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
    let total_crates = tc_base.checked_add(tc_crates.len()).ok_or_else(|| static_compile_err("native crate count overflow"))?;

    let mut crates = with alloc = alloc { crate::guarded::Scratch::with_capacity(total_crates) };
    let mut origins: OwnVec<CrateOrigin<'a>, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut env_facts: OwnVec<Option<EnvFacts<'a>>, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut editions: OwnVec<Edition, Bump<'a>> = OwnVec::with_capacity_in(total_crates, bump);
    let mut proc_keys: OwnVec<(usize, CrateItemKey), Bump<'a>> = OwnVec::new_in(bump);

    let base_cfg = with alloc = alloc {
        let mut cfg = crate::guarded::Scratch::with_capacity(tc_cfg_owned.len() + 2);
        for (n, v) in &tc_cfg_owned {
            cfg.push((&*bump.alloc_str(n), v.as_deref().map(|s| &*bump.alloc_str(s))));
        }
        cfg.push(("debug_assertions", None));
        cfg
    };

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
                let pkg_dir = if uid == root_unit {
                    reads.package.clone().ok_or_else(|| static_compile_err("missing native package root"))?
                } else {
                    let path = reads.workspace.join(dir);
                    path.canonicalize().map_err(|e| {
                        SelfCompileError::StoreError(std::format!("resolving native package {}: {e}", path.display()))
                    })?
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
                                ws_dir: reads.workspace.clone(),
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
        if let Some(pm_idx) = pm_tc_crate_idx.filter(|_| {
            unit_implicit.proc_macro && !deps.iter().any(|(name, _)| *name == "proc_macro")
        }) {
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
        let input = CrateInput {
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
        };
        with alloc = alloc { crates.push(input); }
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
        let input = CrateInput {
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
        };
        with alloc = alloc { crates.push(input); }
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
        let input = CrateInput {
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
        };
        with alloc = alloc { crates.push(input); }
        let view = *tc_packs.get(tc_idx).ok_or_else(|| static_compile_err("missing native toolchain pack"))?;
        origins.push(CrateOrigin::Toolchain { view, prefix: u.shown_from });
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
    reads.bind_external(origins.iter().filter_map(|origin| match origin {
        CrateOrigin::Checkout { pkg_dir, .. } => Some(pkg_dir.as_path()),
        CrateOrigin::Virtual { .. } | CrateOrigin::Pack { .. } | CrateOrigin::Toolchain { .. } => None,
    }))?;
    packages.resize_with(origins.len(), OnceLock::new);
    let frozen_sources: &'a FrozenNativeSources<'a, 'a> = frame.alloc(FrozenNativeSources {
        reads,
        origins: origins.into_bump_slice(),
        packages: packages.as_slice(),
        env_facts: env_facts.into_bump_slice(),
        editions: editions.into_bump_slice(),
        proc_keys: proc_keys.into_bump_slice(),
        procs: pm_hook,
        heap,
    });

    let exported_macros;
    let mut kept_names: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_names_proofs: OwnVec<names_record::Verified<'a>, Bump<'a>> =
        OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_items: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_items_proofs: OwnVec<items_record::VerifiedItems<'a>, Bump<'a>> =
        OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_proc_macros: OwnVec<bool, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_files: OwnVec<&'a [(&'a str, &'a str)], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut solved_files: OwnVec<&'a [items_record::CurrentFile<'a>], Bump<'a>> =
        OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_tc_packs: OwnVec<Option<PackView<'a>>, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_expansions: OwnVec<&'a [(LibKey, &'a str)], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_origins: OwnVec<&'a [(LibKey, &'a [u8])], Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_mapped_expansions: OwnVec<Option<&'a [u8]>, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut kept_link_tables: OwnVec<&'a [u8], Bump<'a>> = OwnVec::with_capacity_in(unit_order.len(), bump);
    // The host prefix always identifies the shared toolchain shard. A no_core
    // root omits it from lookup without reclassifying any crate for caching.
    let mut providers = OwnVec::with_capacity_in(crates.len(), bump);
    providers.extend(tc_base..crates.len());
    let host_count = providers.len();

    {
        let scope_frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
            .map_err(|_| SelfCompileError::StoreError("failed to reserve native scope frame".into()))?;
        let scope_erased = Erased::new(&scope_frame);
        let scope_bump = scope_erased.bump();
        let scope_alloc = scope_erased.handle();

        let tc_keys = with alloc = scope_alloc {
            let mut ks = crate::guarded::Scratch::with_capacity(tc_crates.len());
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
            let par = CompilePar::new()?;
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

        let exports = match (mode, solved.first()) {
            (CompileMode::ProcMacro, Some(Solved::Solved(root_scope))) => root_scope.names.proc_exports.as_slice(),
            (CompileMode::ProcMacro, None | Some(Solved::Found { .. })) => {
                return Err(static_compile_err("missing solved proc-macro root"));
            }
            (CompileMode::BuildScript, _) => &[],
        };
        exported_macros = MacroCatalog::encode(exports, heap.alloc())?;

        // Freeze records into `frame` so `scope_frame` drops cleanly before native codegen.
        let _freeze_span = cx.span("native compile: freeze records");
        let shared_alloc = heap.shared();
        let mut keep_records = |names: &'a [u8], items: &'a [u8]| -> Result<(), SelfCompileError> {
            let krate = kept_names.len();
            let names_proof = names_record::Verified::check_header(names)
                .map_err(|why| std::format!("native crate {krate} names header: {why:?}"))?;
            let items_proof = items_record::VerifiedItems::check_header(items)
                .map_err(|why| std::format!("native crate {krate} items header: {why:?}"))?;
            if !crates.get(krate).map_or(false, |c| c.key == names_proof.key() && c.key == items_proof.key()) {
                return Err(std::format!("native record owner mismatch for crate {krate}").into());
            }
            kept_names.push(names);
            kept_names_proofs.push(names_proof.bind_bump_cache(bump));
            kept_items.push(items);
            kept_items_proofs.push(items_proof);
            Ok(())
        };
        for (krate, entry) in solved.iter().enumerate() {
            let tc_pack = match krate.checked_sub(tc_base) {
                Some(idx) => Some(*tc_packs.get(idx).ok_or_else(|| static_compile_err("missing solved toolchain pack"))?),
                None => None,
            };
            kept_tc_packs.push(tc_pack);
            let is_pm = crates.get(krate).map_or(false, |c| c.implicit.proc_macro);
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
                    keep_records(names_bytes, items_bytes)?;
                    let link_table_slice: Option<&'a [u8]> = if krate < unit_order.len() {
                        let lt_buf = blaze_ladder::native_links::scope_table(c, scope_bump)
                            .map_err(|e| SelfCompileError::Failed(std::format!("native link table for `{}`: {e:?}", c.name)))?;
                        let lt = bump.alloc_slice_copy(lt_buf.as_slice());
                        kept_link_tables.push(lt);
                        Some(lt)
                    } else {
                        None
                    };
                    let files_slice: &'a [(&'a str, &'a str)] = if krate >= tc_base {
                        solved_files.push(&[]);
                        &[]
                    } else {
                        let mut f_vec: OwnVec<(&'a str, &'a str), Bump<'a>> =
                            OwnVec::with_capacity_in(c.files.len(), bump);
                        let mut current = OwnVec::with_capacity_in(c.files.len(), bump);
                        for (index, f) in c.files.iter().enumerate() {
                            let file = u32::try_from(index).map_err(|_| static_compile_err("native file index exceeds u32"))?;
                            let text: &'a str = bump.alloc_str(f.text);
                            current.push(items_record::CurrentFile::from_outline(file, text, &f.outline, bump)
                                .map_err(|why| std::format!("freeze FileItems for {} in {}: {why:?}", f.path, c.name))?);
                            f_vec.push((bump.alloc_str(f.package.as_str()), text));
                        }
                        solved_files.push(current.into_bump_slice());
                        f_vec.sort_unstable_by_key(|(p, _)| *p);
                        f_vec.dedup_by_key(|(p, _)| *p);
                        f_vec.into_bump_slice()
                    };
                    kept_files.push(files_slice);

                    let mut expansions = blaze_own::BTreeMap::new_in(scope_alloc);
                    for (call, e) in c.expansions.iter() {
                        if let Some(m) = e.made.as_ref() {
                            let bytes: &[u8] = match &m.origins {
                                Ok(b) => b,
                                Err(_) => &[],
                            };
                            expansions.insert(*call, (m.text, bytes));
                        }
                    }
                    let mut e_vec: OwnVec<(LibKey, &'a str), Bump<'a>> =
                        OwnVec::with_capacity_in(expansions.len(), bump);
                    let mut o_vec: OwnVec<(LibKey, &'a [u8]), Bump<'a>> =
                        OwnVec::with_capacity_in(expansions.len(), bump);
                    for (&call, &(text, bytes)) in expansions.iter() {
                        e_vec.push((call, bump.alloc_str(text)));
                        o_vec.push((call, bump.alloc_slice_copy(bytes)));
                    }
                    let exp_slice: &'a [(LibKey, &'a str)] = e_vec.into_bump_slice();
                    let orig_slice: &'a [(LibKey, &'a [u8])] = o_vec.into_bump_slice();
                    kept_expansions.push(exp_slice);
                    kept_origins.push(orig_slice);
                    kept_mapped_expansions.push(None);

                    // link_table_slice exists only for units below unit_order.len().
                    let cacheable = link_table_slice
                        .filter(|_| shareable_deps.get(krate) == Some(&true))
                        .zip(crates.get(krate));
                    if let Some((lt, input)) = cacheable {
                        let Some((exports, inner, read)) = wave_kept.take_made(krate) else { continue };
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
                    solved_files.push(&[]);
                    if let Some(cached) = wave_kept.hit(krate).filter(|_| krate < unit_order.len()) {
                        keep_records(aligned(cached.names.as_ref(), bump), aligned(cached.items.as_ref(), bump))?;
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
                    keep_records(names_bytes, items_bytes)?;
                    kept_files.push(&[]);
                    kept_expansions.push(&[]);
                    kept_origins.push(&[]);
                    kept_mapped_expansions.push(Some(exp_v2));
                }
            }
        }

        // unit_order includes helpers used only by dependency proc macros. Stop
        // at those macros so their private lang items cannot clash with ours.
        let linked = blaze_ladder::front2::linked::Linked::closure(
            unit_order.len(), &[0], scope_alloc,
            |at, link| {
                let krate = crates.get(at).ok_or_else(|| static_compile_err("missing native linked crate"))?;
                for &(_, dep) in krate.deps {
                    if dep < unit_order.len() {
                        link(dep);
                    }
                }
                Ok::<(), SelfCompileError>(())
            },
            |at| kept_proc_macros.get(at).copied().ok_or_else(|| static_compile_err("missing native proc-macro flag")),
        )?
        .map_err(|why| std::format!("native lang providers: {why}"))?;
        for at in linked.crates() {
            let proof = *kept_items_proofs.get(at).ok_or_else(|| static_compile_err("missing native item proof"))?;
            let items = items_record::ItemsRecord::from_verified(proof, alloc);
            if items.langs() != 0 || items.may_write_incoherent() {
                providers.push(at);
            }
        }
    }
    let providers: &'a [usize] = providers.into_bump_slice();
    let toolchain_crates = providers.get(..host_count).ok_or_else(|| static_compile_err("missing native host providers"))?;
    let root_proof = *kept_names_proofs.first().ok_or_else(|| static_compile_err("missing native root names"))?;
    let no_core = names_record::NamesRecord::open(root_proof).crate_root().head().no_core;
    let lang_crates = if no_core {
        providers.get(host_count..).ok_or_else(|| static_compile_err("missing native language providers"))?
    } else {
        providers
    };

    let mut keys: OwnVec<CrateItemKey, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    let mut crate_names: OwnVec<&'a str, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
    for c in crates.iter() {
        keys.push(c.key);
        crate_names.push(bump.alloc_str(c.name));
    }
    let keys_slice: &'a [CrateItemKey] = keys.into_bump_slice();
    let crate_names_slice: &'a [&'a str] = crate_names.into_bump_slice();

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

    for _ in 0..crates.len() {
        starts.push(SharedLocalStarts::new(heap.shared()));
    }
    let frozen_kept: &'a FrozenKeptRecords<'a> = frame.alloc(FrozenKeptRecords {
        reads,
        outlines,
        starts: starts.as_slice(),
        names: kept_names.into_bump_slice(),
        names_proofs: kept_names_proofs.into_bump_slice(),
        items: kept_items.into_bump_slice(),
        items_proofs: kept_items_proofs.into_bump_slice(),
        proc_macros: kept_proc_macros.into_bump_slice(),
        files: kept_files.into_bump_slice(),
        solved_files: solved_files.into_bump_slice(),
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

    let mut shareable_dep_edges = with alloc = alloc { crate::guarded::Scratch::new() };
    for (pos, &uid) in unit_order.iter().enumerate() {
        if !shareable_deps.get(pos).copied().unwrap_or(false) {
            continue;
        }
        if let Some(u) = graph.units.get(uid.index()) {
            for dep in u.deps.iter() {
                let Some(&dep_pos) = unit_to_pos.get(&dep.unit) else { continue };
                if shareable_deps.get(dep_pos) == Some(&true) {
                    with alloc = alloc { shareable_dep_edges.push((pos, dep_pos)); }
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
        toolchain_crates,
        lang_crates,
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
        dep_probes.worker_budget,
        dep_probes.wave,
        live_slot,
        frame,
        bump,
        alloc,
        heap,
    )?;

    Ok(CompiledNative { bytes, sidecar: reads.finish()?, macros: exported_macros, safety: published_safety })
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
            if let Some(u) = unit_order.get(pos).and_then(|uid| graph.units.get(uid.index())) {
                for dep in u.deps.iter() {
                    let Some(&dep_pos) = unit_to_pos.get(&dep.unit) else { continue };
                    if seen.get(dep_pos) == Some(&false) {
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

type NativeCrateRow = ([u8; 8], CrateItemKey, bool, bool, u16);

/// Pure host keys are identical in both modes. Mode-sensitive records use the
/// requesting mode's overlay, including immutable registry dependencies.
struct NativeToolchainBodyIds<'a> {
    /// Sorted by 8-byte crate prefix:
    /// `(prefix, crate_key, is_shareable, is_strict_toolchain, shareable_slot)`.
    crates: crate::guarded::Scratch<'a, NativeCrateRow>,
    /// Shareable dep crate keys indexed by `shareable_slot` (`0..shareable_keys.len()`).
    shareable_keys: crate::guarded::Scratch<'a, CrateItemKey>,
    /// Transitive dependency reachability bitset over `0..shareable_keys.len()`:
    /// bit `dep_slot` is set in row `src_slot` iff `src_slot` equals or transitively depends on
    /// `dep_slot`. Flat `[num_shareable * reach_words]` slab, one word per 64 slots rounded up.
    shareable_reach: crate::guarded::Scratch<'a, u64>,
    reach_words: usize,
    mode: CompileMode,
    tc_id: ToolchainId,
    producers_digest: ContentId,
    toolchain_read: BodyRead,
}

struct NativeBodyIdsConfig<'c> {
    keys: &'c [CrateItemKey],
    toolchain_crates: &'c [usize],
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
                toolchain_crates: lang_crates,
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
            toolchain_crates,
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
                let is_tc = toolchain_crates.contains(&idx);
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
            let reach_words = num_shareable / 64 + usize::from(num_shareable % 64 != 0);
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
                        .map_or(false, |w| (*w & kbit) != 0);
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
        prod_h.part(&native_edition_bytes(builder.edition));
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
        Self::lookup_crate(self.crates.as_slice(), item)
    }

    fn lookup_crate(crates: &[NativeCrateRow], item: ItemKey) -> Option<(CrateItemKey, bool, bool, u16)> {
        let prefix = item_crate_prefix(item);
        let idx = crates.binary_search_by_key(&prefix, |&(p, _, _, _, _)| p).ok()?;
        // An ambiguous prefix cannot establish toolchain ownership.
        if crates.get(idx + 1).map_or(false, |r| r.0 == prefix)
            || idx.checked_sub(1).and_then(|prev| crates.get(prev)).map_or(false, |r| r.0 == prefix)
        {
            return None;
        }
        let &(_, key, is_shareable, is_tc, slot) = crates.get(idx)?;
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
            .map_or(false, |w| (*w & (1u64 << (t % 64))) != 0)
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
            Some((_, false, _, _)) | None => CodeClass::Program,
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
        if symbol.map_or(true, |s| !is_compiler_emitted_outside_symbol(s)) {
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
                    } else if !self.touched_slots.iter().take(self.touched_len).any(|&seen| seen == slot) {
                        if let Some(dst) = self.touched_slots.get_mut(self.touched_len) {
                            *dst = slot;
                            self.touched_len += 1;
                        } else {
                            self.overflowed_slots = true;
                        }
                    }
                }
                Some((_, false, _, _)) | None => {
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
                | ReadKind::Static | ReadKind::Abi | ReadKind::Nounwind | ReadKind::FnMode | ReadKind::TrackCaller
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
    match ids.dominator_of_shareable_slots(cls.touched_slots.get(..cls.touched_len)?) {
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
    owner_name: crate::guarded::Guarded<'static, blaze_own::cap::Vec<u8>>,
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
            owner_name: crate::guarded::guard(blaze_own::cap::Vec::new(), heap_alloc),
        }
    }

    // Both Publish and Retain finish with point(), but Retain can skip put().
    // Poly bytes have no independently proven owner. Keep that pair local.
    fn set_next_put_owner(&mut self, owner: ItemKey, name: &[u8], poly: Option<&PolyCanonicalArtifact>) {
        self.publication = if poly.is_some() { Publication::Poly(owner) } else { Publication::Ordinary(owner) };
        with alloc = self.owner_name.1 {
            self.owner_name.0.clear();
            self.owner_name.0.extend_from_slice(name);
        }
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
                classify_entry_shard(owner, self.owner_name.0.as_slice(), bytes, self.ids)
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
        if let Some(shard) = shard.filter(|_| class == CodeClass::Toolchain) {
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
}

impl ExportRunner for NativeExportRunner<'_> {
    // The legacy methods cannot report failed joins. Keep them entirely inline.
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        SequentialExportRunner.for_each_chunk_mut(out, min_chunk, f);
    }

    fn try_for_each_chunk_mut<T: Send, F>(
        &self, out: &mut [T], min_chunk: usize, f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        let min_chunk = min_chunk.max(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if active <= 1 || out.len() <= min_chunk {
            if !out.is_empty() {
                f(0, out);
            }
            return Ok(());
        }
        let max_chunks = (out.len() / min_chunk).max(1);
        let num_chunks = active.min(max_chunks);
        if num_chunks <= 1 {
            f(0, out);
            return Ok(());
        }
        let chunk_len = out.len() / num_chunks + usize::from(out.len() % num_chunks != 0);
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
        let joined = crate::build::join_export_workers(self.cx, handles);
        joined.and(scope.join(self.cx)).map_err(crate::build::runner_error)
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
        SequentialExportRunner.map_splits_mut(buf, splits, results, f);
    }

    fn try_map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        crate::build::validate_splits(buf.len(), splits, results.len())?;
        let num_parts = splits.len().saturating_sub(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if active <= 1 || num_parts <= 1 {
            SequentialExportRunner.map_splits_mut(buf, splits, results, f);
            return Ok(());
        }
        let num_workers = active.min(num_parts);
        let parts_per_worker = num_parts / num_workers + usize::from(num_parts % num_workers != 0);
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
            // w_start < w_end <= num_parts == splits.len() - 1.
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
        let joined = crate::build::join_export_workers(self.cx, handles);
        joined.and(scope.join(self.cx)).map_err(crate::build::runner_error)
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
) -> Result<(CodeSymbol, crate::guarded::Scratch<'a, u8>), SelfCompileError> {
    with alloc = alloc {
        let mut name = crate::guarded::Scratch::with_capacity(20);
        encode_instance_into(item, List::EMPTY, PTys::EMPTY, &mut name)
            .map_err(|e| SelfCompileError::Failed(std::format!("encode instance name: {e}")))?;
        Ok((fn_symbol_of_name(name.as_slice()), name))
    }
}

fn code_touches_tls(view: &RecordView<'_>, getter: CodeSymbol, descriptor: CodeSymbol) -> bool {
    for i in 0..view.targets() {
        let t = view.target(i);
        match t.space {
            Space::Tls => return true,
            Space::Func if t.symbol == getter => return true,
            Space::Static if t.symbol == descriptor => return true,
            Space::Func | Space::Static | Space::Vtable | Space::Outside | Space::WeakOutside => {}
        }
    }
    false
}

/// Position-bearing rows come first in dispatch order. Claim them individually so a short
/// expensive prefix cannot strand all the other workers. Batch the cheaper tail.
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

#[cold]
fn compile_err_display(shared: SharedAlloc<'static>, prefix: &str, err: &dyn core::fmt::Display) -> SelfCompileError {
    compile_err_with(shared, |out| {
        use blaze_text::{PutDisplay as _, Writes as _};
        out.str(prefix).put_display(err)
    })
}

type NativePosition = Result<(u32, u32), PositionError>;
type NativePositionSlot = OwnArc<bstd::sync::Once<NativePosition>, SharedAlloc<'static>>;
type NativePositionKey = (Option<CrateItemKey>, ItemKey, u32);

#[derive(Clone, Debug, PartialEq, Eq)]
enum PositionError {
    Source(blaze_ladder::seam::PositionGap),
    Records(std::string::String),
    Wait(bstd::sync::OnceError<core::convert::Infallible>),
}

impl core::fmt::Display for PositionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Source(gap) => core::fmt::Display::fmt(gap, f),
            Self::Records(why) => f.write_str(why),
            Self::Wait(why) => core::fmt::Display::fmt(why, f),
        }
    }
}

/// 16-way sharded cross-worker L2 cache of resolved `(ItemKey, site) -> (line, col)` source
/// positions during parallel native module row assembly. Each worker checks its lock-free L1 map
/// first and falls back here on miss before invoking `Records::source_position` (which is a pure
/// function of immutable `FrozenKeptRecords`, keeping output 100% deterministic; Rule 25).
struct SharedNativePosCache {
    shared: SharedAlloc<'static>,
    shards: [BlazeLock<Map<NativePositionKey, NativePositionSlot, FixedState, SharedAlloc<'static>>>;
        NATIVE_POS_CACHE_SHARDS],
}

impl SharedNativePosCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            shared,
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
    fn resolve(
        &self,
        cx: &bstd::cx::Cx,
        toolchain: Option<CrateItemKey>,
        item: ItemKey,
        site: u32,
        resolve: impl FnOnce() -> NativePosition,
    ) -> Result<(u32, u32), PositionError> {
        // Never hold a shard while loading a file, building local starts or waiting.
        let slot = {
            let mut shard = self.shards[Self::shard_index(item, site)].lock();
            OwnArc::clone(shard.entry((toolchain, item, site)).or_insert_with(|| {
                OwnArc::new_in(bstd::sync::Once::new("native_compile.assemble.position"), self.shared)
            }))
        };
        // Module-local errors deduplicate within a single assembly. A failed reader must
        // leave the wave slot empty so a different module can retry with its own reader.
        let position = slot.get_or_make(cx, |_| {
            if toolchain.is_some() { resolve().map(Ok) } else { Ok(resolve()) }
        }).map_err(|why| match why {
            bstd::sync::OnceError::Stopped(stop) => PositionError::Wait(bstd::sync::OnceError::Stopped(stop)),
            bstd::sync::OnceError::Failed { error, .. } => error,
        })?;
        position.clone()
    }
}

#[derive(Clone, Copy)]
struct NativeAssembleInput<'r, 'a> {
    symbol: CodeSymbol,
    tabled: ItemKey,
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

    fn toolchain_cache(&self, item: ItemKey) -> Option<(&SharedNativePosCache, CrateItemKey)>;

    fn resolve_position<'w>(
        &'w self,
        worker: &mut Self::Worker<'w>,
        item: ItemKey,
        site: u32,
        row_alloc: Alloc<'_>,
    ) -> NativePosition;
}

struct FrozenNativePosSource<'a> {
    crates: &'a [NativeCrateRow],
    toolchain_positions: &'a SharedNativePosCache,
    keys: &'a [CrateItemKey],
    crate_names: &'a [&'a str],
    kept: &'a FrozenKeptRecords<'a>,
}

impl<'a> NativePosSource for FrozenNativePosSource<'a> {
    type Worker<'w>
        = &'w Records<'w>
    where
        Self: 'w;

    fn toolchain_cache(&self, item: ItemKey) -> Option<(&SharedNativePosCache, CrateItemKey)> {
        let (key, _, strict_toolchain, _) = NativeToolchainBodyIds::lookup_crate(self.crates, item)?;
        strict_toolchain.then_some((self.toolchain_positions, key))
    }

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
        row_alloc: Alloc<'_>,
    ) -> NativePosition {
        let result = worker.source_position(item, site, row_alloc);
        if let Some(why) = worker.first_failure() {
            return Err(PositionError::Records(std::format!("{why}")));
        }
        result.map_err(PositionError::Source)
    }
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
            if let Some(name) = t.space.is_outside().then(|| view.name(t.symbol)).flatten()
                .filter(|_| !outside.iter().any(|(s, _)| *s == t.symbol))
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(NativeAssembledDatum { target, bytes: view.bytes(), align, words, outside, place })
}

fn materialize_native_record<'r, E: core::fmt::Display>(
    bytes: &'r [u8],
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), E>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledRecord<'r>, SelfCompileError> {
    let mut encoded_tmp = with alloc = scratch { crate::guarded::Scratch::new() };
    let out = with alloc = scratch {
        materialize_record_bytes(bytes, |item, site| source(ItemKey(item), site), &mut encoded_tmp)
    }
    .map_err(|err| match err {
        MaterializeRecordError::Decode(why) => {
            compile_err_display(shared, "decode code record: ", &why)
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
            compile_err_display(shared, "materialize code record seal: ", &why)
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
///    `pos_cache` hits and `Records::file_now` text across nearby claims,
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
            (None, _) | (_, None) => a.cmp(&b),
        }
    });
    order
}

/// Decodes, materializes, verifies Layer-3 safety, checks TLS references, and extracts static/TLS/
/// vtable datums for one walked row. Shared verbatim by both serial and parallel assembly paths.
fn assemble_one_native_row<'r, E: core::fmt::Display>(
    input: &NativeAssembleInput<'r, '_>,
    module_name: &str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    resolve_pos: impl FnMut(ItemKey, u32) -> Result<(u32, u32), E>,
    row_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledRow<'r>, SelfCompileError> {
    let symbol = input.symbol;
    let entry_bytes = input.payload;
    let rec_bytes = statics::entry_record(entry_bytes)
        .map_err(|why| compile_err_display(shared, "decode entry record: ", &why))?;
    let mut datums: OwnVec<NativeAssembledDatum<'r>, SharedAlloc<'static>> = OwnVec::new_in(shared);
    let mut decode_datum = |target, bytes: &'r [u8]| -> Result<(), SelfCompileError> {
        let view = DatumView::read(bytes)
            .map_err(|why| compile_err_display(shared, "decode datum record: ", &why))?;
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
                        compile_err_display(shared, "materialize code record read back: ", &why)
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
        |why| compile_err_display(shared, "decode vtable entry: ", &why),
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
    shared: SharedAlloc<'static>,
    position_rows: usize,
    chunk_size: usize,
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
            (self.position_rows != 0)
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
                while self.step_chunk(cx, wf, &mut worker, row_frame.as_mut(), &mut local, &mut emit)? {
                    if cx.check().is_err() {
                        return Err(SelfCompileError::TimedOut(blaze_own::String::from_str_in(
                            "native assemble worker cancelled or timed out",
                            self.shared,
                        )));
                    }
                    if wf.map_or(false, |f| f.used() > NATIVE_ASSEMBLE_WORKER_RESET) {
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
        cx: &bstd::cx::Cx,
        worker_frame: Option<&'w Frame>,
        worker: &mut Option<P::Worker<'w>>,
        mut row_frame: Option<&mut Frame>,
        local: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
        mut emit: impl FnMut(usize, NativeRowResult<'r>),
    ) -> Result<bool, SelfCompileError> {
        let claim = self.next.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        let (start, width) = if self.parallel.is_some() && claim < self.position_rows {
            (claim, 1)
        } else {
            let prefix = if self.parallel.is_some() { self.position_rows } else { 0 };
            (prefix.saturating_add((claim - prefix).saturating_mul(self.chunk_size)), self.chunk_size)
        };
        let end = start.saturating_add(width).min(self.inputs.len());
        for slot in start..end {
            let idx = match self.parallel {
                Some((order, _)) => *order.get(slot)
                    .ok_or_else(|| static_compile_err("missing native assembly dispatch slot"))?,
                None => slot,
            };
            let input = self.inputs.get(idx)
                .ok_or_else(|| static_compile_err("native assembly row out of range"))?;
            let mut assemble = |scratch: Alloc<'_>| {
                assemble_one_native_row(
                    input,
                    self.module_name,
                    self.tls_getter_sym,
                    self.tls_desc_sym,
                    |item, site| -> Result<_, PositionError> {
                        if let Some(&pos) = local.get(&(item, site)) {
                            return Ok(pos);
                        }
                        let mut resolve = || {
                            let wf = worker_frame.ok_or(PositionError::Source(blaze_ladder::seam::PositionGap::Unanswered))?;
                            let state = worker.get_or_insert_with(|| self.pos_source.open_worker(wf));
                            let result = self.pos_source.resolve_position(state, item, site, scratch);
                            // A reader's log invalidates all subsequent answers. Never let a
                            // previous row's failure become another key's shared result.
                            if matches!(&result, Err(PositionError::Records(_))) {
                                *worker = None;
                            }
                            result
                        };
                        let pos = match (self.pos_source.toolchain_cache(item), self.parallel) {
                            (Some((cache, key)), _) => cache.resolve(cx, Some(key), item, site, resolve)?,
                            (None, Some((_, l2))) => l2.resolve(cx, None, item, site, resolve)?,
                            (None, None) => resolve()?,
                        };
                        local.insert((item, site), pos);
                        Ok(pos)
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
        Ok(start < end)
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
#[expect(clippy::too_many_arguments, reason = "parallel native row assembly driver over immutable inputs, worker budget, and position source")]
fn assemble_native_rows<'r, 'a, P: NativePosSource>(
    cx: &bstd::cx::Cx,
    workers: core::num::NonZeroU32,
    inputs: &[NativeAssembleInput<'r, 'a>],
    module_name: &str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    pos_source: &P,
    shared: SharedAlloc<'static>,
) -> Result<OwnVec<NativeRowResult<'r>, SharedAlloc<'static>>, SelfCompileError> {
    let _assemble_span = cx.span("native compile: assemble records");
    let row_count = inputs.len();
    if row_count == 0 {
        return Ok(OwnVec::new_in(shared));
    }
    let position_rows = inputs.iter().filter(|i| i.has_positions).count();
    let active = usize::try_from(workers.get().min(cx.workers()))
        .map_err(|_| static_compile_err("native assembly worker count exceeds usize"))?;
    let worker_count = active.min(row_count).max(1);
    let chunk_size = (row_count / worker_count).clamp(1, NATIVE_ASSEMBLE_CHUNK_SIZE);

    let parallel = worker_count > 1;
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
        shared,
        position_rows,
        chunk_size,
        parallel: dispatch.as_ref().map(|(order, cache)| (order.as_slice(), cache)),
        next: bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0)),
    };
    if !parallel {
        let mut out = OwnVec::with_capacity_in(row_count, shared);
        assembly.run_worker(cx, |_, row| out.push(row))?;
        return Ok(out);
    }

    let assembly = &assembly;
    let est_per_worker = row_count / worker_count + usize::from(row_count % worker_count != 0);
    let scope = cx.scope();
    scope.narrow_workers(workers, bstd::task::Class::Foreground);
    let mut handles = OwnVec::with_capacity_in(worker_count - 1, shared);
    for _ in 1..worker_count {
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
    // The coordinator counts toward the cap. Do useful work while the children run,
    // and always join them, including when the coordinator's own batch fails.
    let mut part = OwnVec::with_capacity_in(est_per_worker, shared);
    let mut infra_err = assembly.run_worker(cx, |idx, row| part.push((idx, row))).err();
    parts.push(part);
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
        let mut entry = blaze_ladder::body_ids::EntryBuffer::new(blaze_own::cap::Vec::new(), self.heap.alloc());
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
        use crate::code_pool::CompileSuccess;
        let row = done.row;
        let pending = self.pending.get_mut(row).and_then(Option::take)
            .ok_or_else(|| std::format!("missing pending native row {row}"))?;
        let result = match done.result {
            Ok(CompileSuccess::Made(entry)) => Ok(entry),
            Ok(CompileSuccess::VerifiedHit { .. }) => Err(SelfCompileError::Failed(std::format!(
                "native row {row}: cache-miss worker unexpectedly returned VerifiedHit"
            ))),
            Err(error) => Err(SelfCompileError::Failed(crate::own_process::compile_refusal(error).walk.as_str().into())),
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
    toolchain_crates: &'a [usize],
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

    if untrusted_count > keys.len() || toolchain_crates.iter().chain(lang_crates).any(|&idx| idx >= keys.len()) {
        return Err(static_compile_err("native provider outside the crate key table"));
    }
    let mut walk = Walk::new_in(heap_alloc);
    let ids = NativeToolchainBodyIds::new_with_config(
        &NativeBodyIdsConfig {
            keys,
            toolchain_crates,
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
            let personality = roots.head().personality.map(|p| p.symbol());
            (entry, personality, maker_entry, roots.maker_start, shim_idx, bootstrap_init, None)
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

    let mut rust_inits = with alloc = alloc { crate::guarded::Scratch::new() };
    if let Some(native) = native_export {
        for &(init_lib_item, priority) in native.inits.iter() {
            let init_item = checker_of(init_lib_item);
            walk.root_static::<RunError>(init_item, WALK_MOST)
                .map_err(|e| SelfCompileError::Failed(std::format!("native module init static root: {e}")))?;
            with alloc = alloc {
                rust_inits.push(blaze_export::InitStatic { symbol: static_symbol(init_item), priority });
            }
        }
    }

    let factory = NativeCompileFactory {
        keys,
        crate_names,
        lang_crates,
        kept: frozen_kept,
        sources: frozen_sources,
        builder,
        maker_entry,
        maker_start,
        shim_override,
        heap,
    };

    let worker_sources = WorkerNativeSources::new_in(frozen_sources, frame);
    let body_sources: &'a Sourced<'a, WorkerNativeSources<'a, 'p, 'a>> = frame.alloc(Sourced(worker_sources));
    let coord_nr = NamesRecords {
        records,
        frame,
        lang_crates,
        body_sources: Some(body_sources),
        impl_shelf: None,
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
        records,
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

    let cache_path = native_code_cache_path(store, &ids.producers_digest, keys, toolchain_crates);
    if wave.toolchain.load_shard_from_disk_once(CodeShard::Toolchain, &cache_path)? {
        wave.compile_gate().mark_warmed();
    }
    let overlay = wave.shared_code_for(mode);
    let mut dep_shard_paths = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(ids.shareable_keys.len())
    };
    for &dep_key in ids.shareable_keys.iter() {
        let path = native_dep_code_cache_path(store, &ids.producers_digest, mode, keys, toolchain_crates, dep_key);
        overlay.load_shard_from_disk_once(CodeShard::Dep(dep_key), &path)?;
        with alloc = alloc { dep_shard_paths.push((dep_key, path)); }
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
    for (dep_key, path) in dep_shard_paths.iter() {
        overlay.save_shard_to_disk_if_dirty(CodeShard::Dep(*dep_key), path)?;
    }
    // Reuse the walk's fan-out cap. A join may run another compile on this thread,
    // so the walk's gate reservation must already be released. Assembly includes
    // this coordinator. Export only counts its child tasks.
    let assembly_workers = core::num::NonZeroU32::new(
        u32::try_from(effective_worker_budget).map_err(|_| static_compile_err("native worker budget exceeds u32"))?,
    ).ok_or_else(|| static_compile_err("native worker budget is zero"))?;

    let results = host.results;
    drop(coord_maker);

    // Assemble native `Function`s and `Data`s in parallel across `Cx::scope` workers, then merge
    // deterministically in exact ascending `0..N` row order (Rule 25, Rule 100).
    slot.set_label(|dst| {
        let _ = write!(dst, "{module_name} · linking");
    });
    let export_workers = core::num::NonZeroU32::new(assembly_workers.get() - 1)
        .unwrap_or(core::num::NonZeroU32::MIN);
    let tls_getter_sym = tls_getter_symbol();
    let tls_desc_sym = tls_desc_symbol();
    let tls_ender_sym = tls_ender_symbol();
    let mut has_tls = false;

    let mut untrusted_prefixes = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(if is_verified_safe { untrusted_count } else { 0 })
    };
    if is_verified_safe {
        for (idx, key) in keys.iter().take(untrusted_count).enumerate() {
            with alloc = alloc { untrusted_prefixes.push((key.prefix(), idx)); }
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
                    let &(_, krate_idx) = untrusted_prefixes.get(at)
                        .ok_or_else(|| static_compile_err("missing untrusted native crate prefix"))?;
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
        assemble_inputs.push(NativeAssembleInput {
            symbol,
            tabled,
            kind,
            untrusted_owner,
            payload,
            has_positions,
        });
    }

    let pos_source = FrozenNativePosSource {
        keys, crate_names, kept: frozen_kept,
        crates: ids.crates.as_slice(), toolchain_positions: &wave.toolchain_positions,
    };
    let assembled_rows = assemble_native_rows(
        cx,
        assembly_workers,
        assemble_inputs.as_slice(),
        module_name,
        tls_getter_sym,
        tls_desc_sym,
        &pos_source,
        shared_alloc,
    )?;

    let mut ok_rows: OwnVec<NativeAssembledRow<'_>, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(assembled_rows.len(), shared_alloc);
    for row_res in assembled_rows {
        ok_rows.push(row_res?);
    }

    let mut functions = with alloc = alloc { crate::guarded::Scratch::new() };
    let mut data = with alloc = alloc { crate::guarded::Scratch::new() };
    with alloc = alloc { functions.try_reserve(results.len().saturating_add(2)) }
        .map_err(|why| SelfCompileError::StoreError(std::format!("reserving native functions: {why:?}")))?;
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
                    .map_err(|why| compile_err_display(shared_alloc, "materialize code record read back: ", &why))?,
            };
            with alloc = alloc { functions.push(RecordFunction { symbol: *symbol, record: view, tier: Tier::Fast }); }
        }
        for d in &assembled.datums {
            if seen_data.insert(d.target) {
                let datum = Data {
                    target: d.target,
                    bytes: d.bytes,
                    align: d.align,
                    words: d.words.as_slice(),
                    outside: d.outside.as_slice(),
                    place: d.place,
                };
                with alloc = alloc { data.try_push(datum) }
                    .map_err(|err| SelfCompileError::StoreError(std::format!("allocating native data: {:?}", err.why)))?;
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
            with alloc = alloc { functions.push(RecordFunction { symbol, record, tier: Tier::Fast }); }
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
    };
    let mut out_bytes = with alloc = heap_alloc { crate::guarded::Scratch::new() };
    let exported = match dylib_exports {
        Some(exports) => {
            let _link_span = cx.span("native compile: blaze_export::export_records_dylib_par");
            let install_name = std::format!("@rpath/{NATIVE_MODULE_FILE}");
            with alloc = heap_alloc {
                blaze_export::export_records_dylib_par(
                    &program_in,
                    platform,
                    &exports,
                    &install_name,
                    &mut out_bytes,
                    &export_runner,
                )
            }
            .map_err(|e| SelfCompileError::export(module_name, "proc-macro native dylib", e))
        }
        None => {
            let _link_span = cx.span("native compile: blaze_export::export_records_par");
            with alloc = heap_alloc {
                blaze_export::export_records_par(
                    &program_in,
                    platform,
                    &mut out_bytes,
                    &export_runner,
                )
            }
            .map_err(|e| SelfCompileError::export(module_name, "build-script native executable", e))
        }
    };
    if let Err(stopped) = cx.check() {
        return Err(SelfCompileError::TimedOut(blaze_text::text_in(shared_alloc, |out| {
            use blaze_text::{PutDisplay as _, Writes as _};
            out.str("native export cancelled or timed out: ").put_display(&stopped);
            if let Err(error) = &exported {
                out.str("; ").put_display(error);
            }
            out
        })));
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
    files: &[(&'static str, &[u8], u32)],
) -> Result<(), PublishModuleError> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt as _;

    let base = ensure_module_dir(store.join(subdir).join("modules"))?;
    let stage_root = ensure_module_dir(store.join(subdir).join(".stage"))?;
    let final_dir = base.join(key);
    let publish_error = |source| PublishModuleError { op: PublishModuleOp::Publish(final_dir.clone()), source };
    // Checking staleness and retiring the old generation must share one
    // cross-process lock. The directory inode itself changes on replacement.
    let lock_path = stage_root.join(std::format!("{key}.lock"));
    let lock_error = |source| PublishModuleError { op: PublishModuleOp::Publish(lock_path.clone()), source };
    #[cfg(unix)]
    let sync_dir = |dir: &Path| {
        fs::File::open(dir).and_then(|file| file.sync_all())
            .map_err(|source| PublishModuleError { op: PublishModuleOp::Publish(dir.to_path_buf()), source })
    };
    let commit = || -> Result<(), PublishModuleError> {
        #[cfg(unix)]
        {
            sync_dir(&base)?;
            sync_dir(&store.join(subdir))?;
            sync_dir(store)?;
        }
        Ok(())
    };
    let open_regular = |path: &Path, create: bool| -> std::io::Result<fs::File> {
        let mut options = fs::OpenOptions::new();
        options.read(true).write(create).create(create).truncate(false);
        #[cfg(unix)]
        {
            use blaze_sys::posix::io::OpenFlags;
            use std::os::unix::fs::OpenOptionsExt as _;
            options.custom_flags(i32::try_from((OpenFlags::NO_FOLLOW | OpenFlags::NONBLOCK).bits())
                .map_err(std::io::Error::other)?);
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt as _;
            options.custom_flags(blaze_sys::windows::fs::FILE_FLAG_OPEN_REPARSE_POINT);
        }
        let file = options.open(path)?;
        if !file.metadata()?.is_file() {
            return Err(std::io::Error::other("expected a regular native module file"));
        }
        Ok(file)
    };
    // A concurrently committed module wins only if it is the same artifact.
    // Reporting our own digest for another publisher's bytes would give the
    // task a result that the runner cannot reproduce.
    let verify_winner = || {
        for &(name, bytes, _) in files {
            let path = final_dir.join(name);
            use std::io::Read as _;
            let mut held = std::vec::Vec::new();
            let read_error = |source| PublishModuleError { op: PublishModuleOp::Publish(path.clone()), source };
            let file = open_regular(&path, false).map_err(read_error)?;
            let limit = u64::try_from(bytes.len()).map_err(|error| read_error(std::io::Error::other(error)))?;
            file.take(limit.saturating_add(1)).read_to_end(&mut held).map_err(read_error)?;
            if held.as_slice() != bytes {
                return Err(PublishModuleError {
                    op: PublishModuleOp::Publish(path),
                    source: std::io::Error::new(std::io::ErrorKind::InvalidData, "conflicting native module content"),
                });
            }
        }
        commit()
    };
    // A crashed process can leave staging directories behind after its pid is reused.
    let mut retries = 16;
    let transaction = loop {
        let seq = next_stage_seq();
        let stage = stage_root.join(std::format!("{key}.{}.{seq}", std::process::id()));
        match fs::create_dir(&stage) {
            Ok(()) => break stage,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && retries > 0 => retries -= 1,
            Err(source) => return Err(PublishModuleError { op: PublishModuleOp::CreateDir(stage), source }),
        }
    };
    let stage = transaction.join("new");
    let mut cleanup_path = Some(transaction.as_path());
    let mut publish = || -> Result<(), PublishModuleError> {
        use std::io::Write as _;
        fs::create_dir(&stage).map_err(|source| PublishModuleError {
            op: PublishModuleOp::CreateDir(stage.clone()), source,
        })?;
        #[cfg(unix)]
        fs::set_permissions(&stage, fs::Permissions::from_mode(0o755))
            .map_err(|source| PublishModuleError { op: PublishModuleOp::Chmod("stage_dir"), source })?;
        for &(name, bytes, _mode) in files {
            let write = |source| PublishModuleError { op: PublishModuleOp::WriteFile(name), source };
            let mut file = fs::File::create_new(stage.join(name)).map_err(write)?;
            file.write_all(bytes).map_err(write)?;
            #[cfg(unix)]
            file.set_permissions(fs::Permissions::from_mode(_mode))
                .map_err(|source| PublishModuleError { op: PublishModuleOp::Chmod(name), source })?;
            file.sync_all().map_err(write)?;
        }
        #[cfg(unix)]
        sync_dir(&stage)?;
        // Recheck after the potentially slow writes and before removing
        // anything from the public namespace.
        let writer = open_regular(&lock_path, true).map_err(lock_error)?;
        writer.lock().map_err(lock_error)?;
        let replace = match fs::symlink_metadata(&final_dir) {
            Ok(meta) if !meta.is_dir() => {
                return Err(publish_error(std::io::Error::other("expected a native module directory")));
            }
            Ok(_) => match blaze_proc_macro::include_reads::verify_sidecar(&final_dir) {
                Ok(()) => return verify_winner(),
                Err(error) if stale_include(&error) => true,
                Err(error) => return Err(publish_error(error)),
            },
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
            Err(error) => return Err(publish_error(error)),
        };
        blaze_proc_macro::include_reads::verify_sidecar(&stage).map_err(publish_error)?;
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        let install = || -> std::io::Result<()> {
            use blaze_sys::posix::io::CWD;
            use blaze_sys::posix::proc::{RenameFlags, rename_at_ex};
            use std::os::unix::ffi::OsStrExt as _;
            let from = std::ffi::CString::new(stage.as_os_str().as_bytes())?;
            let to = std::ffi::CString::new(final_dir.as_os_str().as_bytes())?;
            let flags = if replace { RenameFlags::SWAP } else { RenameFlags::EXCL };
            rename_at_ex(CWD, blaze_sys::Path::new(&from), CWD, blaze_sys::Path::new(&to), flags)
                .map_err(|error| std::io::Error::from_raw_os_error(i32::from(error.raw())))
        };
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        let install = || {
            if replace {
                return Err(std::io::Error::new(std::io::ErrorKind::Unsupported, "atomic module swap unavailable"));
            }
            fs::rename(&stage, &final_dir)
        };
        if let Err(error) = install() {
            if replace || error.kind() != std::io::ErrorKind::AlreadyExists {
                return Err(publish_error(error));
            }
            if !fs::symlink_metadata(&final_dir).map_err(publish_error)?.is_dir() {
                return Err(publish_error(error));
            }
            blaze_proc_macro::include_reads::verify_sidecar(&final_dir).map_err(publish_error)?;
            return verify_winner();
        }
        if replace {
            // The exchange leaves the displaced directory at stage. Never
            // discard an unexpected generation, even if rollback fails.
            let displaced = fs::symlink_metadata(&stage).and_then(|meta| {
                if !meta.is_dir() {
                    return Err(std::io::Error::other("displaced module is not a directory"));
                }
                blaze_proc_macro::include_reads::verify_sidecar(&stage)
            });
            let conflict = match displaced {
                Err(error) if stale_include(&error) => None,
                Err(error) => Some(error),
                Ok(()) => Some(std::io::Error::other("displaced module is no longer stale")),
            };
            if let Some(error) = conflict {
                if let Err(rollback) = install() {
                    cleanup_path = None;
                    return Err(publish_error(std::io::Error::other(std::format!(
                        "{error}; rollback failed: {rollback}; preserved {}", stage.display()
                    ))));
                }
                return Err(publish_error(error));
            }
        }
        #[cfg(unix)]
        sync_dir(&transaction)?;
        commit()
    };
    let result = publish();
    let Some(path) = cleanup_path else { return result };
    if let Err(cleanup) = fs::remove_dir_all(path) {
        let source = match result {
            Ok(()) => cleanup,
            Err(error) => std::io::Error::new(cleanup.kind(), std::format!("{error}; staging cleanup failed: {cleanup}")),
        };
        return Err(PublishModuleError { op: PublishModuleOp::Publish(transaction), source });
    }
    result?;
    #[cfg(unix)]
    sync_dir(&stage_root)?;
    Ok(())
}

fn publish_build_script_module(
    store: &Path,
    key: &str,
    identity: &str,
    bin_bytes: &[u8],
    bin_sha256: &str,
    safety: PublishedSafety,
    sidecar: &[u8],
) -> Result<(), PublishModuleError> {
    let digest_line = std::format!("{bin_sha256}\n");
    let safety_line = safety.format_marker();
    publish_staged_module(
        store,
        "build-script",
        key,
        &[
            (blaze_proc_macro::include_reads::SIDECAR, sidecar, 0o644),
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
    macros: &MacroCatalog,
    decls_global: &str,
    safety: PublishedSafety,
    sidecar: &[u8],
) -> Result<(), PublishModuleError> {
    let macros_text = &macros.0;
    let digest_line = std::format!("{module_sha256}\n");
    let decls_line = std::format!("{decls_global}\n");
    let safety_line = safety.format_marker();
    publish_staged_module(
        store,
        "proc-macro",
        key,
        &[
            (blaze_proc_macro::include_reads::SIDECAR, sidecar, 0o644),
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
    err: &CrateScopeError<'_>,
) -> SelfCompileError {
    let msg = std::format!("resolving crate `{crate_name}` for native module compilation: {err:?}");
    match err {
        CrateScopeError::Record { .. }
        | CrateScopeError::OwnRecord { .. }
        | CrateScopeError::ReadList { .. } => SelfCompileError::StoreError(msg),
        CrateScopeError::Need(_)
        | CrateScopeError::NoSuchDep { .. }
        | CrateScopeError::Names(_)
        | CrateScopeError::NeedNotWaitedOn { .. }
        | CrateScopeError::Stalled { .. }
        | CrateScopeError::Write { .. } => SelfCompileError::Failed(msg),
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
    use blaze_own::{Alloc, Erased, Vec as OwnVec};
    use crate::guarded::Scratch;
    use blaze_typeck::ItemKey;
    use blaze_unit_graph::{HostFeatureSide, Scratch as GraphColumn, scratch, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

    #[test]
    fn proc_macro_catalog_counts_helpers_and_exports_together() {
        use super::{MAX_PROC_MACRO_NAMES, MacroCatalog, ProcKind, SelfCompileError};
        let alloc = blaze_own::testing::heap().alloc();
        let mut helpers = "h,".repeat(MAX_PROC_MACRO_NAMES - 1);
        let encode = |helpers: &str| MacroCatalog::encode(&[blaze_scope::task::ProcHarnessEntry {
            kind: ProcKind::Derive, macro_name: "D", helpers, fn_name: "derive_d",
        }], alloc);
        let exact = encode(&helpers).expect("at the name limit");
        assert!(exact.0.as_str().starts_with("0 derive D h,h,"));
        helpers.push('h');
        assert!(matches!(encode(&helpers), Err(SelfCompileError::ProcMacroNamesLimit)));
        let raw = encode("r#as, other").expect("raw helper");
        assert_eq!(raw.0.as_str(), "0 derive D as,other\n");
        for malformed in ["a b", "a\rb", "a\nb", "a(b,c)"] {
            assert!(matches!(encode(malformed), Err(SelfCompileError::Failed(_))));
        }
    }

    #[test]
    fn proc_macro_catalog_counts_wire_bytes_including_newline() {
        use super::{MAX_PROC_MACRO_MACROS_BYTES, MacroCatalog, ProcKind, SelfCompileError};
        let alloc = blaze_own::testing::heap().alloc();
        let mut name = "x".repeat(MAX_PROC_MACRO_MACROS_BYTES - "0 bang \n".len());
        let encode = |macro_name: &str| MacroCatalog::encode(&[blaze_scope::task::ProcHarnessEntry {
            kind: ProcKind::FnLike, macro_name, helpers: "", fn_name: "expand",
        }], alloc);
        let exact = encode(&name).expect("at the byte limit");
        assert_eq!(exact.0.as_bytes().len(), MAX_PROC_MACRO_MACROS_BYTES);
        name.push('x');
        assert!(matches!(encode(&name), Err(SelfCompileError::ProcMacroBytesLimit)));
        for malformed in ["", "a b", "a\rb", "a\nb", "a,b"] {
            assert!(matches!(encode(malformed), Err(SelfCompileError::Failed(_))));
        }
    }

    #[test]
    fn exact_script_flight_separates_build_dependencies() {
        use super::{CompiledNative, ensure_script_record, script_identity, sha256_hex};

        let store = blaze_core::temp::TempDir::for_test("blaze-script-deps-");
        let identity = |deps| script_identity("pkg", "1", &["feature"], super::ScriptRootSource::Checkout("files"), Some(deps), "compiler");
        let first = identity("a");
        let second = identity("b");
        for (id, bytes) in [(&first, b"one"), (&second, b"two")] {
            let digest = ensure_script_record(store.path(), id, || Ok(CompiledNative {
                bytes: bytes.to_vec(),
                sidecar: super::ReadSet::default().sidecar_bytes(|_| unreachable!()).expect("empty read set"),
                macros: super::MacroCatalog::encode(&[], blaze_own::testing::heap().alloc()).expect("empty catalog"),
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

    fn static_entry<'a>(byte: u8, outside: Option<&str>, alloc: Alloc<'a>) -> Scratch<'a, u8> {
        use blaze_ladder::code_records::statics;
        let mut datum = blaze_code::datum::Datum::new_in(super::DatumPlace::ReadOnly, 3, alloc);
        with alloc = alloc {
            datum.bytes.extend_from_slice(&[byte; 8]);
            if let Some(name) = outside {
                let target = datum.weak_outside(name);
                datum.words.push(blaze_code::record::Word { at: 0, target, addend: 0 });
            }
        }
        let mut bytes = OwnVec::new_in(alloc);
        datum.seal().expect("seal static datum").encode(&mut bytes);
        with alloc = alloc {
            let mut out = Scratch::with_capacity(bytes.len() + 28);
            out.extend_from_slice(&statics::STATIC_ENTRY_MAGIC);
            out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
            out.extend_from_slice(&u32::try_from(bytes.len()).expect("datum length").to_le_bytes());
            out.extend_from_slice(bytes.as_slice());
            out.extend_from_slice(&[0; 12]); // no declared instances, statics or vtables
            statics::StaticEntryView::read(out.as_slice()).expect("static entry");
            out
        }
    }

    fn make_plain_code_record<'a>(alloc: Alloc<'a>) -> OwnVec<u8, Alloc<'a>> {
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            for inst in [0xD503_201Fu32, 0xD503_201F, 0xD503_201F, 0xD65F_03C0] {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
        }
        let mut bytes = OwnVec::new_in(alloc);
        encode_record(&seal(rec).expect("valid plain record"), &mut bytes);
        bytes
    }

    fn make_outside_code_record<'a>(sym: &str, alloc: Alloc<'a>) -> OwnVec<u8, Alloc<'a>> {
        let mut rec = Emitted::new_in(alloc);
        let insts: [u32; 4] = [
            0x9000_0010, // adrp x16, sym
            0xF940_0210, // ldr x16, [x16, #0]
            0xD63F_0200, // blr x16
            0xD65F_03C0, // ret
        ];
        with alloc = alloc {
            for inst in insts {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            let target = rec.outside(sym);
            rec.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            rec.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
        let sealed = seal(rec).expect("valid outside call record");
        let mut out = OwnVec::new_in(alloc);
        encode_record(&sealed, &mut out);
        out
    }

    fn wrap_as_code_entry<'a>(record_bytes: &[u8], alloc: Alloc<'a>) -> Scratch<'a, u8> {
        wrap_as_code_entry_with_reads(record_bytes, &[], alloc)
    }

    fn wrap_as_code_entry_with_reads<'a>(
        record_bytes: &[u8],
        read_items: &[ItemKey],
        alloc: Alloc<'a>,
    ) -> Scratch<'a, u8> {
        entry_with_reads(record_bytes, blaze_ladder::code_records::reads::ReadKind::Repr, read_items, alloc)
    }

    fn entry_with_reads<'a>(
        record_bytes: &[u8],
        kind: blaze_ladder::code_records::reads::ReadKind,
        read_items: &[ItemKey],
        alloc: Alloc<'a>,
    ) -> Scratch<'a, u8> {
        use blaze_ladder::code_records::reads::ReadKind;

        let Some(kind_byte) = (u8::MIN..=u8::MAX).find(|&byte| ReadKind::of(byte) == Some(kind)) else {
            panic!("missing wire byte for {kind:?}");
        };
        with alloc = alloc {
            let mut out = Scratch::with_capacity(record_bytes.len() + 40);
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
            let mut ordered = Scratch::with_capacity(read_items.len());
            ordered.extend_from_slice(read_items);
            ordered.sort_unstable_by_key(|item| item.0.to_le_bytes());
            for &item in ordered.iter() {
                let (_, encoded_name) = encode_bare_instance(item, alloc).expect("encode item name");
                let q_len = u32::try_from(9 + encoded_name.len()).expect("question fits u32");
                out.extend_from_slice(&q_len.to_le_bytes());
                out.push(kind_byte);
                out.extend_from_slice(&[0u8; 8]);
                out.extend_from_slice(encoded_name.as_slice());
                out.extend_from_slice(&[0x55u8; 32]); // answer digest
            }
            EntryView::read(out.as_slice()).expect("wrapped entry decodes cleanly");
            out
        }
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
        let producers = crate::producers::table(b"native-toolchain-sharing").expect("producer table");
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
                bytes: std::sync::Arc::new_in(OwnVec::from_slice_in(poly.as_slice(), heap.shared()), heap.shared()),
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
                bytes: std::sync::Arc::new_in(OwnVec::from_slice_in(poly.as_slice(), heap.shared()), heap.shared()),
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
        with alloc = alloc { emitted.code.push(0xc3); } // ret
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
        let mut out = with alloc = alloc { Scratch::new() };
        let (exported, _) = with alloc = alloc {
            blaze_export::export_records_dylib_par(
                &prog,
                blaze_export::Platform::LinuxX86_64,
                &[("blaze_proc_macro_expand", sym)],
                "@rpath/module.so",
                &mut out,
                &blaze_export::SequentialExportRunner,
            )
        }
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

    fn host_unit<'a>(
        alloc: Alloc<'a>,
        edition: edition::PackageEdition,
        package: LockId,
        name: &str,
        version: &str,
        kind: UnitKind<'a>,
        deps: &[(&str, u32)],
    ) -> Unit<'a> {
        let edges = with alloc = alloc {
            GraphColumn::from_iter(deps.iter().map(|&(dep, id)| UnitDep {
                name: Text::from_str_in(dep, alloc),
                unit: UnitId(id),
            }))
        };
        let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
        Unit {
            package,
            name: Text::from_str_in(name, alloc),
            version: Text::from_str_in(version, alloc),
            kind,
            for_host: true,
            feature_side: HostFeatureSide::Host,
            edition,
            crate_name: Text::from_str_in(&name.replace('-', "_"), alloc),
            root: Text::from_str_in(root, alloc),
            features: scratch(alloc),
            cfg: scratch(alloc),
            deps: edges,
            build_script: None,
            links: None,
        }
    }

    fn host_graph<'a>(units: impl IntoIterator<Item = Unit<'a>>, alloc: Alloc<'a>) -> UnitGraph<'a> {
        UnitGraph {
            units: with alloc = alloc { GraphColumn::from_iter(units) },
            resolver: blaze_unit_graph::Resolver::V2,
            meta: scratch(alloc),
            left_out: scratch(alloc),
        }
    }

    // mac (0) -> reader (1, build.rs 2) -> meta (3, build.rs 4, links="meta").
    fn script_links_graph<'a>(alloc: Alloc<'a>) -> UnitGraph<'a> {
        let edition = edition::PackageEdition::of_manifest("2021").expect("2021");
        let unit = |pkg, name: &str, kind, deps: &[(&str, u32)]| {
            host_unit(alloc, edition, LockId(pkg), name, "0.1.0", kind, deps)
        };
        let units = [
            unit(0, "mac", UnitKind::ProcMacro, &[("reader", 1)]),
            Unit {
                build_script: Some(UnitId(2)),
                ..unit(1, "reader", UnitKind::Lib, &[("meta", 3)])
            },
            unit(1, "reader", UnitKind::BuildScript, &[]),
            Unit {
                build_script: Some(UnitId(4)),
                links: Some(Text::from_str_in("meta", alloc)),
                ..unit(2, "meta", UnitKind::Lib, &[])
            },
            unit(2, "meta", UnitKind::BuildScript, &[]),
        ];
        host_graph(units, alloc)
    }

    #[test]
    fn order_dep_build_scripts_orders_upstream_links_before_downstream_and_refuses_cycle() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut graph = script_links_graph(alloc);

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

        // Make meta depend on reader's metadata as well.
        graph.units[1].links = Some(Text::from_str_in("reader", alloc));
        graph.units[3].deps.push(UnitDep { name: Text::from_str_in("reader", alloc), unit: UnitId(1) });
        let error = super::order_dep_build_scripts(&graph, &unit_order, UnitId(0), CompileMode::ProcMacro)
            .expect_err("mutual links dependencies must be refused");
        assert!(matches!(
            error,
            super::SelfCompileError::Failed(message) if message.contains("cycle of `links` metadata")
        ));
    }

    #[test]
    fn dep_build_script_links_propagate_dep_meta_version_and_refuse_missing_upstream() {
        use blaze_build_script::env::{Given, PackageFacts};
        use blaze_build_script::instr::OutputLimits;
        use blaze_build_script::{Outputs, OutputsRef};
        use blaze_expand::seen::SeenRoot;
        use blaze_proc_macro::script_sandbox::ScriptRoot;
        use blaze_proc_macro::script_unit;

        let alloc = blaze_own::testing::heap().alloc();
        let graph = script_links_graph(alloc);

        // Upstream `meta/build.rs` emits `cargo:version=1`.
        let meta_out = Outputs::read(b"cargo:version=1\n", "/out", OutputLimits::DEFAULT, alloc).expect("meta outputs");
        let mut meta_bytes = blaze_build_script::guarded::GuardedVec::new_in(alloc);
        meta_out.encode_into(&mut meta_bytes);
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
        let make_unit = |idx, name: &str, deps: &[(&str, u32)]| {
            host_unit(alloc, edition, LockId(idx), name, "0.1.0", UnitKind::Lib, deps)
        };
        // Diamond DAG: 0 (root) -> 1 (b), 0 -> 2 (c), 1 -> 3 (d), 2 -> 3 (d).
        // Naive DFS pre-order puts [0, 1, 3, 2] (d BEFORE c — wrong for static archive linking).
        // `native_module_link_order` (reverse post-order) must place BOTH b and c BEFORE d.
        let units = [
            Unit { kind: UnitKind::BuildScript, ..make_unit(0, "root_bs", &[("dep", 1), ("dep", 2)]) },
            make_unit(1, "mid_b", &[("dep", 3)]),
            make_unit(2, "mid_c", &[("dep", 3)]),
            make_unit(3, "leaf_d", &[]),
        ];
        let graph = host_graph(units, alloc);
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
        use blaze_proc_macro::native_unit::NativeUnitError;
        use blaze_proc_macro::script::ScriptRuntime;
        use blaze_proc_macro::script_sandbox::{ScriptRoot, mem_tree};
        use blaze_proc_macro::script_unit::{self, Setting, UnitScriptError};
        use blaze_proc_macro::spawn_route::SpawnSetting;

        let alloc = blaze_own::testing::heap().alloc();
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let ring = |kind| host_unit(alloc, edition, LockId(0), "ring", "0.17.14", kind, &[]);
        let units = [
            Unit { build_script: Some(UnitId(1)), ..ring(UnitKind::Lib) },
            Unit {
                crate_name: Text::from_str_in("build_script_build", alloc),
                ..ring(UnitKind::BuildScript)
            },
        ];
        let graph = host_graph(units, alloc);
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

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn native_includes_republish_only_stale_script_records() {
        use super::{SelfCompileError, probe_script, publish_build_script_module, sha256_hex};
        use blaze_proc_macro::include_reads::{ReadSet, SIDECAR, Scope, verify_sidecar};
        use std::fs;

        let store = blaze_core::temp::TempDir::for_test("blaze-script-includes-");
        let root = store.path();
        let identity = "include test";
        let key = sha256_hex(identity.as_bytes());
        let record = root.join("build-script/modules").join(&key);
        let probe = || probe_script(&record, identity);
        let snapshot = || {
            let mut reads = ReadSet::default();
            for name in ["data", "optional"] {
                let _ = reads.capture(Scope::Package, name, |_, path| match fs::read(root.join(path)) {
                    Ok(bytes) => Ok(Some(bytes)),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                    Err(e) => Err(e),
                }).expect("capture positive and negative reads");
            }
            reads.sidecar_bytes(|_| Ok(root.to_path_buf())).expect("verified sidecar")
        };
        let publish = |binary: &[u8], sidecar: &[u8]| {
            publish_build_script_module(
                root, &key, identity, binary, &sha256_hex(binary), PublishedSafety::NativeFfi, sidecar,
            )
        };
        fs::write(root.join("data"), "original").expect("write include");
        let first = snapshot();
        publish(b"first", &first).expect("publish");
        assert_eq!(fs::read(record.join(SIDECAR)).expect("published sidecar"), first);
        verify_sidecar(&record).expect("unchanged");
        assert_eq!(probe().expect("hit"), Some(sha256_hex(b"first")));
        publish(b"conflicting", &first).expect_err("fresh content cannot be replaced");

        fs::write(root.join("data"), "changed").expect("edit include");
        assert_eq!(probe().expect("changed include"), None);
        publish(b"outdated", &first).expect_err("reject edits before commit");
        let second = snapshot();
        std::thread::scope(|scope| {
            for _ in 0..2 {
                scope.spawn(|| publish(b"second", &second).expect("replace stale or verify winner"));
            }
        });
        assert_eq!(probe().expect("replacement"), Some(sha256_hex(b"second")));
        fs::write(root.join("optional"), "created").expect("create absent include");
        assert_eq!(probe().expect("appeared include"), None);
        let third = snapshot();
        publish(b"third", &third).expect("replace after appearance");
        assert_eq!(probe().expect("replacement"), Some(sha256_hex(b"third")));

        fs::write(record.join(SIDECAR), b"tampered").expect("damage sidecar");
        assert!(matches!(probe(), Err(SelfCompileError::StoreError(_))));
        publish(b"third", &third).expect_err("corruption must not be retired");
        assert_eq!(fs::read(record.join(SIDECAR)).expect("unchanged damage"), b"tampered");
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn proc_macro_replaces_stale_reads_but_refuses_a_linked_sidecar() {
        use blaze_proc_macro::include_reads::SIDECAR;
        use blaze_proc_macro::module::{ModuleError, read_module_by_key};
        use std::fs;

        let store = blaze_core::temp::TempDir::for_test("blaze-macro-includes-");
        let dir = store.path().canonicalize().expect("canonical store");
        let key = super::sha256_hex(b"identity");
        let lookup = || read_module_by_key(&dir, key.clone(), "demo", "1");
        let publish = |bytes: &[u8], expected: Option<&[u8]>| {
            let reads = super::NativeReads::new(None, dir.clone(), super::ReadSet::default()).expect("roots");
            assert_eq!(reads.read(&dir, "input").as_deref(), expected);
            super::publish_proc_macro_module(
                &dir, &key, "identity", bytes, &super::sha256_hex(bytes),
                &super::MacroCatalog::encode(&[], blaze_own::testing::heap().alloc()).expect("empty catalog"), "decls",
                PublishedSafety::NativeFfi, &reads.finish().expect("validated reads"),
            )
        };
        publish(b"first", None).expect("publish");
        assert_eq!(lookup().expect("hit").wasm_sha256, super::sha256_hex(b"first"));
        fs::write(dir.join("input"), b"new").expect("create input");
        assert!(matches!(lookup(), Err(ModuleError::Io { error, .. }) if super::stale_include(&error)));
        publish(b"second", Some(b"new")).expect("replace stale module");
        assert_eq!(lookup().expect("fresh hit").wasm_sha256, super::sha256_hex(b"second"));

        let sidecar = dir.join("proc-macro/modules").join(&key).join(SIDECAR);
        let saved = dir.join("saved");
        fs::rename(&sidecar, &saved).expect("save valid sidecar");
        std::os::unix::fs::symlink(saved, &sidecar).expect("link sidecar");
        assert!(matches!(lookup(), Err(ModuleError::Io { error, .. }) if !super::stale_include(&error)));
        publish(b"second", Some(b"new")).expect_err("linked sidecar is fatal");
    }

    #[test]
    fn build_script_module_cache_isolates_distinct_scripts_producers() {
        use super::{probe_script, publish_build_script_module, script_identity, sha256_hex};
        let store = blaze_core::temp::TempDir::for_test("blaze-script-producer-");
        let producer = |seed| {
            crate::producers::proc_macro_compiler_id(
                blaze_ids::producer::Producers::for_tests(seed).get::<blaze_ids::producer::Scripts>(),
            )
        };
        let identity = |producer: &str, pin: &str| {
            script_identity("serde", "1.0.219", &["default"], super::ScriptRootSource::Fetched(pin), None, producer)
        };
        let current = producer(b"blaze-new-v2");
        let pin = super::Hex64::from_bytes([1; 32]);
        let other_pin = super::Hex64::from_bytes([2; 32]);
        let old = identity(&producer(b"blaze-old-v1"), pin.as_str());
        let new = identity(&current, pin.as_str());
        let other = identity(&current, other_pin.as_str());
        let files_line = std::format!("files {}\n", pin.as_str());
        assert!(new.contains(files_line.as_str()));
        assert_ne!(old, new);
        let probe = |text: &str| {
            let path = store.path().join("build-script/modules").join(sha256_hex(text.as_bytes()));
            probe_script(&path, text).expect("probe exact record")
        };
        let publish = |text: &str, bytes: &[u8]| {
            let digest = sha256_hex(bytes);
            publish_build_script_module(
                store.path(), &sha256_hex(text.as_bytes()), text, bytes, &digest, PublishedSafety::NativeFfi,
                &blaze_proc_macro::include_reads::ReadSet::default()
                    .sidecar_bytes(|_| unreachable!("no reads")).expect("empty sidecar"),
            ).expect("publish");
            digest
        };
        let old_sha = publish(&old, b"old-script-bin");
        assert_eq!(probe(&new), None);
        let new_sha = publish(&new, b"new-script-bin");
        assert_eq!(probe(&other), None);
        let lookup = |files: &str| {
            let wanted = crate::script_modules::Wanted {
                script_unit: UnitId(0), ran_as: crate::scripts::RanAs::Native,
                package: "serde", version: "1.0.219", features: &["default"],
                files: Some(files), deps: None, expected_probes: None,
            };
            crate::script_modules::lookup_digest(store.path(), &wanted, &current).expect("lookup by pin")
        };
        assert_eq!(lookup(other_pin.as_str()), None);
        let other_sha = publish(&other, b"other-script-bin");
        assert_eq!(lookup(pin.as_str()).as_deref(), Some(new_sha.as_str()));
        assert_eq!(lookup(other_pin.as_str()), Some(other_sha));
        let legacy = new.replace(files_line.as_str(), "");
        let legacy_dir = store.path().join("build-script/modules").join(sha256_hex(legacy.as_bytes()));
        std::fs::create_dir_all(&legacy_dir).expect("legacy directory");
        std::fs::write(legacy_dir.join("identity"), &legacy).expect("legacy identity");
        assert_eq!(probe(&legacy), None);
        assert_eq!(probe(&old), Some(old_sha));
        assert_eq!(probe(&new), Some(new_sha));
    }

    #[test]
    fn wave_positions_reuse_only_successful_answers_for_the_same_host_owner() {
        use super::{PositionError, SharedNativePosCache};
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("simulated cx");
        let shared = blaze_own::testing::heap().shared();
        let cache = SharedNativePosCache::new_in(shared);
        let owner = CrateItemKey(ContentId::of("host position", b"core"));
        let mut other = owner;
        other.0.0[31] ^= 1; // Same prefix and item, distinct full crate identity.
        let item = item_in_crate(owner, 9);
        let failure = PositionError::Records("reader failed".into());
        assert_eq!(cache.resolve(&cx, Some(owner), item, 7, || Err(failure.clone())), Err(failure));
        assert_eq!(cache.resolve(&cx, Some(owner), item, 7, || Ok((2, 3))), Ok((2, 3)));
        assert_eq!(cache.resolve(&cx, Some(owner), item, 7, || panic!("recomputed host site")), Ok((2, 3)));
        assert_eq!(cache.resolve(&cx, Some(other), item, 7, || Ok((4, 5))), Ok((4, 5)));
        assert_eq!(cache.resolve(&cx, Some(owner), item, 8, || Ok((6, 7))), Ok((6, 7)));
        assert_eq!(cache.resolve(&cx, Some(owner), item_in_crate(owner, 10), 7, || Ok((8, 9))), Ok((8, 9)));
        let next_wave = SharedNativePosCache::new_in(shared);
        assert_eq!(next_wave.resolve(&cx, Some(owner), item, 7, || Ok((10, 11))), Ok((10, 11)));
        let ambiguous = [owner, other].map(|key| (key.prefix(), key, true, true, super::NO_SHAREABLE_SLOT));
        assert!(NativeToolchainBodyIds::lookup_crate(&ambiguous, item).is_none());
    }

    #[test]
    fn native_local_positions_survive_a_worker_reset_per_item() {
        use core::fmt::Write;
        use super::{FrozenKeptRecords, FrozenNativePosSource, NativePosSource, SharedLocalStarts, aligned, checker_of};
        use blaze_ladder::front2::source::NamesSource;
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct Script<'t>(&'t str);
        impl<'t: 'a, 'a> SourceTexts<'a> for Script<'t> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                (krate == 0 && path == "/build.rs").then_some(self.0)
            }
        }
        let mut text = std::string::String::from("#![no_core]\n");
        for id in 0..100 {
            writeln!(text, "fn f{id}() {{\n    fn local() {{}}\n}}").expect("write source");
        }
        let app = CrateInput {
            name: "script", root: "/build.rs", shown_from: "/",
            key: CrateItemKey(ContentId::of("native position test", text.as_bytes())),
            edition: blaze_surface::Edition::E2021,
            implicit: Implicit {
                std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false, entry: false,
            },
            features: &[], deps: &[], cfg: &[], script: None,
        };
        let heap = blaze_own::testing::heap();
        let solve = Frame::new(Tag::Other).expect("scope frame");
        let storage = Erased::new(&solve);
        let bump = storage.bump();
        let names = resolve_crates(
            &[app], super::Sysroot::default(), &Script(&text), &super::Serial, bump,
        ).expect("solve build script");
        let krate = names.crates()[0];
        let nr = blaze_scope::names_record::encode(storage.arena(), krate).expect("names");
        let ir = blaze_scope::items_record::encode(krate, bump.alloc()).expect("items");
        let names_bytes = aligned(&nr, bump);
        let items_bytes = aligned(&ir, bump);
        let names_proof = blaze_scope::names_record::Verified::check_header(names_bytes)
            .expect("verified names").bind_bump_cache(bump);
        let items_proof = blaze_scope::items_record::VerifiedItems::check_header(items_bytes)
            .expect("verified items");
        let file = krate.files.first().expect("script file");
        let solved = [blaze_scope::items_record::CurrentFile::from_outline(
            0, file.text, &file.outline, bump,
        ).expect("freeze script")];
        let reads = super::NativeReads::new(None, std::env::temp_dir(), super::ReadSet::default()).expect("temp root");
        for (files, expected_outlines) in [(solved.as_slice(), 0), (&[][..], 1)] {
            let outlines = crate::front_load::SharedPackOutlines::new(heap);
            let frozen = FrozenKeptRecords {
                reads: &reads,
                outlines: &outlines, starts: &[SharedLocalStarts::new(heap.shared())],
                names: &[names_bytes], items: &[items_bytes],
                names_proofs: &[names_proof], items_proofs: &[items_proof], proc_macros: &[false],
                files: &[&[("build.rs", text.as_str())]], solved_files: &[files], tc_packs: &[None],
                expansions: &[&[]], origins: &[&[]], mapped_expansions: &[None],
            };
            let source = FrozenNativePosSource {
                keys: &[app.key], crate_names: &[app.name], kept: &frozen,
                crates: &[], toolchain_positions: &super::SharedNativePosCache::new_in(heap.shared()),
            };
            let mut frame = Frame::new(Tag::Other).expect("worker frame");
            let mut seen = [false; 100];
            let mut built = false;
            assert!((&names).each_item(0, &mut |parent, _| {
                let name = (&names).name_of(parent).expect("function");
                let id = name.strip_prefix('f').expect("prefix").parse::<usize>().expect("index");
                assert!(!core::mem::replace(&mut seen[id], true));
                let mut local = blaze_scope::task::key_of(app.key, parent, "written local fn", "local", 0);
                local.0.0[8] |= LibKey::INNER;
                frame.with_reset(super::NATIVE_ASSEMBLE_WORKER_KEEP, |worker_frame| {
                    let mut worker = source.open_worker(worker_frame);
                    if built {
                        assert_eq!(worker.cached_local_start(0, checker_of(local))
                            .expect("shared index").expect("local").0, parent);
                    }
                    let line = 3 + 3 * u32::try_from(id).expect("line");
                    assert_eq!(source.resolve_position(&mut worker, checker_of(local), 0, heap.alloc()), Ok((line, 5)));
                    built = true;
                });
            }));
            assert!(seen.into_iter().all(|v| v));
            assert_eq!(outlines.outline_count(), expected_outlines);
        }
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
            SharedNativePosCache, assemble_native_rows, native_assemble_dispatch_order,
            scatter_native_assembled_parts,
        };

        struct SyntheticPosSource {
            workers_opened: AtomicUsize,
            resolve_calls: AtomicUsize,
            fail_item: Option<ItemKey>,
            host: Option<SharedNativePosCache>,
        }

        impl NativePosSource for SyntheticPosSource {
            type Worker<'w>
                = usize
            where
                Self: 'w;

            fn toolchain_cache(&self, item: ItemKey) -> Option<(&SharedNativePosCache, CrateItemKey)> {
                let cache = self.host.as_ref()?;
                let mut id = [0; 32];
                id[..8].copy_from_slice(&super::item_crate_prefix(item));
                Some((cache, CrateItemKey(ContentId(id))))
            }

            fn open_worker<'w>(&'w self, _frame: &'w Frame) -> Self::Worker<'w> {
                self.workers_opened.fetch_add(1, Ordering::AcqRel)
            }

            fn resolve_position<'w>(
                &'w self,
                _worker: &mut Self::Worker<'w>,
                item: ItemKey,
                site: u32,
                _row_alloc: Alloc<'_>,
            ) -> super::NativePosition {
                self.resolve_calls.fetch_add(1, Ordering::Relaxed);
                if self.fail_item == Some(item) {
                    return Err(super::PositionError::Source(blaze_ladder::seam::PositionGap::NoItem));
                }
                let line = u32::try_from((item.0 & 0xfff).saturating_add(1)).unwrap_or(1);
                let col = site.saturating_add(1);
                Ok((line, col))
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        let make_pos_entry = |item: ItemKey, site: u32| with alloc = alloc {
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

        // With 3 or 4 copies per key, adjacent claims exercise all four workers,
        // including L2 hits in workers that have not opened their own reader.
        let row_count = 100usize;
        let unique_keys = 32usize;
        let mut backing = with alloc = alloc { Scratch::with_capacity(row_count) };
        let mut metas = with alloc = alloc { Scratch::with_capacity(row_count) };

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

            let (entry, kind, has_positions) = if row % 32 == 30 {
                (make_static_entry(u8::try_from(row & 0xff).unwrap_or(0)), RowKind::Static, false)
            } else if row % 32 == 31 {
                (make_static_entry(u8::try_from(row & 0xff).unwrap_or(0)), RowKind::ThreadLocal, false)
            } else if row % 8 == 7 {
                (make_plain_entry(), RowKind::Instance, false)
            } else {
                let site = u32::try_from((row % unique_keys) * 3 + 5).expect("site fits u32");
                (make_pos_entry(item, site), RowKind::Instance, true)
            };
            with alloc = alloc {
                backing.push(entry);
                metas.push((sym, item, kind, has_positions));
            }
        }

        let mut inputs: OwnVec<NativeAssembleInput<'_, '_>, Alloc<'_>> =
            OwnVec::with_capacity_in(row_count, alloc);
        for row in 0..row_count {
            let (symbol, tabled, kind, has_positions) = metas[row];
            inputs.push(NativeAssembleInput {
                symbol,
                tabled,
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
                shared,
                position_rows: inputs.iter().filter(|i| i.has_positions).count(),
                chunk_size: super::NATIVE_ASSEMBLE_CHUNK_SIZE,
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
            let mut locals: [super::NativeRowPart<'_>; 4] = core::array::from_fn(|_| OwnVec::new_in(shared));

            loop {
                let mut progressed = false;
                for w in 0..4usize {
                    let stepped = assembly.step_chunk(
                        &cx,
                        Some(&worker_frames[w]),
                        &mut worker_states[w],
                        Some(&mut row_frames[w]),
                        &mut local_caches[w],
                        |idx, row| locals[w].push((idx, row)),
                    ).expect("valid native assembly dispatch");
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

        let source = |fail_item| SyntheticPosSource {
            workers_opened: AtomicUsize::new(0),
            resolve_calls: AtomicUsize::new(0),
            fail_item,
            host: None,
        };
        let run_serial = |src: &SyntheticPosSource| {
            assemble_native_rows(&cx, workers_1, inputs.as_slice(), "pm_test", tls_getter, tls_desc, src, shared)
        };
        let serial_src = source(None);
        let par_src = source(None);
        let serial_rows = run_serial(&serial_src).expect("serial native assemble succeeds");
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
        // A second module in the same wave must not even open a reader for known host sites.
        let mut host = source(None);
        host.host = Some(SharedNativePosCache::new_in(shared));
        assert!(run_serial(&host).expect("first host assembly").iter().all(Result::is_ok));
        assert!(run_interleaved_4(&host).iter().all(Result::is_ok));
        assert_eq!(host.resolve_calls.load(Ordering::Acquire), serial_calls);
        assert_eq!(host.workers_opened.load(Ordering::Acquire), 1);
        let workers = core::num::NonZeroU32::new(4).expect("4 workers");
        let scoped_rows = io.with_test_workers(workers, |pool| {
            for count in [0usize, 1, 2] {
                let small = source(None);
                let rows = assemble_native_rows(
                    pool, workers, &inputs.as_slice()[..count], "pm_test", tls_getter, tls_desc, &small, shared,
                ).expect("small assembly");
                assert_eq!(rows.len(), count);
                assert!(rows.iter().all(Result::is_ok));
                assert_eq!(small.resolve_calls.load(Ordering::Acquire), count);
            }
            let failing = source(Some(metas[5].1));
            let errors = assemble_native_rows(
                pool, workers, inputs.as_slice(), "pm_test", tls_getter, tls_desc, &failing, shared,
            ).expect("scoped row errors");
            assert_eq!(errors.iter().position(Result::is_err), Some(5));
            assert_eq!(failing.resolve_calls.load(Ordering::Acquire), serial_calls);
            let concurrent = source(None);
            let rows = assemble_native_rows(
                pool, workers, inputs.as_slice(), "pm_test", tls_getter, tls_desc, &concurrent, shared,
            ).expect("scoped assembly");
            assert_eq!(rows.len(), row_count);
            assert!(rows.iter().all(Result::is_ok));
            assert_eq!(concurrent.resolve_calls.load(Ordering::Acquire), serial_calls);
            rows
        });
        assert!(
            serial_calls <= unique_keys,
            "serial L1 pos_cache must resolve at most {unique_keys} unique keys, got {serial_calls}"
        );
        assert!(
            par_calls <= unique_keys && par_calls < total_pos_rows,
            "4-worker L1+L2 pos_cache must resolve at most {unique_keys} unique keys (< {total_pos_rows} pos rows), got {par_calls}"
        );

        // Determinism check: every row matches bit-for-bit in exact ascending 0..N order.
        for (idx, parallel_row) in par_rows.iter().enumerate().chain(scoped_rows.iter().enumerate()) {
            let s_row = serial_rows[idx].as_ref().expect("serial row ok");
            let p_row = parallel_row.as_ref().expect("par row ok");
            bstd::test::assert_eq!(p_row.touches_tls, s_row.touches_tls);
            bstd::test::assert_eq!(p_row.datums.len(), s_row.datums.len());
            for (sd, pd) in s_row.datums.iter().zip(p_row.datums.iter()) {
                bstd::test::assert_eq!(pd.target, sd.target);
                bstd::test::assert_eq!(pd.bytes, sd.bytes);
                bstd::test::assert_eq!(pd.align, sd.align);
                bstd::test::assert_eq!(pd.words.as_slice(), sd.words.as_slice());
                bstd::test::assert_eq!(pd.outside.as_slice(), sd.outside.as_slice());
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
                        (NativeAssembledRecord::Borrowed(_), NativeAssembledRecord::Materialized(_))
                        | (NativeAssembledRecord::Materialized(_), NativeAssembledRecord::Borrowed(_)) => {
                            panic!("row {idx}: serial/parallel record representation diverged")
                        }
                    }
                }
                (Some(_), None) | (None, Some(_)) => panic!("row {idx}: serial/parallel function presence diverged"),
            }
        }

        // Deterministic first-error ordering check: failing on a position key shared across
        // multiple rows must surface the exact same first failing row index in serial & parallel.
        let fail_key = metas[5].1;
        let err_src_1 = source(Some(fail_key));
        let err_src_4 = source(Some(fail_key));
        let err_rows_1 = run_serial(&err_src_1).expect("returns per-row results");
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
                let buf = rf.alloc_slice_fill_with(words, |j| bstd::int::Cast::<usize, u64>::widen(idx + j));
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
                let _ = wf.alloc_slice_fill_with(words, |j| bstd::int::Cast::<usize, u64>::widen(batch + j));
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
        let mk = |name: &str, ver: &str, kind, deps: &[(&str, u32)]| {
            host_unit(alloc, edition, pkg_id(name), name, ver, kind, deps)
        };
        let units = [
            mk("serde_derive", "1.0.219", UnitKind::ProcMacro, &[("syn", 1), ("local_helper", 3), ("tainted_reg", 4)]),
            mk("syn", "2.0.100", UnitKind::Lib, &[("proc_macro2", 2)]),
            mk("proc-macro2", "1.0.94", UnitKind::Lib, &[]),
            mk("local_helper", "0.1.0", UnitKind::Lib, &[("proc_macro2", 2)]),
            mk("tainted_reg", "0.1.0", UnitKind::Lib, &[("local_helper", 3)]),
        ];
        let graph = host_graph(units, alloc);
        let members = [(pkg_id("local_helper"), "crates/local_helper", blaze_world::PathKind::Member)];
        let keys_for = |unit_order: &[UnitId], output: &[u8]| {
            let positions = with alloc = alloc {
                let mut m = crate::guarded::guard(blaze_own::cap::BTreeMap::new(), alloc);
                for (pos, &uid) in unit_order.iter().enumerate() {
                    m.0.insert(uid, pos);
                }
                m
            };
            let mut scripts = HashMap::new();
            scripts.insert(UnitId(2), output);
            super::compute_native_unit_keys(
                &super::NativeUnitKeyInputs {
                    host_triple: crate::graph::TRIPLE,
                    tc_id: blaze_toolchain::PINNED,
                    tc_cfg: &[],
                    graph: &graph,
                    lock: &lock,
                    members: &members,
                    unit_order,
                    unit_to_pos: &positions.0,
                    dep_script_bytes: &scripts,
                },
                alloc,
            ).expect("compute native unit keys")
        };
        let order_a = [UnitId(0), UnitId(1), UnitId(2), UnitId(3), UnitId(4)];
        let (keys_a, shareable_a) = keys_for(&order_a, b"cfg=wrap_proc_macro");
        assert!(!shareable_a[0], "root proc-macro must NEVER be shareable");
        assert!(shareable_a[1], "immutable crates.io lib `syn` must be shareable");
        assert!(shareable_a[2], "immutable crates.io lib `proc-macro2` must be shareable");
        assert!(!shareable_a[3], "workspace member `local_helper` must NEVER be shareable");
        assert!(!shareable_a[4], "registry dep depending on a member must NEVER be shareable");

        // Different DFS order (`syn` at pos 3 instead of pos 1) must yield IDENTICAL key & `/pack/` prefix.
        let order_b = [UnitId(0), UnitId(4), UnitId(3), UnitId(1), UnitId(2)];
        let (keys_b, _) = keys_for(&order_b, b"cfg=wrap_proc_macro");
        assert_eq!(keys_a[1], keys_b[3], "`syn` CrateItemKey must be invariant to DFS order");
        assert_eq!(
            super::canonical_pack_prefix(keys_a[1], bump),
            super::canonical_pack_prefix(keys_b[3], bump),
            "`/pack/<key>/` prefix must be invariant to DFS order"
        );

        // Moving `proc-macro2` dep build-script outputs must invalidate BOTH `proc-macro2` and `syn`.
        let (keys_c, _) = keys_for(&order_a, b"cfg=fallback");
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
        let producers = crate::producers::table(b"test-shareable-dep-reuse").expect("producer table");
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

        let ids_for = |keys: &[CrateItemKey]| NativeToolchainBodyIds::new_with_config(
            &super::NativeBodyIdsConfig {
                keys,
                toolchain_crates: &lang_crates,
                shareable_deps: &shareable_flags,
                shareable_dep_edges: &dep_edges,
                tc_id: blaze_toolchain::PINNED,
                producers: &producers,
                builder: &builder,
                mode: part,
            },
            alloc,
        );
        let ids_a = ids_for(&keys_a);
        let ids_b = ids_for(&keys_b);
        assert_eq!(ids_a.class(syn_item), CodeClass::Toolchain, "shareable dep `syn` classifies as shareable");
        assert_eq!(ids_a.class(pm_a_item), CodeClass::Program, "root proc-macro stays unshared Program");
        assert_eq!(
            ids_a.body_check(syn_item).expect("syn body key").key,
            ids_b.body_check(syn_item).expect("syn body key").key,
            "identical `syn` item must produce identical BodyId across two distinct proc-macros"
        );

        let mut store_a = WaveCodeStore::new(&wave, &ids_a, &frame, alloc, heap.alloc());
        let store_b = WaveCodeStore::new(&wave, &ids_b, &frame, alloc, heap.alloc());
        let syn_rec = make_plain_code_record(alloc);
        let entry = |reads: &[ItemKey]| wrap_as_code_entry_with_reads(syn_rec.as_slice(), reads, alloc);
        // (1) `syn` body reading `syn` + `quote` + `std` -> uniquely dominated by `CodeShard::Dep(syn)`.
        let syn_entry = entry(&[syn_item, quote_item, std_item]);
        assert_eq!(
            super::classify_entry_shard(syn_item, syn_name.as_slice(), syn_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Dep(syn_crate)),
            "syn reading quote+std must classify into syn's dep shard"
        );
        // (2) Generic `std` function monomorphized over `syn` (`owner = std`, reads `syn` + `std`)
        //     -> uniquely dominated by `CodeShard::Dep(syn)` (never pollutes toolchain shard!).
        let std_mono_syn_entry = entry(&[std_item, syn_item]);
        assert_eq!(
            super::classify_entry_shard(std_item, std_name.as_slice(), std_mono_syn_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Dep(syn_crate)),
            "std monomorphization over syn must classify into syn's dep shard"
        );
        // (3) Incomparable sibling deps (`syn` + `other`) -> `CodeShard::WaveOnly`.
        let sibling_entry = entry(&[syn_item, other_item]);
        assert_eq!(
            super::classify_entry_shard(std_item, std_name.as_slice(), sibling_entry.as_slice(), &ids_a),
            Some(super::CodeShard::WaveOnly),
            "incomparable sibling deps must stay WaveOnly"
        );
        // (4) Pure `std` entry -> `CodeShard::Toolchain`.
        let std_entry = entry(&[std_item]);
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
        let dep_path = |key| super::native_dep_code_cache_path(
            tmp_dir.path(), &ids_a.producers_digest, part, &keys_a, &lang_crates, key,
        );
        let syn_dep_path = dep_path(syn_crate);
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
        let store_cmd2 = WaveCodeStore::new(&wave2, &ids_b, &frame, alloc, heap.alloc());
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
        let syn_mutated_path = dep_path(syn_mutated);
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

        let impure_entry = entry(&[pm_a_item]);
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

        let producers = crate::producers::table(b"w26a-point-persist").expect("producer table");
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

    #[test]
    fn native_reads_merge_script_candidates_and_distinguish_sibling_inputs() {
        use super::{NativeReads, ReadScope, ReadSet};
        use std::fs;

        let temp = blaze_core::temp::TempDir::for_test("blaze-native-reads-");
        let base = temp.path().canonicalize().expect("canonical temp");
        let ws = base.join("workspace");
        let pkg = ws.join("script");
        let dep = ws.join("dep");
        let external = base.join("vendor/one/dep");
        let sibling = base.join("vendor/two/dep");
        for dir in [&pkg, &dep, &external, &sibling] {
            fs::create_dir_all(dir).expect("package");
        }
        fs::write(pkg.join("Cargo.toml"), "[package]\nname = 'script'\n").expect("manifest");
        fs::write(pkg.join("build.rs"), r#"include_str!("candidate");"#).expect("script");
        fs::write(pkg.join("data"), b"own").expect("package input");
        fs::write(external.join("data"), b"external").expect("external input");
        let (_, seed) = super::script_unit::script_files_digest_with_reads(&pkg, "build.rs").expect("scan");
        let reads = NativeReads::new(Some(pkg.clone()), ws.clone(), seed).expect("roots");
        reads.bind_external([external.as_path(), sibling.as_path()]).expect("common vendor root");
        assert_eq!(reads.read(&sibling, "data"), None);
        assert_eq!(reads.read(&ws, "script/data").expect("member read"), b"own");
        assert_eq!(reads.read(&dep, "data"), None);
        assert_eq!(reads.read(&external, "data").expect("external read"), b"external");
        let mut expected = ReadSet::default();
        expected.record(ReadScope::Package, "candidate", None).expect("candidate");
        expected.record(ReadScope::Package, "data", Some(b"own")).expect("package");
        expected.record(ReadScope::Workspace, "dep/data", None).expect("workspace");
        expected.record(ReadScope::External, "one/dep/data", Some(b"external")).expect("external");
        expected.record(ReadScope::External, "two/dep/data", None).expect("absent sibling");
        let sidecar = expected.sidecar_bytes(|scope| Ok(match scope {
            ReadScope::Package => pkg.clone(),
            ReadScope::Workspace => ws.clone(),
            ReadScope::External => base.join("vendor"),
            ReadScope::Pack => unreachable!(),
        })).expect("expected sidecar");
        assert_eq!(reads.finish().expect("captured sidecar"), sidecar);
    }

    #[test]
    fn native_reads_latch_conflicts_and_reject_edits_before_publication() {
        use super::{NativeReads, ReadSet, SelfCompileError};

        let temp = blaze_core::temp::TempDir::for_test("blaze-native-conflict-");
        let dir = temp.path().canonicalize().expect("canonical temp");
        let capture = || NativeReads::new(None, dir.clone(), ReadSet::default()).expect("roots");
        let conflict = capture();
        let stale = capture();
        assert_eq!(conflict.read(&dir, "data"), None);
        assert_eq!(stale.read(&dir, "data"), None);
        std::fs::write(dir.join("data"), b"appeared").expect("create input");
        assert_eq!(conflict.read(&dir, "data"), None);
        assert!(matches!(conflict.check_error(), Err(SelfCompileError::StoreError(message))
            if message.contains("conflicting include reads")));
        assert!(matches!(stale.finish(), Err(SelfCompileError::StoreError(message))
            if message.contains("stale compile-time include")));
    }

    #[cfg(unix)]
    #[test]
    fn native_reads_reject_links_before_returning_bytes() {
        let temp = blaze_core::temp::TempDir::for_test("blaze-native-links-");
        let dir = temp.path().canonicalize().expect("canonical temp");
        std::fs::write(dir.join("input"), b"content").expect("write input");
        std::os::unix::fs::symlink("input", dir.join("leaf")).expect("leaf link");
        std::os::unix::fs::symlink(".", dir.join("parent")).expect("parent link");
        for name in ["leaf", "parent/input"] {
            let reads = super::NativeReads::new(None, dir.clone(), super::ReadSet::default()).expect("root");
            assert_eq!(reads.read(&dir, name), None);
            assert!(reads.finish().is_err());
        }
    }
}
