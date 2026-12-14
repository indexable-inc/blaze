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
use blaze_emit::{Isa, Os};
use blaze_export::{
    Data, DataPlace, DataWord, Entry, ExportRunner, MaterializeRecordError, MaterializedRecord,
    Panic as ExportPanic, Platform, RecordFunction, RecordsProgramIn, SequentialExportRunner, Tier,
    TlsRuntime, materialize_record_bytes,
};
use blaze_tier::record::{RecordView, read as read_record};
use blaze_fetch::{FileBytes, PackView};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_ids::producer::{CodeBuilder, ProducerId, Producers};
use blaze_ladder::body_ids::{Begun, BodyId, BodyIds, EntryForm, Make, Pending, Read as BodyRead, RowKind, Scratch as WalkScratch, Stepped, Walk, each_item};
use blaze_ladder::code_records::{Builder, CodeClass, CodeKey, CodeStore, EntryView, MemoryStore, PolyCanonicalArtifact, Settings, StoreError, TierName, make_getter_entry, statics};
use blaze_ladder::crates::ShelfFile;
use blaze_ladder::front2::body_host::Sourced;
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

/// Early bootstrap initializer exported by `blaze-comptime-sys` (`export-c-abi`) and wired into
/// `ProgramIn::bootstrap_init` when a `VerifiedSafe` build script is linked with the comptime shim.
pub(crate) const COMPTIME_EARLY_INIT_SYMBOL: &str = "__blaze_comptime_early_init";

/// Name of the safety classification marker file written alongside `script.bin` / `module.dylib`.
pub(crate) const SAFETY_MARKER_FILE: &str = "safety";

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

/// Partition key isolating compiled host-toolchain [`CodeRecord`] caches by `(mode, is_verified_safe)`
/// so `VerifiedSafe` build scripts (comptime-instrumented), `MemUnsafeOnly`/`NativeFfi` build
/// scripts (OS-confined), and `ProcMacro` crates (`NATIVE_PROC_MACRO_SHIM`) share 100% of
/// `std::sys`/`io`/`fs`/`env`/`__rust_*` records within their own partition while staying
/// cryptographically disjoint across partitions (Rule 21).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) struct NativeCodePartition {
    pub(crate) mode: CompileMode,
    pub(crate) is_verified_safe: bool,
}

impl NativeCodePartition {
    pub(crate) const COUNT: usize = 4;

    /// Canonical codegen partition for `(mode, shim_idx)`:
    /// - Only a comptime-shimmed `BuildScript` (`shim_idx.is_some()`) alters codegen from an
    ///   un-shimmed `BuildScript` and uses `is_verified_safe: true`.
    /// - Both safe and unsafe `ProcMacro` crates share `(ProcMacro, false)` (identical
    ///   `NATIVE_PROC_MACRO_SHIM` codegen), and both safe and unsafe un-shimmed `BuildScript`s
    ///   share `(BuildScript, false)`, eliminating duplicate `std`/`proc-macro2`/`quote`/`syn`
    ///   compilations across safety tiers while Layer-3 `verify_untrusted_code_no_outside` still
    ///   checks every `VerifiedSafe` module (Rule 21, Rule 30).
    #[inline]
    pub(crate) const fn for_emit(mode: CompileMode, shim_idx: Option<usize>) -> Self {
        Self {
            mode,
            is_verified_safe: matches!(mode, CompileMode::BuildScript) && shim_idx.is_some(),
        }
    }

    #[inline]
    pub(crate) const fn index(self) -> usize {
        self.mode.index() * 2 + if self.is_verified_safe { 1 } else { 0 }
    }
}

type SharedEntryBytes = OwnArc<[u8], SharedAlloc<'static>>;

/// Binary magic and safety caps for persisted `<store>/native-code-v1/` pure host-toolchain and
/// per-dep content-addressed code & scope caches (Rule 18, Rule 21, Rule 51, Rule 74).
const NATIVE_CODE_CACHE_MAGIC: [u8; 8] = *b"BZNCOD01";
const NATIVE_CODE_CACHE_DOMAIN: &str = "blaze-cli native host code cache 1";
const NATIVE_DEP_CODE_CACHE_DOMAIN: &str = "blaze-cli native dep host code cache 1";
const NATIVE_DEP_SCOPE_CACHE_MAGIC: [u8; 8] = *b"BZNDSC01";
const NATIVE_DEP_SCOPE_CACHE_DOMAIN: &str = "blaze-cli native dep host scope cache 1";
const MAX_NATIVE_CODE_CACHE_ENTRIES: usize = 65_536;
const MAX_NATIVE_CODE_CACHE_ENTRY_BYTES: usize = 16 << 20;
const MAX_NATIVE_CODE_CACHE_FILE_BYTES: usize = 256 << 20;
const MAX_NATIVE_DEP_SCOPE_CACHE_BYTES: usize = 64 << 20;

/// Canonical persistence shard for a pure entry stored in [`SharedNativeCodeCache`]:
/// - [`CodeShard::Toolchain`]: reads ONLY strict host-toolchain crates (`core`/`alloc`/`std`/
///   `proc_macro`); persisted under `<store>/native-code-v1/<toolchain_key>.bin`.
/// - [`CodeShard::Dep`]: reads strict host-toolchain crates plus shareable immutable crates.io
///   host dependencies uniquely dominated in the dep DAG by `CrateItemKey` (e.g. `syn`, `quote`,
///   `proc-macro2`, `unicode-ident`, `cc`, `autocfg`, and `std`/`alloc` monomorphizations over
///   their types); persisted per-dep under `<store>/native-code-v1/deps/<dep_shard_key>.bin`.
/// - [`CodeShard::WaveOnly`]: touches incomparable sibling shareable deps with no single
///   dominating `CrateItemKey`; reused in memory across the active wave only.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
enum CodeShard {
    Toolchain,
    Dep(CrateItemKey),
    WaveOnly,
}

struct SharedNativeCodeInner {
    /// Cached pure `CodeRecord` entries: `(bytes, persistence_shard)`.
    entries: Map<CodeKey, (SharedEntryBytes, CodeShard), FixedState, SharedAlloc<'static>>,
    /// Pointer table mapping call-site `CodeKey` -> `(content_key, persistence_shard)`.
    pointers: Map<CodeKey, (CodeKey, CodeShard), FixedState, SharedAlloc<'static>>,
    verified: Set<(CodeKey, CodeKey), FixedState, SharedAlloc<'static>>,
    /// Distinct cache file paths already loaded into this partition.
    loaded_paths: std::vec::Vec<PathBuf>,
    /// Monotonically incremented per persistable [`CodeShard`] whenever an entry or pointer in
    /// that shard changes.
    dirty_gens: Map<CodeShard, u64, FixedState, SharedAlloc<'static>>,
    /// Last `dirty_gen` durably published per cache file path.
    saved_path_gens: std::vec::Vec<(PathBuf, u64)>,
}

/// Thread-safe, wave-scoped cache of host-toolchain (`core`/`alloc`/`std`/`proc_macro`) and
/// immutable crates.io host-dependency (`syn`/`quote`/`proc-macro2`/`unicode-ident`/`cc`/...)
/// compiled [`CodeRecord`] entries shared across all build scripts or proc macros in the same
/// [`NativeCodePartition`] within a command wave, with strict host-toolchain shards persisted
/// under `<store>/native-code-v1/<key>.bin` and per-dep shards persisted under
/// `<store>/native-code-v1/deps/<key>.bin` across commands (Rule 21, Rule 51, Rule 74).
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
                    verified: Set::new(SetOpts { hasher: FixedState, alloc: shared, capacity: None }),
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

    fn bump_dirty(dirty_gens: &mut Map<CodeShard, u64, FixedState, SharedAlloc<'static>>, shard: CodeShard) {
        if shard == CodeShard::WaveOnly {
            return;
        }
        let generation = dirty_gens.entry(shard).or_insert(0);
        *generation = generation.wrapping_add(1);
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
        guard.pointers.get(&key).map(|&(content, _)| content)
    }

    /// Returns the persistence [`CodeShard`] of an already-cached content entry (including entries
    /// loaded from `<store>/native-code-v1/` or inserted by an earlier compile in this wave) so
    /// [`WaveCodeStore::point`] persists pointers to reused entries instead of dropping them into
    /// ephemeral local storage.
    fn shard_of_entry(&self, content: CodeKey) -> Option<CodeShard> {
        let guard = self.inner.lock();
        guard.entries.get(&content).map(|&(_, shard)| shard)
    }

    fn is_verified(&self, key: CodeKey, under: CodeKey) -> bool {
        let guard = self.inner.lock();
        guard.verified.contains(&(key, under))
    }

    #[cfg(test)]
    fn put(&self, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        self.put_in_shard(key, bytes, CodeShard::Toolchain)
    }

    fn put_in_shard(&self, key: CodeKey, bytes: &[u8], shard: CodeShard) -> Result<(), StoreError> {
        let mut guard = self.inner.lock();
        if let Some((existing, existing_shard)) = guard.entries.get_mut(&key) {
            return if existing.as_ref() == bytes {
                if shard == CodeShard::Toolchain && *existing_shard != CodeShard::Toolchain {
                    *existing_shard = CodeShard::Toolchain;
                    Self::bump_dirty(&mut guard.dirty_gens, CodeShard::Toolchain);
                }
                Ok(())
            } else {
                Err(StoreError::TwoValues { key })
            };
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
        let prev = guard.pointers.insert(key, (content, shard));
        if prev != Some((content, shard)) && guard.entries.contains_key(&content) {
            Self::bump_dirty(&mut guard.dirty_gens, shard);
        }
        guard.verified.insert((key, content));
    }

    /// Reads and merges verified persisted [`CodeRecord`] entries for `shard` from `path`
    /// while `self.save_lock` is held. Returns `true` iff at least one verified pointer/entry
    /// was loaded from `path`.
    fn merge_shard_from_disk_locked(&self, shard: CodeShard, path: &Path) -> bool {
        let Ok(bytes) = fs::read(path) else {
            return false;
        };
        let Some((decoded_entries, decoded_pointers)) =
            decode_native_code_cache(bytes.as_slice(), self.shared)
        else {
            return false;
        };
        if decoded_entries.is_empty() || decoded_pointers.is_empty() {
            return false;
        }
        let loaded_entries = decoded_entries.len();
        let mut guard = self.inner.lock();
        for (key, payload) in decoded_entries {
            if let Some((_, existing_shard)) = guard.entries.get_mut(&key) {
                if shard == CodeShard::Toolchain {
                    *existing_shard = CodeShard::Toolchain;
                }
            } else {
                guard.entries.insert(key, (payload, shard));
            }
        }
        let mut loaded_ptrs = 0usize;
        for (key, content) in decoded_pointers {
            if guard.entries.contains_key(&content) {
                guard.pointers.entry(key).or_insert((content, shard));
                guard.verified.insert((key, content));
                loaded_ptrs = loaded_ptrs.saturating_add(1);
            }
        }
        if loaded_ptrs > 0 {
            self.disk_loaded_entries
                .fetch_add(loaded_entries, core::sync::atomic::Ordering::Relaxed);
            true
        } else {
            false
        }
    }

    /// Loads verified persisted [`CodeRecord`] entries for `shard` from `path` at most once per
    /// `(partition, path)` under `save_lock` so a concurrent save can never race a load.
    fn load_shard_from_disk_once(&self, shard: CodeShard, path: &Path) -> bool {
        let _io_guard = self.save_lock.lock();
        {
            let guard = self.inner.lock();
            if guard.loaded_paths.iter().any(|p| p == path) {
                return guard.pointers.values().any(|&(_, s)| s == shard);
            }
        }
        let loaded = self.merge_shard_from_disk_locked(shard, path);
        let mut guard = self.inner.lock();
        if !guard.loaded_paths.iter().any(|p| p == path) {
            guard.loaded_paths.push(path.to_path_buf());
        }
        loaded
    }

    #[cfg(test)]
    fn load_from_disk_once(&self, path: &Path) -> bool {
        self.load_shard_from_disk_once(CodeShard::Toolchain, path)
    }

    /// Atomically persists `shard`'s [`CodeRecord`] entries and pointers to `path` when new
    /// entries or pointers in `shard` were recorded during this wave (Rule 51). Serialized per
    /// partition via `save_lock`, merges any on-disk entries written by another wave/process before
    /// encoding, and advances the per-path saved generation ONLY after atomic rename succeeds.
    fn save_shard_to_disk_if_dirty(&self, shard: CodeShard, path: &Path) {
        if shard == CodeShard::WaveOnly {
            return;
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
            return;
        }
        // Merge any concurrent wave/process snapshot already at `path` before writing our merged
        // snapshot so we never drop entries persisted by another command.
        let _ = self.merge_shard_from_disk_locked(shard, path);
        let (target_gen, entries, pointers) = {
            let guard = self.inner.lock();
            let mut pointers = std::vec::Vec::new();
            let mut needed_contents = Set::new(SetOpts {
                hasher: FixedState,
                alloc: self.shared,
                capacity: None,
            });
            for (&k, &(c, ptr_shard)) in guard.pointers.iter() {
                if ptr_shard == shard && guard.entries.contains_key(&c) {
                    pointers.push((k, c));
                    needed_contents.insert(c);
                }
            }
            let mut entries = std::vec::Vec::new();
            for &c in needed_contents.iter() {
                if let Some((v, _)) = guard.entries.get(&c) {
                    entries.push((c, OwnArc::clone(v)));
                }
            }
            if entries.is_empty()
                || pointers.is_empty()
                || entries.len() > MAX_NATIVE_CODE_CACHE_ENTRIES
                || pointers.len() > MAX_NATIVE_CODE_CACHE_ENTRIES
            {
                return;
            }
            let dirty = guard.dirty_gens.get(&shard).copied().unwrap_or(0);
            (dirty, entries, pointers)
        };
        let Some(blob) = encode_native_code_cache(&entries, &pointers) else {
            return;
        };
        if let Some(parent) = path.parent()
            && fs::create_dir_all(parent).is_err()
        {
            return;
        }
        let tmp = atomic_stage_tmp_path(path, "native-code.bin");
        if fs::write(&tmp, &blob).is_ok() {
            if fs::rename(&tmp, path).is_ok() {
                self.disk_saved_shards
                    .fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                let mut guard = self.inner.lock();
                if let Some((_, saved)) = guard.saved_path_gens.iter_mut().find(|(p, _)| p == path) {
                    *saved = target_gen;
                } else {
                    guard.saved_path_gens.push((path.to_path_buf(), target_gen));
                }
            } else {
                let _ = std::fs::remove_file(&tmp);
            }
        } else {
            let _ = std::fs::remove_file(&tmp);
        }
    }

    #[cfg(test)]
    fn save_to_disk_if_dirty(&self, path: &Path) {
        self.save_shard_to_disk_if_dirty(CodeShard::Toolchain, path);
    }
}

fn encode_native_code_cache(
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
    let digest = blaze_blake3::hash(&out);
    out.extend_from_slice(&digest);
    Some(out)
}

fn decode_native_code_cache(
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
    let expected = blaze_blake3::hash(body);
    if trailer != expected.as_slice() {
        return None;
    }
    let entry_count = usize::try_from(u32::from_le_bytes(body.get(8..12)?.try_into().ok()?)).ok()?;
    let pointer_count = usize::try_from(u32::from_le_bytes(body.get(12..16)?.try_into().ok()?)).ok()?;
    if entry_count > MAX_NATIVE_CODE_CACHE_ENTRIES || pointer_count > MAX_NATIVE_CODE_CACHE_ENTRIES {
        return None;
    }
    let mut pos = 16usize;
    let mut entries = std::vec::Vec::with_capacity(entry_count);
    for _ in 0..entry_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        pos = pos.checked_add(32)?;
        let len = usize::try_from(u32::from_le_bytes(body.get(pos..pos.checked_add(4)?)?.try_into().ok()?)).ok()?;
        pos = pos.checked_add(4)?;
        if len > MAX_NATIVE_CODE_CACHE_ENTRY_BYTES {
            return None;
        }
        let payload = body.get(pos..pos.checked_add(len)?)?;
        pos = pos.checked_add(len)?;
        let arc = OwnArc::<[u8], SharedAlloc<'static>>::from_slice_in(payload, shared);
        entries.push((CodeKey(ContentId(key_bytes)), arc));
    }
    let mut pointers = std::vec::Vec::with_capacity(pointer_count);
    for _ in 0..pointer_count {
        let key_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        pos = pos.checked_add(32)?;
        let content_bytes: [u8; 32] = body.get(pos..pos.checked_add(32)?)?.try_into().ok()?;
        pos = pos.checked_add(32)?;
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

/// Formats `<mode>-<64-hex>.bin` (`bs-` / `pm-`) on the stack with zero heap allocations so
/// `ScriptQueue` can detect cached per-mode toolchain shards in O(1) at startup without opening
/// the host sysroot on the coordinator thread.
fn mode_hex_bin_file_name(mode: CompileMode, digest: [u8; 32]) -> [u8; 71] {
    let prefix: &[u8; 3] = match mode {
        CompileMode::BuildScript => b"bs-",
        CompileMode::ProcMacro => b"pm-",
    };
    let hex = Hex64::from_bytes(digest);
    let mut buf = [0u8; 71];
    buf[..3].copy_from_slice(prefix);
    buf[3..67].copy_from_slice(hex.as_str().as_bytes());
    buf[67..71].copy_from_slice(b".bin");
    buf
}

#[derive(Clone, Copy)]
enum DiskCacheProbeIgnore {
    DirUnreadable,
    EntryUnreadable,
}

impl bstd::error::Why for DiskCacheProbeIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::DirUnreadable => "native-code-v1-probe-dir: absent or unreadable cache dir falls back to cold warmup",
            Self::EntryUnreadable => "native-code-v1-probe-entry: unreadable cache dir entry skipped during warmup hint scan",
        }
    }
}

/// Fast O(1) directory scan reporting whether `<store>/native-code-v1/` already holds a persisted
/// host-toolchain shard for `[BuildScript, ProcMacro]` so `ScriptQueue` can fan out steady-state
/// concurrent compiles immediately at `t = 0` on warm stores (still guarded by `CompileGate` if
/// the on-disk shard belongs to an older producer).
pub(crate) fn has_cached_toolchain_code_on_disk(store: &Path) -> [bool; 2] {
    let dir = store.join("native-code-v1");
    let entries = match fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(err) => {
            bstd::error::ignored(err, DiskCacheProbeIgnore::DirUnreadable);
            return [false, false];
        }
    };
    let mut found = [false, false];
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
        if !name_str.ends_with(".bin") {
            continue;
        }
        if name_str.starts_with("bs-") {
            found[CompileMode::BuildScript.index()] = true;
        } else if name_str.starts_with("pm-") {
            found[CompileMode::ProcMacro.index()] = true;
        }
        if found[0] && found[1] {
            break;
        }
    }
    found
}

fn native_code_cache_path(
    store: &Path,
    producers_digest: &ContentId,
    partition: NativeCodePartition,
    keys: &[CrateItemKey],
    lang_crates: &[usize],
) -> PathBuf {
    let mut h = blaze_ids::Hasher::new(NATIVE_CODE_CACHE_DOMAIN);
    h.id(producers_digest);
    h.part(&[partition.mode as u8, u8::from(partition.is_verified_safe)]);
    for &idx in lang_crates {
        if let Some(k) = keys.get(idx) {
            h.id(&k.0);
        }
    }
    if partition.mode == CompileMode::ProcMacro {
        h.part(&blaze_blake3::hash(NATIVE_PROC_MACRO_SHIM.as_bytes()));
    }
    let digest = h.finish();
    let name = mode_hex_bin_file_name(partition.mode, digest.0);
    let name_str = core::str::from_utf8(&name).unwrap_or("native-code.bin");
    store.join("native-code-v1").join(name_str)
}

/// Content-addressed disk shard path for one immutable crates.io host dependency's compiled
/// [`CodeRecord`] entries (`<store>/native-code-v1/deps/<key>.bin`, Rule 21, Rule 25, Rule 51).
/// `dep_key` already commits to host triple, toolchain id/cfg, package metadata, crates.io SHA-256,
/// edition, features, dependency `build.rs` outputs, and transitive dependency keys; folding
/// `producers_digest`, `partition`, `lang_crates`, and `NATIVE_PROC_MACRO_SHIM` guarantees zero
/// cross-partition or cross-toolchain collisions.
fn native_dep_code_cache_path(
    store: &Path,
    producers_digest: &ContentId,
    partition: NativeCodePartition,
    keys: &[CrateItemKey],
    lang_crates: &[usize],
    dep_key: CrateItemKey,
) -> PathBuf {
    let mut h = blaze_ids::Hasher::new(NATIVE_DEP_CODE_CACHE_DOMAIN);
    h.id(producers_digest);
    h.part(&[partition.mode as u8, u8::from(partition.is_verified_safe)]);
    for &idx in lang_crates {
        if let Some(k) = keys.get(idx) {
            h.id(&k.0);
        }
    }
    if partition.mode == CompileMode::ProcMacro {
        h.part(&blaze_blake3::hash(NATIVE_PROC_MACRO_SHIM.as_bytes()));
    }
    h.id(&dep_key.0);
    let digest = h.finish();
    let name = hex_bin_file_name(digest.0);
    let name_str = core::str::from_utf8(&name).unwrap_or("dep-code.bin");
    store.join("native-code-v1").join("deps").join(name_str)
}

/// Content-addressed disk shard path for one immutable crates.io host dependency's resolved scope
/// records (`<store>/native-code-v1/scopes/<key>.bin`, Rule 21, Rule 25, Rule 51).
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
    store.join("native-code-v1").join("scopes").join(name_str)
}

/// Bounded wait cap for followers awaiting an in-flight `ModuleSingleflight` leader (Rule 18).
/// Sized so a cold proc-macro leader (e.g. `serde_derive`) on a 3-vCPU CI runner does not fail
/// duplicate followers while still bounding waits strictly (clamped by `cx.deadline()`).
const MODULE_SINGLEFLIGHT_WAIT: core::time::Duration = core::time::Duration::from_secs(900);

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

/// Preserves the [`SelfCompileError`] failure class across [`ModuleSingleflight`] followers so a
/// leader's transient timeout, store error, or missing host tool is NEVER downgraded to a cached
/// deterministic [`SelfCompileError::Failed`] refusal (Issue #3379, Rule 21).
#[derive(Clone, Copy, PartialEq, Eq)]
enum SingleflightErrKind {
    StoreError,
    HostToolUnavailable,
    TimedOut,
    Failed,
}

impl SingleflightErrKind {
    fn of(err: &SelfCompileError) -> Self {
        match err {
            SelfCompileError::StoreError(_) => Self::StoreError,
            SelfCompileError::HostToolUnavailable(_) => Self::HostToolUnavailable,
            SelfCompileError::TimedOut(_) => Self::TimedOut,
            SelfCompileError::Tier2Unsupported { .. } | SelfCompileError::Failed(_) => Self::Failed,
        }
    }

    fn rebuild(self, msg: &str, shared: SharedAlloc<'static>) -> SelfCompileError {
        match self {
            Self::StoreError => SelfCompileError::StoreError(msg.into()),
            Self::HostToolUnavailable => SelfCompileError::HostToolUnavailable(msg.into()),
            Self::TimedOut => {
                SelfCompileError::TimedOut(blaze_own::String::from_str_in(msg, shared))
            }
            Self::Failed => SelfCompileError::Failed(msg.into()),
        }
    }
}

enum InFlightModuleState {
    Running {
        waiters: OwnVec<OwnArc<blaze_core::wait::Parker, SharedAlloc<'static>>, SharedAlloc<'static>>,
    },
    Done(
        Result<
            blaze_own::String<SharedAlloc<'static>>,
            (SingleflightErrKind, blaze_own::String<SharedAlloc<'static>>),
        >,
    ),
}

struct InFlightModule {
    state: BlazeLock<InFlightModuleState>,
}

impl InFlightModule {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            state: BlazeLock::new(
                "native_compile.wave.singleflight.inflight",
                InFlightModuleState::Running { waiters: OwnVec::new_in(shared) },
            ),
        }
    }

    fn finish(
        &self,
        outcome: Result<
            blaze_own::String<SharedAlloc<'static>>,
            (SingleflightErrKind, blaze_own::String<SharedAlloc<'static>>),
        >,
    ) {
        let mut guard = self.state.lock();
        let prev = core::mem::replace(&mut *guard, InFlightModuleState::Done(outcome));
        drop(guard);
        if let InFlightModuleState::Running { waiters } = prev {
            for waiter in waiters {
                waiter.unpark();
            }
        }
    }

    fn wait(
        &self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        shared: SharedAlloc<'static>,
    ) -> Result<std::string::String, SelfCompileError> {
        let _span = cx.span("native compile: wait module singleflight");
        let wait_clock = ModuleWaitClock(clock);
        let cap = blaze_core::wait::Deadline::after(
            blaze_core::wait::Clock::now(&wait_clock),
            MODULE_SINGLEFLIGHT_WAIT,
        );
        let deadline = match cx.deadline().finite() {
            Some(cx_dl) if cx_dl.get() < cap.get() => cx_dl,
            _ => cap,
        };
        let parker = OwnArc::new_in(blaze_core::wait::Parker::new(), shared);
        let mut registered = false;
        loop {
            {
                let mut guard = self.state.lock();
                match &mut *guard {
                    InFlightModuleState::Done(Ok(digest)) => {
                        return Ok(std::string::String::from(digest.as_str()));
                    }
                    InFlightModuleState::Done(Err((kind, msg))) => {
                        return Err(kind.rebuild(msg.as_str(), shared));
                    }
                    InFlightModuleState::Running { waiters } => {
                        if !registered {
                            waiters.push(OwnArc::clone(&parker));
                            registered = true;
                        }
                    }
                }
            }
            match parker.park(
                "native compile: wait module singleflight",
                Some(deadline),
                &wait_clock,
            ) {
                Ok(blaze_core::wait::Waited::Ready(())) => continue,
                Ok(blaze_core::wait::Waited::Deadline) => {
                    return Err(SelfCompileError::TimedOut(blaze_text::text_in(shared, |out| {
                        use blaze_text::Writes as _;
                        out.str("timed out after ")
                            .int(MODULE_SINGLEFLIGHT_WAIT.as_secs())
                            .str("s waiting for duplicate native module compile")
                    })));
                }
                Err(error) => {
                    return Err(SelfCompileError::TimedOut(blaze_text::text_in(shared, |out| {
                        use blaze_text::{PutDisplay as _, Writes as _};
                        out.str("native module singleflight park failed: ").put_display(&error)
                    })));
                }
            }
        }
    }
}

/// Per-`(CompileMode, module_key)` singleflight slot hosted on [`NativeWaveCache`] (Batch-2 Lane C2
/// hook): ensures concurrent callers requesting the same native build script or proc-macro module
/// compile it once while followers park with a bounded deadline (Rule 18).
pub(crate) struct ModuleSingleflight {
    in_flight: BlazeLock<
        Map<
            (CompileMode, ContentId),
            OwnArc<InFlightModule, SharedAlloc<'static>>,
            FixedState,
            SharedAlloc<'static>,
        >,
    >,
    shared: SharedAlloc<'static>,
}

impl ModuleSingleflight {
    pub(crate) fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            in_flight: BlazeLock::new(
                "native_compile.wave.singleflight",
                Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None }),
            ),
            shared,
        }
    }

    /// Runs `build` for `(mode, module_key)` if no other worker in this wave is already compiling
    /// it; otherwise parks with a bounded deadline and returns the leader's published digest.
    #[expect(dead_code, reason = "wired directly by Batch-2 Lane C2 callers")]
    pub(crate) fn run_or_wait(
        &self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        mode: CompileMode,
        module_key: &str,
        build: impl FnOnce() -> Result<std::string::String, SelfCompileError>,
    ) -> Result<std::string::String, SelfCompileError> {
        let slot_key = (
            mode,
            ContentId::of("blaze-cli native module singleflight 1", module_key.as_bytes()),
        );
        let role = {
            let mut guard = self.in_flight.lock();
            if let Some(existing) = guard.get(&slot_key) {
                Err(OwnArc::clone(existing))
            } else {
                let flight = OwnArc::new_in(InFlightModule::new_in(self.shared), self.shared);
                guard.insert(slot_key, OwnArc::clone(&flight));
                Ok(flight)
            }
        };
        let flight = match role {
            Ok(leader) => leader,
            Err(follower) => return follower.wait(cx, clock, self.shared),
        };

        struct Guard<'a> {
            owner: &'a ModuleSingleflight,
            key: (CompileMode, ContentId),
            flight: OwnArc<InFlightModule, SharedAlloc<'static>>,
            completed: bool,
        }

        impl Drop for Guard<'_> {
            fn drop(&mut self) {
                if !self.completed {
                    {
                        let mut guard = self.owner.in_flight.lock();
                        guard.remove(&self.key);
                    }
                    let msg = blaze_own::String::from_str_in(
                        "native module singleflight leader panicked before completing",
                        self.owner.shared,
                    );
                    self.flight.finish(Err((SingleflightErrKind::StoreError, msg)));
                }
            }
        }

        let mut guard = Guard { owner: self, key: slot_key, flight, completed: false };
        let res = build();
        {
            let mut map = self.in_flight.lock();
            map.remove(&slot_key);
        }
        guard.completed = true;
        match &res {
            Ok(digest) => {
                guard
                    .flight
                    .finish(Ok(blaze_own::String::from_str_in(digest.as_str(), self.shared)));
            }
            Err(err) => {
                let kind = SingleflightErrKind::of(err);
                let msg = std::format!("{err}");
                guard
                    .flight
                    .finish(Err((kind, blaze_own::String::from_str_in(msg.as_str(), self.shared))));
            }
        }
        res
    }
}

/// Wave-wide bounded concurrency & worker-budget gate on [`NativeWaveCache`] (Rule 18):
///
/// - Tracks per-[`NativeCodePartition`] warmup state (`warmed` / `warming`) so at most **1 leader**
///   compiles `std` per partition (zero duplicate `std` compiles inside a partition).
/// - Tracks a single wave-wide `active_workers` token budget across ALL partitions so concurrent
///   `BuildScript(VerifiedSafe)`, `BuildScript(Allowlisted)`, and `ProcMacro` compiles NEVER
///   oversubscribe the machine's `total_workers` cores.
struct CompileGateInner {
    active_workers: usize,
    warmed: [bool; NativeCodePartition::COUNT],
    warming: [bool; NativeCodePartition::COUNT],
    waiters: OwnVec<OwnArc<blaze_core::wait::Parker, SharedAlloc<'static>>, SharedAlloc<'static>>,
}

struct CompileGate {
    state: BlazeLock<CompileGateInner>,
    shared: SharedAlloc<'static>,
}

struct CompileGateGuard<'a> {
    gate: &'a CompileGate,
    partition: NativeCodePartition,
    worker_budget: usize,
    is_warmup_leader: bool,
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
            let idx = self.partition.index();
            if self.is_warmup_leader {
                inner.warming[idx] = false;
            }
            if self.mark_warmed {
                inner.warmed[idx] = true;
            }
            let mut out = OwnVec::with_capacity_in(inner.waiters.len(), self.gate.shared);
            for w in inner.waiters.iter() {
                out.push(OwnArc::clone(w));
            }
            inner.waiters.clear();
            out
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
                    warmed: [false; NativeCodePartition::COUNT],
                    warming: [false; NativeCodePartition::COUNT],
                    waiters: OwnVec::new_in(shared),
                },
            ),
            shared,
        }
    }

    fn steady_worker_budget(total_workers: usize) -> usize {
        steady_worker_budget(total_workers)
    }

    /// Marks `partition` as already warmed (e.g. after loading verified persisted host-toolchain
    /// `CodeRecord`s from `<store>/native-code-v1/`) and wakes any waiting followers.
    fn mark_partition_warmed(&self, partition: NativeCodePartition) {
        let to_wake = {
            let mut inner = self.state.lock();
            let idx = partition.index();
            if inner.warmed[idx] {
                return;
            }
            inner.warmed[idx] = true;
            let mut out = OwnVec::with_capacity_in(inner.waiters.len(), self.shared);
            for w in inner.waiters.iter() {
                out.push(OwnArc::clone(w));
            }
            inner.waiters.clear();
            out
        };
        for waiter in to_wake {
            waiter.unpark();
        }
    }

    #[cfg(test)]
    fn acquire<'a>(
        &'a self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        partition: NativeCodePartition,
        total_workers: usize,
        shared: SharedAlloc<'static>,
    ) -> Result<CompileGateGuard<'a>, SelfCompileError> {
        self.acquire_capped(cx, clock, partition, total_workers, None, shared)
    }

    fn acquire_capped<'a>(
        &'a self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        partition: NativeCodePartition,
        total_workers: usize,
        max_budget: Option<usize>,
        shared: SharedAlloc<'static>,
    ) -> Result<CompileGateGuard<'a>, SelfCompileError> {
        let total = total_workers.clamp(1, crate::code_pool::MAX_WORKERS);
        let steady_budget = Self::steady_worker_budget(total);
        let cap_budget = max_budget.map(|b| b.clamp(1, total));
        let idx = partition.index();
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
                if !inner.warmed[idx] {
                    // Allow a partition's warmup leader to start as soon as at least
                    // `steady_budget` workers are free (or all workers are idle), preventing
                    // cross-partition starvation (e.g. `serde_derive` waiting 16s for unrelated
                    // `build.rs` steady compiles to drain) while still preventing duplicate
                    // same-partition warmup leaders (`!inner.warming[idx]`) and never
                    // oversubscribing `total`.
                    if !inner.warming[idx]
                        && (inner.active_workers == 0 || inner.active_workers + steady_budget <= total)
                    {
                        let raw_budget = total.saturating_sub(inner.active_workers).max(1);
                        let budget = cap_budget.map_or(raw_budget, |c| c.min(raw_budget)).max(1);
                        inner.warming[idx] = true;
                        inner.active_workers += budget;
                        return Ok(CompileGateGuard {
                            gate: self,
                            partition,
                            worker_budget: budget,
                            is_warmup_leader: true,
                            mark_warmed: false,
                        });
                    }
                } else if inner.active_workers + cap_budget.unwrap_or(steady_budget) <= total
                    || inner.active_workers == 0
                {
                    let want = cap_budget.unwrap_or(steady_budget);
                    let budget = want.min(total.saturating_sub(inner.active_workers)).max(1);
                    inner.active_workers += budget;
                    return Ok(CompileGateGuard {
                        gate: self,
                        partition,
                        worker_budget: budget,
                        is_warmup_leader: false,
                        mark_warmed: false,
                    });
                }
                let p = parker
                    .get_or_insert_with(|| OwnArc::new_in(blaze_core::wait::Parker::new(), shared));
                inner.waiters.push(OwnArc::clone(p));
            }
            let _span = cx.span("native compile: wait compile gate");
            let p = parker.as_ref().expect("parker initialized before park");
            match p.park("native compile: wait compile gate", Some(deadline), &wait_clock) {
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
pub(crate) fn is_deferred_linux_sysroot_error(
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
/// across commands by immutable BLAKE3-verified files under `<store>/native-code-v1/scopes/`.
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
        cache: Option<&WaveDepScopeCache>,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let mut hits = OwnVec::with_capacity_in(unit_count, shared);
        let mut made_blobs = OwnVec::with_capacity_in(unit_count, shared);
        for krate in 0..unit_count {
            let hit = if shareable_deps.get(krate).copied().unwrap_or(false)
                && let Some(input) = crates.get(krate)
            {
                if let Some(mem_hit) = cache.and_then(|dep_cache| dep_cache.get(input.key)) {
                    Some(mem_hit)
                } else {
                    let scope_path = native_dep_scope_cache_path(store, producers, tc_keys, input.key);
                    let disk_hit = load_cached_dep_scope_from_disk(&scope_path, shared);
                    if let (Some(dep_cache), Some(loaded)) = (cache, disk_hit.as_ref()) {
                        dep_cache.insert(input.key, OwnArc::clone(loaded));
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
pub(crate) struct NativeWaveCache {
    /// Partitioned shared lazy front-end handles keyed by [`NativeCodePartition`] so
    /// `BuildScript(VerifiedSafe)`, `BuildScript(Allowlisted)`, and `ProcMacro` NEVER share
    /// `SharedLazyFront` state (Rule 21).
    shared_front: [SharedLazyFrontHandle; NativeCodePartition::COUNT],
    /// Partitioned compiled host-toolchain & immutable crates.io host-dependency code records
    /// reused across all build scripts and proc macros sharing the same [`NativeCodePartition`]
    /// in this active command wave (Rule 21, Rule 51).
    shared_code: [SharedNativeCodeCache; NativeCodePartition::COUNT],
    /// Wave-shared resolved scope records for immutable crates.io host dependency crates (`syn`,
    /// `quote`, `proc-macro2`, `unicode-ident`, ...) reused across `resolve_kept` calls in this
    /// active command wave (Rule 21, Rule 51).
    dep_scopes: WaveDepScopeCache,
    /// Wave-wide concurrency & worker-budget gate so warmup leaders compile `std` once at full
    /// width and subsequent compiles never oversubscribe the machine across partitions.
    compile_gate: CompileGate,
    /// Wave-scoped bounded singleflight for unified host sysroot resolution/mapping (replaces
    /// global `SYSROOT_INIT_LOCK`, Rule 18 & Rule 30).
    sysroot: crate::native_sysroot::HostSysrootSingleflight,
    /// Command-scoped lease keeping the shared host-sysroot bridge alive across overlapping
    /// `Stage::Scripts` and `Stage::Names` work (dropped when the wave ends, Rule 70).
    _sysroot_lease: crate::native_sysroot::HostSysrootLease,
    /// Per-`(CompileMode, module_key)` singleflight slot for Batch-2 Lane C2.
    singleflight: ModuleSingleflight,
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
    assert_sync::<ModuleSingleflight>();
    assert_sync::<DepLinuxNativeRun>();
    assert_sync::<NativeWaveCache>();
};

impl NativeWaveCache {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            shared_front: core::array::from_fn(|_| Arc::new_in(SharedLazyFront::new_in(shared), shared)),
            shared_code: core::array::from_fn(|_| SharedNativeCodeCache::new_in(shared)),
            dep_scopes: WaveDepScopeCache::new_in(shared),
            compile_gate: CompileGate::new_in(shared),
            sysroot: crate::native_sysroot::HostSysrootSingleflight::new_in(shared),
            _sysroot_lease: crate::native_sysroot::acquire_command_lease(),
            singleflight: ModuleSingleflight::new_in(shared),
            script_runtime: BlazeLock::new("native_compile.wave.script_runtime", None),
            linux_native_run: bstd::sync::Once::new("native_compile.wave.linux_native_run"),
            safe_linux_native_run: bstd::sync::Once::new("native_compile.wave.safe_linux_native_run"),
            host_feature_rows: bstd::sync::Once::new("native_compile.wave.host_feature_rows"),
        }
    }

    #[inline]
    fn shared_front_for(&self, partition: NativeCodePartition) -> &SharedLazyFrontHandle {
        &self.shared_front[partition.index()]
    }

    #[inline]
    fn shared_code_for(&self, partition: NativeCodePartition) -> &SharedNativeCodeCache {
        &self.shared_code[partition.index()]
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
    pub(crate) fn sysroot(&self) -> &crate::native_sysroot::HostSysrootSingleflight {
        &self.sysroot
    }

    #[inline]
    #[expect(dead_code, reason = "accessor hook for Batch-2 Lane C2")]
    pub(crate) fn singleflight(&self) -> &ModuleSingleflight {
        &self.singleflight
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
pub(crate) enum DepCProbeIdentity<'a> {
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
pub(crate) struct DepProbeIdentity<'a> {
    pub(crate) host: &'a str,
    pub(crate) pins: Option<&'a blaze_proc_macro::spawn_route::FactPins>,
    pub(crate) c_probe: DepCProbeIdentity<'a>,
}

impl DepProbeIdentity<'_> {
    /// Computes the deterministic 64-hex digest over all probe/pin inputs.
    pub(crate) fn hex(&self) -> Hex64 {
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
                match clang_sha256 {
                    Some(sha) => {
                        h.update(&[1]);
                        h.update(&sha);
                    }
                    None => {
                        h.update(&[0]);
                    }
                }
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

/// Revalidates `expected` against the live `CProbeSetting` and `SpawnSetting` under `cx` before
/// publishing.
#[expect(clippy::too_many_arguments, reason = "explicit capability parameters for unit-testable revalidation")]
pub(crate) fn revalidate_dep_probe_setting(
    cx: &bstd::cx::Cx,
    host: &str,
    spawn: &SpawnSetting,
    c_probes: Option<&blaze_proc_macro::probe_clang::CProbeSetting>,
    env_sdk_id: Option<&str>,
    expected: Hex64,
    unit_name: &str,
    alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<(), SelfCompileError> {
    let current = dep_probe_identity_from_setting(cx, host, spawn, c_probes, env_sdk_id, alloc, shared).map_err(|e| {
        let mut msg = blaze_own::String::new_in(alloc);
        let _ = write!(msg, "revalidating live C-probe identity of {unit_name}: {e}");
        SelfCompileError::HostToolUnavailable(msg.as_str().into())
    })?;
    verify_dep_probe_unchanged(expected, current, unit_name, alloc)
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
pub(crate) fn fold_dep_probes_hex(deps_hex: &str, probes_hex: &str) -> Hex64 {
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
pub(crate) enum PublishedSafety {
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
    wave: Option<&'a NativeWaveCache>,
    host_env: NativeHostEnv<'a>,
    worker_budget: Option<usize>,
}

impl<'a> DepScriptProbes<'a> {
    fn from_inputs(inputs: CompileInputs<'a>) -> Self {
        Self {
            reflect_patches: inputs.reflect_patches,
            shared: inputs.probes,
            expected_probes: None,
            wave: None,
            host_env: inputs.host_env,
            worker_budget: inputs.worker_budget,
        }
    }

    fn with_expected(self, expected_probes: Option<Hex64>) -> Self {
        Self { expected_probes, ..self }
    }

    fn with_wave<'b>(self, wave: &'b NativeWaveCache) -> DepScriptProbes<'b>
    where
        'a: 'b,
    {
        DepScriptProbes {
            reflect_patches: self.reflect_patches,
            shared: self.shared,
            expected_probes: self.expected_probes,
            wave: Some(wave),
            host_env: self.host_env,
            worker_budget: self.worker_budget,
        }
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

/// Native ARM64 proc-macro shim compiled directly into each proc-macro `.dylib`/`.so`
/// (`shim_idx < tc_base`).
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
const NATIVE_PROC_MACRO_SHIM: &str = r#"#![allow(unsafe_code)]

use std::{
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
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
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

fn host_platform() -> Result<Platform, SelfCompileError> {
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        Ok(Platform::MacosArm64)
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        Ok(Platform::LinuxArm64)
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        Ok(Platform::LinuxX86_64)
    }
    #[cfg(not(any(
        all(target_os = "macos", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "aarch64"),
        all(target_os = "linux", target_arch = "x86_64")
    )))]
    {
        Err(SelfCompileError::Failed(std::format!(
            "unsupported host platform {}-{} for native proc-macro/build-script compilation (only arm64 macOS, arm64 Linux, and x86_64 Linux are supported)",
            std::env::consts::ARCH,
            std::env::consts::OS
        )))
    }
}

fn host_isa() -> Result<Isa, SelfCompileError> {
    match host_platform()? {
        Platform::MacosArm64 => Ok(Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs }),
        Platform::LinuxArm64 => Ok(Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::Linux }),
        Platform::LinuxX86_64 => Ok(Isa { arch: blaze_emit::Arch::X86_64, lse: false, os: Os::Linux }),
        Platform::WindowsX86_64 | Platform::WindowsArm64 => Err(SelfCompileError::Failed(
            std::string::String::from("Windows native proc-macro/build-script compilation is not supported by host_isa yet"),
        )),
    }
}

fn native_builder(id: ToolchainId, producers: &Producers) -> Result<Builder, SelfCompileError> {
    let isa = host_isa()?;
    let producer: ProducerId<CodeBuilder> = producers.get::<CodeBuilder>();
    let edition = edition::PackageEdition::of_manifest("2024")
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("missing 2024 edition")))?;
    Ok(Builder {
        isa,
        tier: TierName::Fast,
        settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Unwind),
        toolchain: id,
        producer,
        edition,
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
    /// Any compilation, resolution, linking, validation, or publication failure.
    Failed(std::string::String),
}

pub(crate) fn single_flight_proc_macro<T>(
    store: &Path,
    key: &str,
    mut probe: impl FnMut() -> Result<Option<T>, SelfCompileError>,
    compile: impl FnOnce() -> Result<T, SelfCompileError>,
) -> Result<T, SelfCompileError> {
    use crate::single_flight::{FlightKey, FlightKind, FlightRunError, OsSingleFlight};

    let flight = OsSingleFlight::new(store.to_path_buf(), Default::default());
    let flight_key = FlightKey {
        kind: FlightKind::ProcMacroKey,
        digest: ContentId::of("blaze-cli proc macro flight 1", key.as_bytes()).0,
    };
    flight.execute_or_wait(
        flight_key,
        || probe().map_err(FlightRunError::Compile),
        || compile().map_err(FlightRunError::Compile),
    ).map_err(|error| match error {
        FlightRunError::Compile(error) => error,
        FlightRunError::Flight(error) => SelfCompileError::StoreError(error.to_string()),
    })
}

impl SelfCompileError {
    pub(crate) fn is_tier2(&self) -> bool {
        matches!(self, SelfCompileError::Tier2Unsupported { .. })
    }

    pub(crate) fn is_timed_out(&self) -> bool {
        matches!(self, SelfCompileError::TimedOut(_))
    }

    pub(crate) fn is_hole(&self) -> bool {
        matches!(
            self,
            SelfCompileError::StoreError(_)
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
    let frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError(std::string::String::from("failed to reserve native compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let lock = Lock::read(inputs.lock, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("Cargo.lock parse failed: {e}")))?;
    let mut want_sorted: std::vec::Vec<&str> = features.to_vec();
    want_sorted.sort_unstable();
    let script_id = select_build_script_unit(&decoded.graph, script_id, package, version, &want_sorted, &frame)?;
    let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
    ensure_build_script_unit(
        cx,
        inputs.clock,
        store,
        &decoded.graph,
        &lock,
        checkout,
        inputs.members,
        &inputs.producers,
        inputs.heap,
        DepScriptProbes::from_inputs(inputs).with_expected(expected_probes).with_wave(&wave),
        slot,
        script_id,
        files_digest,
        expected_deps,
        0,
    )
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

fn member_script_files_digest<'a>(
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    pkg_id: LockId,
    unit_root: &str,
    unit_name: &str,
    alloc: Alloc<'a>,
) -> Result<Option<blaze_own::String<Alloc<'a>>>, SelfCompileError> {
    let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
        if matches!(lock.package(pkg_id).source, LockSource::Path) {
            return Err(SelfCompileError::Failed(std::format!("no checkout directory for build script of {unit_name}")));
        }
        return Ok(None);
    };
    let pkg_dir = if dir.is_empty() {
        checkout.path().to_path_buf()
    } else {
        checkout.path().join(dir)
    };
    let hex = script_unit::script_files_digest(&pkg_dir, unit_root).map_err(|e| {
        let mut msg = blaze_own::String::new_in(alloc);
        let _ = write!(msg, "reading build script files of {unit_name}: {e}");
        SelfCompileError::StoreError(msg.as_str().into())
    })?;
    Ok(Some(blaze_own::String::from_str_in(hex.as_str(), alloc)))
}

#[expect(clippy::too_many_arguments, reason = "build-script module cache lookup takes store, crate coords, host, files digest, producer id, and alloc")]
fn lookup_cached_build_script_module<'a>(
    store: &Path,
    name: &str,
    version: &str,
    feats: &[&str],
    host: &str,
    files_digest: Option<&str>,
    producer_id: &str,
    alloc: Alloc<'a>,
) -> Result<Option<blaze_own::String<Alloc<'a>>>, SelfCompileError> {
    match script_unit::module_of_native_files(store, name, version, feats, host, files_digest, Some(producer_id)) {
        Ok(Some(record_dir)) => {
            let digest = std::fs::read_to_string(record_dir.join("bin-sha256")).map_err(|e| {
                let mut msg = blaze_own::String::new_in(alloc);
                let _ = write!(
                    msg,
                    "reading bin-sha256 for cached build-script binary {name} {version} in {}: {e}",
                    record_dir.display()
                );
                SelfCompileError::StoreError(msg.as_str().into())
            })?;
            Ok(Some(blaze_own::String::from_str_in(digest.trim(), alloc)))
        }
        Ok(None) => Ok(None),
        Err(e) => {
            let mut msg = blaze_own::String::new_in(alloc);
            let _ = write!(
                msg,
                "looking up cached build-script binary {name} {version} in {}: {e}",
                store.display()
            );
            Err(SelfCompileError::StoreError(msg.as_str().into()))
        }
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
) -> Result<std::string::String, SelfCompileError> {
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
    let host = crate::graph::TRIPLE;
    let mut feats: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    feats.sort_unstable();
    let computed_files = member_script_files_digest(
        lock,
        checkout,
        members,
        unit.package,
        unit.root.as_str(),
        unit.name.as_str(),
        heap.alloc(),
    )?;
    let files_digest = caller_files_digest.or(computed_files.as_deref());

    let deps_digest = script_unit::script_deps_digest_with(graph, None, lock, script_id, |dep_pkg| {
        path_pkg_files_digest(checkout, members, dep_pkg)
    }, heap.alloc())
    .map(|digest| digest.map(|hex| std::string::String::from(hex.as_str())))
    .map_err(|e| script_deps_error(unit.name.as_str(), e))?;
    let (deps_digest, frozen_probes) = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, script_id, false, shared.shared()).map_err(|e| {
            let mut msg = blaze_own::String::new_in(heap.alloc());
            let _ = write!(msg, "build-script dep lookup of {}: {e}", unit.name.as_str());
            SelfCompileError::HostToolUnavailable(msg.as_str().into())
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                let mut msg = blaze_own::String::new_in(heap.alloc());
                let _ = write!(msg, "build-script dep probe identity of {}: {e}", unit.name.as_str());
                SelfCompileError::HostToolUnavailable(msg.as_str().into())
            })?;
            if let Some(expected) = dep_probes.expected_probes {
                verify_dep_probe_unchanged(expected, probes_hex, unit.name.as_str(), heap.alloc())?;
            }
            let folded = fold_dep_probes_hex(deps_digest.as_deref().unwrap_or(""), probes_hex.as_str());
            (Some(folded.as_str().into()), Some(probes_hex))
        } else {
            (deps_digest, None)
        }
    } else {
        (deps_digest, None)
    };
    if let Some(want_deps) = expected_deps
        && deps_digest.as_deref() != Some(want_deps)
    {
        let mut msg = blaze_own::String::new_in(heap.alloc());
        let _ = write!(
            msg,
            "build-script unit {} ({} {}) computed deps digest {:?} != requested {want_deps}",
            script_id.0,
            unit.name.as_str(),
            unit.version.as_str(),
            deps_digest.as_deref()
        );
        return Err(SelfCompileError::Failed(msg.as_str().into()));
    }

    let producer_id = crate::producers::proc_macro_compiler_id(
        producers.get::<blaze_ids::producer::Scripts>(),
    );

    if let Some(cached) = lookup_cached_build_script_module(
        store,
        unit.name.as_str(),
        unit.version.as_str(),
        &feats,
        host,
        files_digest,
        producer_id.as_str(),
        heap.alloc(),
    )? {
        return Ok(std::string::String::from(cached.as_str()));
    }

    let mut id_text = std::string::String::new();
    let _ = writeln!(id_text, "{}", script_unit::NATIVE_BOOTSTRAP_HEADER);
    let _ = writeln!(id_text, "name {}", unit.name.as_str());
    let _ = writeln!(id_text, "version {}", unit.version.as_str());
    let _ = writeln!(id_text, "features {}", feats.join(","));
    let _ = writeln!(id_text, "target {host}");
    if let Some(hex) = files_digest {
        let _ = writeln!(id_text, "files {hex}");
    }
    if let Some(ref hex) = deps_digest {
        // Uses `build-deps` rather than `deps` so `script_unit::module_of_native_files` (which
        // checks `!l.starts_with("deps ")`) matches our native build-script record cleanly.
        let _ = writeln!(id_text, "build-deps {hex}");
    }
    let _ = writeln!(id_text, "toolchain {}", blaze_toolchain::PINNED);
    let _ = writeln!(id_text, "{}{}", script_unit::PRODUCED_ID_PREFIX, producer_id.as_str());
    let _ = writeln!(id_text, "{}", script_unit::NATIVE_SELF_LINE);

    let key = sha256_hex(id_text.as_bytes());
    use crate::single_flight::{FlightKey, FlightKind, FlightRunError, OsSingleFlight};
    let flight = OsSingleFlight::new(store.to_path_buf(), Default::default());
    let flight_key = FlightKey {
        kind: FlightKind::ScriptKey,
        digest: ContentId::of("blaze-cli build script flight 1", key.as_bytes()).0,
    };
    let record = store.join("build-script/modules").join(&key);
    flight.execute_or_wait(
        flight_key,
        || {
            if std::fs::read_to_string(record.join("identity")).as_deref().ok() != Some(id_text.as_str())
                || !record.join("script.bin").is_file()
            {
                return Ok(None);
            }
            Ok(std::fs::read_to_string(record.join("bin-sha256")).ok().map(|digest| digest.trim().to_owned()))
        },
        || (|| -> Result<_, SelfCompileError> {
            let built = compile_unit_to_native(
                cx, clock, store, graph, lock, checkout, members, producers, heap,
                dep_probes.with_expected(frozen_probes), slot, dep_probes.worker_budget, script_id, CompileMode::BuildScript, depth,
            )?;
            if let (Some(shared), Some(expected)) = (dep_probes.shared, frozen_probes) {
                revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
            }
            if let Some(wave) = dep_probes.wave {
                wave.verify_linux_native_run_unchanged(host, heap.alloc())?;
            }
            let bin_sha256 = sha256_hex(&built.bytes);
            publish_build_script_module(store, &key, &id_text, &built.bytes, &bin_sha256, built.safety)
                .map_err(|e| SelfCompileError::StoreError(std::format!("{e}")))?;
            Ok(bin_sha256)
        })().map_err(FlightRunError::Compile),
    ).map_err(|error| match error {
        FlightRunError::Compile(error) => error,
        FlightRunError::Flight(error) => SelfCompileError::StoreError(error.to_string()),
    })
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
        .map_err(|e| std::format!("listing proc-macro git folders: {e}"))?;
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
    .map_err(|e| std::format!("identifying proc-macro dep {} {}: {e}", unit.name.as_str(), unit.version.as_str()))?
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
    let (identity, frozen_probes) = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, pm_id, true, shared.shared()).map_err(|e| {
            let mut msg = blaze_own::String::new_in(heap.alloc());
            let _ = write!(msg, "proc-macro dep lookup of {}: {e}", unit.name.as_str());
            SelfCompileError::HostToolUnavailable(msg.as_str().into())
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                let mut msg = blaze_own::String::new_in(heap.alloc());
                let _ = write!(msg, "proc-macro dep probe identity of {}: {e}", unit.name.as_str());
                SelfCompileError::HostToolUnavailable(msg.as_str().into())
            })?;
            if let Some(expected) = dep_probes.expected_probes {
                verify_dep_probe_unchanged(expected, probes_hex, unit.name.as_str(), heap.alloc())?;
            }
            (identity.with_dep_probes(probes_hex.as_str()), Some(probes_hex))
        } else {
            (identity, None)
        }
    } else {
        (identity, None)
    };

    let (mod_key, id_text, existing) = identity.with_id(|id| {
        (
            blaze_proc_macro::module::module_key(id),
            blaze_proc_macro::module::identity(id),
            blaze_proc_macro::module::read_module(store, id),
        )
    });
    let pm_key = blaze_proc_macro::hook::crate_key(&mod_key);
    let record = match existing {
        Ok(rec) => rec,
        Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => single_flight_proc_macro(
            store,
            &mod_key,
            || match identity.with_id(|id| blaze_proc_macro::module::read_module(store, id)) {
                Ok(record) => Ok(Some(record)),
                Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => Ok(None),
                Err(error) => Err(SelfCompileError::StoreError(std::format!("reading proc-macro dep {mod_key}: {error}"))),
            },
            || {
                let built = compile_unit_to_native(
                    cx,
                    clock,
                    store,
                    graph,
                    lock,
                    checkout,
                    members,
                    producers,
                    heap,
                    dep_probes.with_expected(frozen_probes),
                    slot,
                    dep_probes.worker_budget,
                    pm_id,
                    CompileMode::ProcMacro,
                    depth,
                )?;
                if let (Some(shared), Some(expected)) = (dep_probes.shared, frozen_probes) {
                    revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
                }
                if let Some(wave) = dep_probes.wave {
                    wave.verify_linux_native_run_unchanged(crate::graph::TRIPLE, heap.alloc())?;
                }
                let module_sha256 = sha256_hex(&built.bytes);
                publish_proc_macro_module(
                    store,
                    &mod_key,
                    &id_text,
                    &built.bytes,
                    &module_sha256,
                    &built.macros,
                    PROC_MACRO_DECLS_GLOBAL,
                    built.safety,
                )
                .map_err(|e| std::format!("{e}"))?;
                identity
                    .with_id(|id| blaze_proc_macro::module::read_module(store, id))
                    .map_err(|e| {
                        SelfCompileError::StoreError(std::format!(
                            "reading newly published proc-macro dep {} {}: {e}",
                            identity.package, identity.version
                        ))
                    })
            },
        )?,
        Err(e) => {
            return Err(SelfCompileError::Failed(std::format!(
                "reading proc-macro dep {} {}: {e}",
                identity.package, identity.version
            )));
        }
    };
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
    let frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::StoreError(std::string::String::from("failed to reserve native compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let lock = Lock::read(inputs.lock, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("Cargo.lock parse failed: {e}")))?;
    let mut want_sorted: std::vec::Vec<std::string::String> =
        identity.with_id(|id| id.features.iter().map(|s| (*s).to_owned()).collect());
    want_sorted.sort_unstable();
    let want_refs: std::vec::Vec<&str> = want_sorted.iter().map(std::string::String::as_str).collect();
    let Some(unit_idx) = decoded.graph.units.iter().position(|u| {
        u.kind == UnitKind::ProcMacro
            && u.name.as_str() == identity.package.as_str()
            && u.version.as_str() == identity.version.as_str()
            && sorted_features_match(u, &want_refs)
    }) else {
        return Err(SelfCompileError::Failed(std::format!(
            "unit graph has no ProcMacro unit for {} {} with features [{}]",
            identity.package,
            identity.version,
            want_refs.join(",")
        )));
    };
    let pm_raw = u32::try_from(unit_idx).map_err(|_| {
        SelfCompileError::Failed(std::string::String::from("proc-macro unit index exceeds u32"))
    })?;
    let pm_id = UnitId(pm_raw);
    let frozen_probes = match (inputs.probes, expected_probes) {
        (Some(shared), Some(expected)) => {
            revalidate_dep_probes(cx, shared, expected, identity.package.as_str(), inputs.heap.alloc())?;
            Some(expected)
        }
        (Some(shared), None) => {
            let has_dep_scripts = unit_has_dep_build_scripts(&decoded.graph, pm_id, true, shared.shared()).map_err(|e| {
                let mut msg = blaze_own::String::new_in(inputs.heap.alloc());
                let _ = write!(msg, "proc-macro dep lookup of {}: {e}", identity.package);
                SelfCompileError::HostToolUnavailable(msg.as_str().into())
            })?;
            if has_dep_scripts {
                Some(shared.dep_probe_identity_hex(cx).map_err(|e| {
                    let mut msg = blaze_own::String::new_in(inputs.heap.alloc());
                    let _ = write!(msg, "proc-macro dep probe identity of {}: {e}", identity.package);
                    SelfCompileError::HostToolUnavailable(msg.as_str().into())
                })?)
            } else {
                None
            }
        }
        (None, _) => None,
    };
    let wave = acquire_wave_cache(wave_cache_key(blaze_toolchain::PINNED, inputs, checkout), inputs.heap);
    let built = compile_unit_to_native(
        cx,
        inputs.clock,
        store,
        &decoded.graph,
        &lock,
        checkout,
        inputs.members,
        &inputs.producers,
        inputs.heap,
        DepScriptProbes::from_inputs(inputs).with_expected(frozen_probes).with_wave(&wave),
        slot,
        inputs.worker_budget,
        pm_id,
        CompileMode::ProcMacro,
        0,
    )?;

    if let (Some(shared), Some(expected)) = (inputs.probes, frozen_probes) {
        revalidate_dep_probes(cx, shared, expected, identity.package.as_str(), inputs.heap.alloc())?;
    }
    wave.verify_linux_native_run_unchanged(crate::graph::TRIPLE, inputs.heap.alloc())?;

    let (key, id_text) = identity.with_id(|id| {
        (blaze_proc_macro::module::module_key(id), blaze_proc_macro::module::identity(id))
    });
    let module_sha256 = sha256_hex(&built.bytes);
    publish_proc_macro_module(
        store,
        &key,
        &id_text,
        &built.bytes,
        &module_sha256,
        &built.macros,
        PROC_MACRO_DECLS_GLOBAL,
        built.safety,
    )
    .map_err(|e| std::format!("{e}"))?;
    Ok(module_sha256)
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
    let _ = ensure_build_script_unit(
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
            .map_err(|e| std::format!("opening fetched sources for dep build script {}: {e}", unit.name.as_str()))?;
        let (view, dir) = store_sources
            .files(unit.package)
            .map_err(|e| std::format!("locating fetched package for dep build script {}: {e}", unit.name.as_str()))?;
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
                .map_err(|e| std::format!("decode {} in {}: {}", entry.path, unit.name.as_str(), blaze_text::Shown(&e)))?;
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

    let fs_root = match dep_probes.shared {
        Some(shared) => shared.fs_root(cx).map_err(|e| {
            SelfCompileError::HostToolUnavailable(e.detail.as_str().into())
        })?,
        None => {
            return Err(SelfCompileError::HostToolUnavailable(
                "dep build-script lacks command fs capability".into(),
            ));
        }
    };
    let linux_fs_root = blaze_own::Share::share(&fs_root);
    let rt: Arc<ScriptRuntime> = match dep_probes.wave {
        Some(w) => w.script_runtime(store, fs_root).map_err(|e| {
            let msg = blaze_text::text_in(&frame, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("ScriptRuntime init: ").put_display(&e)
            });
            SelfCompileError::Failed(msg.as_str().into())
        })?,
        None => Arc::new(ScriptRuntime::new(store, fs_root).map_err(|e| {
            let msg = blaze_text::text_in(&frame, |out| {
                use blaze_text::{PutDisplay as _, Writes as _};
                out.str("ScriptRuntime init: ").put_display(&e)
            });
            SelfCompileError::Failed(msg.as_str().into())
        })?),
    };
    let shipped = tc_names.iter().map(std::string::String::as_str);
    let rows = blaze_world::script_setting::pinned_table(host, shipped, alloc);
    let mut table: std::vec::Vec<blaze_build_script::probe::Row> = rows.as_slice().to_vec();
    table.extend_from_slice(tc_feature_rows);
    table.sort_unstable_by_key(|r| r.key);
    let files_digest = member_script_files_digest(
        lock,
        checkout,
        members,
        unit.package,
        unit.root.as_str(),
        unit.name.as_str(),
        alloc,
    )?;
    let deps_digest = script_unit::script_deps_digest_with(graph, None, lock, bs_id, |dep_pkg| {
        path_pkg_files_digest(checkout, members, dep_pkg)
    }, alloc)
    .map(|digest| digest.map(|hex| std::string::String::from(hex.as_str())))
    .map_err(|e| script_deps_error(unit.name.as_str(), e))?;
    let deps_digest = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, bs_id, false, shared.shared()).map_err(|e| {
            SelfCompileError::HostToolUnavailable(
                bstd::mem::format_in!(&frame, "dep build-script dep lookup of {}: {e}", unit.name.as_str())
                    .as_str()
                    .into(),
            )
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                SelfCompileError::HostToolUnavailable(
                    bstd::mem::format_in!(&frame, "dep build-script probe identity of {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            let folded = fold_dep_probes_hex(deps_digest.as_deref().unwrap_or(""), probes_hex.as_str());
            Some(folded.as_str().into())
        } else {
            deps_digest
        }
    } else {
        deps_digest
    };
    let producer_id = crate::producers::proc_macro_compiler_id(
        producers.get::<blaze_ids::producer::Scripts>(),
    );
    let can_skip_clang_shelf = blaze_proc_macro::native_unit::script_can_skip_clang_shelf(
        store,
        graph,
        bs_id,
        host,
        files_digest.as_deref(),
        Some(producer_id.as_str()),
        alloc,
    );
    let (c_probes, rustc_probes, spawn_setting, shared_native_run, wave_linux_native_run) = match dep_probes.shared {
        Some(shared) => {
            let cp = shared.c_probes(cx).map_err(|e| {
                SelfCompileError::HostToolUnavailable(
                    bstd::mem::format_in!(&frame, "dep build-script C probes for {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            let rp = shared.rustc_probes(cx, Some(producers)).map_err(|e| {
                SelfCompileError::HostToolUnavailable(
                    bstd::mem::format_in!(&frame, "dep build-script rustc probes for {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            let sp = shared.spawn_setting(cx).map_err(|e| {
                SelfCompileError::HostToolUnavailable(
                    bstd::mem::format_in!(&frame, "dep build-script spawn pins for {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            let workers = cx.workers().max(1);
            let (shared_nr, wave_nr) = match shared.native_run_for_script(cx, workers, can_skip_clang_shelf) {
                Ok(nr) => (Some(nr), None),
                Err(e) if is_deferred_linux_sysroot_error(host, &e) => match dep_probes.wave {
                    Some(wave) => {
                        let lr = wave.linux_native_run_for_script(
                            cx,
                            store,
                            host,
                            workers,
                            linux_fs_root,
                            dep_probes.host_env,
                            heap,
                            can_skip_clang_shelf,
                        )?;
                        (None, Some(lr))
                    }
                    None => {
                        let require_shelf = !can_skip_clang_shelf
                            || crate::scripts::clang_shelf_dir_present(store, host);
                        let lr = open_dep_linux_native_run(
                            store,
                            host,
                            workers,
                            linux_fs_root,
                            dep_probes.host_env,
                            heap,
                            heap.shared(),
                            require_shelf,
                        )
                        .map_err(|err| SelfCompileError::HostToolUnavailable(err.0.as_str().into()))?;
                        (None, Some(lr))
                    }
                },
                Err(e) => {
                    return Err(SelfCompileError::HostToolUnavailable(
                        bstd::mem::format_in!(&frame, "dep build-script native setting for {}: {e}", unit.name.as_str())
                            .as_str()
                            .into(),
                    ));
                }
            };
            (cp, rp, dep_script_spawn_setting(Some(sp)), shared_nr, wave_nr)
        }
        None => (None, None, SpawnSetting::off(), None, None),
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
        files_digest: files_digest.as_deref(),
        deps_digest: deps_digest.as_deref(),
        producer: Some(producer_id.as_str()),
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
    if let (Some(shared), Some(expected)) = (dep_probes.shared, dep_probes.expected_probes) {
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
                .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro runtime init: {e}")))?,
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
            SelfCompileError::Failed("proc-macro expansions path is not UTF-8".into())
        })?;
        let ds = blaze_proc_macro::record::DirStore::expansions_under(&fs_root, expansions_str)
            .map_err(|e| SelfCompileError::Failed(blaze_proc_macro::record::home_why_str(&e.why).into()))?;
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
        dep_probes.wave.map(NativeWaveCache::sysroot),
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
) -> (crate::guarded::Scratch<'a, CrateItemKey>, crate::guarded::Scratch<'a, bool>) {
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
                if expanded {
                    if keys.get(pos).is_some_and(Option::is_some) {
                        if let Some(slot) = visited.get_mut(pos) {
                            *slot = 2;
                        }
                        continue;
                    }
                    let Some(&uid) = unit_order.get(pos) else {
                        continue;
                    };
                    let Some(u) = graph.units.get(uid.index()) else {
                        continue;
                    };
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
                        _ => 8,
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
                            if !shareable.get(dep_pos).copied().unwrap_or(false) {
                                all_deps_shareable = false;
                            }
                            if let Some(dep_key) = keys.get(dep_pos).copied().flatten() {
                                dep_entries.push((dep.name.as_str(), dep_key.0.0));
                            }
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
                    if let Some(slot) = shareable.get_mut(pos) {
                        *slot = is_shareable_dep;
                    }
                    if let Some(slot) = keys.get_mut(pos) {
                        *slot = Some(CrateItemKey(ContentId::of("blaze native unit 2", key_buf.as_slice())));
                    }
                    if let Some(slot) = visited.get_mut(pos) {
                        *slot = 2;
                    }
                    continue;
                }
                if visited.get(pos).copied().unwrap_or(1) != 0 {
                    continue;
                }
                if let Some(slot) = visited.get_mut(pos) {
                    *slot = 1;
                }
                stack.push((pos, true));
                let Some(&uid) = unit_order.get(pos) else {
                    continue;
                };
                if let Some(u) = graph.units.get(uid.index()) {
                    for dep in u.deps.iter() {
                        if let Some(&dep_pos) = unit_to_pos.get(&dep.unit)
                            && visited.get(dep_pos) == Some(&0)
                        {
                            stack.push((dep_pos, false));
                        }
                    }
                }
            }
        }

        let mut out = crate::guarded::Scratch::with_capacity(n);
        for &key in keys.iter() {
            out.push(key.unwrap_or(CrateItemKey(ContentId([0; 32]))));
        }
        (out, shareable)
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
        match dep_probes.wave {
            Some(wave) => wave.host_feature_rows_once(
                cx,
                host_triple,
                tc,
                tc_packs.as_slice(),
                cfg_refs.as_slice(),
                arena,
                alloc,
                heap.shared(),
            )?,
            None => scan_host_feature_rows(
                host_triple,
                tc,
                tc_packs.as_slice(),
                cfg_refs.as_slice(),
                arena,
                alloc,
            )
            .map_err(|e| SelfCompileError::Failed(e.as_str().into()))?,
        }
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

    // Layout of `CrateInput`s:
    // - BuildScript mode: crate 0 = root_unit, crates 1..unit_order.len() = deps, then tc_crates.
    // - ProcMacro mode: crate 0 = root_unit, crates 1..unit_order.len() = deps,
    //   crate `shim_idx = unit_order.len()` = NATIVE_PROC_MACRO_SHIM (strictly before `tc_base`),
    //   then tc_crates.
    let unit_base: usize = 0;
    let shim_idx: Option<usize> = (mode == CompileMode::ProcMacro).then_some(unit_order.len());
    let tc_base: usize = unit_order.len() + usize::from(mode == CompileMode::ProcMacro);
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
    );
    let mut pm_crate_key: Option<CrateItemKey> = None;
    let file_area_dir = store.join(blaze_build_script::outputs::FILE_AREA);
    let mut unit_script_entries: OwnVec<Option<(ContentId, OutputsRef<'a>)>, Bump<'a>> =
        OwnVec::with_capacity_in(unit_order.len(), bump);

    for (pos, &uid) in unit_order.iter().enumerate() {
        let Some(u) = graph.units.get(uid.index()) else {
            return Err(SelfCompileError::Failed(std::format!("unit {} out of range", uid.0)));
        };
        let krate_idx = unit_base + pos;
        let crate_key = unit_keys
            .get(pos)
            .copied()
            .unwrap_or(CrateItemKey(ContentId([0; 32])));
        if uid == root_unit && mode == CompileMode::ProcMacro {
            pm_crate_key = Some(crate_key);
        }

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
                deps.push((bump.alloc_str(dep.name.as_str()), unit_base + dep_pos));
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
            proc_keys.push((krate_idx, pm_key));
        }
    }

    // Synthesized native proc-macro shim (strictly before `tc_base` so its `#[no_mangle] getenv`
    // overrides libc `getenv` via `export_override_crates`).
    let rust24 = edition::PackageEdition::of_manifest("2024")
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("missing 2024 edition")))?;
    if mode == CompileMode::ProcMacro {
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
            dep_probes.wave.map(NativeWaveCache::dep_scopes),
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
                    index: u32::try_from(idx).unwrap_or(u32::MAX),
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
                        if let Some(w) = dep_probes.wave {
                            w.dep_scopes().insert(input.key, cached);
                        }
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
        let src_files = kept_files.get(pos).copied().unwrap_or(&[]);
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
        mode,
        shim_idx,
        module_name,
        pm_crate_key,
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
const NATIVE_TC_DIGEST_DOMAIN: &str = "blaze-cli native wave toolchain digest 2";
const NATIVE_TC_BODY_DOMAIN: &str = "blaze-cli native wave toolchain body 1";
const NATIVE_PROG_CRATE_FACT_DOMAIN: &str = "blaze-cli native wave program crate fact 1";

#[inline]
fn item_crate_prefix(item: ItemKey) -> [u8; 8] {
    let b = item.0.to_be_bytes();
    [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]
}

/// [`BodyIds`] for on-demand native build-script and proc-macro self-compilation (Rule 21):
///
/// - **Host toolchain crates (`krate` in `lang_crates`, i.e. `krate >= tc_base`) AND immutable
///   crates.io host dependency crates (`shareable_deps[krate] == true`, e.g. `syn`, `quote`,
///   `proc-macro2`, `unicode-ident`)** receive deterministic keys covering `(host_triple, tc_id,
///   producers, builder.edition, partition.mode, partition.is_verified_safe, crate_key, item)`
///   with one immutable partition-scoped `toolchain_read`, so compiled `core`/`alloc`/`std`/
///   `proc_macro` AND `syn`/`quote`/`proc-macro2` machine code is shared across every module in
///   the same [`NativeCodePartition`] while staying cryptographically disjoint across partitions.
/// - **Mutable / root / non-registry crates (`is_shareable == false`: root build script, root
///   proc macro, workspace/path/git deps, proc-macro deps, shim)** stay unkeyed (`reads: &[]`),
///   so they are always compiled fresh per module with zero stale-cache risk.
const NO_SHAREABLE_SLOT: u16 = u16::MAX;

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
    partition: NativeCodePartition,
}

impl<'a> NativeToolchainBodyIds<'a> {
    #[cfg(test)]
    fn new(
        keys: &[CrateItemKey],
        lang_crates: &[usize],
        tc_id: ToolchainId,
        producers: &Producers,
        builder: &Builder,
        partition: NativeCodePartition,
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
                partition,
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
            partition,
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
        prod_h.part(&[
            builder.edition.syntax as u8,
            blaze_ed,
            partition.mode as u8,
            u8::from(partition.is_verified_safe),
        ]);
        let producers_digest = prod_h.finish();

        let toolchain_read = BodyRead {
            fact: ContentId::of(NATIVE_TC_FACT_DOMAIN, b"native host toolchain").0,
            digest: producers_digest.0,
        };
        Self {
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

#[cfg(test)]
#[inline]
fn is_overridable_outside_symbol(name: &str) -> bool {
    const HOST_OS: blaze_comptime_sys::Os = if cfg!(target_os = "macos") {
        blaze_comptime_sys::Os::Mac
    } else {
        blaze_comptime_sys::Os::Linux
    };
    name == "getenv"
        || name == "rust_begin_unwind"
        || name.starts_with("__rust_")
        || blaze_comptime_sys::is_exported_c_name(name, HOST_OS)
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

/// Layer-3 safety check for `VerifiedSafe` native modules: verifies that a `RecordView` owned by
/// an untrusted crate (`0..unit_order.len()`) directly references ZERO `Space::Outside` /
/// `Space::WeakOutside` symbols outside pure compiler-emitted routines.
fn verify_untrusted_code_no_outside(
    crate_name: &str,
    module_name: &str,
    view: &RecordView<'_>,
) -> Result<(), SelfCompileError> {
    for i in 0..view.targets() {
        let t = view.target(i);
        if t.space.is_outside() {
            let sym_name = view.name(t.symbol);
            if sym_name.is_none_or(|n| !is_compiler_emitted_outside_symbol(n)) {
                return Err(SelfCompileError::Failed(std::format!(
                    "VerifiedSafe Layer-3 check refused `{module_name}`: untrusted crate `{crate_name}` directly references outside C symbol `{}`",
                    sym_name.unwrap_or("<unnamed>")
                )));
            }
        }
    }
    Ok(())
}

/// Layer-3 safety check for static/TLS datums owned by untrusted crates (`0..unit_order.len()`).
fn verify_untrusted_datum_no_outside(
    crate_name: &str,
    module_name: &str,
    datum: &DatumView<'_>,
) -> Result<(), SelfCompileError> {
    for i in 0..datum.targets() {
        let t = datum.target(i);
        if t.space.is_outside() {
            let sym_name = datum.name(t.symbol);
            if sym_name.is_none_or(|n| !is_compiler_emitted_outside_symbol(n)) {
                return Err(SelfCompileError::Failed(std::format!(
                    "VerifiedSafe Layer-3 check refused `{module_name}`: untrusted crate `{crate_name}` static/TLS datum directly references outside C symbol `{}`",
                    sym_name.unwrap_or("<unnamed>")
                )));
            }
        }
    }
    Ok(())
}

/// Returns `true` iff `entry` (already classified `CodeClass::Toolchain` by `Walk`) touches ONLY
/// host-toolchain items across its read list, making it 100% sound to share within the matching
/// [`NativeCodePartition`] of `SharedNativeCodeCache` (Rule 21).
///
/// Outside symbols overridden per partition (`getenv`, `open`, `read`, `rust_begin_unwind`,
/// `__rust_*`, and `blaze_comptime_sys::EXPORTED_C_NAMES`) are shared freely INSIDE the matching
/// partition because every module in that partition has identical `export_override_crates` and
/// cryptographically disjoint partition `CodeKey`s.
#[cfg(test)]
fn is_pure_wave_toolchain_entry(entry: &[u8], ids: &dyn BodyIds) -> bool {
    if entry.starts_with(&statics::STATIC_ENTRY_MAGIC[..]) {
        let Ok(view) = statics::StaticEntryView::read(entry) else {
            return false;
        };
        return view.each_vtable(|_, _| Ok::<(), ()>(()), |_| ()).is_ok();
    }
    let Ok(view) = EntryView::read(entry) else {
        return false;
    };
    if view.each_vtable(|_, _| Ok::<(), ()>(()), |_| ()).is_err() {
        return false;
    }
    let drop_impl_kind = blaze_ladder::code_records::reads::ReadKind::DropImpl as u8;
    for row in view.reads() {
        let Ok((question, _)) = row else {
            return false;
        };
        let is_drop_impl = question.first().copied() == Some(drop_impl_kind);
        let Some(q_name) = question.get(9..) else {
            return false;
        };
        let mut all_tc = true;
        if each_item(q_name, |item| {
            if is_drop_impl && item == ItemKey(0) {
                return;
            }
            if all_tc && ids.class(item) != CodeClass::Toolchain {
                all_tc = false;
            }
        })
        .is_err()
            || !all_tc
        {
            return false;
        }
    }
    true
}

/// Classifies `entry` (plus its owner `tabled` item when known) for [`SharedNativeCodeCache`]:
/// - Returns `None` if ANY item in `owner`, `reads`, `declared`, or `statics` belongs to a
///   non-shareable crate (`CodeClass::Program` — root proc macro, workspace/path/git dep, shim)
///   or if the entry is malformed.
/// - Returns `Some(CodeShard::Toolchain)` if ONLY strict host-toolchain crates
///   (`core`/`alloc`/`std`/`proc_macro`) are referenced.
/// - Returns `Some(CodeShard::Dep(dom))` if shareable crates.io host deps are referenced and have
///   a unique topological dominator `dom` in the dependency DAG (so `dom`'s `CrateItemKey`
///   cryptographically commits to every dep referenced by `entry`).
/// - Returns `Some(CodeShard::WaveOnly)` if incomparable sibling shareable deps are referenced.
fn classify_entry_shard(
    owner: Option<ItemKey>,
    entry: &[u8],
    ids: &NativeToolchainBodyIds<'_>,
) -> Option<CodeShard> {
    struct Classifier<'a, 'b> {
        ids: &'a NativeToolchainBodyIds<'b>,
        touched_slots: [u16; 32],
        touched_len: usize,
        overflowed_slots: bool,
        all_shareable: bool,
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
    }

    let mut cls = Classifier {
        ids,
        touched_slots: [0u16; 32],
        touched_len: 0,
        overflowed_slots: false,
        all_shareable: true,
    };

    if let Some(owner_item) = owner {
        cls.visit(owner_item);
        if !cls.all_shareable {
            return None;
        }
    }

    if entry.starts_with(&statics::STATIC_ENTRY_MAGIC[..]) {
        let view = statics::StaticEntryView::read(entry).ok()?;
        view.each_vtable(|_, _| Ok::<(), ()>(()), |_| ()).ok()?;
        view.each_declared(
            |decl| {
                cls.visit(decl.tabled);
                each_item(decl.name, |item| cls.visit(item)).map_err(|_| ())
            },
            |_| (),
        )
        .ok()?;
        view.each_static(|item| cls.visit(item));
        if !cls.all_shareable {
            return None;
        }
    } else {
        let view = EntryView::read(entry).ok()?;
        view.each_vtable(|_, _| Ok::<(), ()>(()), |_| ()).ok()?;
        view.each_declared(
            |decl| {
                cls.visit(decl.tabled);
                each_item(decl.name, |item| cls.visit(item)).map_err(|_| ())
            },
            |_| (),
        )
        .ok()?;
        view.each_static(|item| cls.visit(item));
        view.each_thread_local(|item| cls.visit(item));
        if !cls.all_shareable {
            return None;
        }
        let drop_impl_kind = blaze_ladder::code_records::reads::ReadKind::DropImpl as u8;
        for row in view.reads() {
            let (question, _) = row.ok()?;
            let is_drop_impl = question.first().copied() == Some(drop_impl_kind);
            let q_name = question.get(9..)?;
            each_item(q_name, |item| {
                if is_drop_impl && item == ItemKey(0) {
                    return;
                }
                cls.visit(item);
            })
            .ok()?;
            if !cls.all_shareable {
                return None;
            }
        }
    }

    if cls.overflowed_slots {
        return Some(CodeShard::WaveOnly);
    }
    if cls.touched_len == 0 {
        return Some(CodeShard::Toolchain);
    }
    match ids.dominator_of_shareable_slots(&cls.touched_slots[..cls.touched_len]) {
        Some(dom) => Some(CodeShard::Dep(dom)),
        None => Some(CodeShard::WaveOnly),
    }
}

/// Per-compile [`CodeStore`] layering a private `MemoryStore` (for `CodeClass::Program` /
/// non-shareable entries) over the wave's [`SharedNativeCodeCache`] (for pure host-toolchain
/// and immutable crates.io host-dependency entries), pinning shared hits into `frame` so
/// [`CodeStore::get`] returns `&[u8]` with zero `unsafe`.
struct WaveCodeStore<'s, 'a> {
    local: MemoryStore<'static>,
    shared: Option<&'s SharedNativeCodeCache>,
    ids: &'s NativeToolchainBodyIds<'a>,
    pinned: RefCell<Map<CodeKey, &'a [u8], FixedState, Alloc<'a>>>,
    shared_puts: Map<CodeKey, CodeShard, FixedState, Alloc<'a>>,
    /// Owner `ItemKey` set by `NativeSelfWalkHost` right before `walk.finish_with_poly` so
    /// [`classify_entry_shard`] includes the entry's owning crate alongside its read list.
    next_put_owner: Option<ItemKey>,
    frame: &'a Frame,
}

impl<'s, 'a> WaveCodeStore<'s, 'a> {
    fn new(
        shared: Option<&'s SharedNativeCodeCache>,
        ids: &'s NativeToolchainBodyIds<'a>,
        frame: &'a Frame,
        alloc: Alloc<'a>,
        heap_alloc: Alloc<'static>,
    ) -> Self {
        Self {
            local: MemoryStore::new_in(heap_alloc),
            shared,
            ids,
            pinned: RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc, capacity: None })),
            shared_puts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            next_put_owner: None,
            frame,
        }
    }

    #[inline]
    fn set_next_put_owner(&mut self, owner: ItemKey) {
        self.next_put_owner = Some(owner);
    }

    #[inline]
    fn shared_cache(&self) -> Option<&'s SharedNativeCodeCache> {
        self.shared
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
        if let Some(shared) = self.shared
            && let Some(arc) = shared.get_entry(key)
        {
            let slice = self.frame.alloc_slice_copy(arc.as_ref());
            self.pinned.borrow_mut().insert(key, slice);
            return Ok(Some(slice));
        }
        Ok(None)
    }

    fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        let owner = self.next_put_owner.take();
        if class == CodeClass::Toolchain
            && let Some(shared) = self.shared
            && let Some(shard) = classify_entry_shard(owner, bytes, self.ids)
        {
            shared.put_in_shard(key, bytes, shard)?;
            self.shared_puts.insert(key, shard);
            return Ok(());
        }
        self.local.put(class, key, bytes)
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
        if let Some(target) = self.local.pointed(key)? {
            return Ok(Some(target));
        }
        Ok(self.shared.and_then(|shared| shared.pointed(key)))
    }

    fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
        if class == CodeClass::Toolchain
            && let Some(shared) = self.shared
            && let Some(shard) = self
                .shared_puts
                .get(&content)
                .copied()
                .or_else(|| shared.shard_of_entry(content))
        {
            shared.point_in_shard(key, content, shard);
            return Ok(());
        }
        self.local.point(class, key, content)
    }
}

/// [`Make`] wrapper for [`Walk::begin`] that accepts already-verified pure host-toolchain entries
/// from [`SharedNativeCodeCache`] in O(1) without constructing a coordinator `RecordsProgram` or
/// re-verifying immutable toolchain read lists serially on the coordinator thread.
struct WaveVerifier<'m, 'r, 's> {
    maker: &'m mut crate::code_pool::SerialMaker<'r, SelfCompileGrant, SharedTyping<AlwaysCheck>>,
    shared: Option<&'s SharedNativeCodeCache>,
}

impl Make for WaveVerifier<'_, '_, '_> {
    type Error = RunError;
    type Grant = crate::code_pool::PoolGrant<SelfCompileGrant>;

    fn set_checked_body_digest(&mut self, digest: Option<blaze_ids::ContentId>) {
        self.maker.set_checked_body_digest(digest);
    }

    fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
        self.maker.take_poly_artifact()
    }

    fn make(
        &mut self,
        grant: &Self::Grant,
        tabled: ItemKey,
        name: &[u8],
        entry: &mut AVec<'_, u8>,
    ) -> Result<(), Self::Error> {
        self.maker.make(grant, tabled, name, entry)
    }

    fn make_static(
        &mut self,
        grant: &Self::Grant,
        item: ItemKey,
        entry: &mut AVec<'_, u8>,
    ) -> Result<(), Self::Error> {
        self.maker.make_static(grant, item, entry)
    }

    fn make_thread_local(
        &mut self,
        grant: &Self::Grant,
        item: ItemKey,
        entry: &mut AVec<'_, u8>,
    ) -> Result<(), Self::Error> {
        self.maker.make_thread_local(grant, item, entry)
    }

    fn verify(
        &mut self,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        self.maker.verify(tabled, name, entry)
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        if self.shared.is_some_and(|cache| cache.is_verified(key, under)) {
            return Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds));
        }
        self.maker.verify_keyed(key, under, tabled, name, entry)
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
            let _ = handle.join(self.cx);
        }
        let _ = scope.join(self.cx);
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
            let _ = handle.join(self.cx);
        }
        let _ = scope.join(self.cx);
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

fn make_unbuilt_stub_record<'a>(
    isa: Isa,
    message: &str,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, u8>, SelfCompileError> {
    let mut out = OwnVec::new_in(alloc);
    crate::unbuilt_stub::encode(isa.arch, message, alloc, &mut out)
        .map_err(|why| SelfCompileError::Failed(std::format!("unbuilt stub seal: {why}")))?;
    Ok(out)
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

/// Immutable, `Copy + Send + Sync` row payload borrowed zero-copy from `results` for parallel
/// native module assembly (zero upfront `bump.alloc_slice_copy` per `Entry`/`Stub`).
#[derive(Clone, Copy)]
enum NativeAssemblePayload<'r> {
    Stub(&'r [u8]),
    Entry(&'r [u8]),
}

impl NativeAssemblePayload<'_> {
    #[inline]
    fn byte_len(self) -> usize {
        match self {
            NativeAssemblePayload::Stub(b) | NativeAssemblePayload::Entry(b) => b.len(),
        }
    }
}

#[derive(Clone, Copy)]
struct NativeAssembleInput<'r, 'a> {
    symbol: CodeSymbol,
    tabled: ItemKey,
    kind: RowKind,
    untrusted_owner: Option<&'a str>,
    payload: NativeAssemblePayload<'r>,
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
        row_alloc: Alloc<'_>,
    ) -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
        worker.source_position(item, site, row_alloc)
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
                .then_with(|| ib.payload.byte_len().cmp(&ia.payload.byte_len()))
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
    mut resolve_pos: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    row_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<NativeAssembledRow<'r>, SelfCompileError> {
    let symbol = input.symbol;
    let entry_bytes = match input.payload {
        NativeAssemblePayload::Stub(stub_bytes) => {
            let view = read_record(stub_bytes)
                .map_err(|why| compile_err_display!(shared, "decode stub code record: ", &why))?;
            return Ok(NativeAssembledRow {
                func: Some((symbol, NativeAssembledRecord::Borrowed(view))),
                datums: OwnVec::new_in(shared),
                touches_tls: false,
            });
        }
        NativeAssemblePayload::Entry(entry_bytes) => entry_bytes,
    };
    let rec_bytes = statics::entry_record(entry_bytes)
        .map_err(|why| compile_err_display!(shared, "decode entry record: ", &why))?;
    let mut datums: OwnVec<NativeAssembledDatum<'r>, SharedAlloc<'static>> = OwnVec::new_in(shared);
    let decode_vtable = |vtable_sym: CodeSymbol,
                         datum_bytes: &'r [u8],
                         datums: &mut OwnVec<NativeAssembledDatum<'r>, SharedAlloc<'static>>|
     -> Result<(), SelfCompileError> {
        let view = DatumView::read(datum_bytes)
            .map_err(|why| compile_err_display!(shared, "decode datum record: ", &why))?;
        datums.push(native_datum_to_export(
            Target { space: Space::Vtable, symbol: vtable_sym },
            &view,
            shared,
        )?);
        Ok(())
    };
    let (func, touches_tls) = match input.kind {
        RowKind::Instance => {
            let rec = materialize_native_record(rec_bytes, &mut resolve_pos, row_alloc, shared)?;
            let touches_tls = match &rec {
                NativeAssembledRecord::Borrowed(view) => {
                    if let Some(untrusted_crate) = input.untrusted_owner {
                        verify_untrusted_code_no_outside(untrusted_crate, module_name, view)?;
                    }
                    code_touches_tls(view, tls_getter_sym, tls_desc_sym)
                }
                NativeAssembledRecord::Materialized(bytes) => {
                    let view = read_record(bytes.as_slice()).map_err(|why| {
                        compile_err_display!(shared, "materialize code record read back: ", &why)
                    })?;
                    if let Some(untrusted_crate) = input.untrusted_owner {
                        verify_untrusted_code_no_outside(untrusted_crate, module_name, &view)?;
                    }
                    code_touches_tls(&view, tls_getter_sym, tls_desc_sym)
                }
            };
            (Some((symbol, rec)), touches_tls)
        }
        RowKind::Static | RowKind::ThreadLocal => {
            let space = if input.kind == RowKind::ThreadLocal { Space::Tls } else { Space::Static };
            let view = DatumView::read(rec_bytes)
                .map_err(|why| compile_err_display!(shared, "decode datum record: ", &why))?;
            if let Some(untrusted_crate) = input.untrusted_owner {
                verify_untrusted_datum_no_outside(untrusted_crate, module_name, &view)?;
            }
            datums.push(native_datum_to_export(Target { space, symbol }, &view, shared)?);
            (None, input.kind == RowKind::ThreadLocal)
        }
    };
    statics::each_vtable_datum(
        entry_bytes,
        |vtable_sym, datum_bytes| decode_vtable(vtable_sym, datum_bytes, &mut datums),
        |why| compile_err_display!(shared, "decode vtable entry: ", &why),
    )?;
    Ok(NativeAssembledRow { func, datums, touches_tls })
}

/// Claims one `NATIVE_ASSEMBLE_CHUNK_SIZE` work-stealing batch from `next` and assembles its rows
/// using the worker's bounded resettable `row_frame`, lock-free L1 `local_pos_cache`, and shared
/// 16-way L2 `shared_pos`. Returns `true` iff a batch was claimed and processed.
#[expect(clippy::too_many_arguments, reason = "work-stealing native row assembly worker step over worker-local frames and L1/L2 position caches")]
fn step_native_assemble_chunk<'w, 'r, 'a, P: NativePosSource>(
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    inputs: &[NativeAssembleInput<'r, 'a>],
    dispatch: &[usize],
    module_name: &str,
    tls_getter_sym: CodeSymbol,
    tls_desc_sym: CodeSymbol,
    pos_source: &'w P,
    worker_frame: Option<&'w Frame>,
    worker_state: &mut Option<P::Worker<'w>>,
    row_frame: Option<&mut Frame>,
    local_pos_cache: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
    shared_pos: &SharedNativePosCache,
    local: &mut OwnVec<(usize, Result<NativeAssembledRow<'r>, SelfCompileError>), SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> bool {
    let row_count = inputs.len();
    let start = next.fetch_add(NATIVE_ASSEMBLE_CHUNK_SIZE, core::sync::atomic::Ordering::Relaxed);
    if start >= row_count {
        return false;
    }
    let end = start.saturating_add(NATIVE_ASSEMBLE_CHUNK_SIZE).min(row_count);
    let mut row_frame = row_frame;
    for slot_idx in start..end {
        let Some(&row_idx) = dispatch.get(slot_idx) else {
            continue;
        };
        let Some(input) = inputs.get(row_idx) else {
            continue;
        };
        let res = if let Some(rf) = row_frame.as_deref_mut() {
            with_item_frame(rf, |rf| {
                let row_erased = Erased::new(rf);
                let row_alloc = row_erased.handle();
                let mut resolve_pos =
                    |item: ItemKey, site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                        if let Some(&pos) = local_pos_cache.get(&(item, site)) {
                            return Ok(pos);
                        }
                        if let Some(pos) = shared_pos.get(item, site) {
                            local_pos_cache.insert((item, site), pos);
                            return Ok(pos);
                        }
                        let wf = worker_frame.ok_or(blaze_ladder::seam::PositionGap::Unanswered)?;
                        let worker = worker_state.get_or_insert_with(|| pos_source.open_worker(wf));
                        let pos = pos_source.resolve_position(worker, item, site, row_alloc)?;
                        shared_pos.insert(item, site, pos);
                        local_pos_cache.insert((item, site), pos);
                        Ok(pos)
                    };
                assemble_one_native_row(
                    input,
                    module_name,
                    tls_getter_sym,
                    tls_desc_sym,
                    &mut resolve_pos,
                    row_alloc,
                    shared,
                )
            })
        } else {
            let mut resolve_pos =
                |_item: ItemKey, _site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                    Err(blaze_ladder::seam::PositionGap::Unanswered)
                };
            assemble_one_native_row(
                input,
                module_name,
                tls_getter_sym,
                tls_desc_sym,
                &mut resolve_pos,
                shared.local(),
                shared,
            )
        };
        local.push((row_idx, res));
    }
    true
}

/// Scatters per-worker `(row_idx, result)` outputs into exact ascending `0..row_count` order,
/// refusing any out-of-range, duplicated, or missing row index (Rule 25).
fn scatter_native_assembled_parts<'r>(
    row_count: usize,
    parts: OwnVec<
        OwnVec<(usize, Result<NativeAssembledRow<'r>, SelfCompileError>), SharedAlloc<'static>>,
        SharedAlloc<'static>,
    >,
    shared: SharedAlloc<'static>,
) -> Result<OwnVec<Result<NativeAssembledRow<'r>, SelfCompileError>, SharedAlloc<'static>>, SelfCompileError> {
    let mut slots: OwnVec<
        Option<Result<NativeAssembledRow<'r>, SelfCompileError>>,
        SharedAlloc<'static>,
    > = OwnVec::with_capacity_in(row_count, shared);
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
    let mut out: OwnVec<Result<NativeAssembledRow<'r>, SelfCompileError>, SharedAlloc<'static>> =
        OwnVec::with_capacity_in(row_count, shared);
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
) -> Result<OwnVec<Result<NativeAssembledRow<'r>, SelfCompileError>, SharedAlloc<'static>>, SelfCompileError> {
    let _assemble_span = cx.span("native compile: assemble records");
    let row_count = inputs.len();
    if row_count == 0 {
        return Ok(OwnVec::new_in(shared));
    }
    let any_has_positions = inputs.iter().any(|i| i.has_positions);
    let active = if let Ok(n) = usize::try_from(workers.get().min(cx.workers())) { n } else { 1 };
    let num_chunks = row_count.div_ceil(NATIVE_ASSEMBLE_CHUNK_SIZE);
    let worker_count = active.min(num_chunks).max(1);

    if worker_count <= 1 || row_count < NATIVE_ASSEMBLE_PAR_MIN_ROWS {
        let mut worker_frame = if any_has_positions {
            Some(
                Frame::with_reserve(NATIVE_ASSEMBLE_WORKER_FRAME, Tag::Other)
                    .map_err(|_| static_compile_err("failed to reserve native assemble worker frame"))?,
            )
        } else {
            None
        };
        let mut row_frame = if any_has_positions {
            Some(
                Frame::with_reserve(NATIVE_ASSEMBLE_ROW_FRAME, Tag::Other)
                    .map_err(|_| static_compile_err("failed to reserve native assemble row frame"))?,
            )
        } else {
            None
        };
        let mut local_pos_cache: Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>> =
            Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None });
        let mut out: OwnVec<Result<NativeAssembledRow<'r>, SelfCompileError>, SharedAlloc<'static>> =
            OwnVec::with_capacity_in(row_count, shared);
        let mut next_idx = 0usize;
        while next_idx < inputs.len() {
            with_worker_frame_batch(worker_frame.as_mut(), |wf| {
                let mut worker_state: Option<P::Worker<'_>> = None;
                while next_idx < inputs.len() {
                    let input = &inputs[next_idx];
                    next_idx += 1;
                    let res = if let Some(rf) = row_frame.as_mut() {
                        with_item_frame(rf, |rf| {
                            let row_erased = Erased::new(rf);
                            let row_alloc = row_erased.handle();
                            let mut resolve_pos =
                                |item: ItemKey, site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                                    if let Some(&pos) = local_pos_cache.get(&(item, site)) {
                                        return Ok(pos);
                                    }
                                    let wf = wf.ok_or(blaze_ladder::seam::PositionGap::Unanswered)?;
                                    let worker = worker_state.get_or_insert_with(|| pos_source.open_worker(wf));
                                    let pos = pos_source.resolve_position(worker, item, site, row_alloc)?;
                                    local_pos_cache.insert((item, site), pos);
                                    Ok(pos)
                                };
                            assemble_one_native_row(
                                input,
                                module_name,
                                tls_getter_sym,
                                tls_desc_sym,
                                &mut resolve_pos,
                                row_alloc,
                                shared,
                            )
                        })
                    } else {
                        let mut resolve_pos =
                            |_item: ItemKey, _site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
                                Err(blaze_ladder::seam::PositionGap::Unanswered)
                            };
                        assemble_one_native_row(
                            input,
                            module_name,
                            tls_getter_sym,
                            tls_desc_sym,
                            &mut resolve_pos,
                            shared.local(),
                            shared,
                        )
                    };
                    out.push(res);
                    if wf.is_some_and(|wf| wf.used() > NATIVE_ASSEMBLE_WORKER_RESET) {
                        break;
                    }
                }
            });
        }
        return Ok(out);
    }

    let dispatch_order = native_assemble_dispatch_order(inputs, shared);
    let dispatch_slice = dispatch_order.as_slice();
    let shared_pos_cache = SharedNativePosCache::new_in(shared);
    let shared_pos_ref = &shared_pos_cache;
    let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
    let next_ref = &next;
    let est_per_worker = (row_count / worker_count).saturating_add(NATIVE_ASSEMBLE_CHUNK_SIZE);

    let scope = cx.scope();
    scope.narrow_workers(workers, bstd::task::Class::Foreground);
    let mut handles = OwnVec::with_capacity_in(worker_count, shared);
    for _ in 0..worker_count {
        handles.push(scope.may_overlap(
            "native compile: assemble worker",
            4 << 20,
            move |wcx: &bstd::cx::Cx| -> Result<
                Result<
                    OwnVec<
                        (usize, Result<NativeAssembledRow<'r>, SelfCompileError>),
                        SharedAlloc<'static>,
                    >,
                    SelfCompileError,
                >,
                core::convert::Infallible,
            > {
                let mut worker_frame = if any_has_positions {
                    match Frame::with_reserve(NATIVE_ASSEMBLE_WORKER_FRAME, Tag::Other) {
                        Ok(f) => Some(f),
                        Err(err) => {
                            return Ok(Err(compile_err_display!(
                                shared,
                                "failed to reserve native assemble worker frame: ",
                                &err
                            )));
                        }
                    }
                } else {
                    None
                };
                let mut row_frame = if any_has_positions {
                    match Frame::with_reserve(NATIVE_ASSEMBLE_ROW_FRAME, Tag::Other) {
                        Ok(f) => Some(f),
                        Err(err) => {
                            return Ok(Err(compile_err_display!(
                                shared,
                                "failed to reserve native assemble row frame: ",
                                &err
                            )));
                        }
                    }
                } else {
                    None
                };
                let mut local_pos_cache: Map<
                    (ItemKey, u32),
                    (u32, u32),
                    FixedState,
                    SharedAlloc<'static>,
                > = Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: None });
                let mut local: OwnVec<
                    (usize, Result<NativeAssembledRow<'r>, SelfCompileError>),
                    SharedAlloc<'static>,
                > = OwnVec::with_capacity_in(est_per_worker, shared);

                loop {
                    let done = with_worker_frame_batch(
                        worker_frame.as_mut(),
                        |wf| -> Result<bool, SelfCompileError> {
                            let mut worker_state: Option<P::Worker<'_>> = None;
                            while step_native_assemble_chunk(
                                next_ref,
                                inputs,
                                dispatch_slice,
                                module_name,
                                tls_getter_sym,
                                tls_desc_sym,
                                pos_source,
                                wf,
                                &mut worker_state,
                                row_frame.as_mut(),
                                &mut local_pos_cache,
                                shared_pos_ref,
                                &mut local,
                                shared,
                            ) {
                                if wcx.check().is_err() {
                                    return Err(SelfCompileError::TimedOut(
                                        blaze_own::String::from_str_in(
                                            "native assemble worker cancelled or timed out",
                                            shared,
                                        ),
                                    ));
                                }
                                if wf.is_some_and(|wf| wf.used() > NATIVE_ASSEMBLE_WORKER_RESET) {
                                    return Ok(false);
                                }
                            }
                            Ok(true)
                        },
                    );
                    match done {
                        Ok(true) => break,
                        Ok(false) => continue,
                        Err(err) => return Ok(Err(err)),
                    }
                }
                Ok(Ok(local))
            },
        ));
    }

    let mut parts: OwnVec<
        OwnVec<(usize, Result<NativeAssembledRow<'r>, SelfCompileError>), SharedAlloc<'static>>,
        SharedAlloc<'static>,
    > = OwnVec::with_capacity_in(worker_count, shared);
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
                    compile_err_display!(shared, "native assemble worker task failed: ", &err)
                });
            }
        }
    }
    if scope.join(cx).is_err() {
        infra_err.get_or_insert_with(|| {
            static_compile_err("native assemble worker scope join failed")
        });
    }
    if let Some(err) = infra_err {
        return Err(err);
    }
    scatter_native_assembled_parts(row_count, parts, shared)
}

enum WalkRowResult<'a> {
    Entry(OwnVec<u8, SharedAlloc<'static>>),
    Pinned(&'a [u8]),
    Stub(OwnVec<u8, SharedAlloc<'static>>),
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
    root_count: usize,
    done: usize,
    pending: OwnVec<Option<Pending>, SharedAlloc<'static>>,
    results: OwnVec<Option<WalkRowResult<'a>>, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
    heap: &'static blaze_own::Heap,
}

impl NativeSelfWalkHost<'_, '_, '_, '_> {
    fn ensure_row_slots(&mut self) {
        let total = self.walk.len();
        while self.pending.len() < total {
            self.pending.push(None);
        }
        while self.results.len() < total {
            self.results.push(None);
        }
    }

    fn record_found(&mut self, row: usize, key: CodeKey) {
        if let Some(pinned) = self.codes.get_pinned(key) {
            if let Some(slot) = self.results.get_mut(row) {
                *slot = Some(WalkRowResult::Pinned(pinned));
            }
        } else if let Ok(Some(bytes)) = self.codes.get(key) {
            let mut owned = OwnVec::with_capacity_in(bytes.len(), self.shared);
            owned.extend_from_slice(bytes);
            if let Some(slot) = self.results.get_mut(row) {
                *slot = Some(WalkRowResult::Entry(owned));
            }
        }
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
        self.ensure_row_slots();
        let tabled = self.walk.tabled(row);
        let kind = self.walk.kind(row);
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(self.walk, row, tabled);
        self.maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        if let Some(prog) = self.maker.program() {
            prog.attach_shared(self.shared_front);
        }
        let shared_cache = self.codes.shared_cache();
        let mut verifier = WaveVerifier { maker: self.maker, shared: shared_cache };
        let begun = self
            .walk
            .begin(
                row,
                self.ids,
                self.codes,
                self.builder,
                &self.builder.producer,
                &mut verifier,
                &EntryForm,
                WALK_MOST,
                self.scratch,
            )
            .map_err(|e| SelfCompileError::Failed(std::format!("native walk begin: {e}")))?;
        match begun {
            Begun::Stepped(one) => {
                if let Stepped::Found(key) = one.stepped {
                    self.record_found(row, key);
                }
                self.done = self.done.saturating_add(1);
                Ok(())
            }
            Begun::Make(pend) => {
                let order = pend.order();
                let mut entry: AVec<'_, u8> = OwnVec::new_in(self.heap.alloc());
                let name = self.walk.name(row);
                let mut name_copy: AVec<'_, u8> = OwnVec::with_capacity_in(name.len(), self.heap.alloc());
                name_copy.extend_from_slice(name);
                match self.maker.make_order(order, &SelfCompileGrant, name_copy.as_slice(), &mut entry) {
                    Ok(()) => {
                        let poly_artifact = self.maker.take_poly_artifact();
                        self.codes.set_next_put_owner(tabled);
                        self.walk
                            .finish_with_poly::<RunError>(
                                pend, entry.as_slice(), poly_artifact.as_ref(), self.ids,
                                self.codes, &EntryForm, WALK_MOST, self.scratch,
                            )
                            .map_err(|e| SelfCompileError::Failed(std::format!("native walk finish: {e}")))?;
                        let mut owned = OwnVec::with_capacity_in(entry.len(), self.shared);
                        owned.extend_from_slice(entry.as_slice());
                        if let Some(slot) = self.results.get_mut(row) {
                            *slot = Some(WalkRowResult::Entry(owned));
                        }
                        self.done = self.done.saturating_add(1);
                        Ok(())
                    }
                    Err(why) if row >= self.root_count && kind == RowKind::Instance && why.scope() == blaze_ladder::scope::Scope::One => {
                        let _ = self.walk.abandon::<RunError>(pend);
                        let msg = std::format!("blaze native module: called unbuilt function: {why}");
                        let stub = make_unbuilt_stub_record(self.builder.isa, &msg, self.heap.alloc())?;
                        let mut owned = OwnVec::with_capacity_in(stub.len(), self.shared);
                        owned.extend_from_slice(stub.as_slice());
                        if let Some(slot) = self.results.get_mut(row) {
                            *slot = Some(WalkRowResult::Stub(owned));
                        }
                        self.done = self.done.saturating_add(1);
                        Ok(())
                    }
                    Err(why) => {
                        let _ = self.walk.abandon::<RunError>(pend);
                        Err(SelfCompileError::Failed(std::format!("native compile failed: {why}")))
                    }
                }
            }
        }
    }

    fn begin_row(&mut self, row: usize) -> Result<crate::code_pool::BatchWalkBegin<SelfCompileGrant>, SelfCompileError> {
        self.ensure_row_slots();
        let tabled = self.walk.tabled(row);
        let enclosers = crate::test_drive::suite_cache::local_enclosers_of(self.walk, row, tabled);
        let shared_cache = self.codes.shared_cache();
        let mut verifier = WaveVerifier { maker: self.maker, shared: shared_cache };
        let begun = self
            .walk
            .begin(
                row,
                self.ids,
                self.codes,
                self.builder,
                &self.builder.producer,
                &mut verifier,
                &EntryForm,
                WALK_MOST,
                self.scratch,
            )
            .map_err(|e| SelfCompileError::Failed(std::format!("native walk begin: {e}")))?;
        match begun {
            Begun::Stepped(one) => {
                if let Stepped::Found(key) = one.stepped {
                    self.record_found(row, key);
                }
                self.done = self.done.saturating_add(1);
                Ok(crate::code_pool::BatchWalkBegin::Done)
            }
            Begun::Make(pend) => {
                let order = pend.order();
                let symbol = self.walk.symbol(row);
                let raw_name = self.walk.name(row);
                let mut name = OwnVec::with_capacity_in(raw_name.len(), self.shared);
                name.extend_from_slice(raw_name);
                if let Some(slot) = self.pending.get_mut(row) {
                    *slot = Some(pend);
                }
                Ok(crate::code_pool::BatchWalkBegin::Dispatch(
                    crate::code_pool::CompileRequest {
                        code_flight: None,
                        row,
                        symbol: symbol.0,
                        order,
                        proof: SelfCompileGrant,
                        name,
                        enclosers,
                        lir_key_spec: None,
                        verify: crate::code_pool::WorkerVerify::CacheMiss,
                    },
                ))
            }
        }
    }

    fn finish_row(&mut self, done: crate::code_pool::CompileOutcome<()>) -> Result<(), SelfCompileError> {
        let row = done.row;
        let kind = self.walk.kind(row);
        let pend = self
            .pending
            .get_mut(row)
            .and_then(Option::take)
            .ok_or_else(|| SelfCompileError::Failed(std::format!("missing pending row {row}")))?;
        match done.result {
            Ok(crate::code_pool::CompileSuccess::Made(entry_bytes)) => {
                let tabled = self.walk.tabled(row);
                self.codes.set_next_put_owner(tabled);
                self.walk
                    .finish_with_poly::<RunError>(
                        pend, entry_bytes.as_slice(), done.poly_artifact.as_ref(), self.ids,
                        self.codes, &EntryForm, WALK_MOST, self.scratch,
                    )
                    .map_err(|e| SelfCompileError::Failed(std::format!("native walk finish: {e}")))?;
                self.ensure_row_slots();
                if let Some(slot) = self.results.get_mut(row) {
                    *slot = Some(WalkRowResult::Entry(entry_bytes));
                }
                self.done = self.done.saturating_add(1);
                Ok(())
            }
            Ok(crate::code_pool::CompileSuccess::VerifiedHit { under, .. }) => {
                let _ = self.walk.abandon::<RunError>(pend);
                self.record_found(row, under);
                self.done = self.done.saturating_add(1);
                Ok(())
            }
            Err(crate::code_pool::CompileError::Refused(refusal))
                if row >= self.root_count && kind == RowKind::Instance =>
            {
                let _ = self.walk.abandon::<RunError>(pend);
                let stub_msg = std::format!("blaze native module: called unbuilt function: {}", refusal.walk.as_str());
                let stub = make_unbuilt_stub_record(self.builder.isa, &stub_msg, self.heap.alloc())?;
                let mut owned = OwnVec::with_capacity_in(stub.len(), self.shared);
                owned.extend_from_slice(stub.as_slice());
                if let Some(slot) = self.results.get_mut(row) {
                    *slot = Some(WalkRowResult::Stub(owned));
                }
                self.done = self.done.saturating_add(1);
                Ok(())
            }
            Err(crate::code_pool::CompileError::Refused(refusal)) => {
                let _ = self.walk.abandon::<RunError>(pend);
                Err(SelfCompileError::Failed(std::string::String::from(refusal.walk.as_str())))
            }
            Err(crate::code_pool::CompileError::Fatal(msg))
            | Err(crate::code_pool::CompileError::Panicked(msg)) => {
                let _ = self.walk.abandon::<RunError>(pend);
                Err(SelfCompileError::Failed(std::string::String::from(msg.as_str())))
            }
        }
    }

    fn format_row_label(&self, row: usize, out: &mut crate::engine_status::Label) {
        let tabled = self.walk.tabled(row);
        crate::code_pool::format_item_short_label(self.records, tabled, 36, out);
    }

    fn infra_error(&self, msg: core::fmt::Arguments<'_>) -> SelfCompileError {
        SelfCompileError::Failed(std::format!("{msg}"))
    }
}

/// Pluggable walk-execution boundary for [`emit_native_from_records`] (Batch-2 Lane C2 hook):
/// Batch-1 executes each closure walk through [`crate::code_pool::CodePool::run_walk`]; Batch-2
/// Lane C2 swaps in the wave-shared `NativeCodePool` without changing `emit_native_from_records`
/// or `NativeSelfWalkHost`.
pub(crate) trait NativeWalkRunner {
    #[expect(clippy::too_many_arguments, reason = "canonical CodePool::run_walk handoff boundary for Lane C2")]
    fn run_native_walk<S, H>(
        &self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        source: &S,
        shared_front: &SharedLazyFrontHandle,
        worker_budget: usize,
        module_name: &str,
        slot: crate::engine_status::SlotHandle<'_>,
        next_row: &mut usize,
        host: &mut H,
        heap: &'static blaze_own::Heap,
    ) -> Result<(), H::Error>
    where
        S: crate::code_pool::WorkerSource,
        H: crate::code_pool::BatchWalkHost<S::Grant, S::PendingBatch>;
}

struct LocalCodePoolRunner;

impl NativeWalkRunner for LocalCodePoolRunner {
    fn run_native_walk<S, H>(
        &self,
        cx: &bstd::cx::Cx,
        clock: &bstd::clock::Clock,
        source: &S,
        shared_front: &SharedLazyFrontHandle,
        worker_budget: usize,
        module_name: &str,
        slot: crate::engine_status::SlotHandle<'_>,
        next_row: &mut usize,
        host: &mut H,
        heap: &'static blaze_own::Heap,
    ) -> Result<(), H::Error>
    where
        S: crate::code_pool::WorkerSource,
        H: crate::code_pool::BatchWalkHost<S::Grant, S::PendingBatch>,
    {
        crate::code_pool::CodePool::run_walk(
            cx,
            clock,
            source,
            shared_front,
            crate::job_texts::Procs::None,
            crate::code_pool::BatchWalkConfig::for_workers(worker_budget, false),
            next_row,
            crate::code_pool::WalkProgress::Slot {
                handle: slot,
                prefix: module_name,
                phase: "compiling",
            },
            host,
            heap.alloc(),
            heap,
        )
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
    mode: CompileMode,
    shim_idx: Option<usize>,
    module_name: &str,
    pm_crate_key: Option<CrateItemKey>,
    native_export: Option<&crate::engine_native::ExportNative<'a>>,
    worker_budget_override: Option<usize>,
    wave: Option<&NativeWaveCache>,
    slot: crate::engine_status::SlotHandle<'_>,
    frame: &'a Frame,
    bump: Bump<'a>,
    alloc: Alloc<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<std::vec::Vec<u8>, SelfCompileError> {
    let platform = host_platform()?;
    let heap_alloc = heap.alloc();
    let shared_alloc = heap.shared();
    let builder = native_builder(tc_id, producers)?;

    let partition = NativeCodePartition::for_emit(mode, shim_idx);
    let local_front: Option<SharedLazyFrontHandle> = match wave {
        Some(_) => None,
        None => Some(Arc::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc)),
    };
    let shared_front: &SharedLazyFrontHandle = match (wave, &local_front) {
        (Some(w), _) => w.shared_front_for(partition),
        (None, Some(f)) => f,
        (None, None) => {
            return Err(SelfCompileError::Failed(std::string::String::from(
                "missing SharedLazyFront handle",
            )));
        }
    };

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
            partition,
        },
        alloc,
    );
    let mut codes = WaveCodeStore::new(
        wave.map(|w| w.shared_code_for(partition)),
        &ids,
        frame,
        alloc,
        heap_alloc,
    );
    let mut walk_scratch = WalkScratch::new_in(heap_alloc);

    let native_export_items: &[blaze_id::ItemKey] =
        native_export.map_or(&[], |n| n.items.as_slice());
    let (entry, personality, maker_entry, maker_start, shim_override, bootstrap_init, dylib_exports) = match mode {
        CompileMode::BuildScript => {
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
            let bootstrap_init = if let Some(comptime_crate) = shim_idx {
                let mut found_init = None;
                records.each_item(comptime_crate, &mut |key, _| {
                    if found_init.is_none()
                        && records.kind_of_item(key) == Some(ItemKind::Function)
                        && records.name_of(key) == Some(COMPTIME_EARLY_INIT_SYMBOL)
                    {
                        found_init = Some((key, checker_of(key)));
                    }
                });
                let (_, init_item) = found_init.ok_or_else(|| {
                    SelfCompileError::Failed(std::format!(
                        "injected comptime shim crate missing fn `{COMPTIME_EARLY_INIT_SYMBOL}`"
                    ))
                })?;
                let (init_sym, init_name) = encode_bare_instance(init_item, alloc)?;
                walk.root::<RunError>((init_item, init_name.as_slice()), WALK_MOST)
                    .map_err(|e| SelfCompileError::Failed(std::format!("comptime bootstrap_init root: {e}")))?;
                Some(init_sym)
            } else {
                None
            };
            let maker_entry = match roots.shim() {
                Some(shim) => Some(shim.main.tabled),
                None => (!roots.is_empty()).then(|| roots.root(0).tabled),
            };
            let entry = entry_of_roots(&roots);
            let personality = roots.head().personality;
            (entry, personality, maker_entry, roots.maker_start, shim_idx, bootstrap_init, None)
        }
        CompileMode::ProcMacro => {
            let shim_crate = shim_idx.ok_or_else(|| {
                SelfCompileError::Failed(std::string::String::from("missing native proc-macro shim crate index"))
            })?;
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
            let pm_key = pm_crate_key.ok_or_else(|| {
                SelfCompileError::Failed(std::string::String::from("missing proc-macro crate key"))
            })?;
            let decls_lib_key = proc_macro_decls_key(pm_key);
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
                None,
                Some([( "blaze_proc_macro_expand", expand_sym), (PROC_MACRO_DECLS_GLOBAL, decls_sym)]),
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

    let root_count = walk.len();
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
        root_count,
        done: 0,
        pending: OwnVec::new_in(shared_alloc),
        results: OwnVec::new_in(shared_alloc),
        shared: shared_alloc,
        heap,
    };

    let cache_path = native_code_cache_path(
        store,
        &ids.producers_digest,
        partition,
        keys,
        lang_crates,
    );
    let mut dep_shard_paths: AVec<'_, (CrateItemKey, PathBuf)> = OwnVec::new_in(alloc);
    for (idx, &is_shareable) in shareable_deps.iter().enumerate() {
        if is_shareable && let Some(&dep_key) = keys.get(idx) {
            let dep_path = native_dep_code_cache_path(
                store,
                &ids.producers_digest,
                partition,
                keys,
                lang_crates,
                dep_key,
            );
            dep_shard_paths.push((dep_key, dep_path));
        }
    }
    if let Some(w) = wave {
        let shared_code = w.shared_code_for(partition);
        if shared_code.load_shard_from_disk_once(CodeShard::Toolchain, &cache_path) {
            w.compile_gate().mark_partition_warmed(partition);
        }
        for (dep_key, dep_path) in &dep_shard_paths {
            let _ = shared_code.load_shard_from_disk_once(CodeShard::Dep(*dep_key), dep_path);
        }
    }

    let total_workers = usize::try_from(cx.workers())
        .unwrap_or(1)
        .clamp(1, crate::code_pool::MAX_WORKERS);
    let mut next_row = 0usize;
    let effective_worker_budget = {
        let mut gate_guard = match wave {
            Some(w) => Some(w.compile_gate().acquire_capped(
                cx,
                clock,
                partition,
                total_workers,
                worker_budget_override,
                shared_alloc,
            )?),
            None => None,
        };
        let gate_budget = gate_guard.as_ref().map_or(total_workers, CompileGateGuard::worker_budget);
        let reserved_threads = worker_budget_override
            .map_or(gate_budget, |ov| ov.clamp(1, crate::code_pool::MAX_WORKERS).min(gate_budget));
        // Reserve 1 thread for this outer `MacroModule` coordinator; spawn up to
        // `reserved_threads - 1` `must_overlap` walk workers on genuinely idle pool threads
        // (`1 + (reserved_threads - 1) == reserved_threads`, zero oversubscription and zero
        // `Pool::reserve` starvation back to single-threaded serial compilation).
        let walk_workers = reserved_threads.saturating_sub(1);
        let _walk_span = cx.span("native compile: closure walk");
        let walk_runner = LocalCodePoolRunner;
        walk_runner.run_native_walk(
            cx,
            clock,
            &factory,
            shared_front,
            walk_workers,
            module_name,
            slot,
            &mut next_row,
            &mut host,
            heap,
        )?;
        if let Some(g) = gate_guard.as_mut() {
            g.mark_warmed();
        }
        reserved_threads
    };
    if let Some(w) = wave {
        let shared_code = w.shared_code_for(partition);
        shared_code.save_shard_to_disk_if_dirty(CodeShard::Toolchain, &cache_path);
        for (dep_key, dep_path) in &dep_shard_paths {
            shared_code.save_shard_to_disk_if_dirty(CodeShard::Dep(*dep_key), dep_path);
        }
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
    let export_workers_u32 = if let Ok(n) = u32::try_from(worker_budget) { n.max(1) } else { 1 };
    let export_workers = core::num::NonZeroU32::new(export_workers_u32)
        .unwrap_or(core::num::NonZeroU32::MIN);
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
            untrusted_prefixes
                .binary_search_by_key(&prefix, |&(p, _)| p)
                .ok()
                .and_then(|at| untrusted_prefixes.get(at))
                .and_then(|&(_, krate_idx)| crate_names.get(krate_idx).copied())
        } else {
            None
        };
        let entry_has_positions = |slice: &[u8]| -> bool {
            if kind != RowKind::Instance {
                return false;
            }
            let Ok(rec) = statics::entry_record(slice) else {
                return false;
            };
            let Ok(view) = read_record(rec) else {
                return false;
            };
            view.position_slots() > 0
        };
        let (payload, has_positions) = match res {
            WalkRowResult::Stub(stub_bytes) => {
                (NativeAssemblePayload::Stub(stub_bytes.as_slice()), false)
            }
            WalkRowResult::Entry(entry_bytes) => {
                let slice = entry_bytes.as_slice();
                (NativeAssemblePayload::Entry(slice), entry_has_positions(slice))
            }
            WalkRowResult::Pinned(pinned) => {
                let slice = *pinned;
                (NativeAssemblePayload::Entry(slice), entry_has_positions(slice))
            }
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

    let pos_source = FrozenNativePosSource { keys, crate_names, kept: frozen_kept };
    let assembled_rows = assemble_native_rows(
        cx,
        export_workers,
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
        let getter_entry = make_getter_entry(builder.isa, alloc)
            .map_err(|why| SelfCompileError::Failed(std::format!("make TLS getter: {why:?}")))?;
        let getter_copied: &'a [u8] = bump.alloc_slice_copy(getter_entry.as_slice());
        let getter_rec = statics::entry_record(getter_copied)
            .map_err(|why| SelfCompileError::Failed(std::format!("decode TLS getter entry: {why}")))?;
        let getter_view = read_record(getter_rec)
            .map_err(|why| SelfCompileError::Failed(std::format!("decode TLS getter record: {why}")))?;
        functions.push(RecordFunction { symbol: tls_getter_sym, record: getter_view, tier: Tier::Fast });

        let ender_entry = make_ender_entry(builder.isa, alloc)
            .map_err(|why| SelfCompileError::Failed(std::format!("make TLS ender: {why:?}")))?;
        let ender_copied: &'a [u8] = bump.alloc_slice_copy(ender_entry.as_slice());
        let ender_rec = statics::entry_record(ender_copied)
            .map_err(|why| SelfCompileError::Failed(std::format!("decode TLS ender entry: {why}")))?;
        let ender_view = read_record(ender_rec)
            .map_err(|why| SelfCompileError::Failed(std::format!("decode TLS ender record: {why}")))?;
        functions.push(RecordFunction { symbol: tls_ender_sym, record: ender_view, tier: Tier::Fast });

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
        bootstrap_init,
        symbol_names: &[],
        producer: Some(MODULE_PRODUCER),
    };

    let export_runner = NativeExportRunner { cx, workers: export_workers, shared: shared_alloc };
    let mut out_bytes: AVec<'static, u8> = OwnVec::new_in(heap_alloc);
    match dylib_exports {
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
            .map_err(|e| SelfCompileError::Failed(std::format!("proc-macro native dylib export failed: {e}")))?;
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
            .map_err(|e| SelfCompileError::Failed(std::format!("build-script native executable export failed: {e}")))?;
        }
    }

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
    if final_dir.join(marker_file).is_file() {
        return Ok(());
    }
    let seq = next_stage_seq();
    let stage = stage_root.join(std::format!("{key}.{}.{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&stage);
    let stage = ensure_module_dir(stage)?;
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
            return Ok(());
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
        CompileMode, NativeCodePartition, NativeToolchainBodyIds, NativeWaveCache, PublishedSafety,
        WaveCodeStore, encode_bare_instance, is_compiler_emitted_outside_symbol,
        is_overridable_outside_symbol, is_pure_wave_toolchain_entry,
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
    fn script_digest_errors_preserve_transient_failures() {
        use super::{SelfCompileError, script_deps_error};
        use blaze_proc_macro::script_unit::DepsDigestError;

        let frame = blaze_mem::MemError::Exhausted { tag: Tag::Other, reserved: 1, wanted: 2 };
        assert!(script_deps_error("example", DepsDigestError::Frame(frame)).is_hole());
        let read = DepsDigestError::Path {
            package: LockId(0),
            error: SelfCompileError::StoreError("read interrupted".into()),
        };
        assert!(script_deps_error("example", read).is_hole());
        assert!(!script_deps_error("example", DepsDigestError::InvalidPackage(LockId(1))).is_hole());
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
        for &item in read_items {
            let (_, encoded_name) = encode_bare_instance(item, alloc).expect("encode item name");
            let mut question = OwnVec::with_capacity_in(9 + encoded_name.len(), alloc);
            question.push(blaze_ladder::code_records::reads::ReadKind::Resolve as u8);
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
    fn overridable_outside_symbols_cover_all_comptime_shims_and_keep_pure_helpers_shareable() {
        // Core I/O & env C symbols that VerifiedSafe shims override must remain classified as
        // overridable outside symbols so partition isolation covers every shimmed symbol.
        for sym in ["open", "stat", "getenv", "opendir", "read", "write", "clock_gettime", "posix_spawn"] {
            assert!(
                is_overridable_outside_symbol(sym),
                "expected `{sym}` to be marked overridable outside symbol"
            );
        }
        for &sym in blaze_comptime_sys::EXPORTED_C_NAMES {
            assert!(
                is_overridable_outside_symbol(sym),
                "every EXPORTED_C_NAMES entry (`{sym}`) must be overridable"
            );
        }
        assert!(is_overridable_outside_symbol("rust_begin_unwind"));
        assert!(is_overridable_outside_symbol("__rust_alloc"));

        for pure in ["memcpy", "memmove", "memset", "memcmp", "strlen", "malloc", "free"] {
            assert!(
                !is_overridable_outside_symbol(pure),
                "pure helper `{pure}` must not be marked overridable"
            );
        }

        // Prove BOTH cross-partition isolation AND intra-partition sharing of `std::sys`/`io`/
        // `fs`/`env`/`__rust_*` records (Rule 21).
        let heap = blaze_own::testing::heap();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let wave = NativeWaveCache::new_in(heap.shared());
        let producers = crate::producers::table(b"test-partition-isolation");
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let builder = Builder {
            isa: Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
            tier: TierName::Reference,
            settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Unwind),
            toolchain: blaze_toolchain::PINNED,
            producer: producers.get::<blaze_ids::producer::CodeBuilder>(),
            edition,
        };
        let tc_crate = CrateItemKey(ContentId([0x10; 32]));
        let std_item = item_in_crate(tc_crate, 7);
        let keys = [tc_crate];
        let lang_crates = [0usize];

        let partitions = [
            NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: true },
            NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: false },
            NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: false },
            NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: true },
        ];

        // 1. Cryptographically disjoint `BodyId::key` across every pair of partitions.
        let mut body_keys = std::vec::Vec::new();
        for &part in &partitions {
            let ids = NativeToolchainBodyIds::new(
                &keys,
                &lang_crates,
                blaze_toolchain::PINNED,
                &producers,
                &builder,
                part,
                alloc,
            );
            let bk = ids.body_check(std_item).expect("toolchain body_check").key;
            assert!(
                !body_keys.contains(&bk),
                "partition {part:?} must produce a cryptographically distinct BodyId key"
            );
            body_keys.push(bk);
        }

        // 2. Intra-partition sharing of `std::sys`/`io`/`fs`/`env`/`__rust_*` records +
        //    cross-partition cache bucket isolation.
        let safe_bs = partitions[0];
        let unsafe_bs = partitions[1];
        let proc_macro = partitions[2];

        let safe_ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            safe_bs,
            alloc,
        );
        let unsafe_ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            unsafe_bs,
            alloc,
        );
        let pm_ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            proc_macro,
            alloc,
        );

        let mut safe_writer = WaveCodeStore::new(
            Some(wave.shared_code_for(safe_bs)),
            &safe_ids,
            &frame,
            alloc,
            heap.alloc(),
        );
        let safe_reader = WaveCodeStore::new(
            Some(wave.shared_code_for(safe_bs)),
            &safe_ids,
            &frame,
            alloc,
            heap.alloc(),
        );
        let unsafe_reader = WaveCodeStore::new(
            Some(wave.shared_code_for(unsafe_bs)),
            &unsafe_ids,
            &frame,
            alloc,
            heap.alloc(),
        );
        let pm_reader = WaveCodeStore::new(
            Some(wave.shared_code_for(proc_macro)),
            &pm_ids,
            &frame,
            alloc,
            heap.alloc(),
        );

        for (tag, sym) in [
            (1u8, "open"),
            (2u8, "stat"),
            (3u8, "getenv"),
            (4u8, "opendir"),
            (5u8, "read"),
            (6u8, "__rust_alloc"),
        ] {
            let rec = make_outside_code_record(sym, alloc);
            let entry = wrap_as_code_entry(rec.as_slice(), alloc);
            assert!(
                is_pure_wave_toolchain_entry(entry.as_slice(), &safe_ids),
                "toolchain record calling `{sym}` must be shareable within its matching partition"
            );
            let key = CodeKey(ContentId([tag; 32]));
            safe_writer
                .put(CodeClass::Toolchain, key, entry.as_slice())
                .expect("partitioned shared put succeeds");
            assert!(
                safe_reader.get(key).expect("same-partition get").is_some(),
                "second VerifiedSafe build script must reuse `{sym}` from its partition cache"
            );
            assert!(
                unsafe_reader.get(key).expect("cross-partition get").is_none(),
                "AllowlistedUnsafe partition must NEVER see VerifiedSafe `{sym}` record"
            );
            assert!(
                pm_reader.get(key).expect("cross-partition get").is_none(),
                "ProcMacro partition must NEVER see VerifiedSafe `{sym}` record"
            );
        }
    }

    #[test]
    fn shared_native_code_cache_isolates_overridable_io_records_across_scripts() {
        let heap = blaze_own::testing::heap();
        let frame = Frame::new(Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let wave = NativeWaveCache::new_in(heap.shared());
        let producers = crate::producers::table(b"test-cache-isolation");
        let edition = edition::PackageEdition::of_manifest("2024").expect("2024 edition");
        let builder = Builder {
            isa: Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs },
            tier: TierName::Reference,
            settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Unwind),
            toolchain: blaze_toolchain::PINNED,
            producer: producers.get::<blaze_ids::producer::CodeBuilder>(),
            edition,
        };
        let prog_crate = CrateItemKey(ContentId([0xaa; 32]));
        let tc_crate = CrateItemKey(ContentId([0xbb; 32]));
        let prog_item = item_in_crate(prog_crate, 1);
        let tc_item = item_in_crate(tc_crate, 2);
        let keys = [prog_crate, tc_crate];
        let lang_crates = [1usize];

        let safe_part = NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: true };
        let unsafe_part =
            NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: false };
        let safe_ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            safe_part,
            alloc,
        );
        let unsafe_ids = NativeToolchainBodyIds::new(
            &keys,
            &lang_crates,
            blaze_toolchain::PINNED,
            &producers,
            &builder,
            unsafe_part,
            alloc,
        );

        let mut safe_store = WaveCodeStore::new(
            Some(wave.shared_code_for(safe_part)),
            &safe_ids,
            &frame,
            alloc,
            heap.alloc(),
        );
        let unsafe_store = WaveCodeStore::new(
            Some(wave.shared_code_for(unsafe_part)),
            &unsafe_ids,
            &frame,
            alloc,
            heap.alloc(),
        );

        // Overridable I/O records ARE shared within the matching partition, but isolated across
        // VerifiedSafe vs AllowlistedUnsafe partitions.
        for (tag, sym) in [(1u8, "open"), (2u8, "stat"), (3u8, "getenv"), (4u8, "opendir")] {
            let rec = make_outside_code_record(sym, alloc);
            let entry = wrap_as_code_entry_with_reads(rec.as_slice(), &[tc_item], alloc);
            assert!(
                is_pure_wave_toolchain_entry(entry.as_slice(), &safe_ids),
                "toolchain-only record calling `{sym}` must be shareable within its partition"
            );
            let key = CodeKey(ContentId([tag; 32]));
            safe_store.put(CodeClass::Toolchain, key, entry.as_slice()).expect("shared put succeeds");
            assert!(
                wave.shared_code_for(safe_part).get_entry(key).is_some(),
                "matching partition cache must store `{sym}` toolchain record"
            );
            assert!(
                unsafe_store.get(key).expect("cross-partition get").is_none(),
                "opposite partition must NEVER observe `{sym}` record"
            );
        }

        // Any toolchain entry whose read list touches a non-toolchain (`CodeClass::Program`) item
        // must STILL be rejected from SharedNativeCodeCache and kept private in `local`.
        let impure_rec = make_outside_code_record("memcpy", alloc);
        let impure_entry = wrap_as_code_entry_with_reads(impure_rec.as_slice(), &[prog_item], alloc);
        assert!(
            !is_pure_wave_toolchain_entry(impure_entry.as_slice(), &safe_ids),
            "entry reading a CodeClass::Program item must NEVER be shared across modules"
        );
        let impure_key = CodeKey(ContentId([0xee; 32]));
        safe_store
            .put(CodeClass::Toolchain, impure_key, impure_entry.as_slice())
            .expect("local put succeeds");
        assert!(
            wave.shared_code_for(safe_part).get_entry(impure_key).is_none(),
            "program-reading entry must stay private to local store"
        );
        assert!(
            safe_store.get(impure_key).expect("local get").is_some(),
            "local store must still serve private entry to its owning compile"
        );
    }

    #[test]
    fn verified_safe_layer3_refuses_untrusted_outside_calls_and_allows_compiler_routines() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();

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
    fn x86_64_native_module_bzcode10_stub_and_dylib_export() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let x64_isa = blaze_emit::Isa { arch: blaze_emit::Arch::X86_64, lse: false, os: blaze_emit::Os::Linux };

        let stub = super::make_unbuilt_stub_record(x64_isa, "unbuilt x86_64 stub", alloc)
            .expect("x86-64 unbuilt stub record");
        let stub_copy = bump.alloc_slice_copy(stub.as_slice());
        let mat = super::materialize_native_record(
            stub_copy,
            |_, _| Err(blaze_ladder::seam::PositionGap::Unanswered),
            alloc,
            heap.shared(),
        )
        .expect("materialize x86-64 bzcode10 stub");
        let super::NativeAssembledRecord::Borrowed(view) = mat else {
            panic!("position-free stub must stay zero-copy Borrowed");
        };
        assert!(view.is_x86_64(), "x86-64 stub must preserve FLAG_X86_64");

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

        bstd::test::assert_eq!(CompileGate::steady_worker_budget(18), 3);
        bstd::test::assert_eq!(CompileGate::steady_worker_budget(8), 2);
        bstd::test::assert_eq!(CompileGate::steady_worker_budget(4), 2);
        bstd::test::assert_eq!(CompileGate::steady_worker_budget(24), 4);
        bstd::test::assert_eq!(CompileGate::steady_worker_budget(1), 1);

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let gate = std::sync::Arc::new(CompileGate::new_in(shared));
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(7, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
        let safe_bs = NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: true };

        let mut leader = gate.acquire(&cx, &clock, safe_bs, 18, shared).expect("leader acquires");
        assert_eq!(leader.worker_budget(), 18);

        let entered = std::sync::Arc::new(core::sync::atomic::AtomicBool::new(false));
        let gate_bg = std::sync::Arc::clone(&gate);
        let entered_bg = std::sync::Arc::clone(&entered);
        let worker = std::thread::spawn(move || {
            let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(8, bstd::io::Limits::USUAL));
            let clock = io.clock().expect("simulated clock");
            let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
            let g = gate_bg.acquire(&cx, &clock, safe_bs, 18, shared).expect("follower acquires");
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
        let pm = NativeCodePartition::for_emit(CompileMode::ProcMacro, Some(1));
        gate8.mark_partition_warmed(pm);
        let g1 = gate8.acquire(&cx, &clock, pm, 8, shared).expect("slot 1/4");
        let g2 = gate8.acquire(&cx, &clock, pm, 8, shared).expect("slot 2/4");
        let g3 = gate8.acquire(&cx, &clock, pm, 8, shared).expect("slot 3/4");
        let g4 = gate8.acquire(&cx, &clock, pm, 8, shared).expect("slot 4/4");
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
    fn compile_gate_allows_cross_partition_warmup_without_starvation() {
        use super::CompileGate;

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let gate = CompileGate::new_in(shared);
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(9, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
        let bs = NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: false };
        let pm = NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: false };

        // BuildScript partition is already warmed and holding 1 steady compile (3 of 18 workers).
        gate.mark_partition_warmed(bs);
        let bs_guard = gate.acquire(&cx, &clock, bs, 18, shared).expect("bs steady");
        assert_eq!(bs_guard.worker_budget(), 3);

        // ProcMacro warmup leader must NOT starve waiting for active_workers == 0: it claims the
        // remaining 15 workers immediately without oversubscribing 18.
        let mut pm_leader = gate.acquire(&cx, &clock, pm, 18, shared).expect("pm warmup leader");
        assert_eq!(pm_leader.worker_budget(), 15);
        pm_leader.mark_warmed();
        drop(pm_leader);
        drop(bs_guard);
    }

    #[test]
    fn native_code_cache_roundtrip_and_corruption_rejected() {
        use super::SharedNativeCodeCache;

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let tmp = std::env::temp_dir().join(std::format!(
            "blaze-native-code-cache-test-{}.bin",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&tmp);

        let key = CodeKey(ContentId::of("test native code cache key", b"ptr"));
        let content = CodeKey(ContentId::of("test native code cache content", b"val"));
        let payload = b"compiled-toolchain-code-record-bytes";

        let writer = SharedNativeCodeCache::new_in(shared);
        writer.put(content, payload).expect("put entry");
        writer.point(key, content);
        writer.save_to_disk_if_dirty(&tmp);
        assert!(tmp.is_file(), "cache file should be written atomically");

        let reader = SharedNativeCodeCache::new_in(shared);
        assert!(reader.load_from_disk_once(&tmp), "valid cache must load");
        assert_eq!(reader.pointed(key), Some(content));
        assert!(reader.is_verified(key, content));
        assert_eq!(
            reader.get_entry(content).as_deref(),
            Some(payload.as_slice())
        );

        // Flip 1 byte in the payload -> BLAKE3 checksum verification must reject the whole file.
        let mut bad = std::fs::read(&tmp).expect("read written cache");
        bad[20] ^= 0xff;
        std::fs::write(&tmp, &bad).expect("write corrupted cache");
        let corrupted_reader = SharedNativeCodeCache::new_in(shared);
        assert!(
            !corrupted_reader.load_from_disk_once(&tmp),
            "corrupted cache file must be rejected by BLAKE3 verification"
        );
        assert_eq!(corrupted_reader.pointed(key), None);

        // Truncated file must also be rejected cleanly.
        std::fs::write(&tmp, &bad[..24]).expect("write truncated cache");
        let truncated_reader = SharedNativeCodeCache::new_in(shared);
        assert!(!truncated_reader.load_from_disk_once(&tmp));

        let _ = std::fs::remove_file(&tmp);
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

    /// Causal regression for Issue #3075 (Rule 21, Rule 23):
    /// Two distinct `ProducerId<Scripts>` (`old` vs `new`) publish to distinct content-addressed
    /// keys under `<store>/build-script/modules/` and `lookup_cached_build_script_module` never
    /// collides or reuses another producer's `builder blaze-native` build-script binary.
    #[test]
    fn build_script_module_cache_isolates_distinct_scripts_producers() {
        use super::{PublishedSafety, lookup_cached_build_script_module, publish_build_script_module};
        use blaze_proc_macro::module::sha256_hex;
        use blaze_proc_macro::script_unit;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let store = std::env::temp_dir().join(std::format!(
            "blaze-issue-3075-bs-producer-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&store);
        let host = crate::graph::TRIPLE;

        let prod_old = crate::producers::proc_macro_compiler_id(
            blaze_ids::producer::Producers::for_tests(b"blaze-old-v1")
                .get::<blaze_ids::producer::Scripts>(),
        );
        let prod_new = crate::producers::proc_macro_compiler_id(
            blaze_ids::producer::Producers::for_tests(b"blaze-new-v2")
                .get::<blaze_ids::producer::Scripts>(),
        );
        assert_ne!(prod_old, prod_new, "distinct Scripts producers must have distinct hex IDs");

        let make_id_text = |producer: &str| {
            std::format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default\ntarget {host}\ntoolchain {}\n{}{producer}\n{}\n",
                script_unit::NATIVE_BOOTSTRAP_HEADER,
                blaze_toolchain::PINNED,
                script_unit::PRODUCED_ID_PREFIX,
                script_unit::NATIVE_SELF_LINE,
            )
        };
        let id_old = make_id_text(prod_old.as_str());
        let id_new = make_id_text(prod_new.as_str());
        let key_old = sha256_hex(id_old.as_bytes());
        let key_new = sha256_hex(id_new.as_bytes());
        assert_ne!(key_old, key_new, "distinct producers must hash to distinct module store keys");

        let sha_old = sha256_hex(b"old-script-bin");
        let sha_new = sha256_hex(b"new-script-bin");
        publish_build_script_module(
            &store,
            &key_old,
            &id_old,
            b"old-script-bin",
            &sha_old,
            PublishedSafety::NativeFfi,
        )
        .expect("publish old");

        // Old hits its own cached binary; upgraded producer MUST miss cleanly.
        let hit_old = lookup_cached_build_script_module(
            &store,
            "serde",
            "1.0.219",
            &["default"],
            host,
            None,
            prod_old.as_str(),
            alloc,
        )
        .expect("lookup old");
        assert_eq!(hit_old.as_deref(), Some(sha_old.as_str()));

        let miss_new = lookup_cached_build_script_module(
            &store,
            "serde",
            "1.0.219",
            &["default"],
            host,
            None,
            prod_new.as_str(),
            alloc,
        )
        .expect("lookup new before publish");
        assert_eq!(
            miss_new.as_deref(),
            None,
            "upgraded producer must NOT reuse older producer's `builder blaze-native` module"
        );

        // Publish upgraded producer alongside old: both hit their own binary with zero Ambiguous.
        publish_build_script_module(
            &store,
            &key_new,
            &id_new,
            b"new-script-bin",
            &sha_new,
            PublishedSafety::NativeFfi,
        )
        .expect("publish new");
        let hit_old_again = lookup_cached_build_script_module(
            &store,
            "serde",
            "1.0.219",
            &["default"],
            host,
            None,
            prod_old.as_str(),
            alloc,
        )
        .expect("lookup old with both present");
        let hit_new = lookup_cached_build_script_module(
            &store,
            "serde",
            "1.0.219",
            &["default"],
            host,
            None,
            prod_new.as_str(),
            alloc,
        )
        .expect("lookup new with both present");
        assert_eq!(hit_old_again.as_deref(), Some(sha_old.as_str()));
        assert_eq!(hit_new.as_deref(), Some(sha_new.as_str()));

        let _ = std::fs::remove_dir_all(&store);
    }

    /// Causal unit test (Rule 23, Rule 25, Rule 100): verifies that parallel `assemble_native_rows`
    /// over `Cx::scope` workers produces bit-for-bit identical materialized code records, datums,
    /// TLS flags, and deterministic first-error ordering compared to serial (`workers = 1`),
    /// distributes work across multiple workers, and deduplicates repeated `(ItemKey, site)`
    /// position lookups through the L1 + sharded L2 position cache.
    #[test]
    fn parallel_native_assemble_matches_serial_distributes_work_and_caches_positions() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use blaze_code::datum::{Datum, Place as DatumPlace};
        use blaze_code::record::{
            PositionField, PositionPart, PositionRow, Symbol as CodeSymbol,
        };
        use blaze_ladder::body_ids::RowKind;
        use blaze_ladder::code_records::statics::STATIC_ENTRY_MAGIC;
        use blaze_tier::record::read as read_record;
        use super::{
            NativeAssembleInput, NativeAssemblePayload, NativeAssembledRecord, NativePosSource,
            SharedNativePosCache, assemble_native_rows, native_assemble_dispatch_order,
            scatter_native_assembled_parts, step_native_assemble_chunk,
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

        let make_plain_entry = || -> AVec<'_, u8> {
            let mut rec = Emitted::new_in(alloc);
            for inst in [0xD503_201Fu32, 0xD503_201F, 0xD503_201F, 0xD65F_03C0] {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            let sealed = seal(rec).expect("seal plain record");
            let mut rec_bytes = OwnVec::new_in(alloc);
            encode_record(&sealed, &mut rec_bytes);
            wrap_as_code_entry(rec_bytes.as_slice(), alloc)
        };

        let make_static_entry = |byte_val: u8| -> AVec<'_, u8> {
            let mut datum = Datum::new_in(DatumPlace::ReadOnly, 0, alloc);
            datum.bytes.extend_from_slice(&[byte_val; 8]);
            let mut datum_bytes = OwnVec::new_in(alloc);
            datum.seal().expect("seal static datum").encode(&mut datum_bytes);
            let mut out = OwnVec::new_in(alloc);
            out.extend_from_slice(&STATIC_ENTRY_MAGIC);
            out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
            let dlen = u32::try_from(datum_bytes.len()).expect("datum fits u32");
            out.extend_from_slice(&dlen.to_le_bytes());
            out.extend_from_slice(datum_bytes.as_slice());
            out.extend_from_slice(&0u32.to_le_bytes()); // declared
            out.extend_from_slice(&0u32.to_le_bytes()); // statics
            out.extend_from_slice(&0u32.to_le_bytes()); // vtables
            blaze_ladder::code_records::statics::StaticEntryView::read(out.as_slice())
                .expect("synthetic static entry decodes cleanly");
            out
        };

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
                kind,
                untrusted_owner: None,
                payload: NativeAssemblePayload::Entry(backing[row].as_slice()),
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
            let next = bstd::sync::CachePadded::new(AtomicUsize::new(0));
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
                    let stepped = step_native_assemble_chunk(
                        &next,
                        inputs.as_slice(),
                        dispatch.as_slice(),
                        "pm_test",
                        tls_getter,
                        tls_desc,
                        src,
                        Some(&worker_frames[w]),
                        &mut worker_states[w],
                        Some(&mut row_frames[w]),
                        &mut local_caches[w],
                        &shared_pos,
                        &mut locals[w],
                        shared,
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

    /// Regression for indexable-inc/blaze#3379 (Rule 21, Rule 23):
    /// 1. `CompileGate::acquire` deadline timeouts return `SelfCompileError::TimedOut`
    ///    (`is_hole() == true`, `is_timed_out() == true`), never `SelfCompileError::Failed`.
    /// 2. `InFlightModule::wait` deadline timeouts return `SelfCompileError::TimedOut`.
    /// 3. `ModuleSingleflight` preserves leader `HostToolUnavailable` / `TimedOut` failure classes
    ///    to followers so followers never downgrade a hole error into a cached refusal.
    #[test]
    fn compile_gate_and_singleflight_timeouts_classify_as_hole_never_cached_refusal() {
        use super::{
            CompileGate, CompileMode, InFlightModule, NativeCodePartition, SelfCompileError,
            SingleflightErrKind,
        };
        use core::time::Duration;

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(3379, bstd::io::Limits::USUAL));
        let clock = io.clock().expect("simulated clock");
        let live_cx = io.cx(bstd::test::BUDGET, 1 << 20).expect("live cx");
        let expired_cx = io.cx(Duration::ZERO, 1 << 20).expect("expired cx");

        // (1) Hold the CompileGate with a warmup leader; a second waiter with an expired deadline
        // MUST fail with `SelfCompileError::TimedOut` (`is_hole() == true`).
        let gate = CompileGate::new_in(shared);
        let part = NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: false };
        let _leader = gate
            .acquire(&live_cx, &clock, part, 4, shared)
            .expect("leader acquires compile gate");
        let err = match gate.acquire(&expired_cx, &clock, part, 4, shared) {
            Ok(_) => panic!("second waiter must not acquire gate while warmup leader holds it"),
            Err(err) => err,
        };
        assert!(err.is_timed_out(), "CompileGate timeout must be SelfCompileError::TimedOut, got {err:?}");
        assert!(err.is_hole(), "CompileGate timeout must be a hole (never cached), got {err:?}");

        // (2) InFlightModule waiter with an expired deadline returns `SelfCompileError::TimedOut`.
        let flight = InFlightModule::new_in(shared);
        let sf_timeout = flight
            .wait(&expired_cx, &clock, shared)
            .expect_err("expired singleflight waiter must time out");
        assert!(sf_timeout.is_timed_out());
        assert!(sf_timeout.is_hole());

        // (3) Singleflight preserves HostToolUnavailable & TimedOut classes to followers.
        let flight_hole = InFlightModule::new_in(shared);
        flight_hole.finish(Err((
            SingleflightErrKind::HostToolUnavailable,
            blaze_own::String::from_str_in("missing blaze-fact-shim", shared),
        )));
        let follower_hole = flight_hole
            .wait(&live_cx, &clock, shared)
            .expect_err("follower receives leader HostToolUnavailable");
        assert!(follower_hole.is_hole());
        assert!(!follower_hole.is_timed_out());
        assert!(matches!(follower_hole, SelfCompileError::HostToolUnavailable(_)));

        let flight_to = InFlightModule::new_in(shared);
        flight_to.finish(Err((
            SingleflightErrKind::TimedOut,
            blaze_own::String::from_str_in("gate timed out", shared),
        )));
        let follower_to = flight_to
            .wait(&live_cx, &clock, shared)
            .expect_err("follower receives leader TimedOut");
        assert!(follower_to.is_hole());
        assert!(follower_to.is_timed_out());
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
        );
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
        );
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
        );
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

        let part = NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: false };
        let quote_crate = CrateItemKey(ContentId([0x44; 32]));
        let other_crate = CrateItemKey(ContentId([0x66; 32]));
        let quote_item = item_in_crate(quote_crate, 3);
        let other_item = item_in_crate(other_crate, 5);
        let std_item = item_in_crate(std_crate, 9);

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
                partition: part,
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
                partition: part,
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
            Some(wave.shared_code_for(part)),
            &ids_a,
            &frame,
            alloc,
            heap.alloc(),
        );
        let store_b = WaveCodeStore::new(
            Some(wave.shared_code_for(part)),
            &ids_b,
            &frame,
            alloc,
            heap.alloc(),
        );
        let syn_rec = make_outside_code_record("memcpy", alloc);
        // (1) `syn` body reading `syn` + `quote` + `std` -> uniquely dominated by `CodeShard::Dep(syn)`.
        let syn_entry = wrap_as_code_entry_with_reads(
            syn_rec.as_slice(),
            &[syn_item, quote_item, std_item],
            alloc,
        );
        assert_eq!(
            super::classify_entry_shard(Some(syn_item), syn_entry.as_slice(), &ids_a),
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
            super::classify_entry_shard(Some(std_item), std_mono_syn_entry.as_slice(), &ids_a),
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
            super::classify_entry_shard(Some(std_item), sibling_entry.as_slice(), &ids_a),
            Some(super::CodeShard::WaveOnly),
            "incomparable sibling deps must stay WaveOnly"
        );
        // (4) Pure `std` entry -> `CodeShard::Toolchain`.
        let std_entry = wrap_as_code_entry_with_reads(syn_rec.as_slice(), &[std_item], alloc);
        assert_eq!(
            super::classify_entry_shard(Some(std_item), std_entry.as_slice(), &ids_a),
            Some(super::CodeShard::Toolchain),
            "pure std entry must classify into Toolchain shard"
        );

        let syn_content_key = CodeKey(ContentId([0x77; 32]));
        let syn_ptr_key = CodeKey(ContentId([0x78; 32]));
        let mono_content_key = CodeKey(ContentId([0x79; 32]));
        let mono_ptr_key = CodeKey(ContentId([0x7a; 32]));
        store_a.set_next_put_owner(syn_item);
        store_a
            .put(CodeClass::Toolchain, syn_content_key, syn_entry.as_slice())
            .expect("put shareable syn entry");
        store_a
            .point(CodeClass::Toolchain, syn_ptr_key, syn_content_key)
            .expect("point shareable syn entry");
        store_a.set_next_put_owner(std_item);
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
        // and DO persist cleanly in `<store>/native-code-v1/deps/<key>.bin` for fresh commands!
        let tmp_dir = blaze_core::temp::TempDir::for_test("blaze-native-dep-shards-");
        let tc_path = super::native_code_cache_path(
            tmp_dir.path(),
            &ids_a.producers_digest,
            part,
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
        wave.shared_code_for(part)
            .save_shard_to_disk_if_dirty(super::CodeShard::Toolchain, &tc_path);
        assert!(
            !tc_path.exists(),
            "third-party dep entries must NOT pollute the strict toolchain shard"
        );
        wave.shared_code_for(part)
            .save_shard_to_disk_if_dirty(super::CodeShard::Dep(syn_crate), &syn_dep_path);
        assert!(
            syn_dep_path.is_file(),
            "shareable dep `syn` must persist to its own per-dep shard under native-code-v1/deps/"
        );
        assert_eq!(wave.shared_code_for(part).disk_saved_shard_count(), 1);

        // Simulate a second, completely fresh `blaze` command (`wave2`) compiling `pm_b`:
        let wave2 = NativeWaveCache::new_in(shared);
        let loaded = wave2
            .shared_code_for(part)
            .load_shard_from_disk_once(super::CodeShard::Dep(syn_crate), &syn_dep_path);
        assert!(loaded, "fresh command must load persisted `syn` dep shard from disk");
        assert!(
            wave2.shared_code_for(part).disk_loaded_entry_count() >= 2,
            "fresh command must load both `syn` and `std<syn>` entries from disk"
        );
        let store_cmd2 = WaveCodeStore::new(
            Some(wave2.shared_code_for(part)),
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
        assert!(
            wave2.shared_code_for(part).is_verified(syn_ptr_key, syn_content_key),
            "disk-loaded BLAKE3-verified shard entries must be marked verified once on load (Rule 74)"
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
                .load_shard_from_disk_once(super::CodeShard::Dep(syn_mutated), &syn_mutated_path),
            "mutated dep shard path must miss cleanly with zero stale hits"
        );
        assert_eq!(wave3.shared_code_for(part).hit_count(), 0);

        let impure_entry = wrap_as_code_entry_with_reads(syn_rec.as_slice(), &[pm_a_item], alloc);
        let impure_key = CodeKey(ContentId([0x88; 32]));
        store_a.set_next_put_owner(pm_a_item);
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
        assert!(scope_path.is_file(), "shareable dep scope must persist under native-code-v1/scopes/");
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

    /// Wave 26A causal regression (Rule 23, Rule 21):
    /// 1. `NativeCodePartition::for_emit` unifies safe & unsafe `ProcMacro` crates into one shared
    ///    partition `(ProcMacro, false)` and un-shimmed `BuildScript`s into `(BuildScript, false)`,
    ///    while isolating comptime-shimmed `BuildScript`s in `(BuildScript, true)`.
    /// 2. `WaveCodeStore::point` persists call-site pointers targeting entries already loaded from
    ///    `<store>/native-code-v1/deps/` (instead of dropping them into local storage when not
    ///    present in `self.shared_puts`), so subsequent commands hit `pointed(key)` immediately.
    /// 3. `has_cached_toolchain_code_on_disk` independently detects `bs-*.bin` and `pm-*.bin`.
    #[test]
    fn wave26a_unified_partition_disk_pointer_persistence_and_mode_cache_probe() {
        use super::{CodeShard, CompileMode, NativeCodePartition, SharedNativeCodeCache, WaveCodeStore};

        // 1. Partition unification invariant.
        bstd::test::assert_eq!(
            NativeCodePartition::for_emit(CompileMode::ProcMacro, Some(4)),
            NativeCodePartition { mode: CompileMode::ProcMacro, is_verified_safe: false }
        );
        bstd::test::assert_eq!(
            NativeCodePartition::for_emit(CompileMode::BuildScript, None),
            NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: false }
        );
        bstd::test::assert_eq!(
            NativeCodePartition::for_emit(CompileMode::BuildScript, Some(2)),
            NativeCodePartition { mode: CompileMode::BuildScript, is_verified_safe: true }
        );

        // 2. `WaveCodeStore::point` persists pointers to disk-loaded dep shard entries.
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
        let part = NativeCodePartition::for_emit(CompileMode::ProcMacro, Some(1));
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
        let content_key = CodeKey(ContentId([0x91; 32]));
        let call_site_key_1 = CodeKey(ContentId([0x92; 32]));
        let call_site_key_2 = CodeKey(ContentId([0x93; 32]));
        let payload = b"syn-compiled-code-record";

        // Command 1 saves `content_key` + `call_site_key_1` to `native-code-v1/deps/`.
        let cmd1 = SharedNativeCodeCache::new_in(shared);
        cmd1.put_in_shard(content_key, payload, dep_shard).expect("put syn entry");
        cmd1.point_in_shard(call_site_key_1, content_key, dep_shard);
        cmd1.save_shard_to_disk_if_dirty(dep_shard, &dep_path);
        assert!(dep_path.is_file());

        // Command 2 loads `dep_path` from disk (so `WaveCodeStore.shared_puts` is EMPTY),
        // then calls `WaveCodeStore::point(Toolchain, call_site_key_2, content_key)`.
        let cmd2 = SharedNativeCodeCache::new_in(shared);
        assert!(cmd2.load_shard_from_disk_once(dep_shard, &dep_path));
        let mut store2 = WaveCodeStore::new(Some(&cmd2), &ids, &frame, alloc, heap.alloc());
        store2
            .point(CodeClass::Toolchain, call_site_key_2, content_key)
            .expect("point to disk-loaded entry");
        bstd::test::assert_eq!(cmd2.pointed(call_site_key_2), Some(content_key));
        cmd2.save_shard_to_disk_if_dirty(dep_shard, &dep_path);

        // Command 3 reloads from disk and observes `call_site_key_2` immediately!
        let cmd3 = SharedNativeCodeCache::new_in(shared);
        assert!(cmd3.load_shard_from_disk_once(dep_shard, &dep_path));
        bstd::test::assert_eq!(cmd3.pointed(call_site_key_1), Some(content_key));
        bstd::test::assert_eq!(cmd3.pointed(call_site_key_2), Some(content_key));

        // 3. `has_cached_toolchain_code_on_disk` detects `bs-*.bin` and `pm-*.bin` independently.
        bstd::test::assert_eq!(super::has_cached_toolchain_code_on_disk(tmp_dir.path()), [false, false]);
        let pm_tc_path = super::native_code_cache_path(
            tmp_dir.path(),
            &ids.producers_digest,
            part,
            &keys,
            &lang_crates,
        );
        let pm_tc_key = CodeKey(ContentId([0xaa; 32]));
        cmd3.put_in_shard(pm_tc_key, b"tc", CodeShard::Toolchain)
            .expect("put tc");
        cmd3.point_in_shard(CodeKey(ContentId([0xab; 32])), pm_tc_key, CodeShard::Toolchain);
        cmd3.save_shard_to_disk_if_dirty(CodeShard::Toolchain, &pm_tc_path);
        bstd::test::assert_eq!(super::has_cached_toolchain_code_on_disk(tmp_dir.path()), [false, true]);
        let bs_part = NativeCodePartition::for_emit(CompileMode::BuildScript, None);
        let bs_tc_path = super::native_code_cache_path(
            tmp_dir.path(),
            &ids.producers_digest,
            bs_part,
            &keys,
            &lang_crates,
        );
        let cmd_bs = SharedNativeCodeCache::new_in(shared);
        let bs_tc_key = CodeKey(ContentId([0xbb; 32]));
        cmd_bs
            .put_in_shard(bs_tc_key, b"tc-bs", CodeShard::Toolchain)
            .expect("put bs tc");
        cmd_bs.point_in_shard(CodeKey(ContentId([0xbc; 32])), bs_tc_key, CodeShard::Toolchain);
        cmd_bs.save_shard_to_disk_if_dirty(CodeShard::Toolchain, &bs_tc_path);
        bstd::test::assert_eq!(super::has_cached_toolchain_code_on_disk(tmp_dir.path()), [true, true]);
    }
}
