//! On-demand self-compilation of `UnitKind::BuildScript` (`build.rs`) and `UnitKind::ProcMacro`
//! crates into `wasm64` (`memory64`) modules targeting `wasm64-blaze-wasip1` (zero `rustc`, zero
//! `toolrun.sh`, zero `wasm-lld`, zero `wasi-libc`).
//!
//! Invoked on a module-store miss by `script_modules::run` (for `RanAs::Wasm` build scripts) and
//! `macros::run` (for proc-macro crates). Compiled modules are atomically published to
//! `<store>/build-script/modules/<key>` and `<store>/proc-macro/modules/<key>` in the exact record
//! layout read by `blaze_proc_macro::{script_unit, module}`, so both the current command's wave 1
//! `Script`/`CrateScope` tasks and every subsequent command reuse them directly.

use core::cell::RefCell;
use core::fmt::Write as _;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use blaze_build_script::key::CMode;
use blaze_build_script::outputs::OutputsRef;
use blaze_build_script::toolchain::Mode;
use blaze_emit::{Isa, Os};
use blaze_export::wasm64::{Wasm64Opts, check_wasm64, imports_func};
use blaze_fetch::{FileBytes, PackView};
use blaze_id::{ContentId, CrateItemKey, ItemKey as LibKey};
use blaze_ids::producer::{CodeBuilder, ProducerId, Producers};
use blaze_ladder::body_ids::Grant;
use blaze_ladder::code_records::{Builder, Settings, TierName};
use blaze_ladder::crates::DirShelf;
use blaze_ladder::front2::body_host::{BodySources, Sourced};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::run::OverflowChecks;
use blaze_ladder::run::make_one::wasm64::{
    Wasm64BuildError, Wasm64BuildOpts, compile_items_to_wasm64, compile_roots_to_wasm64,
    default_wasm64_import, fn_symbol_of_item,
};
use blaze_ladder::run::make_one::{Maker, NamesRecords, SecondCheck};
use blaze_ladder::run::special::{MakerStart, run_roots};
use blaze_ladder::symbols::static_symbol;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_mem::{Arena, Frame, Tag};
use blaze_own::{AVec, Alloc, Bump, Erased, Vec as OwnVec};
use blaze_proc_macro::module::{Exported, sha256_hex};
use blaze_proc_macro::script::ScriptRuntime;
use blaze_proc_macro::script_sandbox::{ScriptRoot, Tree, dir_tree, fetched_tree};
use blaze_proc_macro::script_unit::{self, Setting};
use blaze_proc_macro::spawn_route::SpawnSetting;
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::crate_scope::{Kept, Ready, Solved, resolve_kept};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, Found, SourceTexts, Unread, aligned};
use blaze_scope::task::{Par, Scratch, Serial, proc_macro_decls_key};
use blaze_scope::{items_record, names_record};
use blaze_surface::{Edition, ItemKind, ProcKind};
use blaze_toolchain::{Role, ToolchainId, ToolchainView, UnitKind as TcUnitKind};
use blaze_typeck::ItemKey;
use blaze_unit_graph::{
    CfgAtom, HostUnitAsk, HostUnitKind, Package, Pass as GraphPass, Records as SourceRecords,
    Resolution, StoreSources, TargetDesc, Text as GraphText, Unit, UnitGraph, UnitId, UnitKind,
    implicit,
};

/// The target triple every self-compiled build script and proc-macro targets (single source of
/// truth in `blaze-toolchain`, Rule 30).
pub(crate) use blaze_toolchain::{WASM64_TARGET, WASM64_TARGET_EXTRA_CFGS};

/// The exported global name holding `&'static [Client]` in self-compiled proc-macro modules.
const PROC_MACRO_DECLS_GLOBAL: &str = "__rustc_proc_macro_decls_blaze__";

/// Soft cap for the scratch arena of one on-demand wasm64 compile (`Frame::with_reserve` commits
/// zero pages until touched and unmaps on drop). Large proc-macros (e.g. `sqlx-macros`) resolve
/// 50–150+ transitive crates into this frame while per-crate solver/call scratch is reclaimed via
/// [`CompilePar`]; growing LIR/Wasm worklists use `heap_alloc`.
const COMPILE_FRAME_RESERVE: usize = 8 << 30;

/// Resident budget kept warm in `CompilePar::call_frame` between macro calls (one 2 MiB chunk):
/// tiny macro calls incur zero trim syscalls while oversized calls (e.g. `write_records_opt` on
/// `core`) immediately return excess pages to the OS, and `solve_scratch` trims `call_frame` to 0
/// once per crate.
const COMPILE_CALL_SCRATCH_KEEP: usize = 2 << 20;

/// Atomic counter for unique staging directory names during atomic module publication.
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Hash domain for the `<store>/wasm64-sysroot-v2/<dir>/` cache directory name (Rule 21, Rule 52):
/// covers the pinned toolchain id and every producer row whose serialized record format or
/// resolution semantics live inside that directory (`exports.bin`, `inner.bin`, `read.bin`,
/// `names.bin`, `items.bin`, `expansions.bin`), so any compiler or record-format upgrade misses
/// cleanly instead of reading stale bytes (`NotThisRecord`).
const WASM64_SYSROOT_DIR_DOMAIN: &str = "blaze-cli wasm64 sysroot dir 1";

/// Computes the content-addressed directory name under `<store>/wasm64-sysroot-v2/` covering
/// `tc_id`, every producer row that produces or decodes sysroot records stored there, and
/// [`WASM64_TARGET_EXTRA_CFGS`] (Rule 21).
fn wasm64_sysroot_dir_name<'a>(
    tc_id: ToolchainId,
    producers: &Producers,
    alloc: Alloc<'a>,
) -> blaze_own::AString<'a> {
    wasm64_sysroot_dir_name_with_cfgs(tc_id, producers, WASM64_TARGET_EXTRA_CFGS, alloc)
}

fn wasm64_sysroot_dir_name_with_cfgs<'a>(
    tc_id: ToolchainId,
    producers: &Producers,
    extra_cfgs: &[(&str, Option<&str>)],
    alloc: Alloc<'a>,
) -> blaze_own::AString<'a> {
    let mut h = blaze_ids::Hasher::new(WASM64_SYSROOT_DIR_DOMAIN);
    h.part(&tc_id.0);
    h.id(producers.get::<blaze_ids::producer::Names>().id());
    h.id(producers.get::<blaze_ids::producer::Expander>().id());
    h.id(producers.get::<blaze_ids::producer::Lowering>().id());
    h.id(producers.get::<blaze_ids::producer::CodeBuilder>().id());
    h.id(producers.get::<blaze_ids::producer::Whole>().id());
    h.part(&u64::try_from(extra_cfgs.len()).unwrap_or(u64::MAX).to_le_bytes());
    for &(name, value) in extra_cfgs {
        h.part(name.as_bytes());
        match value {
            Some(val) => {
                h.part(&[1]);
                h.part(val.as_bytes());
            }
            None => {
                h.part(&[0]);
            }
        }
    }
    let key = h.finish();
    let hex_buf = blaze_hex::encode_array::<32, 64>(&key.0);
    let hex = hex_str(&hex_buf);
    bstd::mem::format_in!(alloc, "{tc_id}-{hex}")
}

/// Appends `extra_cfgs` into a crate-key byte buffer unambiguously (Rule 21).
fn fold_extra_cfgs_bytes<A: core::alloc::Allocator>(
    buf: &mut OwnVec<u8, A>,
    extra_cfgs: &[(&str, Option<&str>)],
) {
    buf.push(0xff);
    for &(name, value) in extra_cfgs {
        buf.extend_from_slice(name.as_bytes());
        match value {
            Some(val) => {
                buf.push(1);
                buf.extend_from_slice(val.as_bytes());
            }
            None => buf.push(0),
        }
        buf.push(0);
    }
}

/// Single-flight guard used ONLY when `<store>/wasm64-sysroot-v2/<dir>/` has missing sysroot
/// crate records on a completely cold store, preventing N parallel build-script/proc-macro
/// workers from simultaneously re-parsing `core`/`alloc`/`std` (~3.5x peak RSS reduction).
static SYSROOT_INIT_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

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

/// C-probe state observable by a dependency build script during wasm64 self-compilation.
/// Never includes diagnostic prose or machine paths (Rule 21).
#[derive(Clone, Copy)]
pub(crate) enum DepCProbeIdentity<'a> {
    /// No `CProbeSetting` configured (`HOME` unset).
    Disabled,
    /// `CProbeSetting::Unavailable(_)` (e.g. non-Linux host using `pins/answers/clang.json`,
    /// or Linux host without a clang pin). Keyed only by a stable unavailability tag plus
    /// semantic clang/SDK/answerer IDs — never by human-readable diagnostic text.
    Unavailable {
        clang_sha256: Option<[u8; 32]>,
        sdk_id: Option<&'a str>,
        answerer_id: ContentId,
    },
    /// `CProbeSetting::Ready(ready)` bound to the live `ready.answerer.id(alloc)` (on Linux,
    /// includes the live host ELF runtime closure of `clang-23`), `ready.clang_sha256`, and
    /// `ready.sdk_id`.
    Ready {
        clang_sha256: [u8; 32],
        sdk_id: &'a str,
        answerer_id: ContentId,
    },
}

/// Deterministic probe/pin inputs that can affect dependency build scripts run during wasm64
/// self-compilation (`host`, derived-fact `pins`, and live C-probe identity). Folded into the
/// compiled module's identity key whenever a unit's wasm64 dependency closure contains at least
/// one dependency build script (Rule 21).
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
        h.update(b"blaze-wasm64-dep-probes-v3\0");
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
                match sdk_id.filter(|s| !s.is_empty()) {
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
                match Some(sdk_id).filter(|s| !s.is_empty()) {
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
        }
        Hex64::from_bytes(h.finalize())
    }
}

/// Computes a deterministic 64-hex error tag for `MacroModule` task planning when probe/pin setup
/// or wasm64 root lookup fails, hashing ONLY the stable semantic [`ProbeErrorKind`] (never
/// human-readable diagnostic prose or machine paths, Rule 21) so the planned task source never
/// matches a previous `Ok` record and always enters lookup to report the typed per-task refusal.
pub(crate) fn probe_error_hex(kind: crate::scripts::ProbeErrorKind) -> Hex64 {
    let mut h = blaze_blake3::Hasher::new();
    h.update(b"blaze-wasm64-dep-probes-err-v2\0");
    h.update(&[kind.tag()]);
    Hex64::from_bytes(h.finalize())
}

/// Computes the deterministic 64-hex probe/pin digest from the shared command `SpawnSetting` and
/// `CProbeSetting`, querying the live `ready.answerer_id_in_cx(cx, alloc)` bounded by caller
/// cancellation/deadline whenever `CProbeSetting::Ready` is active (propagating any answerer
/// identity error verbatim, never falling back to a constant).
pub(crate) fn dep_probe_identity_from_setting(
    cx: &bstd::cx::Cx,
    host: &str,
    spawn: &SpawnSetting,
    c_probes: Option<&blaze_proc_macro::probe_clang::CProbeSetting>,
    env_sdk_id: Option<&str>,
    alloc: Alloc<'_>,
    shared: blaze_own::SharedAlloc<'static>,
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

/// Verifies that the live probe/pin identity (`current`) still matches the frozen identity
/// captured at keying time (`expected`), refusing publication on mid-compile drift (Rule 21).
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
        "live C-probe answerer or derived-fact pin identity changed during wasm64 self-compilation of {unit_name} (keyed {}, now {}); refusing to publish under stale key",
        expected.as_str(),
        current.as_str()
    );
    Err(SelfCompileError::Failed(msg.as_str().into()))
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
    shared: blaze_own::SharedAlloc<'static>,
) -> Result<(), SelfCompileError> {
    let current = dep_probe_identity_from_setting(cx, host, spawn, c_probes, env_sdk_id, alloc, shared).map_err(|e| {
        let mut msg = blaze_own::String::new_in(alloc);
        let _ = write!(msg, "revalidating live C-probe identity of {unit_name}: {e}");
        SelfCompileError::Failed(msg.as_str().into())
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
        SelfCompileError::Failed(msg.as_str().into())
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

/// Returns whether `root_unit`'s `wasm64-blaze-wasip1` dependency closure executes at least one
/// dependency build script (`run_dep_build_script`).
/// Requires `wasm_graph` to be present and contain `root_unit`; never silently falls back to
/// scanning the host graph (Rule 3: a wasm64-only dep build script would otherwise be missed).
pub(crate) fn unit_has_dep_build_scripts(
    graph: &UnitGraph<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    root_unit: UnitId,
    is_proc_macro: bool,
    shared: blaze_own::SharedAlloc<'static>,
) -> Result<bool, crate::scripts::ProbeSetupError> {
    let Some(wg) = wasm_graph else {
        return Err(crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::WasmGraphMissing,
            "wasm64-blaze-wasip1 unit graph is absent; cannot classify dependency build scripts from the host graph",
            shared,
        ));
    };
    let frame = Frame::with_reserve(1 << 20, Tag::Other).map_err(|_| {
        crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::FrameReserve,
            "failed to reserve frame for wasm64 dep build-script scan",
            shared,
        )
    })?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let mode = if is_proc_macro { CompileMode::ProcMacro } else { CompileMode::BuildScript };
    let active_root = match locate_root_in_wasm_graph(graph, wg, root_unit, mode, alloc) {
        Ok(id) => id,
        Err(why) => {
            let mut msg = blaze_own::String::new_in(shared);
            let _ = write!(msg, "{why}");
            return Err(crate::scripts::ProbeSetupError::new(
                crate::scripts::ProbeErrorKind::WasmRootMissing,
                msg,
            ));
        }
    };
    let active_graph = wg;
    let mut visited: AVec<'_, bool> = OwnVec::with_capacity_in(active_graph.units.len(), alloc);
    visited.resize(active_graph.units.len(), false);
    let mut stack: AVec<'_, UnitId> = OwnVec::new_in(alloc);
    stack.push(active_root);
    while let Some(uid) = stack.pop() {
        let Some(slot) = visited.get_mut(uid.index()) else {
            continue;
        };
        if *slot {
            continue;
        }
        *slot = true;
        let Some(u) = active_graph.units.get(uid.index()) else {
            continue;
        };
        if !(uid == active_root && !is_proc_macro) && u.build_script.is_some() {
            return Ok(true);
        }
        for dep in u.deps.iter() {
            if active_graph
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

/// Immutable inputs borrowed from the coordinator for on-demand wasm64 self-compilation.
#[derive(Clone, Copy)]
pub(crate) struct CompileInputs<'a> {
    /// Decodable `UnitGraph` section bytes (`graph_payload::sections(payload)?.graph`).
    pub graph: &'a [u8],
    /// Optional decodable `wasm64-blaze-wasip1` host-unit graph bytes
    /// (`graph_payload::sections(payload)?.wasm_graph`).
    pub wasm_graph: &'a [u8],
    /// Raw `Cargo.lock` bytes, alive for the duration of the command.
    pub lock: &'a [u8],
    /// Resolved checkout root on disk; `None` in simulated test worlds (no on-disk self-compile).
    pub checkout: Option<&'a blaze_proc_macro::script_sandbox::RealRoot>,
    /// Workspace members and external path packages by lock id.
    pub members: &'a [(LockId, &'a str, blaze_world::PathKind)],
    /// Running binary's producer identities (Rule 21, Rule 52): keys `<store>/wasm64-sysroot-v2/`
    /// and the internal LIR/wasm64 builder.
    pub producers: Producers,
    /// Process heap for `Maker` tables (reclaimed when `Maker` drops).
    pub heap: &'static blaze_own::Heap,
    /// Shared command-level lazy C-probe and derived-fact pin holder (opened on demand only when
    /// a unit has dependency build scripts or executes `run_dep_build_script` on cache miss, and
    /// shared with workspace `Script` tasks in `scripts.rs`).
    pub probes: Option<crate::scripts::CommandProbes<'a>>,
}

/// Lazy command-level probe/pin handle threaded from [`CompileInputs`] into dependency build
/// scripts executed during wasm64 self-compilation, plus the frozen `expected_probes` identity
/// captured during keying for mid-compile revalidation before publishing (Rule 21).
#[derive(Clone, Copy, Default)]
pub(crate) struct DepScriptProbes<'a> {
    pub(crate) shared: Option<crate::scripts::CommandProbes<'a>>,
    pub(crate) expected_probes: Option<Hex64>,
}

impl<'a> DepScriptProbes<'a> {
    fn from_inputs(inputs: CompileInputs<'a>) -> Self {
        Self { shared: inputs.probes, expected_probes: None }
    }

    fn with_expected(self, expected_probes: Option<Hex64>) -> Self {
        Self { shared: self.shared, expected_probes }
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

/// Wasm64 proc-macro reactor shim compiled alongside the proc-macro crate (`shim_idx < tc_base`).
/// Mirrors `crates/blaze-proc-macro/guest/shim.rs` for `wasm64-blaze-wasip1` (`blaze_proc_macro_64`)
/// and names the reactor's environment: `_initialize` hands `wasi_rt` the reader `host_getenv`
/// (`__blaze_reactor_environment`, library/wasi_rt/src/rt/env.rs), so std's `env::var` ->
/// `libc::getenv` -> `wasi_rt`'s `getenv` (the one definition the front end binds the
/// declaration to) -> `host_getenv` is one keyed host read through `blaze_pm_env_var`. The shim
/// defines no `getenv` of its own: the export binding never sees this crate (it is outside the
/// link closure of the program's lang crates), so a second definition was never called.
const WASM64_PROC_MACRO_SHIM: &str = r#"#![allow(unsafe_code)]

use std::{ffi::CStr, mem::ManuallyDrop, panic};

unsafe extern "C" {
    #[link_name = "blaze_pm_dispatch"]
    fn dispatch(request: *const u8, len: usize) -> usize;
    #[link_name = "blaze_pm_reply"]
    fn reply(into: *mut u8);
    #[link_name = "blaze_pm_output"]
    fn output(bytes: *const u8, len: usize);
    #[link_name = "blaze_pm_env_var"]
    fn env_var(name: *const u8, len: usize, into: *mut u8, capacity: usize) -> isize;
    #[link_name = "blaze_pm_current_dir"]
    fn current_dir(into: *mut u8, capacity: usize) -> isize;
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

fn enter_working_directory() -> Result<(), u32> {
    let Some(dir) = answer(|into, capacity| unsafe { current_dir(into, capacity) }) else {
        return Ok(());
    };
    let dir = String::from_utf8(dir).map_err(|_| 0u32)?;
    std::env::set_current_dir(dir)
        .map_err(|error| error.raw_os_error().map_or(0, |errno| errno as u32 & 0xFF_FFFF))
}

unsafe extern "C" {
    fn __blaze_reactor_environment(
        read: unsafe extern "C" fn(*const std::ffi::c_char) -> *mut std::ffi::c_char,
    );
}

unsafe extern "C" fn host_getenv(name: *const std::ffi::c_char) -> *mut std::ffi::c_char {
    if name.is_null() {
        return std::ptr::null_mut();
    }
    let name = unsafe { CStr::from_ptr(name) }.to_bytes();
    let Some(mut value) =
        answer(|into, capacity| unsafe { env_var(name.as_ptr(), name.len(), into, capacity) })
    else {
        return std::ptr::null_mut();
    };
    value.push(0);
    Box::leak(value.into_boxed_slice()).as_mut_ptr().cast()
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

extern "C" fn call(_env: *mut u8, buffer: Buffer) -> Buffer {
    let mut bytes = unsafe { buffer.into_vec() };
    let len = unsafe { dispatch(bytes.as_ptr(), bytes.len()) };
    bytes.clear();
    bytes.reserve(len);
    unsafe {
        reply(bytes.as_mut_ptr());
        bytes.set_len(len);
    }
    Buffer::of(bytes)
}

fn panicked(message: &str) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(10 + message.len());
    bytes.extend_from_slice(&[1, 0]);
    bytes.extend_from_slice(&(message.len() as u64).to_le_bytes());
    bytes.extend_from_slice(message.as_bytes());
    bytes
}

fn hook(info: &panic::PanicHookInfo<'_>) {
    let message = match (
        info.payload().downcast_ref::<&str>(),
        info.payload().downcast_ref::<String>(),
    ) {
        (Some(it), _) => *it,
        (_, Some(it)) => it.as_str(),
        (None, None) => "a payload that is not a string",
    };
    let bytes = panicked(message);
    unsafe { output(bytes.as_ptr(), bytes.len()) };
}

#[unsafe(no_mangle)]
pub extern "C" fn _initialize() {
    unsafe { __blaze_reactor_environment(host_getenv) };
}

#[unsafe(no_mangle)]
pub extern "C" fn blaze_proc_macro_alloc(len: usize) -> *mut u8 {
    let mut bytes = ManuallyDrop::new(Vec::<u8>::with_capacity(len));
    bytes.as_mut_ptr()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn blaze_proc_macro_expand(
    decls: *const &'static [Client],
    index: u32,
    input: *mut u8,
    len: usize,
) -> u32 {
    let input = unsafe { Vec::from_raw_parts(input, len, len) };
    let decls: &'static [Client] = unsafe { *decls };
    let Some(client) = decls.get(index as usize).copied() else {
        return 1;
    };
    if let Err(errno) = enter_working_directory() {
        return 2 | (errno << 8);
    }
    panic::set_hook(Box::new(hook));
    let config = Config {
        input: Buffer::of(input),
        dispatch: Closure { call, env: std::ptr::null_mut() },
        force_show_panics: true,
    };
    let out = unsafe { (client.run)(config).into_vec() };
    unsafe { output(out.as_ptr(), out.len()) };
    0
}
"#;

#[derive(Clone, Copy)]
struct SelfCompileGrant;

impl Grant for SelfCompileGrant {}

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
/// graphs run in dedicated resettable frames, and which disables `Tables::by_place` (never read
/// by record-based wasm64 compilation).
struct CompilePar {
    call_frame: RefCell<Frame>,
    solve_frame: RefCell<Frame>,
}

impl CompilePar {
    /// A frame that cannot be reserved stops the compile, never runs every call unreset.
    fn new() -> Result<Self, SelfCompileError> {
        let call_frame = Frame::new(Tag::Expand).map_err(|why| SelfCompileError::Failed(std::format!("reserving the wasm64 compile's macro scratch frame: {why:?}")))?;
        let solve_frame = Frame::new(Tag::Nameres).map_err(|why| SelfCompileError::Failed(std::format!("reserving the wasm64 compile's solve scratch frame: {why:?}")))?;
        Ok(Self { call_frame: RefCell::new(call_frame), solve_frame: RefCell::new(solve_frame) })
    }
}

impl Par for CompilePar {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
        Serial.map(n, f, out);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> Scratch {
        // A call made while the scratch is held (a macro call inside one's work): `Kept` tells
        // the asker the Par did not run it, so it runs in the crate's own allocator, the
        // answer the trait has for it (blaze-scope fill.rs `Scratch::Kept`); no result moves.
        let Ok(mut frame) = self.call_frame.try_borrow_mut() else {
            return Scratch::Kept;
        };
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

enum CrateOrigin<'a> {
    Virtual { root: &'a str, text: &'a str },
    /// A workspace member: read from `pkg_dir` (`workspace` joined with `dir`), and shown to a
    /// macro called in it as `/workspace/<dir>` (`Files::Member`, the root its `CrateEnv`'s
    /// `CARGO_MANIFEST_DIR` names).
    Checkout { pkg_dir: PathBuf, prefix: &'a str, workspace: PathBuf, dir: &'a str },
    Pack { view: PackView<'a>, prefix: &'a str, dir: &'a str },
    Toolchain { view: PackView<'a>, prefix: &'a str },
}

struct Wasm64Sources<'a, 'p> {
    origins: AVec<'a, CrateOrigin<'a>>,
    envs: AVec<'a, Option<CrateEnv<'a>>>,
    editions: AVec<'a, Edition>,
    proc_keys: AVec<'a, (usize, CrateItemKey)>,
    procs: Option<&'p blaze_proc_macro::hook::ProcMacros<'p>>,
    arena: &'a Arena,
    /// The first file the table form (`read`, `read_data`) met unread: checked after the
    /// resolve and after the emit ([`FirstUnread::check`]).
    unread: FirstUnread<'a>,
    /// The first macro call refused because its caller's package could not be made
    /// ([`Wasm64Sources::caller_package`]), its words: checked after the resolve.
    refused_call: RefCell<Option<std::string::String>>,
}

/// Why the package a proc macro called in a crate of the wasm64 closure is shown could not be
/// made ([`Wasm64Sources::caller_package`]): each a refusal of the call, never an emptied
/// environment.
#[derive(Debug)]
enum CallerPackageError {
    /// The crate has no environment (no crate of the closure, or one made without it).
    NoEnv { krate: usize },
    /// A member's dir no sandbox can mount (D96), its `MemberDirError` shown.
    MemberDir { why: std::string::String },
    /// The crate's environment, or where its files are served (proc_env.rs `unit_package`).
    Unit(crate::proc_env::UnitPackageError),
}

impl<'a> Wasm64Sources<'a, '_> {
    /// The bytes of `path` of crate `krate`: `Absent` when its origin has no such file (a path
    /// outside the crate's prefix, a virtual crate's other file, a pack without the entry),
    /// `Unknown` when it is there and cannot be read, or `krate` is no crate of the closure.
    fn found_bytes(&self, krate: usize, path: &str) -> Found<&'a [u8], Unread<'a>> {
        let Some(origin) = self.origins.get(krate) else {
            return Found::Unknown(unread_in(self.arena, path, &std::format_args!("crate {krate} is not in the wasm64 closure's {} crates", self.origins.len())));
        };
        match origin {
            CrateOrigin::Virtual { root, text } => Found::of_table((path == *root).then_some(text.as_bytes())),
            CrateOrigin::Checkout { pkg_dir, prefix, .. } => {
                let Some(rel) = path.strip_prefix(*prefix) else { return Found::Absent };
                found_file(self.arena, &pkg_dir.join(rel))
            }
            CrateOrigin::Pack { view, prefix, dir } => {
                let Some(rel) = path.strip_prefix(*prefix) else { return Found::Absent };
                let lookup = if dir.is_empty() {
                    rel.to_owned()
                } else {
                    std::format!("{dir}/{rel}")
                };
                found_entry(self.arena, *view, &lookup)
            }
            CrateOrigin::Toolchain { view, prefix } => {
                let Some(rel) = path.strip_prefix(*prefix) else { return Found::Absent };
                found_entry(self.arena, *view, rel)
            }
        }
    }

    /// The package a proc macro called in crate `krate` is shown: its files and the crate's
    /// whole environment from its ONE home, the `CrateEnv` `env!` reads (proc_env.rs
    /// `unit_package`, as `check`'s runner makes it): every variable cargo sets, a name this
    /// build does not know given as unknown (a read of it refused by name), every other name
    /// unset. The hand list of nine names this replaced missed the meta family,
    /// `CARGO_PRIMARY_PACKAGE`, `CARGO_BIN_NAME`, `CARGO_MANIFEST_PATH` and the script's
    /// `rustc-env` pairs (answered unset), showed a member at `/package` while its
    /// `CARGO_MANIFEST_DIR` named `/workspace/<dir>`, and gave a crate with no environment an
    /// empty one (every read unset): each now the package or a typed refusal.
    fn caller_package(&self, krate: usize) -> Result<Arc<blaze_proc_macro::sandbox::Package>, CallerPackageError> {
        let Some(Some(env)) = self.envs.get(krate) else {
            return Err(CallerPackageError::NoEnv { krate });
        };
        let files = match self.origins.get(krate) {
            Some(CrateOrigin::Checkout { workspace, dir, .. }) => blaze_proc_macro::sandbox::Files::Member {
                workspace: workspace.clone(),
                root: blaze_proc_macro::script_sandbox::ScriptRoot::member(dir)
                    .map_err(|why| CallerPackageError::MemberDir { why: std::format!("{why}") })?,
            },
            // A fetched or toolchain package: served at `/package`, its files not listed to
            // the macro yet (the hole the report names), never a host folder.
            _ => blaze_proc_macro::sandbox::Files::Listed(Arc::from([])),
        };
        let package = crate::proc_env::unit_package(env, files).map_err(CallerPackageError::Unit)?;
        Ok(Arc::new(package))
    }
}

impl<'a> SourceTexts<'a> for Wasm64Sources<'a, '_> {
    /// The table form, still asked by blaze-scope's include read and lib_features.rs: an
    /// unread file is `None` here and kept in `unread`, so the compile fails naming it.
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        self.unread.table(self.source(krate, path))
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'a str, Unread<'a>> {
        found_text(self.arena, path, self.found_bytes(krate, path))
    }

    fn read_data(&self, krate: usize, _from: &str, path: &str) -> Option<&'a [u8]> {
        self.unread.table(self.found_bytes(krate, path))
    }

    fn source_data(&self, krate: usize, _from: &str, path: &str) -> Found<&'a [u8], Unread<'a>> {
        self.found_bytes(krate, path)
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'a>> {
        self.envs.get(krate).and_then(|e| e.as_ref())
    }

    fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
        self.proc_keys.iter().find(|&&(idx, _)| idx == krate).map(|&(_, key)| key)
    }

    fn run_proc_macro<'b>(
        &self,
        krate: usize,
        def: &blaze_expand::MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        let Some(procs) = self.procs else {
            return Err(blaze_expand::HostError {
                ask: blaze_expand::HostAsk::ProcMacro,
                why: blaze_expand::HostWhy::Refused,
            });
        };
        // A crate with no edition is no crate of the closure; a package whose environment is
        // refused is a bug of its maker: each a refusal of the call, never a guessed edition
        // or an emptied environment.
        let Some(&edition) = self.editions.get(krate) else {
            return Err(blaze_expand::HostError { ask: blaze_expand::HostAsk::ProcMacro, why: blaze_expand::HostWhy::Refused });
        };
        let package = match self.caller_package(krate) {
            Ok(package) => package,
            Err(why) => {
                let mut first = self.refused_call.borrow_mut();
                if first.is_none() {
                    *first = Some(std::format!("crate {krate}: {why:?}"));
                }
                return Err(blaze_expand::HostError { ask: blaze_expand::HostAsk::ProcMacro, why: blaze_expand::HostWhy::Failed });
            }
        };
        procs.run(def, &call, edition, &package, alloc)
    }
}

/// Builds a [`CrateEnv`] for a toolchain or synthesized crate (`package: None`,
/// `seen: SeenRoot::Package`), matching `blaze_world::list`'s toolchain crates so
/// `CARGO_CRATE_NAME` (e.g. `"std"` for `env!("STD_ENV_ARCH")`), `CARGO_MANIFEST_DIR`,
/// and `file!()` resolve instead of failing with `HostError { ask: Env, why: Refused }`.
fn toolchain_crate_env<'a>(
    crate_name: &'a str,
    read_folder: &'a str,
    alloc: Alloc<'a>,
) -> Result<CrateEnv<'a>, SelfCompileError> {
    CrateEnv::of(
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
        },
        alloc,
    )
    .map_err(|why| SelfCompileError::CrateEnv { krate: crate_name.to_owned(), why: std::format!("{why}") })
}

struct KeptRecords<'a> {
    names: OwnVec<&'a [u8], Alloc<'a>>,
    items: OwnVec<&'a [u8], Alloc<'a>>,
    files: OwnVec<blaze_own::BTreeMap<&'a str, &'a str, Alloc<'a>>, Alloc<'a>>,
    tc_packs: OwnVec<Option<PackView<'a>>, Alloc<'a>>,
    arena: &'a Arena,
    expansions: OwnVec<blaze_own::BTreeMap<LibKey, &'a str, Alloc<'a>>, Alloc<'a>>,
    origins: OwnVec<blaze_own::BTreeMap<LibKey, &'a [u8], Alloc<'a>>, Alloc<'a>>,
    /// The first file or origins `Load`'s `Option` seam met unread: checked after the emit.
    unread: FirstUnread<'a>,
}

impl<'a> Load<'a> for KeptRecords<'a> {
    fn names(&self, krate: usize) -> Option<&'a [u8]> {
        self.names.get(krate).copied()
    }

    fn items(&self, krate: usize) -> Option<&'a [u8]> {
        self.items.get(krate).copied()
    }

    fn file(
        &self,
        krate: usize,
        path: blaze_scope::package_path::PackagePath<'_>,
    ) -> Option<&'a str> {
        if let Some(text) = self.files.get(krate).and_then(|m| m.get(&path.as_str()).copied()) {
            return Some(text);
        }
        let pack = self.tc_packs.get(krate).copied().flatten()?;
        let at = path.as_str();
        self.unread.table(found_text(self.arena, at, found_entry(self.arena, pack, at)))
    }

    /// An expansion's text and origins. Origins kept empty are an expansion that has none
    /// (its `ExpansionText::origins` was `Err`: no column places the text), served as `None`, so
    /// a finding in it is filed as unmapped by name; kept bytes that do not split are damage,
    /// kept in `unread` and the compile fails on them, never served as no origins.
    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'a>> {
        let text = self.expansions.get(krate)?.get(&call).copied()?;
        let origins = match self.origins.get(krate).and_then(|m| m.get(&call)).copied() {
            None => None,
            Some([]) => None,
            Some(bytes) => match blaze_scope::expansion_origins::split(bytes) {
                Ok(parts) => Some(parts),
                Err(why) => {
                    let what = std::format!("the origins of expansion {call:?} of crate {krate}");
                    self.unread.keep(unread_in(self.arena, &what, &std::format_args!("{why:?}")));
                    None
                }
            },
        };
        Some(LoadedExpansion { text, origins })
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

fn tc_edition(written: &str) -> Result<Edition, std::string::String> {
    match written {
        "2015" => Ok(Edition::E2015),
        "2018" => Ok(Edition::E2018),
        "2021" => Ok(Edition::E2021),
        "2024" => Ok(Edition::E2024),
        other => Err(std::format!("unsupported toolchain edition `{other}`")),
    }
}

fn wasm64_builder(id: ToolchainId, producers: &Producers) -> Builder {
    let producer: ProducerId<CodeBuilder> = producers.get::<CodeBuilder>();
    Builder {
        isa: Isa { lse: true, os: Os::MacOs },
        tier: TierName::Reference,
        settings: Settings::baseline(OverflowChecks::Off, blaze_ladder::run::Panic::Abort),
        toolchain: id,
        producer,
        edition: edition::PackageEdition::of_manifest("2024").expect("2024 is an edition"),
    }
}

fn sorted_features_match(unit: &Unit<'_>, want_sorted: &[&str]) -> bool {
    if unit.features.len() != want_sorted.len() {
        return false;
    }
    let mut got: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    got.sort_unstable();
    got.as_slice() == want_sorted
}

/// Typed error returned by on-demand `wasm64-blaze-wasip1` self-compilation of build scripts and
/// proc-macro crates (rules 1, 3, 19). Distinguishes Tier-2 native/C-linking/host-spawn gaps from
/// ordinary Rust compilation or store errors — never falls back to `rustc`.
#[derive(Debug)]
pub(crate) enum SelfCompileError {
    /// The build script or proc-macro uses a Tier-2 feature unsupported in the `wasm64` sandbox
    /// (e.g., an external native C/OS FFI symbol outside `wasi_snapshot_preview1_64` /
    /// `blaze_seed` / `blaze_build_script_64` / `blaze_proc_macro_64`).
    Tier2Unsupported {
        module: std::string::String,
        symbol: std::string::String,
        detail: std::string::String,
    },
    /// On-disk store or cached sysroot record read error (`NotThisRecord`, corrupt/truncated cache
    /// file): outside the task's key and reads, so callers return `Did::Hole` and never persist it
    /// as a cached `MacroModule` failure.
    StoreError(std::string::String),
    /// An entry of the `<store>/wasm64-sysroot-v2/` cache is there but cannot be read, decoded
    /// or published ([`SysrootCacheError`]): outside the task's key, so a hole as `StoreError`.
    /// An entry that is not there is a miss, never this.
    SysrootCache(SysrootCacheError),
    /// A source file of the compiled closure (a checkout file, a fetched or toolchain pack's
    /// entry) could not be read for a reason other than its absence (blaze-own found.rs
    /// `Unread`): the compile stops naming it, never reading it as absent (D193 point 5).
    SourceUnread { module: std::string::String, path: std::string::String, why: std::string::String },
    /// A digest of a path package's files (the build script's own, or a path dependency's for
    /// the deps digest) could not be made: the module's key would miss that input (rule 21).
    FilesDigest { package: std::string::String, dir: std::path::PathBuf, why: std::string::String },
    /// A module record found for a build script's key could not be read (blaze-proc-macro
    /// script_unit.rs `ModuleLookupError`, or its `wasm-sha256` file): never compiled again in
    /// its place.
    ModuleRecord { package: std::string::String, why: std::string::String },
    /// A crate's environment could not be made (blaze-scope crate_env.rs `CrateEnv::of`).
    CrateEnv { krate: std::string::String, why: std::string::String },
    /// A dependency build script's stored outputs record does not open (blaze-build-script
    /// outputs.rs `OutputsRef::open`): its `rustc-cfg` atoms are unknown, never taken as none.
    ScriptOutputs { package: std::string::String, why: std::string::String },
    /// Any non-Tier-2 compilation, resolution, linking, validation, or publication failure.
    Failed(std::string::String),
}

impl SelfCompileError {
    pub(crate) fn is_tier2(&self) -> bool {
        matches!(self, SelfCompileError::Tier2Unsupported { .. })
    }

    /// Whether the error is of the store or the disk, outside the task's key and reads: the
    /// caller answers `Did::Hole` and never keeps it as the module's failure.
    pub(crate) fn is_hole(&self) -> bool {
        matches!(
            self,
            SelfCompileError::StoreError(_)
                | SelfCompileError::SysrootCache(_)
                | SelfCompileError::SourceUnread { .. }
                | SelfCompileError::FilesDigest { .. }
                | SelfCompileError::ModuleRecord { .. }
                | SelfCompileError::ScriptOutputs { .. }
        )
    }
}

/// Why an entry of the `<store>/wasm64-sysroot-v2/<dir>/<crate key>/` cache could not be used
/// or kept: the path and the cause (rule 19). A missing entry folder is a miss and none of these.
#[derive(Debug)]
pub(crate) struct SysrootCacheError {
    pub(crate) path: PathBuf,
    pub(crate) why: SysrootCacheWhy,
}

#[derive(Debug)]
pub(crate) enum SysrootCacheWhy {
    /// The entry's folder or one of its files could not be read (a file missing from an entry
    /// that is there is `NotFound` here: entries are published whole, by one rename).
    Read(std::io::Error),
    /// The entry's `expansions.bin` is not the table [`encode_expansions_table`] writes.
    Expansions(ExpansionsRefused),
    /// The resolve solved a sysroot crate but kept no `what` record for it (`Kept::made`,
    /// `names` or `items` was not called): nothing whole to publish.
    Incomplete { what: &'static str },
    /// The entry could not be written (`what`: the folder or file) or published by its rename.
    Write { what: &'static str, error: std::io::Error },
}

impl core::fmt::Display for SysrootCacheError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let path = self.path.display();
        match &self.why {
            SysrootCacheWhy::Read(error) => write!(f, "the wasm64 sysroot cache entry `{path}` could not be read: {error} (wasm64_compile.rs `Wasm64SysrootKept::open`; `blaze clean` removes it)"),
            SysrootCacheWhy::Expansions(why) => write!(f, "the wasm64 sysroot cache entry `{path}`: {why} (`blaze clean` removes it)"),
            SysrootCacheWhy::Incomplete { what } => write!(f, "the wasm64 sysroot crate for `{path}` was solved with no {what} record kept (wasm64_compile.rs `Wasm64SysrootKept`)"),
            SysrootCacheWhy::Write { what, error } => write!(f, "the wasm64 sysroot cache entry `{path}`: writing {what}: {error} (wasm64_compile.rs `publish_sysroot_crate`)"),
        }
    }
}

/// Why an `expansions.bin` table does not decode ([`decode_expansions_table`]): the byte it
/// stops at and what it needed there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExpansionsRefused {
    /// Shorter than its 4-byte count.
    NoCount { len: usize },
    /// The entry header at `at` (32-byte call key, two u32 lengths) runs past the end.
    ShortHeader { at: usize },
    /// The entry payload at `at` of `need` bytes runs past the end.
    ShortPayload { at: usize, need: usize },
    /// The entry text at `at` is not UTF-8.
    Utf8 { at: usize },
    /// Bytes after the last of the count's entries.
    Trailing { at: usize },
}

impl core::fmt::Display for ExpansionsRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ExpansionsRefused::NoCount { len } => write!(f, "its expansions table is {len} bytes, shorter than its count"),
            ExpansionsRefused::ShortHeader { at } => write!(f, "its expansions table's entry header at byte {at} runs past the end"),
            ExpansionsRefused::ShortPayload { at, need } => write!(f, "its expansions table's entry at byte {at} needs {need} bytes past the end"),
            ExpansionsRefused::Utf8 { at } => write!(f, "its expansions table's text at byte {at} is not UTF-8"),
            ExpansionsRefused::Trailing { at } => write!(f, "its expansions table has bytes after its last entry, from byte {at}"),
        }
    }
}

/// The first read a table-form seam (`SourceTexts::read`, `Load::file`) could only answer
/// `None` for although it had no answer (`Found::Unknown`): kept, and the compile stops on it
/// once the asker returns ([`FirstUnread::check`]), so an unread file never passes as an
/// absent one (D193 point 5, rule 3). The `source` form answers `Unknown` itself.
struct FirstUnread<'a> {
    first: RefCell<Option<Unread<'a>>>,
}

impl<'a> FirstUnread<'a> {
    fn new() -> Self {
        Self { first: RefCell::new(None) }
    }

    /// `found` as the table seam takes it: `Some` for `Known`, `None` for `Absent`, and for
    /// `Unknown` `None` with the cause kept (the first only).
    fn table<T>(&self, found: Found<T, Unread<'a>>) -> Option<T> {
        match found {
            Found::Known(value) => Some(value),
            Found::Absent => None,
            Found::Unknown(unread) => {
                self.keep(unread);
                None
            }
        }
    }

    /// Keeps `unread` unless an earlier one is kept.
    fn keep(&self, unread: Unread<'a>) {
        let mut first = self.first.borrow_mut();
        if first.is_none() {
            *first = Some(unread);
        }
    }

    /// The error of the first unread file, if a table seam met one.
    fn check(&self, module: &str) -> Result<(), SelfCompileError> {
        match *self.first.borrow() {
            Some(unread) => Err(SelfCompileError::SourceUnread {
                module: module.to_owned(),
                path: unread.path.to_owned(),
                why: std::format!("{}", unread.why),
            }),
            None => Ok(()),
        }
    }
}

/// A [`Found::Unknown`]'s cause for `path`, its words held in `arena` (an `Unread` borrows).
fn unread_in<'a>(arena: &'a Arena, path: &str, why: &dyn core::fmt::Display) -> Unread<'a> {
    let local = arena.local();
    let path: &'a str = local.alloc_str(path);
    let words: &'a str = local.alloc_str(&std::format!("{why}"));
    let why: &'a &'a str = local.alloc(words);
    Unread { path, why }
}

/// A file read from disk as a lookup: `Absent` only when it is not there (not found, or a
/// folder where a file was asked), `Unknown` with the OS's error otherwise.
fn found_file<'a>(arena: &'a Arena, full: &Path) -> Found<&'a [u8], Unread<'a>> {
    match std::fs::read(full) {
        Ok(bytes) => Found::Known(arena.local().alloc_slice_copy(&bytes)),
        Err(error) if matches!(error.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::IsADirectory | std::io::ErrorKind::NotADirectory) => Found::Absent,
        Err(error) => Found::Unknown(unread_in(arena, &full.display().to_string(), &error)),
    }
}

/// A pack's entry `path` as a lookup: `Absent` when the pack has none, `Unknown` when its
/// bytes do not decode.
fn found_entry<'a>(arena: &'a Arena, view: PackView<'a>, path: &str) -> Found<&'a [u8], Unread<'a>> {
    let Some(entry) = view.find_entry(path) else { return Found::Absent };
    let local = arena.local();
    match entry.read_in(&local) {
        Ok(FileBytes::Borrowed(bytes)) => Found::Known(bytes),
        Ok(FileBytes::Owned(bytes)) => Found::Known(local.alloc_slice_copy(bytes.as_slice())),
        Err(refused) => Found::Unknown(unread_in(arena, path, &blaze_text::Shown(&refused))),
    }
}

/// Bytes as text as a lookup: text that is not UTF-8 is there, and is `Unknown` as no text.
fn found_text<'a>(arena: &'a Arena, path: &str, found: Found<&'a [u8], Unread<'a>>) -> Found<&'a str, Unread<'a>> {
    match found {
        Found::Known(bytes) => match core::str::from_utf8(bytes) {
            Ok(text) => Found::Known(text),
            Err(error) => Found::Unknown(unread_in(arena, path, &error)),
        },
        Found::Absent => Found::Absent,
        Found::Unknown(unread) => Found::Unknown(unread),
    }
}

impl core::fmt::Display for SelfCompileError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SelfCompileError::Tier2Unsupported { module, symbol, detail } => {
                if symbol.is_empty() {
                    write!(
                        f,
                        "Tier-2 unsupported native/host feature in `{module}` ({detail}; no rustc fallback, rules 1 & 3)"
                    )
                } else {
                    write!(
                        f,
                        "Tier-2 unsupported native C/FFI symbol `{symbol}` in `{module}` ({detail}; not provided by wasm64 sandbox and no rustc fallback, rules 1 & 3)"
                    )
                }
            }
            SelfCompileError::StoreError(msg) | SelfCompileError::Failed(msg) => f.write_str(msg),
            SelfCompileError::SysrootCache(error) => write!(f, "{error}"),
            SelfCompileError::SourceUnread { module, path, why } => write!(f, "compiling `{module}` to wasm64: `{path}` could not be read ({why}): neither its bytes nor its absence is known"),
            SelfCompileError::FilesDigest { package, dir, why } => write!(f, "the files digest of path package `{package}` at `{}`: {why} (its module's key needs it, rule 21)", dir.display()),
            SelfCompileError::ModuleRecord { package, why } => write!(f, "the stored wasm64 build-script module of `{package}`: {why}"),
            SelfCompileError::CrateEnv { krate, why } => write!(f, "the environment of crate `{krate}` for its wasm64 compile: {why}"),
            SelfCompileError::ScriptOutputs { package, why } => write!(f, "the stored build-script outputs of `{package}` do not open: {why}"),
        }
    }
}

impl From<std::string::String> for SelfCompileError {
    fn from(value: std::string::String) -> Self {
        SelfCompileError::Failed(value)
    }
}

fn map_wasm64_build_error(module_name: &str, mode: CompileMode, err: Wasm64BuildError) -> SelfCompileError {
    let kind = match mode {
        CompileMode::BuildScript => "build-script",
        CompileMode::ProcMacro => "proc-macro",
    };
    match err {
        Wasm64BuildError::UnresolvedImport { name, name_len, what, .. } => {
            let sym = core::str::from_utf8(&name[..usize::from(name_len)]).unwrap_or("").to_owned();
            SelfCompileError::Tier2Unsupported {
                module: module_name.to_owned(),
                symbol: sym,
                detail: std::format!("wasm64 {kind} link: {what}"),
            }
        }
        other => SelfCompileError::Failed(std::format!("wasm64 {kind} compile failed: {other}")),
    }
}

/// Resolves and validates the exact requested build-script `UnitId` in `graph` against the
/// caller's `(package, version, features)` so resolver-2 target-side vs host-side build scripts
/// (or same-name/version packages from distinct sources) with different WASI dependency closures
/// never alias onto the first matching unit.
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

/// Ensures the build-script unit `script_id` (`package version features`, expected `deps_digest`)
/// has a compiled `wasm64` module in `<store>/build-script/modules/` and returns its
/// `wasm-sha256` hex digest.
#[expect(clippy::too_many_arguments, reason = "build-script compile entry point taking cx, store, inputs, exact UnitId, package identity, and expected deps digest")]
#[expect(clippy::too_many_arguments, reason = "top-level wasm64 build-script entry takes cx, store, compile inputs, unit id, metadata, expected deps, and frozen planned probes")]
pub(crate) fn compile_build_script(
    cx: &bstd::cx::Cx,
    store: &Path,
    inputs: CompileInputs<'_>,
    script_id: UnitId,
    package: &str,
    version: &str,
    features: &[&str],
    expected_deps: Option<&str>,
    expected_probes: Option<Hex64>,
) -> Result<std::string::String, SelfCompileError> {
    let Some(checkout) = inputs.checkout else {
        return Err(SelfCompileError::Failed(std::format!(
            "cannot self-compile build script {package} {version}: no on-disk checkout"
        )));
    };
    let frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("failed to reserve wasm64 compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let wasm_decoded = if inputs.wasm_graph.is_empty() {
        None
    } else {
        Some(
            blaze_unit_graph::record::decode(inputs.wasm_graph, alloc).map_err(|e| {
                SelfCompileError::Failed(bstd::mem::format_in!(&frame, "wasm64 unit graph decode failed at byte {}: {}", e.at, e.why).as_str().into())
            })?,
        )
    };
    let lock = Lock::read(inputs.lock, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("Cargo.lock parse failed: {e}")))?;
    let mut want_sorted: std::vec::Vec<&str> = features.to_vec();
    want_sorted.sort_unstable();
    let script_id = select_build_script_unit(&decoded.graph, script_id, package, version, &want_sorted, &frame)?;
    ensure_build_script_unit(
        cx,
        store,
        &decoded.graph,
        wasm_decoded.as_ref().map(|d| &d.graph),
        &lock,
        checkout,
        inputs.members,
        &inputs.producers,
        inputs.heap,
        DepScriptProbes::from_inputs(inputs).with_expected(expected_probes),
        script_id,
        expected_deps,
        0,
    )
}

/// The files digest of path package `pkg_id`: `None` when it is no member or path package of
/// the checkout (its key row is then its lock pin), an error when its files cannot be listed or
/// read (the digest would miss them, rule 21).
fn path_pkg_files_digest(
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    pkg_id: LockId,
) -> Result<Option<std::string::String>, SelfCompileError> {
    let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else { return Ok(None) };
    let pkg_dir = if dir.is_empty() {
        checkout.path().to_path_buf()
    } else {
        checkout.path().join(dir)
    };
    // Streamed into a scratch frame (#2853): the digest is copied out, the frame dropped.
    let scratch = Frame::new(Tag::Other).map_err(|why| SelfCompileError::FilesDigest {
        package: std::format!("{pkg_id:?}"),
        dir: pkg_dir.clone(),
        why: std::format!("reserving the digest's scratch frame: {why:?}"),
    })?;
    match blaze_proc_macro::module::package_files_digest_in(&pkg_dir, &scratch) {
        Ok(hex) => Ok(Some(std::string::String::from(hex.as_str()))),
        Err(why) => Err(SelfCompileError::FilesDigest { package: std::format!("{pkg_id:?}"), dir: pkg_dir, why: std::format!("{why}") }),
    }
}

/// `script_unit::script_deps_digest` of `script` with each path dependency's files digest
/// ([`path_pkg_files_digest`]): one that cannot be made stops it, never keyed as unpinned.
fn deps_digest_of(
    graph: &UnitGraph<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    lock: &Lock<'_>,
    script: UnitId,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
) -> Result<Option<std::string::String>, SelfCompileError> {
    let mut failed: Option<SelfCompileError> = None;
    let digest = script_unit::script_deps_digest(graph, wasm_graph, lock, script, |dep_pkg| match path_pkg_files_digest(checkout, members, dep_pkg) {
        Ok(digest) => digest,
        Err(why) => {
            // The first failure is the one named; the digest made past it is dropped below.
            if failed.is_none() {
                failed = Some(why);
            }
            None
        }
    });
    if let Some(why) = failed {
        return Err(why);
    }
    digest.map_err(|e| {
        let name = graph.units.get(script.index()).map_or("<unknown>", |u| u.name.as_str());
        SelfCompileError::Failed(std::format!("build-script deps digest of {name}: {e}"))
    })
}

/// The build-script files digest (`Cargo.toml` + `build.rs` root) of `pkg_id` when it is a
/// workspace/path member (`None` for a registry/git package, keyed by its lock pin); a member
/// whose files cannot be read is the typed [`SelfCompileError::FilesDigest`], never `None`
/// (which would change the module lookup class to a source-unqualified key, rules 3 and 21).
fn member_script_files_digest<'a>(
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    pkg_id: LockId,
    unit_root: &str,
    unit_name: &str,
    alloc: Alloc<'a>,
) -> Result<Option<blaze_own::String<Alloc<'a>>>, SelfCompileError> {
    let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) else {
        return Ok(None);
    };
    let pkg_dir = if dir.is_empty() {
        checkout.path().to_path_buf()
    } else {
        checkout.path().join(dir)
    };
    let hex = script_unit::script_files_digest(&pkg_dir, unit_root).map_err(|e| SelfCompileError::FilesDigest {
        package: unit_name.to_owned(),
        dir: pkg_dir.clone(),
        why: std::format!("reading build script files of {unit_name}: {e}"),
    })?;
    Ok(Some(blaze_own::String::from_str_in(hex.as_str(), alloc)))
}

/// The already-compiled build-script module in `store`: no record is a miss (`Ok(None)`); a
/// store that cannot be looked in, or a record without its digest (records are published whole,
/// by one rename), is the typed [`SelfCompileError::ModuleRecord`] naming it, never compiled
/// again in its place (rule 3).
fn lookup_cached_build_script_module<'a>(
    store: &Path,
    name: &str,
    version: &str,
    feats: &[&str],
    files_digest: Option<&str>,
    deps_digest: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<Option<blaze_own::String<Alloc<'a>>>, SelfCompileError> {
    let found = script_unit::module_of_files_and_deps(store, name, version, feats, files_digest, deps_digest).map_err(|why| SelfCompileError::ModuleRecord {
        package: name.to_owned(),
        why: std::format!("looking up cached build-script module {name} {version} in {}: {why}", store.display()),
    })?;
    let Some(record_dir) = found else { return Ok(None) };
    let digest_path = record_dir.join("wasm-sha256");
    let digest = std::fs::read_to_string(&digest_path).map_err(|why| SelfCompileError::ModuleRecord {
        package: name.to_owned(),
        why: std::format!("reading wasm-sha256 at `{}`: {why}", digest_path.display()),
    })?;
    Ok(Some(blaze_own::String::from_str_in(digest.trim(), alloc)))
}

/// Recursively compiles `script_id` (and any build-script dependencies of its build-dependencies)
/// into `<store>/build-script/modules/<key>` and returns its `wasm-sha256` digest.
#[expect(clippy::too_many_arguments, reason = "recursive build-script compilation over cx, store, graph, wasm_graph, lock, checkout, members, heap, dep_probes, unit, expected_deps, and depth")]
fn ensure_build_script_unit(
    cx: &bstd::cx::Cx,
    store: &Path,
    graph: &UnitGraph<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    script_id: UnitId,
    expected_deps: Option<&str>,
    depth: u8,
) -> Result<std::string::String, SelfCompileError> {
    if depth > 8 {
        return Err(SelfCompileError::Failed(std::string::String::from(
            "build-script self-compilation recursion limit exceeded",
        )));
    }
    let unit = &graph.units[script_id.index()];
    let mut feats: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    feats.sort_unstable();
    let files_digest = member_script_files_digest(checkout, members, unit.package, unit.root.as_str(), unit.name.as_str(), heap.alloc())?;
    // Ensure we always classify and compile against the exact `wasm64-blaze-wasip1` graph:
    // if the caller did not supply a precomputed `wasm_graph`, resolve it once up front so both
    // `unit_has_dep_build_scripts` and `compile_unit_to_wasm64` see the exact same WASI closure.
    let resolved_wasm_frame = if wasm_graph.is_none() {
        Some(Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other).map_err(|_| {
            SelfCompileError::Failed("failed to reserve wasm64 resolution frame".into())
        })?)
    } else {
        None
    };
    let resolved_wasm_erased = resolved_wasm_frame.as_ref().map(Erased::new);
    let resolved_wasm = if let (Some(rf), Some(re)) = (&resolved_wasm_frame, &resolved_wasm_erased) {
        let (wg, _) = resolve_wasm64_graph(
            store,
            graph,
            lock,
            checkout,
            members,
            script_id,
            CompileMode::BuildScript,
            rf,
            re.bump(),
        )?;
        Some(wg)
    } else {
        None
    };
    let effective_wasm_graph = wasm_graph.or(resolved_wasm.as_ref());

    let deps_digest = deps_digest_of(graph, effective_wasm_graph, lock, script_id, checkout, members)?;
    let (deps_digest, frozen_probes) = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, effective_wasm_graph, script_id, false, shared.shared()).map_err(|e| {
            let mut msg = blaze_own::String::new_in(heap.alloc());
            let _ = write!(msg, "build-script wasm64 dep lookup of {}: {e}", unit.name.as_str());
            SelfCompileError::Failed(msg.as_str().into())
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                let mut msg = blaze_own::String::new_in(heap.alloc());
                let _ = write!(msg, "build-script dep probe identity of {}: {e}", unit.name.as_str());
                SelfCompileError::Failed(msg.as_str().into())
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

    // Fast path: already compiled and cached on disk. No record is a miss; a store that cannot
    // be looked in, or a record without its digest, is an error naming it, never compiled again
    // in its place ([`lookup_cached_build_script_module`]).
    if let Some(digest) = lookup_cached_build_script_module(
        store,
        unit.name.as_str(),
        unit.version.as_str(),
        &feats,
        files_digest.as_deref(),
        deps_digest.as_deref(),
        heap.alloc(),
    )? {
        return Ok(digest.as_str().to_owned());
    }

    let wasm = compile_unit_to_wasm64(
        cx,
        store,
        graph,
        effective_wasm_graph,
        lock,
        checkout,
        members,
        producers,
        heap,
        dep_probes.with_expected(frozen_probes),
        script_id,
        CompileMode::BuildScript,
        depth,
    )?
    .wasm;

    if let (Some(shared), Some(expected)) = (dep_probes.shared, frozen_probes) {
        revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
    }

    let id = blaze_toolchain::PINNED;
    let mut identity = std::format!(
        "{}\nname {}\nversion {}\nfeatures {}\n",
        script_unit::WASM_MODULE_HEADER,
        unit.name.as_str(),
        unit.version.as_str(),
        feats.join(","),
    );
    if let Some(hex) = &files_digest {
        let _ = writeln!(identity, "files {}", hex.as_str());
    }
    if let Some(hex) = &deps_digest {
        let _ = writeln!(identity, "deps {hex}");
    }
    let _ = writeln!(identity, "toolchain {id}\nwasm-target {WASM64_TARGET}");
    for &(name, value) in WASM64_TARGET_EXTRA_CFGS {
        match value {
            Some(val) => {
                let _ = writeln!(identity, "wasm-target-cfg {name}=\"{val}\"");
            }
            None => {
                let _ = writeln!(identity, "wasm-target-cfg {name}");
            }
        }
    }
    let _ = writeln!(identity, "{}\nbuilder blaze-wasm64", script_unit::shim_line());
    let key = sha256_hex(identity.as_bytes());
    let wasm_sha256 = sha256_hex(&wasm);
    publish_build_script_module(store, &key, &identity, &wasm, &wasm_sha256)
        .map_err(|e| std::format!("{e}"))?;
    Ok(wasm_sha256)
}

/// Ensures a dependency proc-macro unit (e.g. `rustversion` used by `encoding_rs/build.rs`) is
/// compiled to `wasm64` and published in `<store>/proc-macro/modules/<key>`, returning its runner
/// crate key and loaded `ModuleRecord`.
#[expect(clippy::too_many_arguments, reason = "mirrors compile_unit_to_wasm64 inputs")]
fn ensure_proc_macro_unit(
    cx: &bstd::cx::Cx,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    pm_id: UnitId,
    depth: u8,
) -> Result<(CrateItemKey, blaze_proc_macro::module::ModuleRecord, std::string::String, std::string::String), SelfCompileError> {
    if depth > 8 {
        return Err(SelfCompileError::Failed(std::string::String::from(
            "proc-macro dependency self-compilation recursion limit exceeded",
        )));
    }
    let unit = &graph.units[pm_id.index()];
    let locked = blaze_proc_macro::module::LockedPackages::of(lock);
    let folders = blaze_world::procs::git_folders(store)
        .map_err(|e| std::format!("listing proc-macro store git folders: {e}"))?;
    let identity = blaze_world::procs::identify(lock, &locked, &folders, graph, unit, |pkg_id| {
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
    }, heap.alloc())
    .map_err(|e| std::format!("identifying proc-macro dep {} {}: {e}", unit.name.as_str(), unit.version.as_str()))?
    .map_err(|e| std::format!("proc-macro dep {} {} not identified: {e}", unit.name.as_str(), unit.version.as_str()))?;
    // A path dependency whose files digest cannot be made stops the identity (the first named),
    // never keyed as unpinned (rule 21).
    let mut digest_failed: Option<SelfCompileError> = None;
    let identity = identity.with_wasm_features(
        lock,
        graph,
        unit.package,
        |dep_id| match path_pkg_files_digest(checkout, members, dep_id) {
            Ok(digest) => digest,
            Err(why) => {
                if digest_failed.is_none() {
                    digest_failed = Some(why);
                }
                None
            }
        },
        heap.alloc(),
    );
    if let Some(why) = digest_failed {
        return Err(why);
    }
    let identity = identity.map_err(|e| {
        let mut msg = blaze_own::String::new_in(heap.alloc());
        let _ = write!(msg, "proc-macro dep {} {} wasm64 features not identified: {e}", unit.name.as_str(), unit.version.as_str());
        SelfCompileError::Failed(msg.as_str().into())
    })?;
    let (identity, frozen_probes) = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, Some(graph), pm_id, true, shared.shared()).map_err(|e| {
            let mut msg = blaze_own::String::new_in(heap.alloc());
            let _ = write!(msg, "proc-macro wasm64 dep lookup of {}: {e}", unit.name.as_str());
            SelfCompileError::Failed(msg.as_str().into())
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                let mut msg = blaze_own::String::new_in(heap.alloc());
                let _ = write!(msg, "proc-macro dep probe identity of {}: {e}", unit.name.as_str());
                SelfCompileError::Failed(msg.as_str().into())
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
        Err(blaze_proc_macro::module::ModuleError::Missing { .. }) => {
            let built = compile_unit_to_wasm64(
                cx,
                store,
                graph,
                Some(graph),
                lock,
                checkout,
                members,
                producers,
                heap,
                dep_probes.with_expected(frozen_probes),
                pm_id,
                CompileMode::ProcMacro,
                depth,
            )?;
            if let (Some(shared), Some(expected)) = (dep_probes.shared, frozen_probes) {
                revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
            }
            let wasm_sha256 = sha256_hex(&built.wasm);
            publish_proc_macro_module(
                store,
                &mod_key,
                &id_text,
                &built.wasm,
                &wasm_sha256,
                &built.macros,
                PROC_MACRO_DECLS_GLOBAL,
            )
            .map_err(|e| std::format!("{e}"))?;
            identity
                .with_id(|id| blaze_proc_macro::module::read_module(store, id))
                .map_err(|e| {
                    std::format!(
                        "reading newly published proc-macro dep {} {}: {e}",
                        identity.package, identity.version
                    )
                })?
        }
        Err(e) => {
            return Err(SelfCompileError::Failed(std::format!(
                "reading proc-macro dep {} {}: {e}",
                identity.package, identity.version
            )));
        }
    };
    Ok((pm_key, record, identity.package, identity.version))
}

/// Compiles the proc-macro crate named by `identity` to `wasm64-blaze-wasip1`, atomically
/// publishes `<store>/proc-macro/modules/<key>`, and returns its `wasm-sha256` digest.
/// When `expected_probes` is `Some(hex)`, revalidates the live C-probe answerer and derived-fact
/// pins after compilation and refuses publication if the live identity changed mid-compile.
pub(crate) fn compile_proc_macro(
    cx: &bstd::cx::Cx,
    store: &Path,
    inputs: CompileInputs<'_>,
    identity: &blaze_world::procs::MacroIdentity,
    expected_probes: Option<Hex64>,
) -> Result<std::string::String, SelfCompileError> {
    let Some(checkout) = inputs.checkout else {
        return Err(SelfCompileError::Failed(std::format!(
            "cannot self-compile proc-macro {} {}: no on-disk checkout",
            identity.package, identity.version
        )));
    };
    let frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("failed to reserve wasm64 compile frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let decoded = blaze_unit_graph::record::decode(inputs.graph, alloc)
        .map_err(|e| SelfCompileError::Failed(std::format!("unit graph decode failed at byte {}: {}", e.at, e.why)))?;
    let wasm_decoded = if inputs.wasm_graph.is_empty() {
        None
    } else {
        Some(
            blaze_unit_graph::record::decode(inputs.wasm_graph, alloc).map_err(|e| {
                SelfCompileError::Failed(bstd::mem::format_in!(&frame, "wasm64 unit graph decode failed at byte {}: {}", e.at, e.why).as_str().into())
            })?,
        )
    };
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
    let pm_id = UnitId(u32::try_from(unit_idx).unwrap_or(u32::MAX));
    let resolved_wasm_frame = if wasm_decoded.is_none() {
        Some(Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other).map_err(|_| {
            SelfCompileError::Failed("failed to reserve wasm64 resolution frame".into())
        })?)
    } else {
        None
    };
    let resolved_wasm_erased = resolved_wasm_frame.as_ref().map(Erased::new);
    let resolved_wasm = if let (Some(rf), Some(re)) = (&resolved_wasm_frame, &resolved_wasm_erased) {
        let (wg, _) = resolve_wasm64_graph(
            store,
            &decoded.graph,
            &lock,
            checkout,
            inputs.members,
            pm_id,
            CompileMode::ProcMacro,
            rf,
            re.bump(),
        )?;
        Some(wg)
    } else {
        None
    };
    let wasm_graph_ref = wasm_decoded.as_ref().map(|d| &d.graph).or(resolved_wasm.as_ref());
    let frozen_probes = match (inputs.probes, expected_probes) {
        (Some(shared), Some(expected)) => {
            revalidate_dep_probes(cx, shared, expected, identity.package.as_str(), inputs.heap.alloc())?;
            Some(expected)
        }
        (Some(shared), None) => {
            let has_dep_scripts = unit_has_dep_build_scripts(&decoded.graph, wasm_graph_ref, pm_id, true, shared.shared()).map_err(|e| {
                let mut msg = blaze_own::String::new_in(inputs.heap.alloc());
                let _ = write!(msg, "proc-macro wasm64 dep lookup of {}: {e}", identity.package);
                SelfCompileError::Failed(msg.as_str().into())
            })?;
            if has_dep_scripts {
                Some(shared.dep_probe_identity_hex(cx).map_err(|e| {
                    let mut msg = blaze_own::String::new_in(inputs.heap.alloc());
                    let _ = write!(msg, "proc-macro dep probe identity of {}: {e}", identity.package);
                    SelfCompileError::Failed(msg.as_str().into())
                })?)
            } else {
                None
            }
        }
        (None, _) => None,
    };
    let built = compile_unit_to_wasm64(
        cx,
        store,
        &decoded.graph,
        wasm_graph_ref,
        &lock,
        checkout,
        inputs.members,
        &inputs.producers,
        inputs.heap,
        DepScriptProbes::from_inputs(inputs).with_expected(frozen_probes),
        pm_id,
        CompileMode::ProcMacro,
        0,
    )?;

    if let (Some(shared), Some(expected)) = (inputs.probes, frozen_probes) {
        revalidate_dep_probes(cx, shared, expected, identity.package.as_str(), inputs.heap.alloc())?;
    }

    let (key, id_text) = identity.with_id(|id| {
        (blaze_proc_macro::module::module_key(id), blaze_proc_macro::module::identity(id))
    });
    let wasm_sha256 = sha256_hex(&built.wasm);
    publish_proc_macro_module(
        store,
        &key,
        &id_text,
        &built.wasm,
        &wasm_sha256,
        &built.macros,
        PROC_MACRO_DECLS_GLOBAL,
    )
    .map_err(|e| std::format!("{e}"))?;
    Ok(wasm_sha256)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CompileMode {
    BuildScript,
    ProcMacro,
}

struct CompiledWasm64 {
    wasm: std::vec::Vec<u8>,
    macros: std::vec::Vec<Exported>,
}

struct TcUnit<'a> {
    name: &'a str,
    edition: Edition,
    root: &'a str,
    prefix: &'a str,
    features: &'a [&'a str],
    raw_deps: &'a [(&'a str, usize)],
    pack: PackView<'a>,
    key: CrateItemKey,
    role: Role,
    proc_macro: bool,
}

struct TcPackTexts<'a, 'u> {
    units: &'u [TcUnit<'a>],
    arena: &'a Arena,
    /// The first entry the table form met unread: checked after the scan.
    unread: FirstUnread<'a>,
}

impl<'a> SourceTexts<'a> for TcPackTexts<'a, '_> {
    /// The table form lib_features.rs asks: an entry that does not decode is `None` here and
    /// kept in `unread`, so the scan fails naming it.
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        self.unread.table(self.source(krate, path))
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'a str, Unread<'a>> {
        let Some(u) = self.units.get(krate) else {
            return Found::Unknown(unread_in(self.arena, path, &std::format_args!("toolchain unit {krate} is not among the {} scanned", self.units.len())));
        };
        let Some(rel) = path.strip_prefix(u.prefix) else { return Found::Absent };
        found_text(self.arena, path, found_entry(self.arena, u.pack, rel))
    }
}

/// Scans `core` and `std` closures of the `wasm64-blaze-wasip1` toolchain units under `tc_cfg`
/// using `blaze_scope::lib_features::LibFeatures` (mirroring `blaze_world::script_setting::scan_phases`)
/// so `#![feature(..)]` probes such as `rustix`'s `#![feature(wasi_ext)]` are answered cleanly from
/// the pinned toolchain's own stability attributes.
fn scan_wasm64_feature_rows<'a>(
    triple: &str,
    tc_units: &[TcUnit<'a>],
    tc_at: &[usize],
    tc_cfg: &[(&str, Option<&str>)],
    arena: &'a Arena,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, blaze_build_script::probe::Row>, blaze_own::AString<'a>> {
    use blaze_build_script::probe_ask::{Needs, feature_rows};
    use blaze_scope::lib_features::{LibFeatures, LibFeaturesOpts};

    let texts = TcPackTexts { units: tc_units, arena, unread: FirstUnread::new() };
    // The scan's refusal, or an entry the table form met unread (named first: the scan's own
    // error may be that read's `None`).
    let refused = |why: &dyn core::fmt::Display, krate: &str| -> blaze_own::AString<'a> {
        let mut msg = blaze_own::String::new_in(alloc);
        match *texts.unread.first.borrow() {
            Some(unread) => {
                let _ = write!(msg, "scan library features of `{krate}` for {triple}: {unread}");
            }
            None => {
                let _ = write!(msg, "scan library features of `{krate}` for {triple}: {why}");
            }
        }
        msg
    };
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    let mut seen: AVec<'a, bool> = OwnVec::new_in(alloc);
    seen.resize(tc_units.len(), false);
    let mut rows: AVec<'a, blaze_build_script::probe::Row> = OwnVec::new_in(alloc);

    for (needs, role) in [(Needs::Core, Role::Core), (Needs::Std, Role::Std)] {
        let Some(root_idx) = tc_units
            .iter()
            .position(|u| u.role == role)
            .or_else(|| tc_units.iter().position(|u| u.name == needs.krate()))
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
            if let Some(unit) = tc_units.get(at) {
                for &(_, raw_dep) in unit.raw_deps {
                    if let Some(&mapped) = tc_at.get(raw_dep)
                        && mapped != usize::MAX
                    {
                        stack.push(mapped);
                    }
                }
            }
        }
        for &at in phase_crates.iter() {
            let Some(unit) = tc_units.get(at) else {
                continue;
            };
            let staged = match texts.source(at, unit.root) {
                Found::Known(text) => text.contains("staged_api"),
                Found::Absent => false,
                Found::Unknown(unread) => return Err(refused(&unread, unit.name)),
            };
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
                return Err(refused(&why, unit.name));
            }
            if let Some(unread) = *texts.unread.first.borrow() {
                return Err(refused(&unread, unit.name));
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

/// Runs a dependency crate's build script on `wasm64-blaze-wasip1` so crates like `proc-macro2`
/// under `serde_derive` receive their exact `rustc-cfg` atoms and `OUT_DIR` files during compilation.
#[expect(clippy::too_many_arguments, reason = "dependency build-script execution on wasm64")]
fn run_dep_build_script(
    cx: &bstd::cx::Cx,
    store: &Path,
    graph: &UnitGraph<'_>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    bs_id: UnitId,
    tc_cfg: &[(std::string::String, Option<std::string::String>)],
    tc_names: &[std::string::String],
    tc_feature_rows: &[blaze_build_script::probe::Row],
    depth: u8,
) -> Result<std::vec::Vec<u8>, SelfCompileError> {
    // Ensure the build script's own wasm64 module exists first (`graph` here is already `wasm_graph`).
    let _ = ensure_build_script_unit(cx, store, graph, Some(graph), lock, checkout, members, producers, heap, dep_probes, bs_id, None, depth + 1)?;
    let frame = Frame::with_reserve(128 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::Failed(std::string::String::from("failed to reserve dep build-script frame")))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let unit = &graph.units[bs_id.index()];

    let (tree, root) = if let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == unit.package)
    {
        let sr = ScriptRoot::member(dir)
            .map_err(|e| std::format!("member root for {}: {e}", unit.name.as_str()))?;
        (dir_tree(checkout), sr)
    } else {
        let pack_dir = PackDir { folder: store.join("sources"), frame: &frame };
        let mut sources = StoreSources::new(
            lock,
            pack_dir,
            PackView::open_source_put,
            alloc,
        )
        .map_err(|e| std::format!("opening fetched sources for dep build script: {e}"))?;
        let (view, dir) = sources
            .files(unit.package)
            .map_err(|e| std::format!("fetched files for {}: {e}", unit.name.as_str()))?;
        let git = match &lock.packages[unit.package.index()].source {
            // A git package is never taken for a registry crate (rule 3): a commit that is not
            // 40 hex digits is refused by name, as scripts.rs `files_of` refuses it.
            LockSource::Git { commit, .. } => Some(blaze_build_script::git::Oid::parse_hex(commit.as_bytes()).ok_or_else(|| {
                std::format!("{}: the lock's commit `{commit}` is not 40 hex digits", unit.name.as_str())
            })?),
            _ => None,
        };
        // The one mount plan of a fetched package (D230, script_sandbox.rs `fetched_tree`).
        fetched_tree(&view, dir.as_str(), git, &[], &frame)
            .map_err(|e| std::format!("the fetched tree of {}: {e}", unit.name.as_str()))?
    };

    let rt = ScriptRuntime::new(store).map_err(|e| std::format!("ScriptRuntime init: {e}"))?;
    let shipped = tc_names.iter().map(|s| s.as_str());
    let rows = blaze_world::script_setting::pinned_table(WASM64_TARGET, shipped, alloc);
    let mut table: std::vec::Vec<blaze_build_script::probe::Row> = rows.as_slice().to_vec();
    table.extend_from_slice(tc_feature_rows);
    table.sort_unstable_by_key(|r| r.key);
    let files_digest = member_script_files_digest(
        checkout,
        members,
        unit.package,
        unit.root.as_str(),
        unit.name.as_str(),
        alloc,
    )?;
    let deps_digest = deps_digest_of(graph, Some(graph), lock, bs_id, checkout, members)?;
    let deps_digest = if let Some(shared) = dep_probes.shared {
        let has_dep_scripts = unit_has_dep_build_scripts(graph, Some(graph), bs_id, false, shared.shared()).map_err(|e| {
            SelfCompileError::Failed(
                bstd::mem::format_in!(&frame, "dep build-script wasm64 dep lookup of {}: {e}", unit.name.as_str())
                    .as_str()
                    .into(),
            )
        })?;
        if has_dep_scripts {
            let probes_hex = shared.dep_probe_identity_hex(cx).map_err(|e| {
                SelfCompileError::Failed(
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
    let (c_probes, spawn_setting) = match dep_probes.shared {
        Some(shared) => {
            let cp = shared.c_probes(cx).map_err(|e| {
                SelfCompileError::Failed(
                    bstd::mem::format_in!(&frame, "dep build-script C probes for {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            let sp = shared.spawn_setting(cx).map_err(|e| {
                SelfCompileError::Failed(
                    bstd::mem::format_in!(&frame, "dep build-script spawn pins for {}: {e}", unit.name.as_str())
                        .as_str()
                        .into(),
                )
            })?;
            (cp, dep_script_spawn_setting(Some(sp)))
        }
        None => (None, SpawnSetting::off()),
    };
    let setting = Setting {
        store,
        target: WASM64_TARGET,
        host: crate::graph::TRIPLE,
        table: Arc::new(table),
        probes: None,
        c_probes: c_probes.map(|cp| cp.with_cx(cx)),
        c_mode: CMode::Deferred,
        mode: Mode::Check,
        native: None,
        spawn_setting: Arc::new(spawn_setting),
        files_digest: files_digest.as_deref(),
        deps_digest: deps_digest.as_deref(),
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
    let prepared = script_unit::prepare_viewing_on(
        &rt,
        &setting,
        graph,
        bs_id,
        Some(side_cfg.as_slice()),
        tree,
        root,
        &[],
        blaze_proc_macro::script_sandbox::dep_mount::DepViews::none(),
        alloc,
    )
    .map_err(|e| std::format!("prepare dep build script {}: {e}", unit.name.as_str()))?;
    let ran = rt
        .run(&prepared.loaded, prepared.script, &prepared.env, alloc)
        .map_err(|e| std::format!("run dep build script {}: {e}", unit.name.as_str()))?;
    if let (Some(shared), Some(expected)) = (dep_probes.shared, dep_probes.expected_probes) {
        revalidate_dep_probes(cx, shared, expected, unit.name.as_str(), heap.alloc())?;
    }
    let mut encoded: AVec<'_, u8> = OwnVec::new_in(alloc);
    ran.outputs.encode(&mut encoded);
    Ok(encoded.as_slice().to_vec())
}

/// Maximum passes for checkout `Layout` and `wasm64-blaze-wasip1` `Resolution` loops (Rule 18).
const WASM64_LAYOUT_PASSES: u32 = 64;
const WASM64_RESOLVE_PASSES: u32 = 256;

/// Lays out a checkout workspace or package directory on disk using `blaze_manifest::layout::Layout`
/// so workspace inheritance (`*.workspace = true`), `[patch.*]`, `autolib`, and `build.rs`
/// discovery match `units.rs` exactly.
fn layout_checkout_dir<'a>(
    checkout_root: &Path,
    start: &str,
    bump: Bump<'a>,
) -> Result<blaze_manifest::layout::Units<'a>, blaze_own::AString<'a>> {
    use blaze_manifest::layout::{Entry, Layout, Need, Pass};
    let alloc = bump.alloc();
    let fail = |msg: core::fmt::Arguments<'_>| {
        let mut s = blaze_own::String::new_in(alloc);
        let _ = s.write_fmt(msg);
        s
    };
    let mut layout = Layout::new(start, alloc)
        .map_err(|e| fail(format_args!("checkout layout start {start}: {e}")))?
        .with_path_packages();
    for _ in 0..WASM64_LAYOUT_PASSES {
        let needs = match layout
            .pass()
            .map_err(|e| fail(format_args!("checkout layout {start}: {e}")))?
        {
            Pass::Done(units) => return Ok(units),
            Pass::Need(needs) => needs,
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let full = checkout_root.join(path.as_str());
                    match std::fs::read(&full) {
                        Ok(bytes) => {
                            let text = core::str::from_utf8(&bytes).map_err(|_| {
                                fail(format_args!("checkout manifest {} is not UTF-8", path.as_str()))
                            })?;
                            let held = bump.alloc_str(text);
                            layout
                                .manifest(path, Some(held))
                                .map_err(|e| fail(format_args!("manifest {}: {e}", path.as_str())))?;
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            layout
                                .manifest(path, None)
                                .map_err(|e| fail(format_args!("manifest {}: {e}", path.as_str())))?;
                        }
                        Err(e) => {
                            return Err(fail(format_args!("read checkout manifest {}: {e}", path.as_str())));
                        }
                    }
                }
                Need::Listing(dir) => {
                    let full = if dir.is_empty() {
                        checkout_root.to_path_buf()
                    } else {
                        checkout_root.join(dir.as_str())
                    };
                    match std::fs::read_dir(&full) {
                        Ok(iter) => {
                            let mut entries: AVec<'a, Entry<'a>> = OwnVec::new_in(alloc);
                            for item in iter {
                                let entry = item.map_err(|e| {
                                    fail(format_args!("list checkout dir {}: {e}", dir.as_str()))
                                })?;
                                let name_os = entry.file_name();
                                let Some(name_str) = name_os.to_str() else { continue };
                                let is_dir = entry.file_type().is_ok_and(|t| t.is_dir());
                                entries.push(Entry { name: bump.alloc_str(name_str), is_dir });
                            }
                            entries.sort_unstable_by(|a, b| a.name.cmp(b.name));
                            layout.listing(dir, Some(entries.as_slice()));
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            layout.listing(dir, None);
                        }
                        Err(e) => {
                            return Err(fail(format_args!("list checkout dir {}: {e}", dir.as_str())));
                        }
                    }
                }
            }
        }
    }
    Err(fail(format_args!("checkout layout {start} exceeded {WASM64_LAYOUT_PASSES} passes")))
}

/// Converts a laid-out checkout member/path package into `blaze_unit_graph::Package`, stripping
/// the implicit blaze-edition `bstd`/`blaze-std` line just like `crate::graph::Members::of`.
fn checkout_package_from_member<'a>(
    member: &blaze_manifest::layout::Member<'_>,
    alloc: Alloc<'a>,
) -> Package<'a> {
    let mut package = Package::from_member(member, alloc);
    let blaze = member.edition.blaze.is_some();
    package
        .deps
        .retain(|dep| !crate::graph::toolchain_line(blaze, dep.key.as_str(), dep.package.as_str()));
    package
}

/// Locates the matching `BuildScript` or `ProcMacro` unit in `wasm_graph` corresponding to
/// `root_unit` in `host_graph`, preserving distinct `HostFeatureSide` namespaces and requiring
/// every host-resolved feature to be present in `wasm_graph`.
///
/// Target-gated WASI dependencies (e.g., `rustix` enabling `libc?/extra_traits` on
/// `wasm64-blaze-wasip1` when `libc` is inactive on Linux) can unify strictly more features onto
/// the same `(package, kind, HostFeatureSide)` unit in `wasm_graph`. Prefers a unique exact
/// feature match, else accepts a unique feature superset on the exact same `HostFeatureSide`, and
/// fails closed when missing or ambiguous.
fn locate_root_in_wasm_graph(
    host_graph: &UnitGraph<'_>,
    wasm_graph: &UnitGraph<'_>,
    root_unit: UnitId,
    mode: CompileMode,
    alloc: Alloc<'_>,
) -> Result<UnitId, SelfCompileError> {
    let fail = |msg: core::fmt::Arguments<'_>| {
        let mut s = blaze_own::String::new_in(alloc);
        let _ = s.write_fmt(msg);
        SelfCompileError::Failed(s.as_str().into())
    };
    let Some(root) = host_graph.units.get(root_unit.index()) else {
        return Err(fail(format_args!("host unit graph missing root unit {}", root_unit.0)));
    };
    let want_kind = match mode {
        CompileMode::BuildScript => UnitKind::BuildScript,
        CompileMode::ProcMacro => UnitKind::ProcMacro,
    };
    let want_side = host_graph.host_unit_side(root_unit);
    let mut want_root_feats: AVec<'_, &str> = OwnVec::with_capacity_in(root.features.len(), alloc);
    for f in root.features.iter() {
        want_root_feats.push(f.as_str());
    }
    want_root_feats.sort_unstable();
    want_root_feats.dedup();
    let mut exact_idx: Option<usize> = None;
    let mut exact_count: usize = 0;
    let mut superset_idx: Option<usize> = None;
    let mut superset_count: usize = 0;
    for (i, u) in wasm_graph.units.iter().enumerate() {
        let Ok(uid) = u32::try_from(i) else { continue };
        if u.package != root.package
            || u.kind != want_kind
            || wasm_graph.host_unit_side(UnitId(uid)) != want_side
        {
            continue;
        }
        match blaze_proc_macro::module::classify_unit_features(u, want_root_feats.as_slice(), alloc) {
            blaze_proc_macro::module::FeatureMatch::Missing => {}
            blaze_proc_macro::module::FeatureMatch::Exact => {
                exact_idx.get_or_insert(i);
                exact_count += 1;
            }
            blaze_proc_macro::module::FeatureMatch::Superset => {
                superset_idx.get_or_insert(i);
                superset_count += 1;
            }
        }
    }
    let root_idx = if exact_count == 1 {
        exact_idx
    } else if exact_count > 1 {
        return Err(fail(format_args!(
            "wasm64 resolution for {} {} produced {exact_count} ambiguous {:?} units matching side {:?} and features {:?}",
            root.name.as_str(),
            root.version.as_str(),
            want_kind,
            want_side,
            want_root_feats.as_slice()
        )));
    } else if superset_count == 1 {
        superset_idx
    } else if superset_count > 1 {
        return Err(fail(format_args!(
            "wasm64 resolution for {} {} produced {superset_count} ambiguous {:?} units matching side {:?} and containing features {:?}",
            root.name.as_str(),
            root.version.as_str(),
            want_kind,
            want_side,
            want_root_feats.as_slice()
        )));
    } else {
        None
    };
    let Some(root_idx) = root_idx else {
        return Err(fail(format_args!(
            "wasm64 resolution for {} {} produced no {:?} unit matching side {:?} and containing features {:?}",
            root.name.as_str(),
            root.version.as_str(),
            want_kind,
            want_side,
            want_root_feats.as_slice()
        )));
    };
    let root_u32 = u32::try_from(root_idx)
        .map_err(|_| fail(format_args!("wasm64 unit index overflow: {root_idx}")))?;
    Ok(UnitId(root_u32))
}

/// Resolves `root_unit` (a `BuildScript` or `ProcMacro` from the host `UnitGraph`) and its
/// transitive dependency closure strictly against `wasm64-blaze-wasip1`'s `TargetDesc`, so
/// `[target.'cfg(...)'.dependencies]` (including renamed deps like `libc_errno -> errno`, weak
/// feature activation like `libc?/std`, and newly-included deps with their own `build.rs` like
/// `libc`) match the actual `wasm64-blaze-wasip1` compilation target.
#[expect(clippy::too_many_arguments, reason = "resolves one build-script or proc-macro closure against wasm64-blaze-wasip1")]
fn resolve_wasm64_graph<'r>(
    store: &Path,
    host_graph: &UnitGraph<'_>,
    lock: &'r Lock<'r>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    root_unit: UnitId,
    mode: CompileMode,
    resolve_frame: &'r Frame,
    bump: Bump<'r>,
) -> Result<(UnitGraph<'r>, UnitId), SelfCompileError> {
    let alloc = bump.alloc();
    let fail = |msg: core::fmt::Arguments<'_>| {
        let mut s = blaze_own::String::new_in(alloc);
        let _ = s.write_fmt(msg);
        SelfCompileError::Failed(s.as_str().into())
    };
    let Some(root) = host_graph.units.get(root_unit.index()) else {
        return Err(fail(format_args!("host unit graph missing root unit {}", root_unit.0)));
    };

    // Open pinned `wasm64-blaze-wasip1` cfg atoms from `<store>/toolchain`.
    let tc_id = blaze_toolchain::PINNED;
    let shelf_path = store.join("toolchain");
    let mut shelf = DirShelf::new(shelf_path.to_string_lossy().into_owned());
    let manifest_file = blaze_toolchain::shelf::open_manifest(&mut shelf, tc_id)
        .map_err(|e| fail(format_args!("open toolchain manifest {tc_id}: {e}")))?;
    let manifest_bytes: &'r [u8] = bump.alloc_slice_copy(manifest_file.as_ref());
    let tc_view = ToolchainView::open(manifest_bytes, tc_id)
        .map_err(|e| fail(format_args!("invalid toolchain manifest {tc_id}: {e}")))?;
    let wasm_desc = blaze_toolchain::target_desc(&tc_view, WASM64_TARGET, alloc)
        .ok_or_else(|| fail(format_args!("toolchain {tc_id} has no cfg for {WASM64_TARGET}")))?;

    // Seed the wasm64 host resolution with ALL `BuildScript` and `ProcMacro` units from
    // `host_graph` (preserving each unit's `HostFeatureSide`, matching `UnitGraphSession` in
    // `unit_graph_task.rs`) so workspace-wide host feature unification across sibling build
    // scripts and proc macros is preserved without bleeding target-side features into host-side
    // build scripts.
    let mut roots: AVec<'r, HostUnitAsk<'r>> = OwnVec::new_in(alloc);
    for (idx, unit) in host_graph.units.iter().enumerate() {
        let kind = match unit.kind {
            UnitKind::BuildScript => HostUnitKind::BuildScript,
            UnitKind::ProcMacro => HostUnitKind::ProcMacro,
            _ => continue,
        };
        let Ok(uid) = u32::try_from(idx) else { continue };
        let side = host_graph.host_unit_side(UnitId(uid));
        let mut features: AVec<'r, GraphText<'r>> = OwnVec::with_capacity_in(unit.features.len(), alloc);
        for feat in unit.features.iter() {
            features.push(GraphText::from_str_in(feat.as_str(), alloc));
        }
        roots.push(HostUnitAsk { package: unit.package, kind, side, features });
    }
    let mut res = Resolution::for_host_units(lock, &wasm_desc, roots, host_graph.resolver, alloc);

    let pack_dir = PackDir { folder: store.join("sources"), frame: resolve_frame };
    let mut store_sources = StoreSources::new(lock, pack_dir, PackView::open_source_put, alloc)
        .map_err(|e| fail(format_args!("opening fetched sources store for wasm64 resolution: {e}")))?;
    let mut root_layout: Option<blaze_manifest::layout::Units<'r>> = None;

    for _ in 0..WASM64_RESOLVE_PASSES {
        match res.pass().map_err(|e| {
            fail(format_args!(
                "resolving {} {} for {WASM64_TARGET}: {e}",
                root.name.as_str(),
                root.version.as_str()
            ))
        })? {
            GraphPass::Done(wasm_graph) => {
                let wasm_root = locate_root_in_wasm_graph(host_graph, &wasm_graph, root_unit, mode, alloc)?;
                return Ok((wasm_graph, wasm_root));
            }
            GraphPass::Partial(partial) => {
                let mut missing = blaze_own::String::new_in(alloc);
                for (i, &id) in partial.missing().iter().enumerate() {
                    let p = lock.package(id);
                    if i > 0 {
                        missing.push_str(", ");
                    }
                    let _ = write!(missing, "{} {}", p.name.as_str(), p.version);
                }
                return Err(fail(format_args!(
                    "wasm64 resolution for {} {} reached unavailable packages: {}",
                    root.name.as_str(),
                    root.version.as_str(),
                    missing.as_str()
                )));
            }
            GraphPass::Need(needs) => {
                for &pkg_id in needs.iter() {
                    if let Some(&(_, dir, _)) = members.iter().find(|(id, _, _)| *id == pkg_id) {
                        let want_name = lock.package(pkg_id).name.as_str();
                        if root_layout.is_none() {
                            let laid = layout_checkout_dir(checkout.path(), "", bump)
                                .map_err(|e| SelfCompileError::Failed(e.as_str().into()))?;
                            root_layout = Some(laid);
                        }
                        let found = root_layout.as_ref().and_then(|units| {
                            units
                                .members
                                .iter()
                                .chain(units.path_packages.iter())
                                .find(|m| m.dir.as_str() == dir && m.name.as_str() == want_name)
                        });
                        let pkg = if let Some(member) = found {
                            checkout_package_from_member(member, alloc)
                        } else {
                            let direct = layout_checkout_dir(checkout.path(), dir, bump)
                                .map_err(|e| SelfCompileError::Failed(e.as_str().into()))?;
                            let Some(member) = direct
                                .members
                                .iter()
                                .chain(direct.path_packages.iter())
                                .find(|m| m.dir.as_str() == dir && m.name.as_str() == want_name)
                                .or_else(|| direct.members.iter().find(|m| m.name.as_str() == want_name))
                            else {
                                return Err(fail(format_args!(
                                    "checkout layout at {dir} has no package {want_name}"
                                )));
                            };
                            checkout_package_from_member(member, alloc)
                        };
                        res.package(pkg_id, Some(pkg)).map_err(|e| {
                            fail(format_args!("adding checkout package {want_name} for wasm64: {e}"))
                        })?;
                    } else {
                        let pkg = store_sources.package(pkg_id).map_err(|e| {
                            fail(format_args!(
                                "fetched sources missing for wasm64-target dependency of {} {}: {e}",
                                root.name.as_str(),
                                root.version.as_str()
                            ))
                        })?;
                        res.package(pkg_id, Some(pkg)).map_err(|e| {
                            let p = lock.package(pkg_id);
                            fail(format_args!(
                                "adding locked package {} {} for wasm64: {e}",
                                p.name.as_str(),
                                p.version
                            ))
                        })?;
                    }
                }
            }
        }
    }
    Err(fail(format_args!(
        "wasm64 resolution for {} {} exceeded {WASM64_RESOLVE_PASSES} passes",
        root.name.as_str(),
        root.version.as_str()
    )))
}

#[expect(
    clippy::too_many_arguments,
    reason = "whole-program wasm64 compilation over cx, store, graph, pre-resolved wasm_graph, lock, checkout, members, dep_probes, root unit, mode, and recursion depth"
)]
fn compile_unit_to_wasm64(
    cx: &bstd::cx::Cx,
    store: &Path,
    graph: &UnitGraph<'_>,
    pre_wasm_graph: Option<&UnitGraph<'_>>,
    lock: &Lock<'_>,
    checkout: &blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    root_unit: UnitId,
    mode: CompileMode,
    depth: u8,
) -> Result<CompiledWasm64, SelfCompileError> {
    // 0. Reuse the pre-resolved `wasm64-blaze-wasip1` host-unit graph from `graph_payload` when
    //    available (Rule 30: one resolution shared with `script_deps_digest` and `macros.rs`),
    //    or resolve on demand when invoked without one.
    let resolve_frame = Frame::with_reserve(64 << 20, Tag::Other)
        .map_err(|_| SelfCompileError::Failed("failed to reserve wasm64 resolve frame".into()))?;
    let resolve_erased = Erased::new(&resolve_frame);
    let resolve_alloc = resolve_erased.handle();
    let owned_wasm_graph: Option<UnitGraph<'_>>;
    let (wasm_graph, wasm_root_unit): (&UnitGraph<'_>, UnitId) = match pre_wasm_graph {
        Some(wg) => {
            let root_id = locate_root_in_wasm_graph(graph, wg, root_unit, mode, resolve_alloc)?;
            (wg, root_id)
        }
        None => {
            let (wg, root_id) = resolve_wasm64_graph(
                store,
                graph,
                lock,
                checkout,
                members,
                root_unit,
                mode,
                &resolve_frame,
                resolve_erased.bump(),
            )?;
            owned_wasm_graph = Some(wg);
            let Some(wg_ref) = owned_wasm_graph.as_ref() else {
                return Err(SelfCompileError::Failed("missing resolved wasm64 graph".into()));
            };
            (wg_ref, root_id)
        }
    };

    // Collect `wasm_root_unit` + transitive `wasm_graph` dependency closure in deterministic sorted
    // order (Rule 25: independent of workspace unit-index ordering) up front so any dependency
    // proc-macro runtime outlives `compile_unit_in`'s `Frame` (zero leaks).
    let mut unit_order: AVec<'_, UnitId> = OwnVec::new_in(resolve_alloc);
    let mut unit_to_pos: blaze_own::BTreeMap<UnitId, usize, Alloc<'_>> =
        blaze_own::BTreeMap::new_in(resolve_alloc);
    let mut stack: AVec<'_, UnitId> = OwnVec::new_in(resolve_alloc);
    stack.push(wasm_root_unit);
    while let Some(uid) = stack.pop() {
        if unit_to_pos.contains_key(&uid) {
            continue;
        }
        let pos = unit_order.len();
        unit_to_pos.insert(uid, pos);
        unit_order.push(uid);
        let Some(u) = wasm_graph.units.get(uid.index()) else {
            continue;
        };
        let mut child_deps: AVec<'_, (&str, &str, &str, &str, u8, UnitId)> =
            OwnVec::new_in(resolve_alloc);
        for dep in u.deps.iter() {
            let Some(du) = wasm_graph.units.get(dep.unit.index()) else {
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
        for (_, _, _, _, _, dep_unit) in child_deps.into_iter().rev() {
            stack.push(dep_unit);
        }
    }

    // Ensure any dependency proc-macro crates (e.g. `rustversion` used by `encoding_rs/build.rs`)
    // are compiled to `wasm64` and loaded into a per-compile `ProcMacros` runner.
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
        if uid == wasm_root_unit {
            continue;
        }
        if wasm_graph.units.get(uid.index()).is_some_and(|u| u.kind == UnitKind::ProcMacro) {
            let (pm_key, record, pkg, ver) = ensure_proc_macro_unit(
                cx,
                store,
                wasm_graph,
                lock,
                checkout,
                members,
                producers,
                heap,
                dep_probes,
                uid,
                depth + 1,
            )?;
            dep_pm_records.push((uid, pm_key, record, pkg, ver));
        }
    }
    let pm_rt = if dep_pm_records.is_empty() {
        None
    } else {
        Some(
            blaze_proc_macro::host::Runtime::new(heap)
                .map_err(|e| std::format!("creating wasm64 dep proc-macro runtime: {e}"))?,
        )
    };
    let pm_dir_store = pm_rt.as_ref().map(|_| {
        blaze_proc_macro::record::DirStore::new(&store.join(crate::proc_runner::EXPANSIONS))
    });
    let mut pm_hook = match (pm_rt.as_ref(), pm_dir_store.as_ref()) {
        (Some(rt), Some(ds)) => Some(blaze_proc_macro::hook::ProcMacros::new(
            blaze_proc_macro::hook::ProcMacrosOpts {
                runtime: rt,
                store: ds,
                limits: blaze_proc_macro::host::Limits::STANDARD,
                comptime_patch: blaze_proc_macro::hook::ComptimePatch::On,
            },
        )),
        _ => None,
    };
    let mut dep_pm_keys_by_unit: blaze_own::BTreeMap<UnitId, CrateItemKey, Alloc<'_>> =
        blaze_own::BTreeMap::new_in(resolve_alloc);
    if let Some(ref mut hook) = pm_hook {
        for (uid, pm_key, record, pkg, ver) in dep_pm_records {
            hook.add_crate(pm_key, &pkg, &ver, Ok(record));
            dep_pm_keys_by_unit.insert(uid, pm_key);
        }
    }

    let frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Other)
        .map_err(|_| SelfCompileError::Failed("failed to reserve wasm64 compile frame".into()))?;
    let infer_frame = Frame::with_reserve(COMPILE_FRAME_RESERVE, Tag::Infer)
        .map_err(|_| SelfCompileError::Failed("failed to reserve wasm64 infer frame".into()))?;
    let arena = Arena::new(Tag::Other);
    let erased = Erased::new(&frame);
    let bump = erased.bump();
    let result = compile_unit_in(
        cx,
        store,
        wasm_graph,
        lock,
        checkout,
        members,
        producers,
        heap,
        dep_probes,
        wasm_root_unit,
        unit_order.as_slice(),
        &unit_to_pos,
        pm_hook.as_ref(),
        &dep_pm_keys_by_unit,
        mode,
        depth,
        &frame,
        &infer_frame,
        &arena,
        bump,
    )?;
    if let Some(ref hook) = pm_hook {
        let _ = hook.keep_all();
    }
    Ok(result)
}

/// Whether any unit in `unit_order` needs the toolchain's `bstd` (`blaze-std`) crate on
/// `wasm64-blaze-wasip1`: either via a blaze-edition implicit `std` (`StdIs::Bstd(_)`, which
/// excludes `UnitKind::BuildScript | UnitKind::ProcMacro` per `blaze_unit_graph::implicit`), or
/// because a unit or a resolved dependency target unit has package name `"blaze-std"` (never by a
/// caller-chosen Cargo dependency rename alias `dep.name`).
fn unit_closure_needs_bstd(graph: &UnitGraph<'_>, unit_order: &[UnitId]) -> bool {
    unit_order.iter().any(|&uid| {
        let Some(u) = graph.units.get(uid.index()) else {
            return false;
        };
        matches!(implicit(u.edition, &u.kind).std, blaze_unit_graph::StdIs::Bstd(_))
            || u.name.as_str() == "blaze-std"
            || u.deps.iter().any(|dep| {
                graph
                    .units
                    .get(dep.unit.index())
                    .is_some_and(|du| du.name.as_str() == "blaze-std")
            })
    })
}

/// Marks the transitive `wasm64-blaze-wasip1` toolchain sysroot closure needed by a compile in
/// `keep_tc`. Always starts from `core`, `alloc`, `std`, and `proc_macro`; only seeds `bstd`
/// when `needs_bstd` is true so ordinary Rust build scripts and proc macros never pull in
/// `blaze-std` (80+ crates including `sonic-rs`) into `Records` or `wasm64-sysroot-v2`.
fn mark_wasm64_sysroot<'a>(
    all_tc: &[blaze_toolchain::UnitRow<'_>],
    sys: blaze_unit_graph::Sysroot,
    needs_bstd: bool,
    keep_tc: &mut [bool],
    alloc: Alloc<'a>,
) {
    // Harmless discards: a u32 id always fits a usize on blaze's 64-bit hosts, and an id past
    // the toolchain's rows is kept by nobody here and refused by name where a crate depends on
    // it (`compile_unit_in`: "depends on unkept toolchain unit").
    let mut tc_todo: AVec<'a, usize> = OwnVec::new_in(alloc);
    for id in [sys.core.0, sys.alloc.0, sys.std.0, sys.proc_macro.0] {
        if let Ok(idx) = usize::try_from(id) {
            tc_todo.push(idx);
        }
    }
    if needs_bstd
        && let Ok(idx) = usize::try_from(sys.bstd.0)
    {
        tc_todo.push(idx);
    }
    while let Some(u) = tc_todo.pop() {
        let Some(slot) = keep_tc.get_mut(u) else {
            continue;
        };
        if *slot {
            continue;
        }
        *slot = true;
        if let Some(row) = all_tc.get(u)
            && row.kind != TcUnitKind::ProcMacro
        {
            tc_todo.extend(row.deps().filter_map(|(_, d)| usize::try_from(d).ok()));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "whole-program wasm64 compilation over arena-backed frames"
)]
fn compile_unit_in<'a>(
    cx: &bstd::cx::Cx,
    store: &Path,
    graph: &'a UnitGraph<'a>,
    lock: &'a Lock<'a>,
    checkout: &'a blaze_proc_macro::script_sandbox::RealRoot,
    members: &[(LockId, &str, blaze_world::PathKind)],
    producers: &Producers,
    heap: &'static blaze_own::Heap,
    dep_probes: DepScriptProbes<'_>,
    root_unit: UnitId,
    unit_order: &[UnitId],
    unit_to_pos: &blaze_own::BTreeMap<UnitId, usize, Alloc<'_>>,
    pm_hook: Option<&'a blaze_proc_macro::hook::ProcMacros<'a>>,
    dep_pm_keys_by_unit: &blaze_own::BTreeMap<UnitId, CrateItemKey, Alloc<'_>>,
    mode: CompileMode,
    depth: u8,
    frame: &'a Frame,
    infer_frame: &'a Frame,
    arena: &'a Arena,
    bump: Bump<'a>,
) -> Result<CompiledWasm64, SelfCompileError> {
    let alloc = bump.alloc();

    // 1. Open pinned `wasm64-blaze-wasip1` toolchain from `<store>/toolchain`.
    let tc_id = blaze_toolchain::PINNED;
    let shelf_path = store.join("toolchain");
    let mut shelf = DirShelf::new(shelf_path.to_string_lossy().into_owned());
    let manifest_file = blaze_toolchain::shelf::open_manifest(&mut shelf, tc_id)
        .map_err(|e| std::format!("open toolchain manifest {tc_id}: {e}"))?;
    let manifest_bytes: &[u8] = bump.alloc_slice_copy(manifest_file.as_ref());
    let tc_view = ToolchainView::open(manifest_bytes, tc_id)
        .map_err(|e| std::format!("invalid toolchain manifest {tc_id}: {e}"))?;
    let sys = blaze_toolchain::sysroot(&tc_view, WASM64_TARGET, false)
        .ok_or_else(|| std::format!("pinned toolchain {tc_id} lacks target `{WASM64_TARGET}`"))?;
    let all_tc: std::vec::Vec<_> = tc_view
        .units(WASM64_TARGET)
        .ok_or_else(|| std::format!("toolchain {tc_id} has no units for `{WASM64_TARGET}`"))?
        .collect();

    let needs_bstd = unit_closure_needs_bstd(graph, unit_order);
    let mut keep_tc = std::vec![false; all_tc.len()];
    mark_wasm64_sysroot(&all_tc, sys, needs_bstd, &mut keep_tc, alloc);

    let mut tc_cfg_owned: std::vec::Vec<(std::string::String, Option<std::string::String>)> =
        blaze_toolchain::target_cfg(&tc_view, WASM64_TARGET)
            .ok_or_else(|| std::format!("toolchain {tc_id} has no cfg for `{WASM64_TARGET}`"))?
            .map(|(n, v)| (n.to_owned(), v.map(str::to_owned)))
            .collect();
    tc_cfg_owned.sort_unstable();
    tc_cfg_owned.dedup();

    let mut tc_at = std::vec![usize::MAX; all_tc.len()];
    let mut tc_units: std::vec::Vec<TcUnit<'_>> = std::vec::Vec::new();
    let mut tc_names: std::vec::Vec<std::string::String> = std::vec::Vec::new();
    for (u, row) in all_tc.iter().enumerate() {
        let is_pm = row.kind == TcUnitKind::ProcMacro;
        if !keep_tc[u] || !(is_pm || (row.kind == TcUnitKind::Lib && !row.for_host)) {
            continue;
        }
        let krate = tc_view.krate(row.krate);
        let ed = tc_edition(krate.edition)?;
        let shelf_file = blaze_toolchain::shelf::open_pack(&mut shelf, tc_id, &krate)
            .map_err(|e| std::format!("open toolchain pack `{}`: {e}", krate.name))?;
        let held_file: &'a blaze_ladder::crates::ShelfFile =
            blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(shelf_file, frame));
        let pack = PackView::open_verified(held_file.as_ref())
            .map_err(|_| std::format!("invalid toolchain pack `{}`", krate.name))?;
        let prefix = bump.alloc_str(&std::format!("/toolchain/{u}/"));
        let root_str = if krate.dir.is_empty() || row.root.starts_with(krate.dir) {
            std::format!("{prefix}{}", row.root)
        } else {
            std::format!("{prefix}{}/{}", krate.dir, row.root)
        };
        let root = bump.alloc_str(&root_str);
        let mut feats: OwnVec<&str, Bump<'_>> = OwnVec::new_in(bump);
        for f in row.features() {
            feats.push(bump.alloc_str(f));
        }
        let mut key_bytes: OwnVec<u8, Alloc<'_>> = OwnVec::new_in(alloc);
        key_bytes.extend_from_slice(&krate.pack);
        for f in row.features() {
            key_bytes.extend_from_slice(f.as_bytes());
            key_bytes.push(0);
        }
        fold_extra_cfgs_bytes(&mut key_bytes, WASM64_TARGET_EXTRA_CFGS);
        let key = CrateItemKey(ContentId::of("blaze wasm64 tc unit", key_bytes.as_slice()));
        tc_at[u] = tc_units.len();
        tc_names.push(krate.lib.to_owned());
        let raw_deps: &[(&str, usize)] = if is_pm {
            &[]
        } else {
            let mut rdeps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::new_in(bump);
            for (n, d) in row.deps() {
                rdeps.push((&*bump.alloc_str(n), usize::try_from(d).unwrap_or(usize::MAX)));
            }
            rdeps.into_bump_slice()
        };
        tc_units.push(TcUnit {
            name: bump.alloc_str(krate.lib),
            edition: ed,
            root,
            prefix,
            features: feats.into_bump_slice(),
            raw_deps,
            pack,
            key,
            role: krate.role,
            proc_macro: is_pm,
        });
    }

    // 2. Run build scripts for crates in `unit_order` on `wasm64-blaze-wasip1` (e.g., `proc-macro2`
    //    under `serde_derive`, `rustix` under `raft-proto`, or `rustversion`'s own `build.rs`) so
    //    their `rustc-cfg` atoms and `OUT_DIR` are joined into each CrateInput.
    let needs_dep_scripts = unit_order.iter().any(|&uid| {
        !(uid == root_unit && mode == CompileMode::BuildScript)
            && graph.units.get(uid.index()).and_then(|u| u.build_script).is_some()
    });
    let tc_feature_rows = if needs_dep_scripts {
        let mut cfg_refs: AVec<'_, (&str, Option<&str>)> = OwnVec::with_capacity_in(tc_cfg_owned.len(), alloc);
        for (n, v) in &tc_cfg_owned {
            cfg_refs.push((n.as_str(), v.as_deref()));
        }
        scan_wasm64_feature_rows(WASM64_TARGET, &tc_units, &tc_at, cfg_refs.as_slice(), arena, alloc)
            .map_err(|e| SelfCompileError::Failed(e.as_str().into()))?
    } else {
        OwnVec::new_in(alloc)
    };
    let mut dep_script_bytes: HashMap<UnitId, &[u8]> = HashMap::new();
    // Run dependency build scripts in reverse DFS order (leaves/dependencies before dependents)
    // so newly-included wasm64-target deps such as `libc/build.rs` execute cleanly before crates
    // that depend on them.
    for &uid in unit_order.iter().rev() {
        if uid == root_unit && mode == CompileMode::BuildScript {
            continue;
        }
        if let Some(bs_id) = graph.units.get(uid.index()).and_then(|u| u.build_script) {
            let encoded = run_dep_build_script(
                cx,
                store,
                graph,
                lock,
                checkout,
                members,
                producers,
                heap,
                dep_probes,
                bs_id,
                &tc_cfg_owned,
                &tc_names,
                tc_feature_rows.as_slice(),
                depth,
            )?;
            let slice: &[u8] = bump.alloc_slice_copy(&encoded);
            dep_script_bytes.insert(uid, slice);
        }
    }

    // 4. Open fetched package packs for non-member crates in `unit_order`.
    let pack_dir = PackDir { folder: store.join("sources"), frame };
    let mut store_sources =
        StoreSources::new(lock, pack_dir, PackView::open_source_put, alloc)
            .map_err(|e| std::format!("opening fetched sources store: {e}"))?;

    // Layout of `CrateInput`s:
    // - BuildScript mode: crate 0 = root_unit, crates 1..unit_order.len() = deps, then tc_units.
    // - ProcMacro mode: crate 0 = root_unit (so `BucketIndex` links crate 0 even with `proc_macro=true`!),
    //   crates 1..unit_order.len() = deps, crate `shim_idx = unit_order.len()` = WASM64_PROC_MACRO_SHIM,
    //   then tc_units. (The shim is outside the lang crates' link closure: it defines no C
    //   symbol std calls, and names its environment reader to `wasi_rt` at `_initialize`.)
    let unit_base: usize = 0;
    let shim_idx: Option<usize> = (mode == CompileMode::ProcMacro).then_some(unit_order.len());
    let tc_base: usize = unit_order.len() + usize::from(mode == CompileMode::ProcMacro);
    let total_crates = tc_base + tc_units.len();

    let mut crates: AVec<'_, CrateInput<'_>> = OwnVec::with_capacity_in(total_crates, alloc);
    let mut origins: AVec<'_, CrateOrigin<'_>> = OwnVec::with_capacity_in(total_crates, alloc);
    let mut envs: AVec<'_, Option<CrateEnv<'_>>> = OwnVec::with_capacity_in(total_crates, alloc);
    let mut editions: AVec<'_, Edition> = OwnVec::with_capacity_in(total_crates, alloc);
    let mut proc_keys: AVec<'_, (usize, CrateItemKey)> = OwnVec::new_in(alloc);

    // Base wasm64 cfg atoms slice (with `debug_assertions` matching dev profile).
    let mut base_cfg: AVec<'_, (&str, Option<&str>)> =
        OwnVec::with_capacity_in(tc_cfg_owned.len() + 2, alloc);
    for (n, v) in &tc_cfg_owned {
        base_cfg.push((&*bump.alloc_str(n), v.as_deref().map(|s| &*bump.alloc_str(s))));
    }
    base_cfg.push(("debug_assertions", None));

    let pm_tc_crate_idx = tc_units
        .iter()
        .position(|u| u.name == "proc_macro")
        .map(|i| tc_base + i);

    // UnitGraph crates (`root_unit` at index 0 and its transitive dependencies).
    for (pos, &uid) in unit_order.iter().enumerate() {
        let u = &graph.units[uid.index()];
        let krate_idx = unit_base + pos;
        let (origin, prefix_str, seen_root) =
            if let Some((_, dir, _)) = members.iter().find(|(id, _, _)| *id == u.package) {
                let pfx: &'a str = if dir.is_empty() {
                    bump.alloc_str("/checkout/")
                } else {
                    bump.alloc_str(&std::format!("/checkout/{dir}/"))
                };
                let seen = if dir.is_empty() {
                    SeenRoot::Member { dir: "" }
                } else {
                    SeenRoot::Member { dir: bump.alloc_str(dir) }
                };
                let pkg_dir = if dir.is_empty() {
                    checkout.path().to_path_buf()
                } else {
                    checkout.path().join(dir)
                };
                let member_dir: &'a str = bump.alloc_str(dir);
                let origin = CrateOrigin::Checkout { pkg_dir, prefix: pfx, workspace: checkout.path().to_path_buf(), dir: member_dir };
                (origin, pfx, seen)
            } else {
                let (view, dir) = store_sources.files(u.package).map_err(|e| {
                    std::format!("fetched sources missing for {} {}: {e}", u.name.as_str(), u.version.as_str())
                })?;
                let pfx: &'a str = bump.alloc_str(&std::format!("/pack/{krate_idx}/"));
                let dir_s: &'a str = bump.alloc_str(dir.as_str());
                (CrateOrigin::Pack { view, prefix: pfx, dir: dir_s }, pfx, SeenRoot::Package)
            };

        let root_path = bump.alloc_str(&std::format!("{prefix_str}{}", u.root.as_str()));
        let mut feats: OwnVec<&str, Bump<'_>> = OwnVec::with_capacity_in(u.features.len(), bump);
        for f in u.features.iter() {
            feats.push(&*bump.alloc_str(f.as_str()));
        }
        let feats_slice: &[&str] = feats.into_bump_slice();

        let script_ref: Option<OutputsRef<'_>> = match dep_script_bytes.get(&uid) {
            Some(bytes) => Some(OutputsRef::open(bytes).map_err(|why| SelfCompileError::ScriptOutputs { package: u.name.as_str().to_owned(), why: std::format!("{why:?}") })?),
            None => None,
        };

        let mut cfg: OwnVec<(&str, Option<&str>), Bump<'_>> =
            OwnVec::with_capacity_in(base_cfg.len() + feats_slice.len() + 8, bump);
        cfg.extend_from_slice(base_cfg.as_slice());
        for &f in feats_slice {
            cfg.push(("feature", Some(f)));
        }
        if let Some(ref outputs) = script_ref {
            for (k, v) in outputs.cfgs() {
                cfg.push((&*bump.alloc_str(k), v.map(|s| &*bump.alloc_str(s))));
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
        if let Some(pm_idx) = pm_tc_crate_idx
            && !deps.iter().any(|(n, _)| *n == "proc_macro")
        {
            deps.push(("proc_macro", pm_idx));
        }

        let unit_implicit = implicit(u.edition, &u.kind);

        // Workspace-independent deterministic crate key (Rule 25): never hashes host `UnitId(uid.0)`,
        // so compiling the same build script or proc-macro from any workspace emits byte-identical
        // `.wasm` output.
        let mut key_buf: OwnVec<u8, Alloc<'_>> = OwnVec::new_in(alloc);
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
        let mut sorted_feats: OwnVec<&str, Alloc<'_>> = OwnVec::with_capacity_in(feats_slice.len(), alloc);
        sorted_feats.extend_from_slice(feats_slice);
        sorted_feats.sort_unstable();
        sorted_feats.dedup();
        for f in sorted_feats {
            key_buf.push(0);
            key_buf.extend_from_slice(f.as_bytes());
        }
        fold_extra_cfgs_bytes(&mut key_buf, WASM64_TARGET_EXTRA_CFGS);
        let crate_key = CrateItemKey(ContentId::of("blaze wasm64 unit 2", key_buf.as_slice()));

        let env = CrateEnv::of(
            EnvFacts {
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
            },
            alloc,
        )
        .map_err(|why| SelfCompileError::CrateEnv { krate: u.crate_name.as_str().to_owned(), why: std::format!("{why}") })?;
        let env = Some(env);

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
        envs.push(env);
        editions.push(unit_edition);
        if let Some(&pm_key) = dep_pm_keys_by_unit.get(&uid) {
            proc_keys.push((krate_idx, pm_key));
        }
    }

    // Synthesized wasm64 proc-macro reactor shim (its `_initialize` names `host_getenv` as
    // `wasi_rt`'s environment reader: library/wasi_rt/src/rt/env.rs).
    if mode == CompileMode::ProcMacro {
        let shim_root = "/virtual/shim/src/lib.rs";
        let shim_key = CrateItemKey(ContentId::of(
            "blaze wasm64 pm shim",
            WASM64_PROC_MACRO_SHIM.as_bytes(),
        ));
        let mut shim_cfg: OwnVec<(&str, Option<&str>), Bump<'_>> =
            OwnVec::with_capacity_in(base_cfg.len(), bump);
        shim_cfg.extend_from_slice(base_cfg.as_slice());
        let mut shim_deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(1, bump);
        if let Some(pm_idx) = pm_tc_crate_idx {
            shim_deps.push(("proc_macro", pm_idx));
        }
        let ed24 = edition::PackageEdition::of_manifest("2024").expect("2024");
        crates.push(CrateInput {
            name: "blaze_wasm64_pm_shim",
            key: shim_key,
            edition: Edition::E2024,
            implicit: implicit(ed24, &UnitKind::Lib),
            root: shim_root,
            shown_from: "/virtual/shim/",
            features: &[],
            deps: shim_deps.into_bump_slice(),
            cfg: shim_cfg.into_bump_slice(),
            script: None,
        });
        origins.push(CrateOrigin::Virtual { root: shim_root, text: WASM64_PROC_MACRO_SHIM });
        envs.push(Some(toolchain_crate_env("blaze_wasm64_pm_shim", "/virtual/shim/", alloc)?));
        editions.push(Edition::E2024);
    }

    // Toolchain crates (`wasm64-blaze-wasip1`).
    let rust24 = edition::PackageEdition::of_manifest("2024").expect("2024");
    let tc_lib_implicit = implicit(rust24, &UnitKind::Lib);
    let tc_pm_implicit = implicit(rust24, &UnitKind::ProcMacro);
    for u in &tc_units {
        let mut cfg: OwnVec<(&str, Option<&str>), Bump<'_>> =
            OwnVec::with_capacity_in(tc_cfg_owned.len() + u.features.len(), bump);
        for (n, v) in &tc_cfg_owned {
            cfg.push((&*bump.alloc_str(n), v.as_deref().map(|s| &*bump.alloc_str(s))));
        }
        for &f in u.features {
            cfg.push(("feature", Some(f)));
        }
        cfg.sort_unstable();
        cfg.dedup();
        let mut deps: OwnVec<(&str, usize), Bump<'_>> = OwnVec::with_capacity_in(u.raw_deps.len(), bump);
        for &(name, raw_d) in u.raw_deps {
            let mapped = tc_at[raw_d];
            if mapped == usize::MAX {
                return Err(SelfCompileError::Failed(std::format!(
                    "toolchain crate `{}` depends on unkept toolchain unit {raw_d}",
                    u.name
                )));
            }
            deps.push((name, tc_base + mapped));
        }
        crates.push(CrateInput {
            name: u.name,
            key: u.key,
            edition: u.edition,
            implicit: if u.proc_macro { tc_pm_implicit } else { tc_lib_implicit },
            root: u.root,
            shown_from: u.prefix,
            features: u.features,
            deps: deps.into_bump_slice(),
            cfg: cfg.into_bump_slice(),
            script: None,
        });
        origins.push(CrateOrigin::Toolchain { view: u.pack, prefix: u.prefix });
        envs.push(Some(toolchain_crate_env(u.name, u.prefix, alloc)?));
        editions.push(u.edition);
    }

    // Harmless: a closure of more than u32::MAX crates cannot be held, so the conversion
    // cannot fail; `None` is only a role the toolchain has no unit for.
    let role_id = |r: Role| {
        tc_units
            .iter()
            .position(|u| u.role == r && !u.proc_macro)
            .and_then(|i| u32::try_from(tc_base + i).ok())
            .map(CrateId)
    };
    let sysroot = Sysroot {
        core: role_id(Role::Core),
        alloc: role_id(Role::Alloc),
        std: role_id(Role::Std),
        proc_macro: role_id(Role::ProcMacro),
        bstd: role_id(Role::Bstd),
    };

    // 5. Resolve all crates together with `blaze-scope`, reusing persisted disk records for
    //    `wasm64-blaze-wasip1` sysroot crates (`krate >= tc_base`) under
    //    `<store>/wasm64-sysroot-v2/<tc_id>-<producers_hash>/` (Rule 21 & Rule 51: content-addressed
    //    records on disk keyed by toolchain + producer/format identity, page cache only, zero
    //    in-memory cross-command cache).
    let sources: &'a Wasm64Sources<'a, 'a> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        Wasm64Sources {
            origins,
            envs,
            editions,
            proc_keys,
            procs: pm_hook,
            arena,
            unread: FirstUnread::new(),
            refused_call: RefCell::new(None),
        },
        frame,
    ));
    let par = CompilePar::new()?;
    let sysroot_dir = store
        .join("wasm64-sysroot-v2")
        .join(wasm64_sysroot_dir_name(tc_id, producers, alloc).as_str());
    let mut sysroot_kept = Wasm64SysrootKept::open(&sysroot_dir, tc_base, crates.as_slice(), bump).map_err(SelfCompileError::SysrootCache)?;
    let sysroot_guard = if sysroot_kept.has_missing() {
        // A poisoned lock guards nothing (the `()` it holds has no state a panic could have
        // torn): the single flight goes on.
        let guard = SYSROOT_INIT_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        sysroot_kept = Wasm64SysrootKept::open(&sysroot_dir, tc_base, crates.as_slice(), bump).map_err(SelfCompileError::SysrootCache)?;
        if sysroot_kept.has_missing() { Some(guard) } else { None }
    } else {
        None
    };
    let ready = Ready::serial(core::time::Duration::from_secs(120));
    let resolved = resolve_kept(crates.as_slice(), sysroot, sources, &par, &ready, &sysroot_kept, bump);
    // A file the table form met unread first: the resolve's own error (an absent file, say)
    // may be that read's `None`, so the unread file is the cause named.
    let root_name = graph.units[root_unit.index()].name.as_str();
    sources.unread.check(root_name)?;
    // A macro call whose caller's package could not be made: the expansion's own error says
    // only `Failed`, so this is the cause named.
    if let Some(why) = sources.refused_call.borrow_mut().take() {
        return Err(SelfCompileError::Failed(std::format!("`{root_name}`: a proc-macro call's package was refused: {why}")));
    }
    let (solved, _) = resolved.map_err(|(at, e)| {
        let name = crates.get(at).map_or("<unknown>", |c| c.name);
        classify_scope_resolve_error(name, &e)
    })?;
    // Release `call_frame` and `solve_frame` before record encoding and wasm64 codegen.
    drop(par);

    // Extract proc-macro exports in exact `_DECLS` order (including macro-generated
    // `#[proc_macro*]` items such as `derive_more-impl`'s `create_derive!`) if in ProcMacro mode.
    let mut exported_macros: std::vec::Vec<Exported> = std::vec::Vec::new();
    if mode == CompileMode::ProcMacro
        && let Some(Solved::Solved(pm_scope)) = solved.first()
    {
        for (idx, entry) in pm_scope.names.proc_exports.iter().enumerate() {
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

    // 6. Collect names & items records into `bump`, atomically persist newly-solved sysroot
    //    records, and construct `blaze-ladder` `Records`.
    let fresh_sysroot = sysroot_kept.take_fresh();
    let mut kept = KeptRecords {
        names: OwnVec::with_capacity_in(crates.len(), alloc),
        items: OwnVec::with_capacity_in(crates.len(), alloc),
        files: OwnVec::with_capacity_in(crates.len(), alloc),
        tc_packs: OwnVec::with_capacity_in(crates.len(), alloc),
        arena,
        expansions: OwnVec::with_capacity_in(crates.len(), alloc),
        origins: OwnVec::with_capacity_in(crates.len(), alloc),
        unread: FirstUnread::new(),
    };
    for (krate, entry) in solved.iter().enumerate() {
        let tc_pack = (krate >= tc_base).then(|| tc_units[krate - tc_base].pack);
        kept.tc_packs.push(tc_pack);
        match entry {
            Solved::Solved(scope) => {
                let c = scope.names;
                if let Some(fresh) = fresh_sysroot.get(&krate) {
                    kept.names.push(aligned(&fresh.names, bump));
                    kept.items.push(aligned(&fresh.items, bump));
                } else {
                    let nr = names_record::encode(blaze_own::Arena::of(bump), c)
                        .map_err(|e| std::format!("names_record encode for `{}`: {e:?}", c.name))?;
                    kept.names.push(aligned(&nr, bump));
                    let ir = items_record::encode(c, alloc)
                        .map_err(|e| std::format!("items_record encode for `{}`: {e:?}", c.name))?;
                    kept.items.push(aligned(&ir, bump));
                }
                let mut f_map = blaze_own::BTreeMap::new_in(alloc);
                for f in c.files.iter() {
                    f_map.insert(&*bump.alloc_str(f.package.as_str()), f.text);
                }
                kept.files.push(f_map);
                let mut e_map = blaze_own::BTreeMap::new_in(alloc);
                let mut o_map = blaze_own::BTreeMap::new_in(alloc);
                for (call, e) in c.expansions.iter() {
                    if let Some(m) = e.made.as_ref() {
                        e_map.insert(*call, m.text);
                        // `Err`: the expansion has no origins (blaze-scope resolve.rs
                        // `ExpansionText::origins`; its finding says why where it is filed).
                        // Kept as no bytes, which `KeptRecords::expansion` serves as `None`
                        // (not served, filed by name), never as an empty column.
                        let bytes: &'a [u8] = match &m.origins {
                            Ok(b) => bump.alloc_slice_copy(b),
                            Err(_) => &[],
                        };
                        o_map.insert(*call, bytes);
                    }
                }
                if krate >= tc_base
                    && let Some(fresh) = fresh_sysroot.get(&krate)
                {
                    let exp_bytes = encode_expansions_table(&e_map, &o_map);
                    let key_hex_buf = blaze_hex::encode_array::<32, 64>(&crates[krate].key.0.0);
                    publish_sysroot_crate(&sysroot_dir, hex_str(&key_hex_buf), fresh, &exp_bytes).map_err(SelfCompileError::SysrootCache)?;
                }
                kept.expansions.push(e_map);
                kept.origins.push(o_map);
            }
            Solved::Found { .. } => {
                let cached = sysroot_kept.loaded_at(krate).ok_or_else(|| {
                    let name = crates.get(krate).map_or("<unknown>", |c| c.name);
                    SelfCompileError::StoreError(std::format!(
                        "cached sysroot crate `{name}` missing loaded records"
                    ))
                })?;
                kept.names.push(cached.names);
                kept.items.push(cached.items);
                // Toolchain files are served directly from `tc_packs[krate]` (zero extra copy).
                kept.files.push(blaze_own::BTreeMap::new_in(alloc));
                let mut e_map = blaze_own::BTreeMap::new_in(alloc);
                let mut o_map = blaze_own::BTreeMap::new_in(alloc);
                decode_expansions_table(cached.expansions, &mut e_map, &mut o_map).map_err(|why| {
                    SelfCompileError::SysrootCache(SysrootCacheError { path: cached.dir.join("expansions.bin"), why: SysrootCacheWhy::Expansions(why) })
                })?;
                kept.expansions.push(e_map);
                kept.origins.push(o_map);
            }
        }
    }
    drop(sysroot_guard);

    let keys: &'a [CrateItemKey] = {
        let mut v: OwnVec<CrateItemKey, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
        v.extend(crates.iter().map(|c| c.key));
        v.into_bump_slice()
    };
    let crate_names: &'a [&'a str] = {
        let mut v: OwnVec<&'a str, Bump<'a>> = OwnVec::with_capacity_in(crates.len(), bump);
        v.extend(crates.iter().map(|c| c.name));
        v.into_bump_slice()
    };
    let pos_of = |name: &str| crate_names.iter().position(|&n| n == name);
    let lang_crates: &'a [usize] = {
        let mut v: OwnVec<usize, Bump<'a>> = OwnVec::new_in(bump);
        for idx in [
            Some(0),
            pos_of("core"),
            pos_of("alloc"),
            pos_of("std"),
            pos_of("proc_macro"),
            pos_of("panic_abort"),
            pos_of("bstd"),
            pos_of("blaze_std"),
        ]
        .into_iter()
        .flatten()
        {
            if !v.as_slice().contains(&idx) {
                v.push(idx);
            }
        }
        v.into_bump_slice()
    };

    let load: &'a KeptRecords<'a> =
        blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(kept, frame));
    let log: &'a Log<'a> =
        blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Log::new(crate_names, alloc), frame));
    let records: &'a Records<'a> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        Records::new(keys, load, log, infer_frame, alloc),
        frame,
    ));
    let module_name = graph.units[root_unit.index()].name.as_str();
    let pm_crate_key = crates.first().map(|c| c.key);
    let body_sources: &'a Sourced<'a, Wasm64Sources<'a, 'a>> =
        blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(Sourced(sources), frame));
    let wasm = emit_wasm64_from_records(
        records,
        infer_frame,
        lang_crates,
        body_sources,
        tc_id,
        producers,
        mode,
        shim_idx,
        module_name,
        pm_crate_key,
        alloc,
        heap.alloc(),
    )
    .map_err(|err| {
        // A file or origins the table seams met unread is the cause named first (the emit's
        // own error may be that read's `None`).
        if let Err(unread) = sources.unread.check(module_name).and_then(|()| load.unread.check(module_name)) {
            return unread;
        }
        if let Some(Solved::Solved(scope)) = solved.first()
            && !scope.names.notes.is_empty()
        {
            let mut note_str = std::string::String::new();
            for n in scope.names.notes.iter().take(6) {
                let _ = write!(note_str, "; scope note: {n:?}");
            }
            return match err {
                SelfCompileError::Failed(msg) => SelfCompileError::Failed(std::format!("{msg}{note_str}")),
                other => other,
            };
        }
        err
    })?;
    sources.unread.check(module_name)?;
    load.unread.check(module_name)?;
    Ok(CompiledWasm64 { wasm, macros: exported_macros })
}

#[expect(clippy::too_many_arguments, reason = "ties NamesRecords<'n> lifetime cleanly to &records")]
fn emit_wasm64_from_records<'n>(
    records: &'n Records<'n>,
    infer_frame: &'n Frame,
    lang_crates: &'n [usize],
    body_sources: &'n dyn BodySources,
    tc_id: ToolchainId,
    producers: &Producers,
    mode: CompileMode,
    shim_idx: Option<usize>,
    module_name: &str,
    pm_crate_key: Option<CrateItemKey>,
    alloc: Alloc<'n>,
    heap_alloc: Alloc<'static>,
) -> Result<std::vec::Vec<u8>, SelfCompileError> {
    let nr = NamesRecords { records, frame: infer_frame, lang_crates, body_sources: Some(body_sources) };
    let builder = wasm64_builder(tc_id, producers);

    // 7. Single-pass LIR -> Wasm64 compilation! Use `heap_alloc` for the growing worklist,
    //    `Vec<OwnedFunc>`, and emitted wasm buffer so reallocations free old backing storage
    //    instead of accumulating inside the bump-only scratch frame.
    let mut wasm_out: AVec<'static, u8> = OwnVec::new_in(heap_alloc);
    match mode {
        CompileMode::BuildScript => {
            let roots = run_roots(nr.records, nr.lang_crates, builder.settings.panic, &[], nr.frame, heap_alloc, alloc)
                .map_err(|e| std::format!("build-script run_roots failed: {e}"))?;
            let maker_entry = match roots.shim() {
                Some(shim) => Some(shim.main.tabled),
                None => (!roots.is_empty()).then(|| roots.root(0).tabled),
            };
            let mut maker = Maker::<SelfCompileGrant, SecondCheck>::of_roots(
                nr,
                maker_entry,
                &roots,
                SecondCheck,
                &builder,
                Some(crate::run_parent::command_make_watch()),
                heap_alloc,
            );
            let opts = Wasm64BuildOpts {
                module_name,
                start_symbol: Some(roots.entry),
                exports: &[],
                export_globals: &[],
                include_blaze_host_v1: false,
                opts: Wasm64Opts::USER_PROGRAM,
            };
            compile_roots_to_wasm64(
                &roots,
                |_| Some(SelfCompileGrant),
                &mut maker,
                &opts,
                default_wasm64_import,
                &mut wasm_out,
                heap_alloc,
            )
            .map_err(|e| map_wasm64_build_error(module_name, CompileMode::BuildScript, e))?;
        }
        CompileMode::ProcMacro => {
            let shim_crate = shim_idx
                .ok_or_else(|| std::string::String::from("missing proc-macro shim crate index"))?;
            let find_fn = |name: &str| -> Result<(LibKey, ItemKey), std::string::String> {
                let mut found = None;
                records.each_item(shim_crate, &mut |key, _| {
                    if found.is_none()
                        && records.kind_of_item(key) == Some(ItemKind::Function)
                        && records.name_of(key) == Some(name)
                    {
                        found = Some((key, checker_of(key)));
                    }
                });
                found.ok_or_else(|| std::format!("proc-macro shim missing fn `{name}`"))
            };
            let (_, init_item) = find_fn("_initialize")?;
            let (_, alloc_item) = find_fn("blaze_proc_macro_alloc")?;
            let (expand_lib, expand_item) = find_fn("blaze_proc_macro_expand")?;
            // The environment: `_initialize` names the shim's `host_getenv` as `wasi_rt`'s
            // reader (`__blaze_reactor_environment`), and std's `libc::getenv` is bound by the
            // front end to `wasi_rt`'s `getenv`, the one strong definition in the link closure
            // of the lang crates (blaze-ladder front2/export_shim.rs `bound_in`; the shim crate
            // is outside that closure). A shim `getenv` exported and rooted here (form 11) was
            // compiled and never called: std's call was already a direct call to `wasi_rt`'s.
            let pm_key = pm_crate_key.ok_or_else(|| std::string::String::from("missing proc-macro crate key"))?;
            let decls_lib_key = proc_macro_decls_key(pm_key);
            let decls_item = checker_of(decls_lib_key);

            let init_sym = fn_symbol_of_item(init_item, alloc)
                .map_err(|e| std::format!("symbol for _initialize: {e}"))?;
            let alloc_sym = fn_symbol_of_item(alloc_item, alloc)
                .map_err(|e| std::format!("symbol for blaze_proc_macro_alloc: {e}"))?;
            let expand_sym = fn_symbol_of_item(expand_item, alloc)
                .map_err(|e| std::format!("symbol for blaze_proc_macro_expand: {e}"))?;
            let decls_sym = static_symbol(decls_item);

            let mut maker = Maker::<SelfCompileGrant, SecondCheck>::of_start(
                nr,
                Some(expand_item),
                MakerStart::Direct(expand_lib),
                SecondCheck,
                &builder,
                Some(crate::run_parent::command_make_watch()),
                heap_alloc,
            );
            // The shim crate as an export-override crate. Since af306fc38c the shim defines no
            // `getenv` (see the environment note above), so its precedence wins no symbol any
            // declaration names (its strong exports are `_initialize`,
            // `blaze_proc_macro_alloc`, `blaze_proc_macro_expand`); what this call still does is
            // add the shim to `export_roots` (blaze-ladder front2/program/lazy/mod.rs), so the
            // shim's link closure (the macro crate and its dependencies) is searched when a
            // declaration is bound, beside the lang crates' closure.
            maker.set_export_override_crates(&[shim_crate]);
            let exports = [
                (init_sym, "_initialize"),
                (alloc_sym, "blaze_proc_macro_alloc"),
                (expand_sym, "blaze_proc_macro_expand"),
            ];
            let export_globals = [(PROC_MACRO_DECLS_GLOBAL, decls_sym)];
            let opts = Wasm64BuildOpts {
                module_name,
                start_symbol: None,
                exports: &exports,
                export_globals: &export_globals,
                include_blaze_host_v1: false,
                opts: Wasm64Opts::USER_PROGRAM,
            };
            compile_items_to_wasm64(
                &[init_item, alloc_item, expand_item],
                &[decls_item],
                |_| Some(SelfCompileGrant),
                &mut maker,
                &opts,
                default_wasm64_import,
                &mut wasm_out,
                heap_alloc,
            )
            .map_err(|e| map_wasm64_build_error(module_name, CompileMode::ProcMacro, e))?;
        }
    }

    // Verify the emitted wasm64 module before publishing.
    check_wasm64(wasm_out.as_slice())
        .map_err(|e| std::format!("emitted wasm64 failed validation: {e}"))?;
    // A proc-macro module that never names the host's reader answers no environment read:
    // `wasi_rt`'s `getenv` stops by name. The import is emitted only when `_initialize`'s
    // registration of `host_getenv` was linked (a function reached from a root); it does NOT
    // prove std's `getenv` asks it (form 11's module imported `env_var` through an export
    // nothing called): the behavioural proof is
    // `derive_reading_cargo_pkg_name_sees_each_callers_own_name`.
    if mode == CompileMode::ProcMacro {
        let reaches_host = imports_func(wasm_out.as_slice(), "blaze_proc_macro_64", "env_var")
            .map_err(|e| std::format!("emitted wasm64 import section of `{module_name}`: {e}"))?;
        if !reaches_host {
            return Err(SelfCompileError::Failed(std::format!(
                "proc-macro module `{module_name}`: it imports no `blaze_proc_macro_64.env_var`, so `_initialize` names no environment reader (`__blaze_reactor_environment`) and every `std::env::var` would stop"
            )));
        }
    }

    Ok(wasm_out.as_slice().to_vec())
}

#[derive(Debug)]
enum PublishModuleOp {
    CreateDir(std::path::PathBuf),
    WriteFile(&'static str),
    Publish(std::path::PathBuf),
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
            PublishModuleOp::Publish(path) => write!(f, "publish {}: {}", path.display(), self.source),
        }
    }
}

fn ensure_module_dir(path: std::path::PathBuf) -> Result<std::path::PathBuf, PublishModuleError> {
    match std::fs::create_dir_all(&path) {
        Ok(()) => Ok(path),
        Err(source) => Err(PublishModuleError { op: PublishModuleOp::CreateDir(path), source }),
    }
}

fn publish_staged_module(
    store: &Path,
    subdir: &str,
    key: &str,
    files: &[(&'static str, &[u8])],
) -> Result<(), PublishModuleError> {
    let base = ensure_module_dir(store.join(subdir).join("modules"))?;
    let stage_root = ensure_module_dir(store.join(subdir).join(".stage"))?;
    let final_dir = base.join(key);
    if final_dir.join("wasm-sha256").is_file() {
        return Ok(());
    }
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage = stage_root.join(std::format!("{key}.{}.{seq}", std::process::id()));
    // The stage's name is this process's and this call's own (pid, sequence): nothing else
    // writes it, so a fresh folder is made and one there already is refused.
    let stage = match std::fs::create_dir(&stage) {
        Ok(()) => stage,
        Err(source) => return Err(PublishModuleError { op: PublishModuleOp::CreateDir(stage), source }),
    };
    for &(name, bytes) in files {
        std::fs::write(stage.join(name), bytes)
            .map_err(|source| PublishModuleError { op: PublishModuleOp::WriteFile(name), source })?;
    }
    if let Err(source) = std::fs::rename(&stage, &final_dir) {
        let published = final_dir.join("wasm-sha256").is_file();
        // Harmless discard: the stage is this call's own and named by no record; one left by
        // a failed removal is garbage no reader opens. The outcome is `published`.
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
    wasm: &[u8],
    wasm_sha256: &str,
) -> Result<(), PublishModuleError> {
    let digest_line = std::format!("{wasm_sha256}\n");
    publish_staged_module(
        store,
        "build-script",
        key,
        &[
            ("identity", identity.as_bytes()),
            ("module.wasm", wasm),
            ("wasm-sha256", digest_line.as_bytes()),
        ],
    )
}

fn publish_proc_macro_module(
    store: &Path,
    key: &str,
    identity: &str,
    wasm: &[u8],
    wasm_sha256: &str,
    macros: &[Exported],
    decls_global: &str,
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
    let digest_line = std::format!("{wasm_sha256}\n");
    let decls_line = std::format!("{decls_global}\n");
    publish_staged_module(
        store,
        "proc-macro",
        key,
        &[
            ("identity", identity.as_bytes()),
            ("module.wasm", wasm),
            ("wasm-sha256", digest_line.as_bytes()),
            ("macros", macros_text.as_bytes()),
            ("decls", decls_line.as_bytes()),
        ],
    )
}

struct CachedSysrootCrate<'a> {
    /// The entry's folder: what an error about its bytes names.
    dir: PathBuf,
    exports: &'a [u8],
    inner: &'a [u8],
    read: &'a [u8],
    names: &'a [u8],
    items: &'a [u8],
    expansions: &'a [u8],
}

#[derive(Default)]
struct FreshSysrootCrate {
    exports: std::vec::Vec<u8>,
    inner: std::vec::Vec<u8>,
    read: std::vec::Vec<u8>,
    names: std::vec::Vec<u8>,
    items: std::vec::Vec<u8>,
}

/// Persisted disk record store for resolved `wasm64-blaze-wasip1` sysroot crates
/// (`<store>/wasm64-sysroot-v2/<tc_id>-<producers_hash>/<crate_key_hex>/`). Follows Rule 21 &
/// Rule 51: content-addressed records written once via atomic staging-dir rename, read in place
/// via the kernel page cache, and verified by `resolve_kept`'s read-list check
/// (`blaze_scope::asked::check`).
struct Wasm64SysrootKept<'a> {
    tc_base: usize,
    loaded: std::vec::Vec<Option<CachedSysrootCrate<'a>>>,
    fresh: std::sync::Mutex<HashMap<usize, FreshSysrootCrate>>,
}

impl<'a> Wasm64SysrootKept<'a> {
    /// The cache's entry of each sysroot crate (`krate >= tc_base`): `None` (a miss) when its
    /// folder is not there; an error naming the path when the folder is there and a file of
    /// it cannot be read (entries are published whole by one rename, so a file missing from one
    /// is damage, never a miss), or its folder cannot be looked at. The records' own bytes are
    /// checked where they are read (`resolve_kept`'s read-list check, `decode_expansions_table`).
    fn open(sysroot_dir: &Path, tc_base: usize, crates: &[CrateInput<'_>], bump: Bump<'a>) -> Result<Self, SysrootCacheError> {
        let mut loaded = std::vec::Vec::with_capacity(crates.len());
        for (krate, input) in crates.iter().enumerate() {
            if krate < tc_base {
                loaded.push(None);
                continue;
            }
            loaded.push(Self::open_entry(sysroot_dir.join(hex_str(&blaze_hex::encode_array::<32, 64>(&input.key.0.0))), bump)?);
        }
        Ok(Self { tc_base, loaded, fresh: std::sync::Mutex::new(HashMap::new()) })
    }

    /// One entry, the folder `dir`: `Ok(None)` (a miss) when it is not there, its six records
    /// when it is, an error naming the path otherwise (a file of it missing included).
    fn open_entry(dir: PathBuf, bump: Bump<'a>) -> Result<Option<CachedSysrootCrate<'a>>, SysrootCacheError> {
        match std::fs::metadata(&dir) {
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(SysrootCacheError { path: dir, why: SysrootCacheWhy::Read(error) }),
        }
        let read_file = |name: &str| -> Result<std::vec::Vec<u8>, SysrootCacheError> {
            let path = dir.join(name);
            std::fs::read(&path).map_err(|error| SysrootCacheError { path, why: SysrootCacheWhy::Read(error) })
        };
        let exports = read_file("exports.bin")?;
        let inner = read_file("inner.bin")?;
        let read = read_file("read.bin")?;
        let names = read_file("names.bin")?;
        let items = read_file("items.bin")?;
        let expansions = read_file("expansions.bin")?;
        Ok(Some(CachedSysrootCrate {
            exports: aligned(&exports, bump),
            inner: aligned(&inner, bump),
            read: aligned(&read, bump),
            names: aligned(&names, bump),
            items: aligned(&items, bump),
            expansions: bump.alloc_slice_copy(&expansions),
            dir,
        }))
    }

    fn has_missing(&self) -> bool {
        self.loaded.iter().skip(self.tc_base).any(Option::is_none)
    }

    fn loaded_at(&self, krate: usize) -> Option<&CachedSysrootCrate<'a>> {
        self.loaded.get(krate)?.as_ref()
    }

    fn take_fresh(&self) -> HashMap<usize, FreshSysrootCrate> {
        let mut guard = self.fresh.lock().unwrap_or_else(|p| p.into_inner());
        core::mem::take(&mut *guard)
    }
}

impl Kept for Wasm64SysrootKept<'_> {
    fn find(&self, krate: usize) -> Option<(&[u8], &[u8], &[u8])> {
        let c = self.loaded.get(krate)?.as_ref()?;
        Some((c.exports, c.inner, c.read))
    }

    fn made(&self, krate: usize, record: &[u8], inner: &[u8], read: &[u8]) {
        if krate < self.tc_base {
            return;
        }
        let mut guard = self.fresh.lock().unwrap_or_else(|p| p.into_inner());
        let entry = guard.entry(krate).or_default();
        entry.exports = record.to_vec();
        entry.inner = inner.to_vec();
        entry.read = read.to_vec();
    }

    fn keeps_names(&self) -> bool {
        true
    }

    fn names(&self, krate: usize, names: &[u8]) {
        if krate < self.tc_base {
            return;
        }
        let mut guard = self.fresh.lock().unwrap_or_else(|p| p.into_inner());
        guard.entry(krate).or_default().names = names.to_vec();
    }

    fn keeps_items(&self) -> bool {
        true
    }

    fn items(&self, krate: usize, items: &[u8]) {
        if krate < self.tc_base {
            return;
        }
        let mut guard = self.fresh.lock().unwrap_or_else(|p| p.into_inner());
        guard.entry(krate).or_default().items = items.to_vec();
    }
}

fn classify_scope_resolve_error(
    krate: &str,
    err: &blaze_scope::crate_scope::CrateScopeError<'_>,
) -> SelfCompileError {
    let msg = std::format!("blaze-scope resolve failed on `{krate}`: {err:?}");
    if matches!(
        err,
        blaze_scope::crate_scope::CrateScopeError::OwnRecord {
            error: blaze_scope::crate_scope::RecordRead::NotThisRecord,
            ..
        } | blaze_scope::crate_scope::CrateScopeError::ReadList {
            error: blaze_scope::asked::ReadListError::NotThisRecord,
            ..
        }
    ) {
        SelfCompileError::StoreError(msg)
    } else {
        SelfCompileError::Failed(msg)
    }
}

/// The text of `blaze_hex::encode_array`'s digits. Harmless default: every byte is one of
/// blaze-hex's sixteen ASCII digits, so the UTF-8 check cannot fail and the `""` is never reached.
fn hex_str(buf: &[u8; 64]) -> &str {
    core::str::from_utf8(buf).unwrap_or("")
}

fn encode_expansions_table(
    expansions: &blaze_own::BTreeMap<LibKey, &str, Alloc<'_>>,
    origins: &blaze_own::BTreeMap<LibKey, &[u8], Alloc<'_>>,
) -> std::vec::Vec<u8> {
    let mut out = std::vec::Vec::new();
    let count = u32::try_from(expansions.len()).unwrap_or(u32::MAX);
    out.extend_from_slice(&count.to_le_bytes());
    for (&call, &text) in expansions.iter() {
        let orig = origins.get(&call).copied().unwrap_or(&[]);
        out.extend_from_slice(&call.0.0);
        out.extend_from_slice(&u32::try_from(text.len()).unwrap_or(u32::MAX).to_le_bytes());
        out.extend_from_slice(&u32::try_from(orig.len()).unwrap_or(u32::MAX).to_le_bytes());
        out.extend_from_slice(text.as_bytes());
        out.extend_from_slice(orig);
    }
    out
}

fn decode_expansions_table<'a>(
    bytes: &'a [u8],
    expansions: &mut blaze_own::BTreeMap<LibKey, &'a str, Alloc<'a>>,
    origins: &mut blaze_own::BTreeMap<LibKey, &'a [u8], Alloc<'a>>,
) -> Result<(), ExpansionsRefused> {
    // A u32 read at `at` as a length. Harmless widening: blaze runs on 64-bit hosts only
    // (macOS/Linux arm64), where every u32 fits a usize; `usize::MAX` then fails the bounds
    // check below, never reads as a short length.
    let len_at = |at: usize| -> usize {
        usize::try_from(u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])).unwrap_or(usize::MAX)
    };
    if bytes.len() < 4 {
        return Err(ExpansionsRefused::NoCount { len: bytes.len() });
    }
    let count = len_at(0);
    let mut at = 4usize;
    for _ in 0..count {
        if bytes.len() - at < 40 {
            return Err(ExpansionsRefused::ShortHeader { at });
        }
        let mut id = [0u8; 32];
        id.copy_from_slice(&bytes[at..at + 32]);
        let key = LibKey(ContentId(id));
        let tlen = len_at(at + 32);
        let olen = len_at(at + 36);
        let header = at;
        at += 40;
        let need = tlen.saturating_add(olen);
        if bytes.len() - at < need {
            return Err(ExpansionsRefused::ShortPayload { at: header, need });
        }
        let text = core::str::from_utf8(&bytes[at..at + tlen]).map_err(|_| ExpansionsRefused::Utf8 { at })?;
        let orig = &bytes[at + tlen..at + need];
        at += need;
        expansions.insert(key, text);
        origins.insert(key, orig);
    }
    if at != bytes.len() {
        return Err(ExpansionsRefused::Trailing { at });
    }
    Ok(())
}

/// The error of writing `what` at `path` of the sysroot cache.
fn sysroot_write_err(path: &Path, what: &'static str, error: std::io::Error) -> SysrootCacheError {
    SysrootCacheError { path: path.to_path_buf(), why: SysrootCacheWhy::Write { what, error } }
}

fn publish_sysroot_crate(
    sysroot_dir: &Path,
    key_hex: &str,
    fresh: &FreshSysrootCrate,
    expansions: &[u8],
) -> Result<(), SysrootCacheError> {
    let final_dir = sysroot_dir.join(key_hex);
    // Each of the three is kept by the resolve of a solved crate (`Kept::made`, `names`,
    // `items`; `keeps_names`/`keeps_items` are true): one empty is a solve that kept nothing
    // whole, refused by name, never published in part nor quietly left unpublished.
    for (what, bytes) in [("exports", &fresh.exports), ("names", &fresh.names), ("items", &fresh.items)] {
        if bytes.is_empty() {
            return Err(SysrootCacheError { path: final_dir, why: SysrootCacheWhy::Incomplete { what } });
        }
    }
    std::fs::create_dir_all(sysroot_dir).map_err(|error| sysroot_write_err(sysroot_dir, "the cache folder", error))?;
    let stage_root = match sysroot_dir.parent() {
        Some(parent) => parent.join(".stage"),
        None => sysroot_dir.join(".stage"),
    };
    std::fs::create_dir_all(&stage_root).map_err(|error| sysroot_write_err(&stage_root, "the staging folder", error))?;
    match std::fs::metadata(final_dir.join("expansions.bin")) {
        // Published already (by an earlier compile, or another process's): written once.
        Ok(_) => return Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(SysrootCacheError { path: final_dir, why: SysrootCacheWhy::Read(error) }),
    }
    // The stage's name is this process's and this call's own (pid, sequence): nothing else
    // writes it, so a fresh one is made, and one there already is refused by `create_dir`.
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage = stage_root.join(std::format!("{key_hex}.{}.{seq}", std::process::id()));
    std::fs::create_dir(&stage).map_err(|error| sysroot_write_err(&stage, "the stage", error))?;
    for (name, bytes) in [
        ("exports.bin", fresh.exports.as_slice()),
        ("inner.bin", fresh.inner.as_slice()),
        ("read.bin", fresh.read.as_slice()),
        ("names.bin", fresh.names.as_slice()),
        ("items.bin", fresh.items.as_slice()),
        ("expansions.bin", expansions),
    ] {
        std::fs::write(stage.join(name), bytes).map_err(|error| sysroot_write_err(&stage, name, error))?;
    }
    if let Err(error) = std::fs::rename(&stage, &final_dir) {
        // Lost the race to another writer of the same entry (the rename onto its full folder
        // fails): its entry is the same bytes (content-addressed), so it stands. Otherwise the
        // publish failed. Harmless discard: the stage is this call's own and named by no
        // entry; a stage left behind by a failed removal is garbage no reader opens.
        let _ = std::fs::remove_dir_all(&stage);
        return match std::fs::metadata(final_dir.join("expansions.bin")) {
            Ok(_) => Ok(()),
            Err(_) => Err(SysrootCacheError { path: final_dir, why: SysrootCacheWhy::Write { what: "the entry's rename", error } }),
        };
    }
    Ok(())
}

#[cfg(test)]
mod wasm64_probe_table_tests {
    use blaze_build_script::probe::Table;
    use blaze_build_script::probe_ask::{Ask, By, Rejection, Verdict, answer, classify};
    use blaze_fetch::PackView;
    use blaze_mem::{Arena, Frame, Tag};
    use blaze_own::{Erased, Vec as OwnVec};
    use blaze_surface::Edition;
    use blaze_toolchain::{Role, ToolchainView};

    use super::{TcUnit, WASM64_TARGET, scan_wasm64_feature_rows};

    #[test]
    fn wasm64_dep_probe_table_answers_rustix_wasi_ext_and_rejects_unknown_feature() {
        let frame = Frame::with_reserve(16 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let arena = Arena::new(Tag::Other);

        // Synthetic staged `core` and WASI `std` packs declaring `wasi_ext` under `target_os = "wasi"`.
        let core_src = b"#![no_std]\n#![feature(staged_api)]\n#![stable(feature = \"rust1\", since = \"1.0.0\")]\n";
        let std_src = concat!(
            "#![no_std]\n",
            "#![feature(staged_api)]\n",
            "#![stable(feature = \"rust1\", since = \"1.0.0\")]\n",
            "#[cfg(all(target_family = \"wasm\", target_os = \"wasi\", target_env = \"p1\"))]\n",
            "#[unstable(feature = \"wasi_ext\", issue = \"71213\")]\n",
            "pub mod wasi_fs {}\n",
        )
        .as_bytes();

        let pack_of = |files: &[(&str, &[u8])]| -> std::vec::Vec<u8> {
            let limits = blaze_fetch::pack::Limits { most_files: 64, most_bytes: 1 << 20, most_path: 256 };
            let mut builder = blaze_fetch::pack::Builder::new(
                blaze_fetch::pack::Kind::Tree,
                [7; 32],
                limits,
                0,
                alloc,
            )
            .expect("pack builder");
            for &(p, b) in files {
                builder.file(p, blaze_fetch::Mode::File, b).expect("pack file");
            }
            builder.finish().expect("pack finish").to_vec()
        };
        let core_bytes = pack_of(&[("src/lib.rs", core_src)]);
        let std_bytes = pack_of(&[("src/lib.rs", std_src)]);
        let core_pack = PackView::open_verified(&core_bytes).expect("core pack");
        let std_pack = PackView::open_verified(&std_bytes).expect("std pack");

        let tc_units = std::vec![
            TcUnit {
                name: "core",
                edition: Edition::E2024,
                root: "/toolchain/0/src/lib.rs",
                prefix: "/toolchain/0/",
                features: &[],
                raw_deps: &[],
                pack: core_pack,
                key: blaze_id::CrateItemKey(blaze_id::ContentId([1; 32])),
                role: Role::Core,
                proc_macro: false,
            },
            TcUnit {
                name: "std",
                edition: Edition::E2024,
                root: "/toolchain/1/src/lib.rs",
                prefix: "/toolchain/1/",
                features: &[],
                raw_deps: &[("core", 0)],
                pack: std_pack,
                key: blaze_id::CrateItemKey(blaze_id::ContentId([2; 32])),
                role: Role::Std,
                proc_macro: false,
            },
        ];
        let tc_at = [0usize, 1usize];
        let tc_cfg: [(&str, Option<&str>); 3] = [
            ("target_family", Some("wasm")),
            ("target_os", Some("wasi")),
            ("target_env", Some("p1")),
        ];

        let feat_rows = scan_wasm64_feature_rows(WASM64_TARGET, &tc_units, &tc_at, &tc_cfg, &arena, alloc)
            .expect("scan wasm64 feature rows");
        let mut table: std::vec::Vec<_> =
            blaze_world::script_setting::pinned_table(WASM64_TARGET, ["core", "std"].into_iter(), alloc)
                .as_slice()
                .to_vec();
        table.extend_from_slice(feat_rows.as_slice());
        table.sort_unstable_by_key(|r| r.key);

        let args = ["--crate-type=rlib", "--emit=metadata", "--target", WASM64_TARGET, "-o", "-", "-"];
        let Ask::Compile(compile) = classify(&args, alloc).expect("classify rustix probe") else {
            panic!("expected Compile ask");
        };
        let rustix_snippet = b"#![allow(stable_features)]\n#![feature(wasi_ext)]\n";
        let got = answer(&compile, crate::graph::TRIPLE, rustix_snippet, &Table { rows: &table });
        assert_eq!(got.target, WASM64_TARGET);
        assert_eq!(got.verdict, Verdict::Accepted(By::Decided), "rustix wasi_ext probe must be accepted on wasm64-blaze-wasip1");

        // Negative control: unknown library feature must be rejected with E0635.
        let bad_snippet = b"#![allow(stable_features)]\n#![feature(totally_unknown_wasi_feat)]\n";
        let bad = answer(&compile, crate::graph::TRIPLE, bad_snippet, &Table { rows: &table });
        assert_eq!(
            bad.verdict,
            Verdict::Rejected(Rejection::UnknownFeature { at: 38, len: 25 }),
            "unknown feature on wasm64-blaze-wasip1 must be refused E0635"
        );

        // If the host's pinned toolchain shelf is installed under `$HOME/.blaze/v2/toolchain`,
        // ALSO verify against the real pinned `wasm64-blaze-wasip1` `core`/`std` packs!
        if let Ok(home) = std::env::var("HOME") {
            let shelf_path = std::path::PathBuf::from(home).join(".blaze/v2/toolchain");
            let tc_id = blaze_toolchain::PINNED;
            if shelf_path.join(std::format!("{tc_id}")).is_file() {
                let mut shelf = blaze_ladder::crates::DirShelf::new(shelf_path.to_string_lossy().into_owned());
                let mf = blaze_toolchain::shelf::open_manifest(&mut shelf, tc_id).expect("real manifest");
                let view = ToolchainView::open(mf.as_ref(), tc_id).expect("real view");
                let sys = blaze_toolchain::sysroot(&view, WASM64_TARGET, false).expect("real sysroot");
                let mut all = OwnVec::new_in(alloc);
                all.extend(view.units(WASM64_TARGET).expect("real units"));
                let mut keep = OwnVec::new_in(alloc);
                keep.resize(all.len(), false);
                let mut todo = OwnVec::new_in(alloc);
                todo.extend_from_slice(&[
                    usize::try_from(sys.core.0).unwrap_or(0),
                    usize::try_from(sys.alloc.0).unwrap_or(0),
                    usize::try_from(sys.std.0).unwrap_or(0),
                ]);
                while let Some(u) = todo.pop() {
                    if keep[u] { continue; }
                    keep[u] = true;
                    todo.extend(all[u].deps().filter_map(|(_, d)| usize::try_from(d).ok()));
                }
                let mut real_cfg = OwnVec::new_in(alloc);
                real_cfg.extend(
                    blaze_toolchain::target_cfg(&view, WASM64_TARGET)
                        .expect("real cfg")
                        .map(|(n, v)| (n.to_owned(), v.map(str::to_owned))),
                );
                real_cfg.sort_unstable();
                real_cfg.dedup();
                let mut real_at = OwnVec::new_in(alloc);
                real_at.resize(all.len(), usize::MAX);
                let mut real_units = OwnVec::new_in(alloc);
                let mut real_names = OwnVec::new_in(alloc);
                let bump = erased.bump();
                for (u, row) in all.iter().enumerate() {
                    if !keep[u] || row.kind != blaze_toolchain::UnitKind::Lib || row.for_host {
                        continue;
                    }
                    let krate = view.krate(row.krate);
                    let sf = blaze_toolchain::shelf::open_pack(&mut shelf, tc_id, &krate).expect("real pack");
                    let held: &blaze_ladder::crates::ShelfFile =
                        blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(sf, &frame));
                    let pack = PackView::open_verified(held.as_ref()).expect("verified real pack");
                    let prefix = bump.alloc_str(bstd::mem::format_in!(&frame, "/toolchain/{u}/").as_str());
                    let root_str = if krate.dir.is_empty() || row.root.starts_with(krate.dir) {
                        bstd::mem::format_in!(&frame, "{prefix}{}", row.root)
                    } else {
                        bstd::mem::format_in!(&frame, "{prefix}{}/{}", krate.dir, row.root)
                    };
                    let mut feats: blaze_own::Vec<&str, _> = blaze_own::Vec::new_in(bump);
                    for f in row.features() {
                        feats.push(bump.alloc_str(f));
                    }
                    real_at[u] = real_units.len();
                    real_names.push(krate.lib.to_owned());
                    let mut rdeps: blaze_own::Vec<(&str, usize), _> = blaze_own::Vec::new_in(bump);
                    for (n, d) in row.deps() {
                        rdeps.push((&*bump.alloc_str(n), d as usize));
                    }
                    real_units.push(TcUnit {
                        name: bump.alloc_str(krate.lib),
                        edition: Edition::E2024,
                        root: bump.alloc_str(root_str.as_str()),
                        prefix,
                        features: feats.into_bump_slice(),
                        raw_deps: rdeps.into_bump_slice(),
                        pack,
                        key: blaze_id::CrateItemKey(blaze_id::ContentId([0; 32])),
                        role: krate.role,
                        proc_macro: false,
                    });
                }
                let mut real_cfg_refs: blaze_own::Vec<(&str, Option<&str>), _> = blaze_own::Vec::new_in(alloc);
                for (n, v) in &real_cfg {
                    real_cfg_refs.push((n.as_str(), v.as_deref()));
                }
                let real_feat = scan_wasm64_feature_rows(WASM64_TARGET, real_units.as_slice(), real_at.as_slice(), real_cfg_refs.as_slice(), &arena, alloc)
                    .expect("scan real wasm64 toolchain");
                let mut real_table = OwnVec::new_in(alloc);
                real_table.extend_from_slice(
                    blaze_world::script_setting::pinned_table(
                        WASM64_TARGET,
                        real_names.iter().map(std::string::String::as_str),
                        alloc,
                    )
                    .as_slice(),
                );
                real_table.extend_from_slice(real_feat.as_slice());
                real_table.sort_unstable_by_key(|r| r.key);
                let real_got = answer(&compile, crate::graph::TRIPLE, rustix_snippet, &Table { rows: &real_table });
                assert_eq!(
                    real_got.verdict,
                    Verdict::Accepted(By::Decided),
                    "real pinned wasm64-blaze-wasip1 toolchain must accept rustix's wasi_ext probe"
                );
                let real_bad = answer(&compile, crate::graph::TRIPLE, bad_snippet, &Table { rows: &real_table });
                assert_eq!(
                    real_bad.verdict,
                    Verdict::Rejected(Rejection::UnknownFeature { at: 38, len: 25 }),
                    "real pinned wasm64-blaze-wasip1 toolchain must reject unknown feature with E0635"
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_export::wasm64::exports_func;
    use blaze_unit_graph::{Resolver, Text, UnitDep};

    fn make_unit<'a>(
        pkg: u32,
        name: &str,
        crate_name: &str,
        kind: UnitKind<'a>,
        edition_str: &str,
        deps: &[(&str, u32)],
        alloc: Alloc<'a>,
    ) -> Unit<'a> {
        let mut dep_vec = OwnVec::new_in(alloc);
        for &(dep_name, target) in deps {
            dep_vec.push(UnitDep {
                name: Text::from_str_in(dep_name, alloc),
                unit: UnitId(target),
            });
        }
        let feature_side = match kind {
            UnitKind::BuildScript => blaze_unit_graph::HostFeatureSide::Target,
            _ => blaze_unit_graph::HostFeatureSide::Host,
        };
        Unit {
            package: LockId(pkg),
            name: Text::from_str_in(name, alloc),
            version: Text::from_str_in("0.1.0", alloc),
            kind,
            for_host: true,
            feature_side,
            edition: edition::PackageEdition::of_manifest(edition_str).expect("valid edition"),
            crate_name: Text::from_str_in(crate_name, alloc),
            root: Text::from_str_in("build.rs", alloc),
            features: OwnVec::new_in(alloc),
            cfg: OwnVec::new_in(alloc),
            deps: dep_vec,
            build_script: None,
            links: None,
        }
    }

    fn make_graph<'a>(units: std::vec::Vec<Unit<'a>>, alloc: Alloc<'a>) -> UnitGraph<'a> {
        let mut all = OwnVec::with_capacity_in(units.len(), alloc);
        for u in units {
            all.push(u);
        }
        UnitGraph {
            units: all,
            resolver: Resolver::V3,
            meta: OwnVec::new_in(alloc),
            left_out: OwnVec::new_in(alloc),
        }
    }

    #[test]
    fn wasm64_unit_closure_needs_bstd_only_when_referenced() {
        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        // Standard Rust build script + Rust lib dep -> false.
        let g_bs = make_graph(
            std::vec![
                make_unit(0, "ring", "build_script_build", UnitKind::BuildScript, "2024", &[("cc", 1)], a),
                make_unit(1, "cc", "cc", UnitKind::Lib, "2021", &[], a),
            ],
            a,
        );
        assert!(!unit_closure_needs_bstd(&g_bs, &[UnitId(0), UnitId(1)]));

        // Standard Rust proc macro + Rust lib dep -> false.
        let g_pm = make_graph(
            std::vec![
                make_unit(0, "serde_derive", "serde_derive", UnitKind::ProcMacro, "2021", &[("syn", 1)], a),
                make_unit(1, "syn", "syn", UnitKind::Lib, "2021", &[], a),
            ],
            a,
        );
        assert!(!unit_closure_needs_bstd(&g_pm, &[UnitId(0), UnitId(1)]));

        // Blaze-edition package's own BuildScript / ProcMacro are Rust units -> false.
        let g_blaze_host = make_graph(
            std::vec![
                make_unit(0, "blaze_pkg", "build_script_build", UnitKind::BuildScript, "blaze-2026.11", &[], a),
                make_unit(1, "blaze_pm", "blaze_pm", UnitKind::ProcMacro, "blaze-2026.11", &[], a),
            ],
            a,
        );
        assert!(!unit_closure_needs_bstd(&g_blaze_host, &[UnitId(0)]));
        assert!(!unit_closure_needs_bstd(&g_blaze_host, &[UnitId(1)]));

        // Build script with a blaze-edition Lib dependency -> true.
        let g_blaze_lib = make_graph(
            std::vec![
                make_unit(0, "app", "build_script_build", UnitKind::BuildScript, "2024", &[("helper", 1)], a),
                make_unit(1, "helper", "helper", UnitKind::Lib, "blaze-2026.11", &[], a),
            ],
            a,
        );
        assert!(unit_closure_needs_bstd(&g_blaze_lib, &[UnitId(0), UnitId(1)]));

        // Negative control: renaming an unrelated crate (`package = "my-helper"`) to `dep.name = "bstd"`
        // or `"blaze_std"` must NOT pull in the toolchain's `bstd`.
        let g_alias_bstd = make_graph(
            std::vec![
                make_unit(0, "app", "build_script_build", UnitKind::BuildScript, "2024", &[("bstd", 1), ("blaze_std", 2)], a),
                make_unit(1, "my-helper", "my_helper", UnitKind::Lib, "2024", &[], a),
                make_unit(2, "other-helper", "other_helper", UnitKind::Lib, "2024", &[], a),
            ],
            a,
        );
        assert!(!unit_closure_needs_bstd(&g_alias_bstd, &[UnitId(0), UnitId(1), UnitId(2)]));

        // Resolved dependency whose target package is `"blaze-std"` (even under a renamed alias) -> true.
        let g_dep_blaze_std = make_graph(
            std::vec![
                make_unit(0, "app", "build_script_build", UnitKind::BuildScript, "2024", &[("my_alias", 1)], a),
                make_unit(1, "blaze-std", "bstd", UnitKind::Lib, "2024", &[], a),
            ],
            a,
        );
        assert!(unit_closure_needs_bstd(&g_dep_blaze_std, &[UnitId(0)]));
        assert!(unit_closure_needs_bstd(&g_dep_blaze_std, &[UnitId(0), UnitId(1)]));

        // Unit whose package name is `"blaze-std"` -> true; unrelated package with `crate_name = "bstd"` -> false.
        let g_named = make_graph(
            std::vec![
                make_unit(0, "blaze-std", "bstd", UnitKind::Lib, "2024", &[], a),
                make_unit(1, "unrelated-bstd", "bstd", UnitKind::Lib, "2024", &[], a),
            ],
            a,
        );
        assert!(unit_closure_needs_bstd(&g_named, &[UnitId(0)]));
        assert!(!unit_closure_needs_bstd(&g_named, &[UnitId(1)]));
    }

    #[test]
    fn wasm64_sysroot_mark_excludes_bstd_and_transitive_deps_hermetic() {
        use blaze_toolchain::implied::ImplicitSysroot;
        use blaze_toolchain::record::{CrateIn, TargetIn, UnitIn, write};

        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        let mk_crate = |name: &'static str, role: Role| CrateIn {
            name,
            version: "0.0.0",
            edition: "2024",
            lib: name,
            root: "src/lib.rs",
            dir: "",
            role,
            pack_kind: 3,
            pack_len: 0,
            pack: [0; 32],
        };
        let crates = [
            mk_crate("core", Role::Core),
            mk_crate("alloc", Role::Alloc),
            mk_crate("compiler_builtins", Role::Library),
            mk_crate("std", Role::Std),
            mk_crate("proc_macro", Role::ProcMacro),
            mk_crate("sonic_rs", Role::Registry),
            mk_crate("ref_cast_impl", Role::Registry),
            mk_crate("blaze_data", Role::Blaze),
            mk_crate("bstd", Role::Bstd),
        ];
        let units = [
            UnitIn { krate: 0, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[], sysroot: ImplicitSysroot::None },
            UnitIn { krate: 1, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
            UnitIn { krate: 2, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0)], sysroot: ImplicitSysroot::Core },
            UnitIn { krate: 3, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("alloc", 1), ("compiler_builtins", 2)], sysroot: ImplicitSysroot::Core },
            UnitIn { krate: 4, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("std", 3)], sysroot: ImplicitSysroot::Std },
            UnitIn { krate: 5, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("std", 3), ("ref_cast_impl", 6)], sysroot: ImplicitSysroot::Std },
            UnitIn { krate: 6, kind: TcUnitKind::ProcMacro, for_host: true, root: "src/lib.rs", features: &[], deps: &[], sysroot: ImplicitSysroot::Std },
            UnitIn { krate: 7, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("std", 3), ("sonic_rs", 5)], sysroot: ImplicitSysroot::Std },
            UnitIn { krate: 8, kind: TcUnitKind::Lib, for_host: false, root: "src/lib.rs", features: &[], deps: &[("core", 0), ("alloc", 1), ("std", 3), ("blaze_data", 7)], sysroot: ImplicitSysroot::Std },
        ];
        let targets = [TargetIn { triple: WASM64_TARGET, units: &units, cfg: &[] }];
        let bytes = write(&crates, &targets, a).expect("encode synthetic toolchain");
        let tc_id = ToolchainView::id_of_bytes(bytes.as_slice());
        let tc_view = ToolchainView::open(bytes.as_slice(), tc_id).expect("open synthetic view");
        let sys = blaze_toolchain::sysroot(&tc_view, WASM64_TARGET, false).expect("synthetic sysroot");
        let all_tc: std::vec::Vec<_> = tc_view.units(WASM64_TARGET).expect("synthetic units").collect();

        let kept_names = |needs_bstd: bool| -> std::vec::Vec<&str> {
            let mut keep = std::vec![false; all_tc.len()];
            mark_wasm64_sysroot(&all_tc, sys, needs_bstd, &mut keep, a);
            let mut names: std::vec::Vec<&str> = all_tc
                .iter()
                .enumerate()
                .filter(|(u, row)| keep[*u] && (row.kind == TcUnitKind::ProcMacro || (row.kind == TcUnitKind::Lib && !row.for_host)))
                .map(|(_, row)| tc_view.krate(row.krate).lib)
                .collect();
            names.sort_unstable();
            names
        };

        assert_eq!(
            kept_names(false),
            ["alloc", "compiler_builtins", "core", "proc_macro", "std"],
            "needs_bstd=false must keep only core/alloc/std/proc_macro closure and exclude bstd/blaze_data/sonic_rs/ref_cast_impl"
        );
        assert_eq!(
            kept_names(true),
            ["alloc", "blaze_data", "bstd", "compiler_builtins", "core", "proc_macro", "ref_cast_impl", "sonic_rs", "std"],
            "needs_bstd=true must include bstd and its transitive closure"
        );
    }

    #[test]
    #[ignore = "needs installed pinned toolchain under $HOME/.blaze/v2/toolchain"]
    fn wasm64_sysroot_closure_excludes_bstd_and_sonic_rs_without_needs_bstd() {
        let home = std::env::var("HOME").expect("HOME must be set for installed toolchain test");
        let shelf_dir = PathBuf::from(home).join(".blaze/v2/toolchain");
        let tc_id = blaze_toolchain::PINNED;
        assert!(
            shelf_dir.join(tc_id.to_string()).exists(),
            "pinned toolchain {tc_id} missing under {}",
            shelf_dir.display()
        );
        let mut shelf = DirShelf::new(shelf_dir.to_string_lossy().into_owned());
        let manifest_file = blaze_toolchain::shelf::open_manifest(&mut shelf, tc_id).expect("open manifest");
        let tc_view = ToolchainView::open(manifest_file.as_ref(), tc_id).expect("open view");
        let sys = blaze_toolchain::sysroot(&tc_view, WASM64_TARGET, false).expect("wasm64 sysroot");
        let all_tc: std::vec::Vec<_> = tc_view.units(WASM64_TARGET).expect("wasm64 units").collect();

        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        let kept_names = |needs_bstd: bool| -> std::vec::Vec<std::string::String> {
            let mut keep = std::vec![false; all_tc.len()];
            mark_wasm64_sysroot(&all_tc, sys, needs_bstd, &mut keep, a);
            all_tc
                .iter()
                .enumerate()
                .filter(|(u, row)| keep[*u] && (row.kind == TcUnitKind::ProcMacro || (row.kind == TcUnitKind::Lib && !row.for_host)))
                .map(|(_, row)| tc_view.krate(row.krate).lib.to_owned())
                .collect()
        };

        let rust_only = kept_names(false);
        let with_bstd = kept_names(true);

        for required in ["core", "alloc", "std", "proc_macro"] {
            assert!(
                rust_only.iter().any(|n| n == required),
                "minimal wasm64 sysroot must contain `{required}`, got {rust_only:?}"
            );
        }
        for forbidden in ["bstd", "blaze_std", "blaze_data", "sonic_rs"] {
            assert!(
                !rust_only.iter().any(|n| n == forbidden),
                "minimal wasm64 sysroot must NOT contain `{forbidden}`, got {rust_only:?}"
            );
        }
        assert!(
            with_bstd.len() > rust_only.len() + 30,
            "expected bstd closure ({}) to be much larger than minimal Rust sysroot ({})",
            with_bstd.len(),
            rust_only.len()
        );
        assert!(
            with_bstd.iter().any(|n| n == "bstd" || n == "blaze_std"),
            "with_bstd closure should contain bstd/blaze_std, got {with_bstd:?}"
        );
        eprintln!(
            "wasm64 sysroot counts: minimal_rust={} ({:?}), with_bstd={}",
            rust_only.len(),
            rust_only,
            with_bstd.len()
        );
    }

    #[test]
    #[ignore = "needs installed pinned toolchain under $HOME/.blaze/v2/toolchain"]
    fn wasm64_compile_build_script_with_real_toolchain_excludes_bstd_and_emits_valid_wasm64() {
        let home = std::env::var("HOME").expect("HOME must be set for installed toolchain test");
        let real_shelf = PathBuf::from(home).join(".blaze/v2/toolchain");
        let tc_id = blaze_toolchain::PINNED;
        assert!(
            real_shelf.join(tc_id.to_string()).exists(),
            "pinned toolchain {tc_id} missing under {}",
            real_shelf.display()
        );

        let tmp = std::env::temp_dir().join(std::format!(
            "blaze-wasm64-no-ambient-bstd-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let checkout_dir = tmp.join("checkout");
        let store_dir = tmp.join("store");
        std::fs::create_dir_all(&checkout_dir).expect("checkout dir");
        std::fs::create_dir_all(&store_dir).expect("store dir");
        #[cfg(unix)]
        std::os::unix::fs::symlink(&real_shelf, store_dir.join("toolchain")).expect("symlink toolchain");
        std::fs::write(
            checkout_dir.join("Cargo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .expect("write Cargo.toml");
        std::fs::write(
            checkout_dir.join("build.rs"),
            "fn main() {\n    println!(\"cargo:rustc-cfg=no_ambient_bstd_ok\");\n}\n",
        )
        .expect("write build.rs");

        let frame = Frame::with_reserve(16 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        let lock_text = "version = 4\n\n[[package]]\nname = \"demo\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_text.as_bytes(), a).expect("parse lock");
        let graph = make_graph(
            std::vec![make_unit(
                0,
                "demo",
                "build_script_build",
                UnitKind::BuildScript,
                "2024",
                &[],
                a,
            )],
            a,
        );
        let checkout = blaze_proc_macro::script_sandbox::RealRoot::of_start(
            &checkout_dir,
            blaze_own::planted::NoPlant,
        )
        .expect("open checkout");
        let members = [(LockId(0), "", blaze_world::PathKind::Member)];
        let producers = Producers::for_tests(b"wasm64-compile-test");
        let heap = blaze_own::testing::heap();

        let io = bstd::test::native(&checkout_dir).expect("native io");
        let cx = io
            .cx(core::time::Duration::from_secs(60), bstd::mem::TASK_FRAME)
            .expect("root cx");
        let compiled = compile_unit_to_wasm64(
            &cx,
            &store_dir,
            &graph,
            None,
            &lock,
            &checkout,
            &members,
            &producers,
            heap,
            DepScriptProbes::default(),
            UnitId(0),
            CompileMode::BuildScript,
            0,
        )
        .expect("build.rs compiles cleanly to wasm64 without bstd");

        let checked = check_wasm64(&compiled.wasm).expect("valid wasm64");
        assert!(checked.memory64, "emitted module must use memory64");

        // Verify the persisted sysroot cache contains ONLY the minimal Rust sysroot closure
        // (never bstd / sonic-rs) under its producer-keyed directory.
        let sysroot_dir = store_dir
            .join("wasm64-sysroot-v2")
            .join(super::wasm64_sysroot_dir_name(tc_id, &producers, heap.alloc()).as_str());
        let cached_count = std::fs::read_dir(&sysroot_dir)
            .expect("read wasm64-sysroot-v2")
            .filter_map(Result::ok)
            .filter(|e| e.file_type().map(|t| t.is_dir()).unwrap_or(false))
            .count();
        assert!(
            (4..30).contains(&cached_count),
            "expected minimal Rust sysroot cache (~15 crates, zero bstd/sonic-rs), got {cached_count}"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// The derive the CARGO_PKG_NAME tests compile: real `std`, read through `std::env::var`
    /// (std -> `libc::getenv` -> `wasi_rt`'s `getenv` -> the reader the shim's `_initialize`
    /// named, `host_getenv` -> the host's `env_var`), as
    /// `harness-native-flecs-derive`'s `golden.rs` reads it.
    const PKG_NAME_DERIVE: &str = r#"
use proc_macro::TokenStream;

#[proc_macro_derive(PkgName)]
pub fn pkg_name(_input: TokenStream) -> TokenStream {
    let name = match std::env::var("CARGO_PKG_NAME") {
        Ok(name) => name,
        Err(_) => "<unset>".to_owned(),
    };
    let never = std::env::var("BLAZE_TEST_NEVER_SET").is_err();
    format!("const PKG: &str = {name:?}; const NEVER_UNSET: bool = {never};").parse().unwrap()
}
"#;

    /// `Ok` when `produced` is `const PKG: &str = "<caller>"; const NEVER_UNSET: bool = true;`
    /// and its reads hold `env:CARGO_PKG_NAME` (a digest) and `env:BLAZE_TEST_NEVER_SET`
    /// (absent): the caller's own name, both reads keyed.
    fn sees_caller(produced: &blaze_expand::Produced<'_>, caller: &str) -> Result<(), std::string::String> {
        let texts: std::vec::Vec<&str> = produced.tokens.tokens().iter().map(|t| produced.tokens.text_of(t)).collect();
        let quoted = std::format!("{caller:?}");
        if !texts.iter().any(|t| *t == quoted) {
            return Err(std::format!("expected {quoted} in the expansion, got {texts:?}"));
        }
        let never_at = texts.iter().position(|t| *t == "NEVER_UNSET").ok_or_else(|| std::format!("no NEVER_UNSET in {texts:?}"))?;
        if texts.get(never_at + 5) != Some(&"true") {
            return Err(std::format!("expected NEVER_UNSET = true (an unset name reads not-set), got {texts:?}"));
        }
        let read = |name: &str| produced.reads.list().iter().find(|r| produced.reads.subject(r) == name).map(|r| r.answer);
        match read("env:CARGO_PKG_NAME") {
            Some(blaze_expand::ReadAnswer::Digest(_)) => {}
            other => return Err(std::format!("env:CARGO_PKG_NAME must be read with its digest, got {other:?}")),
        }
        match read("env:BLAZE_TEST_NEVER_SET") {
            Some(blaze_expand::ReadAnswer::Absent) => {}
            other => return Err(std::format!("env:BLAZE_TEST_NEVER_SET must be read absent, got {other:?}")),
        }
        Ok(())
    }

    /// The package a derive called in crate `name` (a fetched package, served at `/package`)
    /// is shown, made as both runners make it: `CrateEnv::of` (the one home `env!` reads)
    /// through `proc_env::unit_package`.
    fn caller_of(name: &'static str, a: Alloc<'_>) -> Arc<blaze_proc_macro::sandbox::Package> {
        let env = CrateEnv::of(
            EnvFacts {
                crate_name: name,
                package: Some((name, "0.1.0")),
                bin: None,
                seen: SeenRoot::Package,
                read_folder: "/pack/1/",
                build_script: false,
                script: None,
                test_or_bench: false,
                bin_exes: BinNames::NONE,
                meta: None,
            },
            a,
        )
        .unwrap_or_else(|why| panic!("the caller's CrateEnv: {why}"));
        Arc::new(crate::proc_env::unit_package(&env, blaze_proc_macro::sandbox::Files::Listed(Arc::from([]))).expect("the caller's package"))
    }

    /// A derive reading `CARGO_PKG_NAME`, self-compiled to wasm64 with the reactor shim and
    /// run in the host runtime, called from crates `alpha` and `beta`: each expansion names its
    /// own caller, the read is recorded with its digest, an unset name reads not-set and is
    /// recorded absent, and the module imports `blaze_proc_macro_64.env_var`. The planted
    /// control hands the call the MACRO crate's own name (the bug class: a package other than
    /// the caller's) and `sees_caller` must refuse it.
    ///
    /// The import assertion is NOT the proof: form 11 (898df3bae9) exported and rooted a shim
    /// `getenv`, so the module imported `env_var` while std's call went straight to `wasi_rt`'s
    /// `getenv` (the front end binds the declaration to the one definition in the lang crates'
    /// link closure) and every read was `<unset>`, none recorded. That cause fails here at
    /// `sees_caller` for `alpha` (`expected "alpha" in the expansion`), and so does any later
    /// route around the reader. The module also must not export a `getenv` of its own.
    /// Prints `pkg-name derive: alpha sees "alpha", beta sees "beta", planted control refused`.
    #[test]
    #[ignore = "needs installed pinned toolchain under $HOME/.blaze/v2/toolchain"]
    fn derive_reading_cargo_pkg_name_sees_each_callers_own_name() {
        let home = std::env::var("HOME").expect("HOME must be set for installed toolchain test");
        let real_shelf = PathBuf::from(home).join(".blaze/v2/toolchain");
        let tmp = std::env::temp_dir().join(std::format!("blaze-wasm64-pkg-name-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let checkout_dir = tmp.join("checkout");
        let store_dir = tmp.join("store");
        std::fs::create_dir_all(checkout_dir.join("src")).expect("checkout dir");
        std::fs::create_dir_all(&store_dir).expect("store dir");
        #[cfg(unix)]
        std::os::unix::fs::symlink(&real_shelf, store_dir.join("toolchain")).expect("symlink toolchain");
        std::fs::write(
            checkout_dir.join("Cargo.toml"),
            "[package]\nname = \"pkg_name_derive\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n",
        )
        .expect("write Cargo.toml");
        std::fs::write(checkout_dir.join("src/lib.rs"), PKG_NAME_DERIVE).expect("write src/lib.rs");

        let frame = Frame::with_reserve(16 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let lock_text = "version = 4\n\n[[package]]\nname = \"pkg_name_derive\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_text.as_bytes(), a).expect("parse lock");
        let mut unit = make_unit(0, "pkg_name_derive", "pkg_name_derive", UnitKind::ProcMacro, "2024", &[], a);
        unit.root = Text::from_str_in("src/lib.rs", a);
        let graph = make_graph(std::vec![unit], a);
        let checkout = blaze_proc_macro::script_sandbox::RealRoot::of_start(&checkout_dir, blaze_own::planted::NoPlant).expect("open checkout");
        let members = [(LockId(0), "", blaze_world::PathKind::Member)];
        let producers = Producers::for_tests(b"wasm64-pkg-name-test");
        let heap = blaze_own::testing::heap();
        let io = bstd::test::native(&checkout_dir).expect("native io");
        let cx = io
            .cx(core::time::Duration::from_secs(60), bstd::mem::TASK_FRAME)
            .expect("root cx");
        let compiled = compile_unit_to_wasm64(&cx, &store_dir, &graph, None, &lock, &checkout, &members, &producers, heap, DepScriptProbes::default(), UnitId(0), CompileMode::ProcMacro, 0)
            .expect("the derive self-compiles to wasm64");
        assert!(
            imports_func(&compiled.wasm, "blaze_proc_macro_64", "env_var").expect("import section reads"),
            "the module's environment reader must import blaze_proc_macro_64.env_var"
        );
        assert!(
            !exports_func(&compiled.wasm, "getenv").expect("export section reads"),
            "no shim `getenv` export: a second definition std's call never reaches (form 11's cause)"
        );
        assert!(
            !imports_func(&compiled.wasm, "wasi_snapshot_preview1_64", "environ_get").expect("import section reads"),
            "no environ list: the host answers each name"
        );

        let module_dir = tmp.join("module");
        std::fs::create_dir_all(&module_dir).expect("module dir");
        std::fs::write(module_dir.join("module.wasm"), &compiled.wasm).expect("write module.wasm");
        let digest = blaze_proc_macro::module::sha256_hex(&compiled.wasm);
        let record = blaze_proc_macro::module::ModuleRecord {
            key: digest.clone(),
            name: "pkg_name_derive".to_owned(),
            version: "0.1.0".to_owned(),
            wasm_sha256: digest,
            macros: compiled.macros.clone(),
            decls: PROC_MACRO_DECLS_GLOBAL.to_owned(),
            dir: module_dir.clone(),
            compiled: module_dir.join("compiled"),
        };
        let at = record.macros.iter().position(|m| m.name == "PkgName").expect("PkgName exported");
        let rt = blaze_proc_macro::host::Runtime::new(heap).expect("Runtime");
        let loaded = rt.load(&record).expect("Runtime loads the module");
        let input = blaze_expand::lex("struct S;", Edition::E2024, a).expect("lex");
        let call = blaze_expand::ProcCall {
            kind: blaze_expand::ProcKind::Derive,
            input: &input,
            attr_args: None,
            file: Ok("src/lib.rs"),
            call_path: blaze_expand::CallPath::Written,
        };
        let expand = |package| {
            rt.expand(&loaded, &record.macros[at], &call, Edition::E2024, package, blaze_proc_macro::host::Limits::STANDARD, a)
                .unwrap_or_else(|e| panic!("the derive expands: {e:?}"))
                .produced
        };
        for caller in ["alpha", "beta"] {
            let produced = expand(caller_of(caller, a));
            sees_caller(&produced, caller).unwrap_or_else(|why| panic!("caller {caller}: {why}"));
        }
        // Planted control: the macro crate's own package for a call made in `alpha`.
        let planted = expand(caller_of("pkg_name_derive", a));
        assert!(sees_caller(&planted, "alpha").is_err(), "the planted control (macro crate's own name for caller alpha) must be refused");
        eprintln!("pkg-name derive: alpha sees \"alpha\", beta sees \"beta\", planted control refused");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn wasm64_sysroot_dir_key_moves_on_each_producer_row_and_toolchain() {
        use blaze_ids::producer::Row;

        let alloc = blaze_own::testing::heap().alloc();
        let tc_a = blaze_toolchain::PINNED;
        let tc_b = blaze_toolchain::ToolchainId([0x5a; 32]);
        let base = Producers::for_tests(b"sysroot-key-base");
        let base_dir = super::wasm64_sysroot_dir_name(tc_a, &base, alloc);

        // Deterministic for identical inputs.
        assert_eq!(base_dir, super::wasm64_sysroot_dir_name(tc_a, &base, alloc));
        assert!(base_dir.starts_with(bstd::mem::format_in!(alloc, "{tc_a}-").as_str()));

        // Changing the toolchain id moves the directory key.
        assert_ne!(
            base_dir,
            super::wasm64_sysroot_dir_name(tc_b, &base, alloc),
            "toolchain id must change wasm64-sysroot-v2 key"
        );

        // Moving each producer row whose record format or semantics live in `wasm64-sysroot-v2`
        // (Names, Expander, Lowering, CodeBuilder, Whole) MUST produce a distinct directory key
        // so format bumps miss cleanly instead of reading stale `NotThisRecord` bytes (Rule 21).
        for row in [Row::Names, Row::Expander, Row::Lowering, Row::CodeBuilder, Row::Whole] {
            let moved = base.planted_for_tests(row, b"sysroot-key-bumped");
            let moved_dir = super::wasm64_sysroot_dir_name(tc_a, &moved, alloc);
            assert_ne!(
                base_dir, moved_dir,
                "moving producer row {row:?} must change wasm64-sysroot-v2 key"
            );
        }

        // Extra target cfgs (`WASM64_TARGET_EXTRA_CFGS`) MUST enter the sysroot directory key
        // (Rule 21 negative control: removing or changing extra cfgs yields a distinct key).
        assert_eq!(
            base_dir,
            super::wasm64_sysroot_dir_name_with_cfgs(tc_a, &base, super::WASM64_TARGET_EXTRA_CFGS, alloc)
        );
        assert_ne!(
            base_dir,
            super::wasm64_sysroot_dir_name_with_cfgs(tc_a, &base, &[], alloc),
            "omitting WASM64_TARGET_EXTRA_CFGS must change wasm64-sysroot-v2 key"
        );
        assert_ne!(
            base_dir,
            super::wasm64_sysroot_dir_name_with_cfgs(
                tc_a,
                &base,
                &[("getrandom_backend", Some("other"))],
                alloc,
            ),
            "changing extra target cfg value must change wasm64-sysroot-v2 key"
        );
        assert_ne!(
            super::wasm64_sysroot_dir_name_with_cfgs(tc_a, &base, &[("getrandom_backend", None)], alloc),
            super::wasm64_sysroot_dir_name_with_cfgs(tc_a, &base, &[("getrandom_backend", Some(""))], alloc),
            "flag vs empty-value extra cfg must hash distinctly"
        );
    }

    #[test]
    fn wasm64_sysroot_not_this_record_is_hole_and_not_cached_failure() {
        let own_rec_err = blaze_scope::crate_scope::CrateScopeError::OwnRecord {
            krate: "core",
            error: blaze_scope::crate_scope::RecordRead::NotThisRecord,
        };
        let mapped = super::classify_scope_resolve_error("core", &own_rec_err);
        assert!(
            mapped.is_hole(),
            "OwnRecord::NotThisRecord must map to StoreError (Did::Hole, never cached failure), got {mapped:?}"
        );
        assert!(!mapped.is_tier2());

        let read_list_err = blaze_scope::crate_scope::CrateScopeError::ReadList {
            krate: "core",
            error: blaze_scope::asked::ReadListError::NotThisRecord,
        };
        let mapped_rl = super::classify_scope_resolve_error("core", &read_list_err);
        assert!(
            mapped_rl.is_hole(),
            "ReadList::NotThisRecord must map to StoreError (Did::Hole, never cached failure), got {mapped_rl:?}"
        );
    }

    #[test]
    fn select_build_script_unit_and_wasm_root_distinguish_same_identity_target_and_host_scripts() {
        let frame = Frame::with_reserve(16 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        // Two BuildScript units for the same `(pkg, version, features)` (`demo 0.1.0 []`),
        // one owned by a target-side Lib (`Side::Target`) and one owned by a host-side Lib
        // (`Side::Host`), each having a distinct WASI-only build-dependency closure (`dep-a` vs
        // `dep-b`). Selecting by exact `UnitId` + `HostFeatureSide` must keep them separate.
        let lock_text = "\
version = 4

[[package]]
name = \"demo\"
version = \"0.1.0\"
dependencies = [
 \"dep-a\",
 \"dep-b\",
]

[[package]]
name = \"dep-a\"
version = \"0.1.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"

[[package]]
name = \"dep-b\"
version = \"0.1.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"
";
        let lock = Lock::read(lock_text.as_bytes(), a).expect("parse lock");

        use blaze_unit_graph::HostFeatureSide;
        let make_bs = |pkg: u32, side: HostFeatureSide, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, "demo", "build_script_build", UnitKind::BuildScript, "2024", deps, a);
            u.feature_side = side;
            u
        };
        let make_lib = |pkg: u32, name: &str, for_host: bool, bs: Option<u32>| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, UnitKind::Lib, "2024", &[], a);
            u.for_host = for_host;
            u.feature_side = if for_host { HostFeatureSide::Host } else { HostFeatureSide::Target };
            u.build_script = bs.map(UnitId);
            u
        };

        // Host graph:
        //   0: demo BuildScript (target side, owned by unit 1)
        //   1: demo Lib (for_host = false, build_script = 0)
        //   2: demo BuildScript (host side, owned by unit 3)
        //   3: demo Lib (for_host = true, build_script = 2)
        let host_graph = make_graph(
            std::vec![
                make_bs(0, HostFeatureSide::Target, &[]),
                make_lib(0, "demo", false, Some(0)),
                make_bs(0, HostFeatureSide::Host, &[]),
                make_lib(0, "demo", true, Some(2)),
            ],
            a,
        );

        // Wasm graph (order intentionally flipped so host-side script comes first):
        //   0: dep-b Lib (host-side)
        //   1: demo BuildScript (host side, depends on dep-b = UnitId(0))
        //   2: demo Lib (for_host = true, build_script = 1)
        //   3: dep-a Lib (target-side)
        //   4: demo BuildScript (target side, depends on dep-a = UnitId(3))
        //   5: demo Lib (for_host = false, build_script = 4)
        let mut wasm_dep_b = make_lib(2, "dep_b", true, None);
        wasm_dep_b.name = blaze_own::String::from_str_in("dep-b", a);
        let mut wasm_dep_a = make_lib(1, "dep_a", false, None);
        wasm_dep_a.name = blaze_own::String::from_str_in("dep-a", a);
        let wasm_graph = make_graph(
            std::vec![
                wasm_dep_b,
                make_bs(0, HostFeatureSide::Host, &[("dep_b", 0)]),
                make_lib(0, "demo", true, Some(1)),
                wasm_dep_a,
                make_bs(0, HostFeatureSide::Target, &[("dep_a", 3)]),
                make_lib(0, "demo", false, Some(4)),
            ],
            a,
        );

        let target_bs = select_build_script_unit(&host_graph, UnitId(0), "demo", "0.1.0", &[], &frame)
            .expect("target-side script selected by exact UnitId");
        let host_bs = select_build_script_unit(&host_graph, UnitId(2), "demo", "0.1.0", &[], &frame)
            .expect("host-side script selected by exact UnitId");
        assert_eq!(target_bs, UnitId(0));
        assert_eq!(host_bs, UnitId(2));

        // Passing a non-BuildScript unit or mismatched package/features must fail loudly.
        assert!(select_build_script_unit(&host_graph, UnitId(1), "demo", "0.1.0", &[], &frame).is_err());
        assert!(select_build_script_unit(&host_graph, UnitId(0), "demo", "0.1.0", &["extra"], &frame).is_err());

        let wasm_target_bs = locate_root_in_wasm_graph(&host_graph, &wasm_graph, target_bs, CompileMode::BuildScript, a)
            .expect("locate target-side build script in wasm graph");
        let wasm_host_bs = locate_root_in_wasm_graph(&host_graph, &wasm_graph, host_bs, CompileMode::BuildScript, a)
            .expect("locate host-side build script in wasm graph");
        assert_eq!(wasm_target_bs, UnitId(4));
        assert_eq!(wasm_host_bs, UnitId(1));

        let target_digest = script_unit::script_deps_digest(&host_graph, Some(&wasm_graph), &lock, target_bs, |_| None)
            .expect("target script deps digest");
        let host_digest = script_unit::script_deps_digest(&host_graph, Some(&wasm_graph), &lock, host_bs, |_| None)
            .expect("host script deps digest");
        assert!(target_digest.is_some());
        assert!(host_digest.is_some());
        assert_ne!(
            target_digest, host_digest,
            "same-(pkg, version, features) target-side and host-side build scripts with distinct WASI deps must have distinct digests"
        );
    }

    #[test]
    fn wasm64_toolchain_crate_env_exposes_std_crate_name_for_std_env_arch() {
        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        let env = toolchain_crate_env("std", "/toolchain/3/", a)
            .expect("toolchain CrateEnv must construct with package: None");
        assert_eq!(env.get("CARGO_CRATE_NAME"), Ok(Some("std")));
        assert_eq!(env.get("CARGO_MANIFEST_DIR"), Ok(Some("/package")));
        assert_eq!(env.get("CARGO_PKG_NAME"), Err(blaze_scope::crate_env::EnvUnknown));
        assert_eq!(
            env.get("STD_ENV_ARCH"),
            Ok(None),
            "STD_ENV_ARCH must be unset (Ok(None)) so BodyHost/Host falls back to target_arch"
        );
    }

    /// The `<store>/wasm64-sysroot-v2/` cache (rule 3): an entry that is not there is a miss;
    /// one whose file is missing, or whose expansions table is damaged, is the typed error
    /// naming its path, never a miss that compiles the crate again in its place. CONTROL: the
    /// whole entry, as `publish_sysroot_crate` writes it, opens and its table decodes.
    #[test]
    fn a_damaged_sysroot_cache_entry_is_an_error_and_a_missing_one_a_miss() {
        let tmp = std::env::temp_dir().join(std::format!("blaze-wasm64-sysroot-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let sysroot_dir = tmp.join("wasm64-sysroot-v2").join("dir");
        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();
        let alloc = erased.handle();

        // Missing: a miss.
        let missing = Wasm64SysrootKept::open_entry(sysroot_dir.join("absent"), bump).expect("a missing entry is no error");
        assert!(missing.is_none(), "a missing entry is a miss");

        // CONTROL: a whole entry opens, and its expansions table decodes.
        let mut e_map = blaze_own::BTreeMap::new_in(alloc);
        let mut o_map = blaze_own::BTreeMap::new_in(alloc);
        e_map.insert(LibKey(ContentId([7; 32])), "fn x() {}");
        o_map.insert(LibKey(ContentId([7; 32])), &b"or"[..]);
        let table = encode_expansions_table(&e_map, &o_map);
        let fresh = FreshSysrootCrate { exports: std::vec![1], inner: std::vec![2], read: std::vec![3], names: std::vec![4], items: std::vec![5] };
        publish_sysroot_crate(&sysroot_dir, "whole", &fresh, &table).expect("publish");
        let whole = Wasm64SysrootKept::open_entry(sysroot_dir.join("whole"), bump).expect("a whole entry opens").expect("present");
        let mut e_back = blaze_own::BTreeMap::new_in(alloc);
        let mut o_back = blaze_own::BTreeMap::new_in(alloc);
        decode_expansions_table(whole.expansions, &mut e_back, &mut o_back).expect("the table decodes");
        assert_eq!(e_back.get(&LibKey(ContentId([7; 32]))).copied(), Some("fn x() {}"));

        // A file missing from an entry that is there: the typed error naming that file.
        publish_sysroot_crate(&sysroot_dir, "torn", &fresh, &table).expect("publish");
        std::fs::remove_file(sysroot_dir.join("torn").join("read.bin")).expect("tear the entry");
        match Wasm64SysrootKept::open_entry(sysroot_dir.join("torn"), bump) {
            Err(SysrootCacheError { path, why: SysrootCacheWhy::Read(error) }) => {
                assert_eq!(path, sysroot_dir.join("torn").join("read.bin"), "the error names the missing file");
                assert_eq!(error.kind(), std::io::ErrorKind::NotFound);
            }
            Err(other) => panic!("a torn entry: expected the read error, got {other}"),
            Ok(found) => panic!("a torn entry read as {}", if found.is_some() { "a hit" } else { "a miss" }),
        }

        // A damaged expansions table: the typed refusal at its byte.
        let mut cut = table.clone();
        cut.truncate(cut.len() - 1);
        let mut e_cut = blaze_own::BTreeMap::new_in(alloc);
        let mut o_cut = blaze_own::BTreeMap::new_in(alloc);
        assert_eq!(decode_expansions_table(&cut, &mut e_cut, &mut o_cut), Err(ExpansionsRefused::ShortPayload { at: 4, need: 11 }));
        let mut long = table.clone();
        long.push(0);
        let mut e_long = blaze_own::BTreeMap::new_in(alloc);
        let mut o_long = blaze_own::BTreeMap::new_in(alloc);
        assert_eq!(decode_expansions_table(&long, &mut e_long, &mut o_long), Err(ExpansionsRefused::Trailing { at: table.len() }));

        // An incomplete solve is refused by name, never left unpublished in silence.
        let empty = FreshSysrootCrate { exports: std::vec![1], items: std::vec![5], ..FreshSysrootCrate::default() };
        match publish_sysroot_crate(&sysroot_dir, "incomplete", &empty, &table) {
            Err(SysrootCacheError { why: SysrootCacheWhy::Incomplete { what: "names" }, .. }) => {}
            other => panic!("an incomplete solve: expected Incomplete names, got {other:?}"),
        }
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// RAII scratch directory for unit tests in this module; removes its tree on drop.
    struct ScratchDir(PathBuf);

    impl ScratchDir {
        fn new(tag: &str) -> Self {
            let frame = Frame::with_reserve(64 << 10, Tag::Other).expect("scratch frame");
            let name = bstd::mem::format_in!(&frame, "blaze-wasm64-{tag}-{}", std::process::id());
            let path = std::env::temp_dir().join(name.as_str());
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("create scratch dir");
            Self(path)
        }

        fn path(&self) -> &Path {
            &self.0
        }

        fn join(&self, rel: &str) -> PathBuf {
            self.0.join(rel)
        }

        fn mkdir(&self, rel: &str) -> PathBuf {
            let p = self.0.join(rel);
            std::fs::create_dir_all(&p).expect("create scratch subdir");
            p
        }

        fn write(&self, rel: &str, body: impl AsRef<[u8]>) -> PathBuf {
            let p = self.0.join(rel);
            if let Some(parent) = p.parent() {
                std::fs::create_dir_all(parent).expect("create scratch parent");
            }
            std::fs::write(&p, body).expect("write scratch file");
            p
        }
    }

    impl Drop for ScratchDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn shared_command_probes_is_lazy_coalesced_and_threads_into_dep_script_setting() {
        let scratch = ScratchDir::new("dep-probes-unit");
        let checkout = scratch.mkdir("checkout");
        let home_dir = scratch.join("home");
        scratch.mkdir("home/.blaze/v2");

        let io = bstd::test::native(&checkout).expect("native io");
        let cx = io
            .cx(core::time::Duration::from_secs(30), bstd::mem::TASK_FRAME)
            .expect("root cx");
        let home_str = home_dir.to_str().expect("utf8 home");
        let env_with_home = crate::fetch::FetchEnv {
            clock: io.need_clock().expect("clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: Some(home_str),
            cargo_home: None,
            start: Some(checkout.to_str().expect("utf8 checkout")),
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap: blaze_own::testing::heap(),
        };

        // Constructing `SharedCommandProbes` and threading it into `CompileInputs` must perform
        // zero eager home-fs, clang-shelf, or derived-fact pin initialization (deferred until miss).
        let holder = crate::scripts::SharedCommandProbes::new();
        let probes = holder.with_env(&env_with_home);
        assert!(
            !probes.c_probes_initialized(),
            "SharedCommandProbes::new must defer c_probes opening"
        );
        assert!(
            !probes.spawn_setting_initialized(),
            "SharedCommandProbes::new must defer spawn_setting initialization"
        );

        let inputs = CompileInputs {
            graph: &[],
            wasm_graph: &[],
            lock: &[],
            checkout: None,
            members: &[],
            producers: Producers::for_tests(b"wasm64-compile-test"),
            heap: blaze_own::testing::heap(),
            probes: Some(probes),
        };
        let from_inputs = DepScriptProbes::from_inputs(inputs);
        assert!(!probes.c_probes_initialized());
        assert!(!probes.spawn_setting_initialized());

        // Computing `dep_probe_identity_hex` for a unit with dep build scripts opens BOTH the
        // shared `spawn_setting` and the shared `CProbeSetting` (to query the live answerer ID)
        // and coalesces subsequent `c_probes(&cx)` calls on the same `Once` instance.
        let id_hex = probes
            .dep_probe_identity_hex(&cx)
            .expect("dep_probe_identity_hex must succeed on supported host");
        assert_eq!(id_hex.as_str().len(), 64);
        assert!(probes.c_probes_initialized());
        assert!(probes.spawn_setting_initialized());

        // Subsequent `c_probes` calls coalesce and reuse the exact same shared setting.
        let first_c_probes = from_inputs
            .shared
            .expect("shared probes")
            .c_probes(&cx)
            .expect("c_probes open must succeed");
        assert!(
            first_c_probes.is_some(),
            "SharedCommandProbes::c_probes with home=Some(..) must open c_probes"
        );
        let second_c_probes = probes
            .c_probes(&cx)
            .expect("second c_probes call must coalesce");
        assert_eq!(
            first_c_probes.as_ref().and_then(|p| p.ready()).is_some(),
            second_c_probes.as_ref().and_then(|p| p.ready()).is_some(),
            "coalesced c_probes must share identical Ready/Unavailable state"
        );
        #[cfg(target_os = "linux")]
        if blaze_proc_macro::probe_clang::active_clang_pin(crate::graph::TRIPLE).is_some() {
            assert!(
                first_c_probes.as_ref().and_then(|p| p.ready()).is_some(),
                "Linux host with pinned clang must open CProbeSetting::Ready"
            );
        }

        let spawn = probes
            .spawn_setting(&cx)
            .expect("command_spawn_setting must succeed for supported host");
        let shared_snapshot = probes
            .spawn_setting_snapshot(&cx)
            .expect("spawn_setting_snapshot must share the same verified snapshot");
        assert_eq!(shared_snapshot.pins, spawn.pins);
        assert!(!spawn.hvbox_allowed, "dep script spawn_setting must never allow unhermetic hvbox");
        assert!(spawn.tools.is_empty(), "dep script spawn_setting must not enable ambient tools");
        assert!(spawn.userland.is_none(), "dep script spawn_setting must not enable ambient userland");
        if matches!(
            crate::graph::TRIPLE,
            "aarch64-unknown-linux-gnu" | "aarch64-apple-darwin"
        ) {
            let pins = spawn
                .pins
                .as_ref()
                .expect("pinned host must populate derived-fact pins");
            assert!(
                pins.clang_version_text.starts_with("clang version "),
                "unexpected clang_version_text: {:?}",
                pins.clang_version_text
            );
        }

        let setting = Setting {
            store: &home_dir,
            target: WASM64_TARGET,
            host: crate::graph::TRIPLE,
            table: Arc::new(Default::default()),
            probes: None,
            c_probes: first_c_probes,
            c_mode: CMode::Deferred,
            mode: Mode::Check,
            native: None,
            spawn_setting: Arc::new(dep_script_spawn_setting(Some(spawn))),
            files_digest: None,
            deps_digest: None,
        };
        assert!(
            setting.c_probes.is_some(),
            "CompileInputs must thread c_probes into dep build script Setting"
        );
        assert_eq!(
            setting.spawn_setting.pins.is_some(),
            spawn.pins.is_some(),
            "CompileInputs must thread derived-fact pins into dep build script Setting"
        );
        assert!(!setting.spawn_setting.hvbox_allowed);
        assert!(setting.spawn_setting.tools.is_empty());

        // Negative control 1: when `home` is `None`, `c_probes` must remain `Ok(None)` and
        // `dep_probe_identity_hex` reflects disabled C probes (different from `home = Some(..)`).
        let env_no_home = crate::fetch::FetchEnv {
            clock: io.need_clock().expect("clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap: blaze_own::testing::heap(),
        };
        let no_home_holder = crate::scripts::SharedCommandProbes::new();
        let no_home_probes = no_home_holder.with_env(&env_no_home);
        assert!(
            no_home_probes.c_probes(&cx).expect("no-home c_probes").is_none(),
            "SharedCommandProbes::c_probes with home=None must return Ok(None)"
        );
        assert_ne!(
            no_home_probes.dep_probe_identity_hex(&cx).expect("no-home id"),
            id_hex,
            "Disabled C probes (home=None) must produce a different probe identity from home=Some(..)"
        );

        // Negative control 2: CompileInputs with probes=None keeps SpawnSetting::off().
        let empty_inputs = CompileInputs { probes: None, ..inputs };
        assert!(DepScriptProbes::from_inputs(empty_inputs).shared.is_none());
        let empty_spawn = dep_script_spawn_setting(None);
        assert!(empty_spawn.pins.is_none());
        assert!(!empty_spawn.hvbox_allowed);
        assert!(empty_spawn.tools.is_empty());

        // Negative control 3: even if a caller constructed a SpawnSetting with hvbox_allowed=true,
        // `dep_script_spawn_setting` strips it and retains only hermetic derived-fact pins.
        let unhermetic = SpawnSetting {
            hvbox_allowed: true,
            tools: Default::default(),
            userland: None,
            pins: spawn.pins.clone(),
        };
        let sanitized = dep_script_spawn_setting(Some(&unhermetic));
        assert!(!sanitized.hvbox_allowed, "dep_script_spawn_setting must stay strictly hermetic");
        assert!(sanitized.tools.is_empty());
        assert!(sanitized.userland.is_none());
        assert_eq!(sanitized.pins, spawn.pins);
    }

    #[test]
    fn dep_probe_identity_invalidates_module_and_script_keys_on_pin_or_probe_change() {
        let base_pins = blaze_proc_macro::spawn_route::FactPins {
            clang_version_text: "clang version 23.0.0".into(),
            macos_product_version: "15.4".into(),
            macos_build_version: "24E248".into(),
        };
        let base_ready = DepCProbeIdentity::Ready {
            clang_sha256: [0x11; 32],
            sdk_id: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            answerer_id: ContentId([0x22; 32]),
        };
        let base = DepProbeIdentity {
            host: "aarch64-unknown-linux-gnu",
            pins: Some(&base_pins),
            c_probe: base_ready,
        };
        let base_hex = base.hex();
        assert_eq!(base_hex, base.hex(), "DepProbeIdentity::hex must be deterministic");

        let mut alt_clang_ver = base_pins.clone();
        alt_clang_ver.clang_version_text = "clang version 24.0.0".into();
        let mut alt_macos_ver = base_pins.clone();
        alt_macos_ver.macos_product_version = "15.5".into();
        let mut alt_macos_build = base_pins.clone();
        alt_macos_build.macos_build_version = "24F74".into();

        let variants: [(&str, DepProbeIdentity<'_>); 10] = [
            ("host", DepProbeIdentity { host: "aarch64-apple-darwin", ..base }),
            ("pins=None", DepProbeIdentity { pins: None, ..base }),
            ("clang_version_text", DepProbeIdentity { pins: Some(&alt_clang_ver), ..base }),
            ("macos_product_version", DepProbeIdentity { pins: Some(&alt_macos_ver), ..base }),
            ("macos_build_version", DepProbeIdentity { pins: Some(&alt_macos_build), ..base }),
            ("ready.clang_sha256", DepProbeIdentity {
                c_probe: DepCProbeIdentity::Ready {
                    clang_sha256: [0x33; 32],
                    sdk_id: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                    answerer_id: ContentId([0x22; 32]),
                },
                ..base
            }),
            ("ready.sdk_id", DepProbeIdentity {
                c_probe: DepCProbeIdentity::Ready {
                    clang_sha256: [0x11; 32],
                    sdk_id: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
                    answerer_id: ContentId([0x22; 32]),
                },
                ..base
            }),
            ("ready.live_answerer_id", DepProbeIdentity {
                c_probe: DepCProbeIdentity::Ready {
                    clang_sha256: [0x11; 32],
                    sdk_id: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
                    answerer_id: ContentId([0x44; 32]),
                },
                ..base
            }),
            ("c_probe=Unavailable", DepProbeIdentity {
                c_probe: DepCProbeIdentity::Unavailable {
                    clang_sha256: Some([0x11; 32]),
                    sdk_id: Some("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"),
                    answerer_id: ContentId([0x22; 32]),
                },
                ..base
            }),
            ("c_probe=Disabled", DepProbeIdentity { c_probe: DepCProbeIdentity::Disabled, ..base }),
        ];

        let base_script_deps = fold_dep_probes_hex("deadbeef", base_hex.as_str());
        let frame = Frame::with_reserve(2 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let lock = Lock::read(
            b"version = 4\n\n[[package]]\nname = \"sqlx-macros\"\nversion = \"0.9.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\n",
            a,
        )
        .expect("parse lock");
        let mut pm_unit = make_unit(0, "sqlx-macros", "sqlx_macros", UnitKind::ProcMacro, "2024", &[], a);
        pm_unit.version = Text::from_str_in("0.9.0", a);
        let pm_graph = make_graph([pm_unit].into(), a);
        let locked = blaze_proc_macro::module::LockedPackages::of(&lock);
        let git_folders = Default::default();
        let base_identity = blaze_world::procs::identify(
            &lock,
            &locked,
            &git_folders,
            &pm_graph,
            &pm_graph.units[0],
            |_| Ok(None::<&str>),
            a,
        )
        .expect("identify io")
        .expect("macro identity");
        let make_macro_key = |probes_hex: &str| {
            base_identity
                .clone()
                .with_dep_probes(probes_hex)
                .with_id(blaze_proc_macro::module::module_key)
        };
        let base_macro_key = make_macro_key(base_hex.as_str());
        assert_ne!(
            base_identity.with_id(blaze_proc_macro::module::module_key),
            base_macro_key,
            "with_dep_probes must produce a distinct module_key from unfolded identity"
        );

        for (label, variant) in variants {
            let v_hex = variant.hex();
            assert_ne!(
                v_hex, base_hex,
                "changing {label} must change DepProbeIdentity::hex"
            );
            assert_ne!(
                fold_dep_probes_hex("deadbeef", v_hex.as_str()),
                base_script_deps,
                "changing {label} must invalidate build-script deps_digest"
            );
            assert_ne!(
                make_macro_key(v_hex.as_str()),
                base_macro_key,
                "changing {label} must invalidate proc-macro module_key"
            );
        }
    }

    #[test]
    fn dep_probe_identity_from_setting_keys_by_live_answerer_id_and_propagates_errors() {
        use blaze_build_script::c_tasks_probe::{CanonicalProbe, ProbeAnswer, ProbeAnswerer};
        use blaze_proc_macro::probe_clang::{CProbeSetting, CProbeStore, CScriptProbes, MemCProbeStore};

        struct FakeAnswerer(Result<ContentId, &'static str>);

        impl ProbeAnswerer for FakeAnswerer {
            fn id<'a>(&self, alloc: Alloc<'a>) -> Result<ContentId, blaze_own::AString<'a>> {
                match self.0 {
                    Ok(id) => Ok(id),
                    Err(msg) => Ok(()).and_then(|()| Err(blaze_own::AString::from_str_in(msg, alloc))),
                }
            }

            fn answer<'a, 'b>(
                &self,
                _probe: &CanonicalProbe<'_, '_>,
                _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
                alloc: Alloc<'a>,
            ) -> Result<ProbeAnswer<'a>, blaze_own::AString<'a>> {
                Err(blaze_own::AString::from_str_in("unused in identity test", alloc))
            }
        }

        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let make_ready = |res: Result<ContentId, &'static str>| {
            let answerer: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, blaze_own::SharedAlloc<'static>> =
                blaze_own::Arc::new_in(FakeAnswerer(res), shared);
            let records: blaze_own::Arc<dyn CProbeStore, blaze_own::SharedAlloc<'static>> =
                blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
            CProbeSetting::Ready(CScriptProbes {
                answerer,
                #[cfg(target_os = "linux")]
                hermetic: None,
                records,
                sdk_dir: blaze_own::Arc::from_str_in("", shared),
                sdk_id: blaze_own::Arc::from_str_in("", shared),
                sdk_digest: [0; 32],
                clang_sha256: [0x99; 32],
            })
        };

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let cx = io
            .cx(core::time::Duration::from_secs(10), bstd::mem::TASK_FRAME)
            .expect("sim cx");
        let spawn = SpawnSetting::facts_only(blaze_proc_macro::spawn_route::FactPins {
            clang_version_text: "clang version 23.0.0".into(),
            macos_product_version: Default::default(),
            macos_build_version: Default::default(),
        });
        let ready_a = make_ready(Ok(ContentId([0xaa; 32])));
        let ready_b = make_ready(Ok(ContentId([0xbb; 32])));
        let ready_err = make_ready(Err("corrupt elf inode record"));

        let hex_a = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&ready_a),
            None,
            heap.alloc(),
            shared,
        )
        .expect("live answerer A");
        let hex_b = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&ready_b),
            None,
            heap.alloc(),
            shared,
        )
        .expect("live answerer B");
        assert_ne!(
            hex_a, hex_b,
            "changing the live ProbeAnswerer::id() (e.g. host ELF runtime closure) must invalidate module keys"
        );
        assert_ne!(
            fold_dep_probes_hex("deadbeef", hex_a.as_str()),
            fold_dep_probes_hex("deadbeef", hex_b.as_str()),
        );

        let err = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&ready_err),
            None,
            heap.alloc(),
            shared,
        )
        .expect_err("live answerer id error must propagate");
        assert_eq!(err.kind, crate::scripts::ProbeErrorKind::AnswererIdentity);
        assert!(
            err.detail.as_str().contains("corrupt elf inode record"),
            "unexpected error: {}",
            err.detail.as_str()
        );

        // Caller cancellation propagation: a cancelled `Cx` MUST abort `answerer_id_in_cx`
        // immediately rather than running under an unlinked root context.
        let _ = cx.scope_with(|scope| {
            scope.cancel();
            let cancel_err = dep_probe_identity_from_setting(
                scope.cx(),
                "aarch64-unknown-linux-gnu",
                &spawn,
                Some(&ready_a),
                None,
                heap.alloc(),
                shared,
            )
            .expect_err("cancelled caller Cx must abort answerer_id_in_cx");
            assert_eq!(cancel_err.kind, crate::scripts::ProbeErrorKind::AnswererIdentity);
            assert!(
                cancel_err.detail.as_str().contains("cancelled"),
                "unexpected cancel error: {}",
                cancel_err.detail.as_str()
            );
        });

        // Setup-error task-key stability (P2): `probe_error_hex` hashes ONLY the semantic
        // `ProbeErrorKind`, NEVER human-readable diagnostic prose or machine-specific paths.
        let err_alice = crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::CProbesOpen,
            "/home/alice/.blaze/v2: permission denied",
            shared,
        );
        let err_bob = crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::CProbesOpen,
            "/Users/bob/.blaze/v2: missing shelf",
            shared,
        );
        let err_other_kind = crate::scripts::ProbeSetupError::from_str(
            crate::scripts::ProbeErrorKind::SpawnPinsOpen,
            "/home/alice/.blaze/v2: permission denied",
            shared,
        );
        assert_eq!(
            probe_error_hex(err_alice.kind),
            probe_error_hex(err_bob.kind),
            "different diagnostic prose/paths for the same ProbeErrorKind must produce the exact same key tag"
        );
        assert_eq!(
            crate::engine_scripts::PlannedProbe::Failed(err_alice).source_hex(),
            crate::engine_scripts::PlannedProbe::Failed(err_bob).source_hex(),
        );
        assert_ne!(
            probe_error_hex(crate::scripts::ProbeErrorKind::CProbesOpen),
            probe_error_hex(err_other_kind.kind),
            "distinct ProbeErrorKind variants must produce distinct key tags"
        );

        // Diagnostic text exclusion: two `CProbeSetting::Unavailable` values with different
        // human-readable reasons (e.g. different machine/home paths) MUST produce the exact same
        // probe identity digest.
        let unavail_alice = CProbeSetting::Unavailable(blaze_own::Arc::from_str_in(
            "c-probe home capability: /home/alice/.blaze/v2: permission denied",
            shared,
        ));
        let unavail_bob = CProbeSetting::Unavailable(blaze_own::Arc::from_str_in(
            "c-probe home capability: /Users/bob/.blaze/v2: missing shelf",
            shared,
        ));
        let hex_unavail_a = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&unavail_alice),
            None,
            heap.alloc(),
            shared,
        )
        .expect("unavail alice");
        let hex_unavail_b = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&unavail_bob),
            None,
            heap.alloc(),
            shared,
        )
        .expect("unavail bob");
        assert_eq!(
            hex_unavail_a, hex_unavail_b,
            "Unavailable diagnostic text/paths must not enter DepProbeIdentity"
        );

        // Mid-compile answerer mutation refusal: if the live `ProbeAnswerer::id()` changes
        // between keying and publication, `revalidate_dep_probe_setting` MUST refuse publication.
        struct MutableAnswerer(blaze_own::Arc<core::sync::atomic::AtomicU8, blaze_own::SharedAlloc<'static>>);
        impl ProbeAnswerer for MutableAnswerer {
            fn id<'a>(&self, _alloc: Alloc<'a>) -> Result<ContentId, blaze_own::AString<'a>> {
                Ok(ContentId([self.0.load(core::sync::atomic::Ordering::SeqCst); 32]))
            }
            fn answer<'a, 'b>(
                &self,
                _probe: &CanonicalProbe<'_, '_>,
                _input_bytes: &mut dyn FnMut(&str) -> Option<&'b [u8]>,
                alloc: Alloc<'a>,
            ) -> Result<ProbeAnswer<'a>, blaze_own::AString<'a>> {
                Err(blaze_own::AString::from_str_in("unused", alloc))
            }
        }
        let mutable_state = blaze_own::Arc::new_in(core::sync::atomic::AtomicU8::new(0xaa), shared);
        let answerer_dyn: blaze_own::Arc<dyn ProbeAnswerer + Send + Sync, blaze_own::SharedAlloc<'static>> =
            blaze_own::Arc::new_in(MutableAnswerer(blaze_own::Share::share(&mutable_state)), shared);
        let records_dyn: blaze_own::Arc<dyn CProbeStore, blaze_own::SharedAlloc<'static>> =
            blaze_own::Arc::new_in(MemCProbeStore::new_in(shared), shared);
        let mutable_ready = CProbeSetting::Ready(CScriptProbes {
            answerer: answerer_dyn,
            #[cfg(target_os = "linux")]
            hermetic: None,
            records: records_dyn,
            sdk_dir: blaze_own::Arc::from_str_in("", shared),
            sdk_id: blaze_own::Arc::from_str_in("", shared),
            sdk_digest: [0; 32],
            clang_sha256: [0x99; 32],
        });
        let frozen_hex = dep_probe_identity_from_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&mutable_ready),
            None,
            heap.alloc(),
            shared,
        )
        .expect("initial frozen identity");
        revalidate_dep_probe_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&mutable_ready),
            None,
            frozen_hex,
            "sqlx-macros",
            heap.alloc(),
            shared,
        )
        .expect("unchanged live answerer must pass revalidation");

        // Simulate a live host ELF closure switch mid-compile (e.g. `/run/current-system` switch).
        mutable_state.store(0xbb, core::sync::atomic::Ordering::SeqCst);
        let drift_err = revalidate_dep_probe_setting(
            &cx,
            "aarch64-unknown-linux-gnu",
            &spawn,
            Some(&mutable_ready),
            None,
            frozen_hex,
            "sqlx-macros",
            heap.alloc(),
            shared,
        )
        .expect_err("mid-compile live answerer mutation must refuse publication");
        assert!(
            bstd::mem::format_in!(cx.frame(), "{drift_err}").as_str().contains("refusing to publish under stale key"),
            "unexpected drift error: {drift_err}"
        );

        // `MacroModule` task source/key invalidation: changing `probes_hex` MUST change BOTH
        // proc-macro and build-script `MacroModule` task sources and their `Tools::key`.
        let graph_source = ContentId([0x55; 32]);
        let subject = ContentId([0x66; 32]);
        let pm_base = crate::macros::part_source_with_files(graph_source, ContentId([0x77; 32]), subject);
        let pm_src_a = crate::macros::part_source_with_dep_probes(pm_base, hex_a.as_str());
        let pm_src_b = crate::macros::part_source_with_dep_probes(pm_base, hex_b.as_str());
        assert_ne!(pm_src_a, pm_base);
        assert_ne!(pm_src_a, pm_src_b, "changing probe digest must change proc-macro MacroModule source");

        // The build-script lookup's closure-keyed source (names.rs `Names::script_module_source`)
        // is what the probes are mixed onto.
        let bs_base = crate::script_modules::part_source(graph_source, subject, ContentId([0x77; 32]));
        let bs_src_a = crate::engine_scripts::script_module_task_source(
            bs_base,
            subject,
            &[(subject, crate::engine_scripts::PlannedProbe::Digest(hex_a))],
        );
        let bs_src_b = crate::engine_scripts::script_module_task_source(
            bs_base,
            subject,
            &[(subject, crate::engine_scripts::PlannedProbe::Digest(hex_b))],
        );
        assert_ne!(bs_src_a, bs_base);
        assert_ne!(bs_src_a, bs_src_b, "changing probe digest must change build-script MacroModule source");
        assert_eq!(
            crate::engine_scripts::script_module_task_source(bs_base, subject, &[]),
            bs_base,
            "units without dep build scripts must keep their original MacroModule task source"
        );
        let tools = blaze_engine::Tools([blaze_drive::Tool(ContentId([0x88; 32])); blaze_drive::key::KINDS]);
        let task_name = crate::script_modules::name(subject);
        assert_ne!(
            tools.key(task_name, &pm_src_a),
            tools.key(task_name, &pm_src_b),
            "changing probe digest must invalidate proc-macro MacroModule task key"
        );
        assert_ne!(
            tools.key(task_name, &bs_src_a),
            tools.key(task_name, &bs_src_b),
            "changing probe digest must invalidate build-script MacroModule task key"
        );
    }

    #[test]
    fn unit_has_dep_build_scripts_distinguishes_units_with_and_without_dep_scripts() {
        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let make_u = |pkg: u32, name: &str, kind: UnitKind<'static>, build_script: Option<u32>, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", deps, a);
            u.build_script = build_script.map(UnitId);
            u
        };

        // Units:
        // 0: plain_lib (Lib, no build script)
        // 1: ring_bs (BuildScript, no deps)
        // 2: ring_lib (Lib, build_script = Some(1))
        // 3: bs_plain (BuildScript, depends on 0: plain_lib)
        // 4: bs_with_ring (BuildScript, depends on 2: ring_lib)
        // 5: pm_plain (ProcMacro, depends on 0: plain_lib, no build script)
        // 6: pm_own_bs (ProcMacro, build_script = Some(1), depends on 0)
        // 7: pm_dep_ring (ProcMacro, depends on 2: ring_lib)
        let graph = make_graph(
            [
                make_u(0, "plain_lib", UnitKind::Lib, None, &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[]),
                make_u(2, "bs_plain", UnitKind::BuildScript, None, &[("plain_lib", 0)]),
                make_u(3, "bs_with_ring", UnitKind::BuildScript, None, &[("ring", 2)]),
                make_u(4, "pm_plain", UnitKind::ProcMacro, None, &[("plain_lib", 0)]),
                make_u(5, "pm_own_bs", UnitKind::ProcMacro, Some(1), &[("plain_lib", 0)]),
                make_u(6, "pm_dep_ring", UnitKind::ProcMacro, None, &[("ring", 2)]),
            ]
            .into(),
            a,
        );

        let shared = blaze_own::testing::heap().shared();
        // Passing `None` for `wasm_graph` MUST return `Err(WasmGraphMissing)` rather than
        // silently scanning the host graph (wasm64 target-gated deps can differ from host).
        let missing_wg = unit_has_dep_build_scripts(&graph, None, UnitId(3), false, shared)
            .expect_err("missing wasm_graph must return Err instead of scanning host graph");
        assert_eq!(missing_wg.kind, crate::scripts::ProbeErrorKind::WasmGraphMissing);

        assert!(!unit_has_dep_build_scripts(&graph, Some(&graph), UnitId(3), false, shared).expect("bs_plain"));
        assert!(unit_has_dep_build_scripts(&graph, Some(&graph), UnitId(4), false, shared).expect("bs_with_ring"));
        assert!(!unit_has_dep_build_scripts(&graph, Some(&graph), UnitId(5), true, shared).expect("pm_plain"));
        assert!(unit_has_dep_build_scripts(&graph, Some(&graph), UnitId(6), true, shared).expect("pm_own_bs"));
        assert!(unit_has_dep_build_scripts(&graph, Some(&graph), UnitId(7), true, shared).expect("pm_dep_ring"));

        // When a `wasm_graph` is supplied and does NOT contain the requested root unit,
        // `unit_has_dep_build_scripts` MUST return `Err(WasmRootMissing)` instead of falling back.
        let empty_wasm_graph = make_graph([make_u(0, "plain_lib", UnitKind::Lib, None, &[])].into(), a);
        let bs_err = unit_has_dep_build_scripts(&graph, Some(&empty_wasm_graph), UnitId(4), false, shared)
            .expect_err("missing BuildScript root in wasm_graph must return Err");
        assert_eq!(bs_err.kind, crate::scripts::ProbeErrorKind::WasmRootMissing);
        assert!(
            bs_err.detail.as_str().contains("bs_with_ring"),
            "error should name the missing build-script root: {}",
            bs_err.detail.as_str()
        );
        let pm_err = unit_has_dep_build_scripts(&graph, Some(&empty_wasm_graph), UnitId(7), true, shared)
            .expect_err("missing ProcMacro root in wasm_graph must return Err");
        assert_eq!(pm_err.kind, crate::scripts::ProbeErrorKind::WasmRootMissing);
        assert!(
            pm_err.detail.as_str().contains("pm_dep_ring"),
            "error should name the missing proc-macro root: {}",
            pm_err.detail.as_str()
        );
    }

    #[test]
    fn macros_list_isolates_probe_failures_and_refuses_planned_drift() {
        let frame = Frame::with_reserve(8 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let make_u = |pkg: u32, name: &str, kind: UnitKind<'static>, build_script: Option<u32>, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", deps, a);
            u.version = Text::from_str_in("0.1.0", a);
            u.build_script = build_script.map(UnitId);
            u.cfg.push(CfgAtom::flag("debug_assertions", a));
            if matches!(u.kind, UnitKind::ProcMacro) {
                u.cfg.push(CfgAtom::flag("proc_macro", a));
            }
            u.cfg.sort();
            u
        };
        let graph = make_graph(
            [
                make_u(0, "plain-lib", UnitKind::Lib, None, &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[]),
                make_u(2, "pm-plain", UnitKind::ProcMacro, None, &[("plain_lib", 0)]),
                make_u(3, "pm-dep-ring", UnitKind::ProcMacro, None, &[("ring", 2)]),
            ]
            .into(),
            a,
        );
        let target = blaze_unit_graph::TargetDesc::new(
            "x86_64-unknown-linux-gnu",
            blaze_own::Vec::new_in(a),
            a,
        );
        let encoded = blaze_unit_graph::record::encode(&graph, &target, &target, a).expect("encode graph");
        let sections = crate::graph_payload::Sections {
            graph: &encoded,
            list: &[],
            wasm_graph: &encoded,
        };

        let lock_text = b"version = 4\n\n\
[[package]]\nname = \"plain-lib\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\n\n\
[[package]]\nname = \"ring\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"2222222222222222222222222222222222222222222222222222222222222222\"\n\n\
[[package]]\nname = \"pm-plain\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"3333333333333333333333333333333333333333333333333333333333333333\"\n\n\
[[package]]\nname = \"pm-dep-ring\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"4444444444444444444444444444444444444444444444444444444444444444\"\n";
        let heap = blaze_own::testing::heap();
        let lock = crate::fetch::Lockfile::read(lock_text, heap, &frame).expect("parse lockfile");
        let rows = crate::sweep::Rows::new_in(&frame);
        let place = crate::macros::Place { home: None, checkout: "", members: None, rows: &rows };
        let empty_modules = Path::new("/nonexistent-blaze-test-modules-dir");

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(42, bstd::io::Limits::USUAL));
        let cx = io
            .cx(core::time::Duration::from_secs(10), bstd::mem::TASK_FRAME)
            .expect("sim cx");
        let fetch_env = crate::fetch::FetchEnv {
            clock: io.need_clock().expect("sim clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("sim fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap,
        };
        let shared_probes = crate::scripts::SharedCommandProbes::new();
        let probes = shared_probes.with_env(&fetch_env);

        let pm_plain_subj = crate::macros::subject_of("pm-plain", "0.1.0");
        let pm_dep_subj = crate::macros::subject_of("pm-dep-ring", "0.1.0");

        // Case 1: Planned probe failure on `pm-dep-ring` (`UnitId(4)`) MUST be isolated to
        // `pm-dep-ring`, leaving unrelated `pm-plain` listed as `Ok(ListedMacro { dep_probes: None, .. })`.
        let planned_failed = [(
            UnitId(4),
            crate::engine_scripts::PlannedProbe::Failed(crate::scripts::ProbeSetupError::from_str(
                crate::scripts::ProbeErrorKind::SpawnPinsOpen,
                "simulated spawn pin failure",
                heap.shared(),
            )),
        )];
        let listed_fail = crate::macros::list(
            &cx,
            sections,
            &lock,
            empty_modules,
            &place,
            Some(probes),
            Some(&planned_failed),
            a,
        )
        .expect("list must isolate per-macro probe failures");
        let plain_res = listed_fail.iter().find(|(s, _)| *s == pm_plain_subj).expect("pm-plain");
        assert!(
            matches!(&plain_res.1, Ok(m) if m.dep_probes.is_none()),
            "unrelated proc-macro must stay Ok without dep_probes"
        );
        let dep_res = listed_fail.iter().find(|(s, _)| *s == pm_dep_subj).expect("pm-dep-ring");
        assert!(
            matches!(
                &dep_res.1,
                Err(crate::macros::MacroListFailure::Probes(e)) if e.kind == crate::scripts::ProbeErrorKind::SpawnPinsOpen
            ),
            "dependent proc-macro must carry its planned probe failure"
        );

        // Case 2: Stale planned digest on `pm-dep-ring` (`UnitId(4)`) MUST be refused with `PlannedDrift`
        // rather than silently compiling/filing a different live probe identity under the planned
        // task key — while still keeping `pm-plain` unaffected.
        let stale_hex = Hex64(*b"0000000000000000000000000000000000000000000000000000000000000000");
        let planned_stale = [(UnitId(4), crate::engine_scripts::PlannedProbe::Digest(stale_hex))];
        let listed_drift = crate::macros::list(
            &cx,
            sections,
            &lock,
            empty_modules,
            &place,
            Some(probes),
            Some(&planned_stale),
            a,
        )
        .expect("list must isolate planned-drift refusal");
        let plain_res2 = listed_drift.iter().find(|(s, _)| *s == pm_plain_subj).expect("pm-plain");
        assert!(matches!(&plain_res2.1, Ok(m) if m.dep_probes.is_none()));
        let dep_res2 = listed_drift.iter().find(|(s, _)| *s == pm_dep_subj).expect("pm-dep-ring");
        assert!(
            matches!(
                &dep_res2.1,
                Err(crate::macros::MacroListFailure::Probes(e)) if e.kind == crate::scripts::ProbeErrorKind::PlannedDrift
            ),
            "drifted live probe identity must be refused with PlannedDrift"
        );
    }

    #[test]
    fn duplicate_proc_macro_subjects_aggregate_probes_without_false_planned_drift() {
        let frame = Frame::with_reserve(8 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let make_u = |pkg: u32, name: &str, kind: UnitKind<'static>, build_script: Option<u32>, features: &[&str], deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", deps, a);
            u.version = Text::from_str_in("0.1.0", a);
            u.build_script = build_script.map(UnitId);
            for &feat in features {
                u.features.push(Text::from_str_in(feat, a));
                u.cfg.push(CfgAtom::pair("feature", feat, a));
            }
            u.cfg.push(CfgAtom::flag("debug_assertions", a));
            if matches!(u.kind, UnitKind::ProcMacro) {
                u.cfg.push(CfgAtom::flag("proc_macro", a));
            }
            u.cfg.sort();
            u
        };

        // Two distinct `UnitKind::ProcMacro` units sharing the SAME `(name, version)` ("pm-dup" 0.1.0):
        // - Unit 3: feature "with-ring" -> depends on `ring` (HAS dependency build script)
        // - Unit 4: feature "plain" -> depends on `plain-lib` (NO dependency build script)
        let graph_dep_first = make_graph(
            [
                make_u(0, "plain-lib", UnitKind::Lib, None, &[], &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[], &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[], &[]),
                make_u(2, "pm-dup", UnitKind::ProcMacro, None, &["with-ring"], &[("ring", 2)]),
                make_u(2, "pm-dup", UnitKind::ProcMacro, None, &["plain"], &[("plain_lib", 0)]),
            ]
            .into(),
            a,
        );
        let graph_plain_first = make_graph(
            [
                make_u(0, "plain-lib", UnitKind::Lib, None, &[], &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[], &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[], &[]),
                make_u(2, "pm-dup", UnitKind::ProcMacro, None, &["plain"], &[("plain_lib", 0)]),
                make_u(2, "pm-dup", UnitKind::ProcMacro, None, &["with-ring"], &[("ring", 2)]),
            ]
            .into(),
            a,
        );

        let lock_text = b"version = 4\n\n\
[[package]]\nname = \"plain-lib\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\n\n\
[[package]]\nname = \"ring\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"2222222222222222222222222222222222222222222222222222222222222222\"\n\n\
[[package]]\nname = \"pm-dup\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"5555555555555555555555555555555555555555555555555555555555555555\"\n";
        let heap = blaze_own::testing::heap();
        let lock = crate::fetch::Lockfile::read(lock_text, heap, &frame).expect("parse lockfile");
        let rows = crate::sweep::Rows::new_in(&frame);
        let place = crate::macros::Place { home: None, checkout: "", members: None, rows: &rows };
        let empty_modules = Path::new("/nonexistent-blaze-test-modules-dir");

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(78, bstd::io::Limits::USUAL));
        let cx = io
            .cx(core::time::Duration::from_secs(10), bstd::mem::TASK_FRAME)
            .expect("sim cx");
        let fetch_env = crate::fetch::FetchEnv {
            clock: io.need_clock().expect("sim clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("sim fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap,
        };
        let shared_probes = crate::scripts::SharedCommandProbes::new();
        let probes = shared_probes.with_env(&fetch_env);
        let pm_dup_subj = crate::macros::subject_of("pm-dup", "0.1.0");
        let target = blaze_unit_graph::TargetDesc::new(
            "x86_64-unknown-linux-gnu",
            blaze_own::Vec::new_in(a),
            a,
        );

        for (label, graph, expected_dep_uid) in [
            ("dep-first", &graph_dep_first, UnitId(3)),
            ("plain-first", &graph_plain_first, UnitId(4)),
        ] {
            let planned = crate::engine_scripts::classify_dep_probe_tags(
                &cx,
                graph,
                Some(graph),
                true,
                &[],
                None,
                probes,
                &frame,
            );
            assert_eq!(planned.proc_macros.len(), 1, "{label}: subject table must contain pm-dup");
            assert_eq!(planned.proc_macros[0].0, pm_dup_subj);
            assert_eq!(planned.proc_macro_units.len(), 1, "{label}: only the dep-script unit gets a planned probe entry");
            assert_eq!(planned.proc_macro_units[0].0, expected_dep_uid);
            let live_hex = planned.digest().expect("planned digest");

            let encoded = blaze_unit_graph::record::encode(graph, &target, &target, a).expect("encode graph");
            let sections = crate::graph_payload::Sections {
                graph: &encoded,
                list: &[],
                wasm_graph: &encoded,
            };
            let listed = crate::macros::list(
                &cx,
                sections,
                &lock,
                empty_modules,
                &place,
                Some(probes),
                Some(planned.proc_macro_units.as_slice()),
                a,
            )
            .expect("macros::list must succeed for duplicate subjects");
            assert_eq!(listed.len(), 2, "{label}: both duplicate units must be listed");
            // Neither unit may hit `PlannedDrift`!
            assert!(
                listed.iter().all(|(s, r)| *s == pm_dup_subj && r.is_ok()),
                "{label}: neither duplicate unit may fail with PlannedDrift"
            );
            // Deterministic sort puts the probe-dependent unit FIRST (rank 1) and the plain unit
            // SECOND (rank 2), so `macros::run`'s `partition_point` matches `planned.proc_macros`.
            assert!(
                matches!(&listed[0].1, Ok(m) if m.dep_probes == Some(live_hex)),
                "{label}: first duplicate entry must carry dep_probes = Some(live_hex)"
            );
            assert!(
                matches!(&listed[1].1, Ok(m) if m.dep_probes.is_none()),
                "{label}: second duplicate entry must stay Ok with dep_probes = None"
            );
        }

        // Also verify that if the second duplicate unit fails (missing wasm root), `classify_dep_probe_tags`
        // does NOT drop its error when the first duplicate unit succeeded with `Digest`!
        let partial_wasm = make_graph(
            [
                make_u(0, "plain-lib", UnitKind::Lib, None, &[], &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[], &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[], &[]),
                make_u(2, "pm-dup", UnitKind::ProcMacro, None, &["with-ring"], &[("ring", 2)]),
            ]
            .into(),
            a,
        );
        let planned_err = crate::engine_scripts::classify_dep_probe_tags(
            &cx,
            &graph_dep_first,
            Some(&partial_wasm),
            true,
            &[],
            None,
            probes,
            &frame,
        );
        assert_eq!(planned_err.proc_macro_units.len(), 2, "both units must be classified (first Digest, second Failed)");
        assert!(
            matches!(
                planned_err.proc_macros.first(),
                Some((s, crate::engine_scripts::PlannedProbe::Failed(e)))
                    if *s == pm_dup_subj && e.kind == crate::scripts::ProbeErrorKind::WasmRootMissing
            ),
            "error on second duplicate unit must win over first duplicate's Digest"
        );
    }

    #[test]
    fn find_wasm_root_unit_rejects_inexact_features_and_host_feature_side() {
        let frame = Frame::with_reserve(4 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        use blaze_unit_graph::HostFeatureSide;
        let make_u = |pkg: u32,
                      name: &str,
                      kind: UnitKind<'static>,
                      for_host: bool,
                      feature_side: HostFeatureSide,
                      build_script: Option<u32>,
                      feats: &[&str]|
         -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", &[], a);
            u.for_host = for_host;
            u.feature_side = feature_side;
            u.build_script = build_script.map(UnitId);
            for &f in feats {
                u.features.push(Text::from_str_in(f, a));
            }
            u
        };

        // Host graph:
        // 0: foo BuildScript (features=["std"], Target side)
        // 1: foo Lib (for_host=false, build_script=Some(0))
        // 2: my-macro ProcMacro (features=["macros"])
        // 3: libc BuildScript (features=["default", "std"], Host side)
        // 4: libc Lib (for_host=true, build_script=Some(3))
        let host_graph = make_graph(
            [
                make_u(1, "foo", UnitKind::BuildScript, true, HostFeatureSide::Target, None, &["std"]),
                make_u(1, "foo", UnitKind::Lib, false, HostFeatureSide::Target, Some(0), &["std"]),
                make_u(2, "my-macro", UnitKind::ProcMacro, true, HostFeatureSide::Host, None, &["macros"]),
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "std"]),
                make_u(3, "libc", UnitKind::Lib, true, HostFeatureSide::Host, Some(3), &["default", "std"]),
            ]
            .into(),
            a,
        );

        // Wasm graph 1: same package & kind, WRONG features (missing "std" / wrong feature "other").
        let wg_wrong_feats = make_graph(
            [
                make_u(1, "foo", UnitKind::BuildScript, true, HostFeatureSide::Target, None, &["other"]),
                make_u(1, "foo", UnitKind::Lib, false, HostFeatureSide::Target, Some(0), &["other"]),
                make_u(2, "my-macro", UnitKind::ProcMacro, true, HostFeatureSide::Host, None, &[]),
            ]
            .into(),
            a,
        );
        let bs_feat_err = locate_root_in_wasm_graph(&host_graph, &wg_wrong_feats, UnitId(0), CompileMode::BuildScript, a)
            .expect_err("BuildScript missing requested features in wasm_graph must be refused");
        assert!(
            bstd::mem::format_in!(&frame, "{bs_feat_err}").as_str().contains("produced no"),
            "unexpected error: {bs_feat_err}"
        );
        let pm_feat_err = locate_root_in_wasm_graph(&host_graph, &wg_wrong_feats, UnitId(2), CompileMode::ProcMacro, a)
            .expect_err("ProcMacro missing requested features in wasm_graph must be refused");
        assert!(
            bstd::mem::format_in!(&frame, "{pm_feat_err}").as_str().contains("produced no"),
            "unexpected error: {pm_feat_err}"
        );

        // Wasm graph 2: same package & kind & exact features, WRONG HostFeatureSide
        // (Host instead of Target).
        let wg_wrong_side = make_graph(
            [
                make_u(1, "foo", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["std"]),
                make_u(1, "foo", UnitKind::Lib, true, HostFeatureSide::Host, Some(0), &["std"]),
            ]
            .into(),
            a,
        );
        let bs_side_err = locate_root_in_wasm_graph(&host_graph, &wg_wrong_side, UnitId(0), CompileMode::BuildScript, a)
            .expect_err("wrong HostFeatureSide BuildScript in wasm_graph must be refused");
        assert!(
            bstd::mem::format_in!(&frame, "{bs_side_err}").as_str().contains("produced no"),
            "unexpected error: {bs_side_err}"
        );

        // Wasm graph 3 (Wave 14 PR 3 regression): orphan `libc` BuildScript with NO server unit
        // (`saw_server == false`) and explicit `feature_side = HostFeatureSide::Host` MUST match
        // host_graph's Host-side `libc` BuildScript, and MUST NOT match a Target-side root.
        let wg_orphan_host = make_graph(
            [
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "std"]),
                make_u(1, "foo", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["std"]),
            ]
            .into(),
            a,
        );
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &wg_orphan_host, UnitId(3), CompileMode::BuildScript, a)
                .expect("orphan Host-side libc BuildScript in wasm_graph must match"),
            UnitId(0)
        );
        let orphan_wrong_side_err = locate_root_in_wasm_graph(&host_graph, &wg_orphan_host, UnitId(0), CompileMode::BuildScript, a)
            .expect_err("orphan Host-side foo BuildScript must be refused for Target-side root");
        assert!(
            bstd::mem::format_in!(&frame, "{orphan_wrong_side_err}").as_str().contains("produced no"),
            "unexpected error: {orphan_wrong_side_err}"
        );

        // Wasm graph 4 (libc 0.2.191 / rustix regression): WASI-only target dep adds `extra_traits`
        // onto `libc (BuildScript, Host)` -> `["default", "extra_traits", "std"]`, and `wasi_extra`
        // onto `my-macro (ProcMacro, Host)` -> `["macros", "wasi_extra"]`. Unique supersets on the
        // exact same `HostFeatureSide` MUST resolve cleanly.
        let wg_superset = make_graph(
            [
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "extra_traits", "std"]),
                make_u(2, "my-macro", UnitKind::ProcMacro, true, HostFeatureSide::Host, None, &["macros", "wasi_extra"]),
                make_u(1, "foo", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["extra", "std"]),
            ]
            .into(),
            a,
        );
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &wg_superset, UnitId(3), CompileMode::BuildScript, a)
                .expect("WASI-added extra_traits superset on Host-side libc BuildScript must match"),
            UnitId(0)
        );
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &wg_superset, UnitId(2), CompileMode::ProcMacro, a)
                .expect("WASI-added superset on ProcMacro must match"),
            UnitId(1)
        );
        // Negative 1: wrong HostFeatureSide (Host vs Target) MUST still fail closed even for a superset.
        let superset_wrong_side = locate_root_in_wasm_graph(&host_graph, &wg_superset, UnitId(0), CompileMode::BuildScript, a)
            .expect_err("Host-side superset must be refused for Target-side root");
        assert!(
            bstd::mem::format_in!(&frame, "{superset_wrong_side}").as_str().contains("produced no"),
            "unexpected error: {superset_wrong_side}"
        );

        // Negative 2: missing requested feature (`["default", "missing", "std"]` vs `["default", "extra_traits", "std"]`)
        // MUST still fail closed.
        let host_missing_feat = make_graph(
            [
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "missing", "std"]),
            ]
            .into(),
            a,
        );
        let missing_feat_err = locate_root_in_wasm_graph(&host_missing_feat, &wg_superset, UnitId(0), CompileMode::BuildScript, a)
            .expect_err("missing requested feature must be refused even when wasm has extra features");
        assert!(
            bstd::mem::format_in!(&frame, "{missing_feat_err}").as_str().contains("produced no"),
            "unexpected error: {missing_feat_err}"
        );

        // Negative 3: two distinct superset units on the same `(package, kind, side)` MUST fail
        // closed as ambiguous.
        let wg_ambiguous = make_graph(
            [
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "extra_a", "std"]),
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "extra_b", "std"]),
            ]
            .into(),
            a,
        );
        let ambig_err = locate_root_in_wasm_graph(&host_graph, &wg_ambiguous, UnitId(3), CompileMode::BuildScript, a)
            .expect_err("multiple superset units must fail closed as ambiguous");
        assert!(
            bstd::mem::format_in!(&frame, "{ambig_err}").as_str().contains("ambiguous"),
            "unexpected error: {ambig_err}"
        );

        // Exact match is preferred when both an exact match and a strict superset exist.
        let wg_exact_and_superset = make_graph(
            [
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "extra_traits", "std"]),
                make_u(3, "libc", UnitKind::BuildScript, true, HostFeatureSide::Host, None, &["default", "std"]),
            ]
            .into(),
            a,
        );
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &wg_exact_and_superset, UnitId(3), CompileMode::BuildScript, a)
                .expect("unique exact match must win over strict superset"),
            UnitId(1)
        );

        // Exact match on package + kind + side + features succeeds.
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &host_graph, UnitId(0), CompileMode::BuildScript, a)
                .expect("exact BuildScript root must match"),
            UnitId(0)
        );
        assert_eq!(
            locate_root_in_wasm_graph(&host_graph, &host_graph, UnitId(2), CompileMode::ProcMacro, a)
                .expect("exact ProcMacro root must match"),
            UnitId(2)
        );
    }

    /// End-to-end `Resolution::new` + `Resolution::for_host_units` regression for the `libc 0.2.191`
    /// / `rustix` failure: on Linux host, `rustix_like`'s `libc` dep is optional and off so
    /// `libc (BuildScript, Host)` resolves with `["default", "std"]`; on `wasm64-blaze-wasip1`,
    /// `rustix_like`'s WASI-gated non-optional `libc` dep activates `libc?/extra_traits`, unifying
    /// `["default", "extra_traits", "std"]` onto `libc (BuildScript, Host)`.
    /// Includes a negative control removing the WASI-gated `libc` edge to prove causality.
    #[test]
    fn locate_root_in_wasm_graph_resolves_wasi_unified_libc_feature_superset_via_resolution() {
        use blaze_manifest::layout::DepKind;
        use blaze_unit_graph::{
            Ask, Dep, DepSource, FeatureDef, FeatureValue, HostFeatureSide, HostUnitAsk,
            HostUnitKind, Lib, PackageMeta, Platform, Resolution, Resolver, TargetDesc,
        };

        let frame = Frame::with_reserve(8 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let t = |s: &str| Text::from_str_in(s, a);

        let lock_text = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [
 \"host_user\",
 \"rustix_like\",
]

[[package]]
name = \"host_user\"
version = \"0.1.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"1111111111111111111111111111111111111111111111111111111111111111\"
dependencies = [
 \"libc\",
]

[[package]]
name = \"libc\"
version = \"0.2.191\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"2222222222222222222222222222222222222222222222222222222222222222\"

[[package]]
name = \"rustix_like\"
version = \"0.38.44\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"3333333333333333333333333333333333333333333333333333333333333333\"
dependencies = [
 \"libc\",
]
";
        let lock = Lock::read(lock_text.as_bytes(), a).expect("parse lock");
        let app_id = lock.named("app").next().expect("app");
        let host_user_id = lock.named("host_user").next().expect("host_user");
        let libc_id = lock.named("libc").next().expect("libc");
        let rustix_id = lock.named("rustix_like").next().expect("rustix_like");

        let linux_desc = {
            let mut cfg = OwnVec::new_in(a);
            cfg.push(CfgAtom::pair("target_os", "linux", a));
            cfg.push(CfgAtom::pair("target_arch", "aarch64", a));
            cfg.push(CfgAtom::pair("target_family", "unix", a));
            TargetDesc::new("aarch64-unknown-linux-gnu", cfg, a)
        };
        let wasi_desc = {
            let mut cfg = OwnVec::new_in(a);
            cfg.push(CfgAtom::pair("target_os", "wasi", a));
            cfg.push(CfgAtom::pair("target_env", "p1", a));
            cfg.push(CfgAtom::pair("target_arch", "wasm64", a));
            TargetDesc::new(WASM64_TARGET, cfg, a)
        };

        let mk_feat = |name: &str, vals: &[&str]| -> FeatureDef<'_> {
            let mut vs = OwnVec::new_in(a);
            for &v in vals {
                vs.push(FeatureValue::parse(v, a));
            }
            FeatureDef { name: t(name), values: vs }
        };
        let mk_dep = |name: &str, kind: DepKind, platform: Option<&str>, optional: bool, default_features: bool| -> Dep<'_> {
            Dep {
                key: t(name),
                package: t(name),
                kind,
                platform: platform.map(|p| Platform::parse(p, a)),
                optional,
                default_features,
                features: OwnVec::new_in(a),
                source: DepSource::Registry { req: None },
            }
        };
        fn mk_pkg<'a>(
            name: &str,
            has_build: bool,
            feats: &mut [FeatureDef<'a>],
            deps: OwnVec<Dep<'a>, Alloc<'a>>,
            a: Alloc<'a>,
        ) -> Package<'a> {
            feats.sort_by(|x, y| x.name.as_str().cmp(y.name.as_str()));
            let mut fvec = OwnVec::with_capacity_in(feats.len(), a);
            for f in feats.iter() {
                fvec.push(f.clone());
            }
            Package {
                name: Text::from_str_in(name, a),
                edition: edition::PackageEdition::of_manifest("2021").expect("2021"),
                lib: Some(Lib {
                    crate_name: Text::from_str_in(name, a),
                    root: Text::from_str_in("src/lib.rs", a),
                    proc_macro: false,
                }),
                bins: OwnVec::new_in(a),
                extras: OwnVec::new_in(a),
                build: has_build.then(|| Text::from_str_in("build.rs", a)),
                links: None,
                features: fvec,
                deps,
                meta: PackageMeta::unstated(a),
                patched_from: OwnVec::new_in(a),
            }
        }

        let resolve_pair = |with_wasi_libc_edge: bool| -> (UnitGraph<'_>, UnitGraph<'_>) {
            let mut app_deps = OwnVec::new_in(a);
            app_deps.push(mk_dep("host_user", DepKind::Build, None, false, true));
            app_deps.push(mk_dep("rustix_like", DepKind::Build, None, false, true));
            let app_pkg = mk_pkg("app", true, &mut [], app_deps, a);

            let mut host_user_deps = OwnVec::new_in(a);
            host_user_deps.push(mk_dep("libc", DepKind::Normal, None, false, true));
            let host_user_pkg = mk_pkg("host_user", false, &mut [], host_user_deps, a);

            let mut libc_feats = [
                mk_feat("default", &["std"]),
                mk_feat("extra_traits", &[]),
                mk_feat("std", &[]),
            ];
            let libc_pkg = mk_pkg("libc", true, &mut libc_feats, OwnVec::new_in(a), a);

            let mut rustix_deps = OwnVec::new_in(a);
            rustix_deps.push(mk_dep("libc", DepKind::Normal, Some("cfg(target_os = \"linux\")"), true, false));
            if with_wasi_libc_edge {
                rustix_deps.push(mk_dep("libc", DepKind::Normal, Some("cfg(target_os = \"wasi\")"), false, false));
            }
            let mut rustix_feats = [
                mk_feat("default", &["std", "libc-extra-traits"]),
                mk_feat("libc", &["dep:libc"]),
                mk_feat("libc-extra-traits", &["libc?/extra_traits"]),
                mk_feat("std", &["libc?/std"]),
            ];
            let rustix_pkg = mk_pkg("rustix_like", false, &mut rustix_feats, rustix_deps, a);

            let mut ask_roots = OwnVec::new_in(a);
            ask_roots.push(app_id);
            let ask = Ask { roots: ask_roots, features: OwnVec::new_in(a), all_features: false, no_default_features: false, tests: false };
            let mut host_res = Resolution::new(&lock, &linux_desc, &linux_desc, &ask, Resolver::V2, a);
            host_res.member(app_id, app_pkg).expect("app");
            host_res.package(host_user_id, Some(host_user_pkg)).expect("host_user");
            host_res.package(libc_id, Some(libc_pkg)).expect("libc");
            host_res.package(rustix_id, Some(rustix_pkg)).expect("rustix_like");
            let host_graph = match host_res.pass().expect("host pass") {
                GraphPass::Done(g) => g,
                _ => panic!("expected Done on Linux host resolution"),
            };

            let mut wasm_roots: AVec<'_, HostUnitAsk<'_>> = OwnVec::new_in(a);
            for (idx, unit) in host_graph.units.iter().enumerate() {
                let kind = match unit.kind {
                    UnitKind::BuildScript => HostUnitKind::BuildScript,
                    UnitKind::ProcMacro => HostUnitKind::ProcMacro,
                    _ => continue,
                };
                let uid = u32::try_from(idx).expect("uid fits");
                let mut features: AVec<'_, Text<'_>> = OwnVec::with_capacity_in(unit.features.len(), a);
                for feat in unit.features.iter() {
                    features.push(t(feat.as_str()));
                }
                wasm_roots.push(HostUnitAsk {
                    package: unit.package,
                    kind,
                    side: host_graph.host_unit_side(UnitId(uid)),
                    features,
                });
            }
            let mut wasm_res = Resolution::for_host_units(&lock, &wasi_desc, wasm_roots, host_graph.resolver, a);
            host_res.move_packages_into(&mut wasm_res).expect("move packages");
            let wasm_graph = match wasm_res.pass().expect("wasm64 pass") {
                GraphPass::Done(g) => g,
                _ => panic!("expected Done on wasm64 resolution"),
            };
            (host_graph, wasm_graph)
        };

        // Positive case: WASI-gated non-optional `rustix_like -> libc` activates `libc?/extra_traits`.
        let (host_with, wasm_with) = resolve_pair(true);
        let host_libc_bs = UnitId(
            u32::try_from(
                host_with
                    .units
                    .iter()
                    .position(|u| u.package == libc_id && u.kind == UnitKind::BuildScript)
                    .expect("host libc BuildScript"),
            )
            .expect("uid"),
        );
        assert_eq!(host_with.host_unit_side(host_libc_bs), HostFeatureSide::Host);
        let host_feats: std::vec::Vec<&str> = host_with.units[host_libc_bs.index()].features.iter().map(|f| f.as_str()).collect();
        assert_eq!(host_feats.as_slice(), &["default", "std"]);

        let wasm_libc_bs = locate_root_in_wasm_graph(&host_with, &wasm_with, host_libc_bs, CompileMode::BuildScript, a)
            .expect("WASI-unified libc BuildScript feature superset must locate cleanly");
        assert_eq!(wasm_with.host_unit_side(wasm_libc_bs), HostFeatureSide::Host);
        let wasm_feats: std::vec::Vec<&str> = wasm_with.units[wasm_libc_bs.index()].features.iter().map(|f| f.as_str()).collect();
        assert_eq!(wasm_feats.as_slice(), &["default", "extra_traits", "std"]);

        let superset_digest = script_unit::script_deps_digest(&host_with, Some(&wasm_with), &lock, host_libc_bs, |_| None)
            .expect("digest ok")
            .expect("WASI-added extra_traits on zero-dep libc must still produce a Rule 21 deps digest");

        // Negative control: removing the WASI-gated `rustix_like -> libc` edge produces exact
        // `["default", "std"]` in `wasm_graph` and `None` deps digest (proving causality & Rule 21).
        let (host_without, wasm_without) = resolve_pair(false);
        let host_libc_bs_exact = UnitId(
            u32::try_from(
                host_without
                    .units
                    .iter()
                    .position(|u| u.package == libc_id && u.kind == UnitKind::BuildScript)
                    .expect("host libc BuildScript without WASI edge"),
            )
            .expect("uid"),
        );
        let wasm_libc_bs_exact = locate_root_in_wasm_graph(&host_without, &wasm_without, host_libc_bs_exact, CompileMode::BuildScript, a)
            .expect("exact libc BuildScript must locate cleanly");
        let wasm_exact_feats: std::vec::Vec<&str> =
            wasm_without.units[wasm_libc_bs_exact.index()].features.iter().map(|f| f.as_str()).collect();
        assert_eq!(wasm_exact_feats.as_slice(), &["default", "std"]);
        let exact_digest = script_unit::script_deps_digest(&host_without, Some(&wasm_without), &lock, host_libc_bs_exact, |_| None)
            .expect("digest ok");
        assert_eq!(exact_digest, None, "exact zero-dep libc match must stay None");
        assert_ne!(Some(superset_digest), exact_digest);
    }

    #[test]
    fn lookup_cached_build_script_module_propagates_store_and_digest_errors() {
        let scratch = ScratchDir::new("cache-lookup");
        let frame = Frame::with_reserve(256 << 10, Tag::Other).expect("frame");
        let heap = blaze_own::testing::heap();

        // 1. Clean empty store -> explicit Ok(None) cache miss.
        let empty_store = scratch.mkdir("empty-store");
        let miss = lookup_cached_build_script_module(
            &empty_store,
            "ring",
            "0.17.14",
            &["alloc"],
            None,
            Some("deadbeef"),
            heap.alloc(),
        )
        .expect("empty store must return Ok(None)");
        assert!(miss.is_none());

        // 2. Corrupt/unreadable module store (a regular file at `build-script/modules`) -> Err.
        let corrupt_store = scratch.join("corrupt-store");
        scratch.write("corrupt-store/build-script/modules", b"not-a-dir");
        let store_err = lookup_cached_build_script_module(
            &corrupt_store,
            "ring",
            "0.17.14",
            &["alloc"],
            None,
            Some("deadbeef"),
            heap.alloc(),
        )
        .expect_err("unreadable/corrupt build-script module store must propagate Err");
        assert!(
            bstd::mem::format_in!(&frame, "{store_err}").as_str().contains("looking up cached build-script module"),
            "unexpected store error: {store_err}"
        );

        // 3. Cached record dir present with valid identity but missing `wasm-sha256` -> Err (NOT cache miss!).
        let id = blaze_toolchain::PINNED;
        let identity = bstd::mem::format_in!(
            &frame,
            "{}\nname ring\nversion 0.17.14\nfeatures alloc\ndeps deadbeef\ntoolchain {id}\nwasm-target {WASM64_TARGET}\n{}\nbuilder blaze-wasm64\n",
            script_unit::WASM_MODULE_HEADER,
            script_unit::shim_line(),
        );
        scratch.write("empty-store/build-script/modules/cached-ring-rec/identity", identity.as_str());
        scratch.write("empty-store/build-script/modules/cached-ring-rec/module.wasm", b"\0asm\x01\0\0\0");
        let digest_err = lookup_cached_build_script_module(
            &empty_store,
            "ring",
            "0.17.14",
            &["alloc"],
            None,
            Some("deadbeef"),
            heap.alloc(),
        )
        .expect_err("missing wasm-sha256 in existing cached module dir must propagate Err");
        assert!(
            bstd::mem::format_in!(&frame, "{digest_err}").as_str().contains("reading wasm-sha256"),
            "unexpected digest error: {digest_err}"
        );

        // 4. Writing `wasm-sha256` makes lookup return Ok(Some(digest)).
        scratch.write("empty-store/build-script/modules/cached-ring-rec/wasm-sha256", "abcd1234\n");
        let hit = lookup_cached_build_script_module(
            &empty_store,
            "ring",
            "0.17.14",
            &["alloc"],
            None,
            Some("deadbeef"),
            heap.alloc(),
        )
        .expect("valid cached module must succeed")
        .expect("valid cached module must hit");
        assert_eq!(hit.as_str(), "abcd1234");
    }

    #[test]
    fn member_script_files_digest_propagates_io_errors_instead_of_downgrading_to_none() {
        let scratch = ScratchDir::new("member-digest");
        let frame = Frame::with_reserve(256 << 10, Tag::Other).expect("frame");
        scratch.write("good-member/Cargo.toml", "[package]\nname = \"good\"\nversion = \"0.1.0\"\n");
        scratch.write("good-member/build.rs", "fn main() {}\n");

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let unreadable_manifest = scratch.write(
                "unreadable-member/Cargo.toml",
                "[package]\nname = \"bad\"\nversion = \"0.1.0\"\n",
            );
            let set_mode = |m: u32| std::fs::set_permissions(&unreadable_manifest, std::fs::Permissions::from_mode(m));
            set_mode(0o000).expect("chmod 000");

            let checkout = blaze_proc_macro::script_sandbox::RealRoot::resolve(scratch.path()).expect("open checkout");
            let members = [
                (LockId(1), "good-member", blaze_world::PathKind::Member),
                (LockId(2), "unreadable-member", blaze_world::PathKind::Member),
            ];
            let heap = blaze_own::testing::heap();

            // Non-member registry/git package -> Ok(None).
            let non_member = member_script_files_digest(
                &checkout,
                &members,
                LockId(99),
                "build.rs",
                "registry-crate",
                heap.alloc(),
            )
            .expect("non-member must return Ok(None)");
            assert!(non_member.is_none());

            // Valid workspace member -> Ok(Some(hex)).
            let good = member_script_files_digest(
                &checkout,
                &members,
                LockId(1),
                "build.rs",
                "good",
                heap.alloc(),
            )
            .expect("valid member must return Ok(Some)")
            .expect("digest present");
            assert_eq!(good.as_str().len(), 64);

            // Workspace/path member with unreadable Cargo.toml MUST return Err, NOT Ok(None).
            let err = member_script_files_digest(
                &checkout,
                &members,
                LockId(2),
                "build.rs",
                "unreadable-member",
                heap.alloc(),
            )
            .expect_err("member build-script files digest I/O error must propagate");
            assert!(
                bstd::mem::format_in!(&frame, "{err}").as_str().contains("reading build script files of unreadable-member"),
                "unexpected member digest error: {err}"
            );

            let _ = set_mode(0o644);
        }
    }

    #[test]
    fn ready_dep_probe_mismatch_detects_changed_probes_on_ready_wake_path() {
        use blaze_drive::{Kind, Name, Tool};
        use blaze_engine::{Cause, Gen, Phase, Row, Stage, Tools, pages};

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(53, bstd::io::Limits::USUAL));
        let cx = io
            .cx(core::time::Duration::from_secs(10), bstd::mem::TASK_FRAME)
            .expect("sim cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let err = io.need_err().expect("err");
        let home = crate::store::Home::of(&cx, &fs, Some("/h")).expect("home");
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 53 }, heap.alloc())
            .expect("open store");
        let mut store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle())
            .expect("command store");
        let tools = Tools([Tool(ContentId([0x33; 32])); blaze_drive::key::KINDS]);

        let graph_source = ContentId([0x11; 32]);
        let hex_a = Hex64(*b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        let hex_b = Hex64(*b"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");

        let bs_subj = ContentId([0x21; 32]);
        let bs_name = crate::script_modules::name(bs_subj);
        // The build-script module's closure-keyed source, as the request's names would give it
        // (names.rs `Names::script_module_source`): its lock-closure digest is this test's own.
        let bs_closure = ContentId([0x99; 32]);
        let script_source = |subject: ContentId| -> Result<ContentId, crate::names::ScriptClosure> {
            Ok(crate::script_modules::part_source(graph_source, subject, bs_closure))
        };
        let bs_src_a = crate::engine_scripts::script_module_task_source(
            crate::script_modules::part_source(graph_source, bs_subj, bs_closure),
            bs_subj,
            &[(bs_subj, crate::engine_scripts::PlannedProbe::Digest(hex_a))],
        );

        let pm_reg_subj = crate::macros::subject_of("sqlx-macros", "0.9.0");
        let pm_reg_name = Name::new(Kind::MacroModule, pm_reg_subj);
        let pm_reg_src_a = crate::macros::part_source_with_dep_probes(
            crate::macros::part_source_with_files(graph_source, crate::macro_files::empty_closure_digest(), pm_reg_subj),
            hex_a.as_str(),
        );

        // Workspace/patched proc-macro with a non-empty `closure_digest`: `macros::run` stores the
        // 64-byte `dep_probes` hex in its `MacroModule` record payload.
        let pm_ws_subj = crate::macros::subject_of("ws-macros", "0.1.0");
        let pm_ws_name = Name::new(Kind::MacroModule, pm_ws_subj);
        let non_empty_files = ContentId([0x77; 32]);
        let pm_ws_src_a = crate::macros::part_source_with_dep_probes(
            crate::macros::part_source_with_files(graph_source, non_empty_files, pm_ws_subj),
            hex_a.as_str(),
        );
        let pm_ws_rec_bytes = blaze_drive::record::write_plain(
            pm_ws_name,
            pm_ws_src_a,
            ContentId([0x88; 32]),
            &[],
            hex_a.as_str().as_bytes(),
            erased.handle(),
        );
        let pm_ws_rec_key = blaze_drive::key::content_key(&pm_ws_rec_bytes);
        crate::store::Store::put(&mut store, &cx, pm_ws_rec_key, &pm_ws_rec_bytes).expect("put pm_ws record");

        let mut kept = pages::Kept::new_in(alloc);
        kept.answer.serial = Gen(1);
        let phase = Phase::new(Stage::Scripts, 0);
        for (name, source, rec) in [
            (bs_name, bs_src_a, None),
            (pm_reg_name, pm_reg_src_a, None),
            (pm_ws_name, pm_ws_src_a, Some(pm_ws_rec_key)),
        ] {
            kept.answer.by_file.entry(name).or_insert_with(|| blaze_own::Vec::new_in(alloc)).push(name);
            kept.answer.rows.insert(
                name,
                Row {
                    key: tools.key(name, &source),
                    phase,
                    file: name,
                    source,
                    out: ContentId([0x88; 32]),
                    serial: Gen(1),
                    defines: blaze_own::Vec::new_in(alloc),
                    reads: blaze_own::Vec::new_in(alloc),
                    by_cell: blaze_own::Vec::new_in(alloc),
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.causes.insert(name, (Gen(1), Cause::New));
            if let Some(k) = rec {
                kept.records.insert(name, k);
            }
        }
        let enc = pages::encode_at_bits(&kept, 4, alloc);
        for (k, b) in enc.puts.iter() {
            crate::store::Store::put(&mut store, &cx, *k, b).expect("put page");
        }
        let dir = crate::engine_answer::open_root(&cx, &mut store, enc.root, alloc)
            .expect("open root io")
            .expect("valid root");
        let snap = store.snapshot_in(alloc).expect("snapshot");
        let headers = pages::Headers::Absent { since: Gen(1) };
        let stored = crate::engine_answer::Stored::new(&dir, &snap, &headers, pages::Check::Store, alloc);

        let make_planned = |bs_hex: Hex64, reg_hex: Hex64, ws_hex: Hex64| {
            let mut p = crate::engine_scripts::PlannedDepProbes::empty(frame);
            p.script_modules.push((bs_subj, crate::engine_scripts::PlannedProbe::Digest(bs_hex)));
            p.proc_macros.push((pm_reg_subj, crate::engine_scripts::PlannedProbe::Digest(reg_hex)));
            p.proc_macros.push((pm_ws_subj, crate::engine_scripts::PlannedProbe::Digest(ws_hex)));
            p.proc_macros.sort_unstable_by_key(|(s, _)| *s);
            p
        };

        // Unchanged probe digest across all 3 tasks -> ready wake admitted (`Ok(None)`).
        let same = make_planned(hex_a, hex_a, hex_a);
        assert_eq!(
            crate::engine_scripts::ready_dep_probe_mismatch(&cx, script_source, &mut store, &stored, graph_source, &same)
                .expect("unchanged probes check"),
            None
        );

        // Changed probe digest on build-script MacroModule -> ready wake refused (`Some(bs_name)`).
        let drift_bs = make_planned(hex_b, hex_a, hex_a);
        assert_eq!(
            crate::engine_scripts::ready_dep_probe_mismatch(&cx, script_source, &mut store, &stored, graph_source, &drift_bs)
                .expect("drift bs check"),
            Some(bs_name)
        );

        // Changed probe digest on registry proc-macro -> ready wake refused (`Some(pm_reg_name)`).
        let drift_reg = make_planned(hex_a, hex_b, hex_a);
        assert_eq!(
            crate::engine_scripts::ready_dep_probe_mismatch(&cx, script_source, &mut store, &stored, graph_source, &drift_reg)
                .expect("drift reg check"),
            Some(pm_reg_name)
        );

        // Changed probe digest on workspace/patched proc-macro -> ready wake refused (`Some(pm_ws_name)`).
        let drift_ws = make_planned(hex_a, hex_a, hex_b);
        assert_eq!(
            crate::engine_scripts::ready_dep_probe_mismatch(&cx, script_source, &mut store, &stored, graph_source, &drift_ws)
                .expect("drift ws check"),
            Some(pm_ws_name)
        );
    }

    #[test]
    fn scoped_dep_probe_planning_excludes_out_of_scope_macros_and_scripts_without_probe_init() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(76, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root sim cx");
        let fs = io.need_fs().expect("sim fs");
        let clock = io.need_clock().expect("sim clock");
        let heap = blaze_own::testing::heap();
        let env = crate::fetch::FetchEnv {
            clock,
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs,
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap,
        };
        let frame = cx.frame();
        let erased = Erased::new(frame);
        let a = erased.handle();
        let make_u = |pkg: u32, name: &str, kind: UnitKind<'static>, build_script: Option<u32>, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", deps, a);
            u.build_script = build_script.map(UnitId);
            u
        };

        // Workspace graph with BOTH probe-free (`pm_plain`, `bs_plain`) and probe-dependent
        // (`pm_dep_ring`, `bs_with_ring`) units.
        let graph = make_graph(
            [
                make_u(0, "plain_lib", UnitKind::Lib, None, &[]),
                make_u(1, "ring", UnitKind::BuildScript, None, &[]),
                make_u(1, "ring", UnitKind::Lib, Some(1), &[]),
                make_u(2, "bs_plain", UnitKind::BuildScript, None, &[("plain_lib", 0)]),
                make_u(3, "bs_with_ring", UnitKind::BuildScript, None, &[("ring", 2)]),
                make_u(4, "pm_plain", UnitKind::ProcMacro, None, &[("plain_lib", 0)]),
                make_u(5, "pm_dep_ring", UnitKind::ProcMacro, None, &[("ring", 2)]),
            ]
            .into(),
            a,
        );
        let pm_plain_subj = crate::macros::subject(&graph.units[5]);
        let pm_dep_ring_subj = crate::macros::subject(&graph.units[6]);
        let bs_plain_subj = ContentId::of("scoped-dep-probe-test", b"bs_plain");
        let bs_with_ring_subj = ContentId::of("scoped-dep-probe-test", b"bs_with_ring");
        let wasm_scripts = [(bs_plain_subj, UnitId(3)), (bs_with_ring_subj, UnitId(4))];

        // 1. Scoped closure excluding ALL macros and scripts -> zero probe init, `leaf_id() == None`.
        let holder_empty = crate::scripts::SharedCommandProbes::new();
        let empty_scope = crate::engine_scripts::ScopedModuleSets {
            script_modules: blaze_own::Vec::new_in(frame),
            macro_modules: blaze_own::Vec::new_in(frame),
        };
        let planned_empty = crate::engine_scripts::classify_dep_probe_tags(
            &cx,
            &graph,
            Some(&graph),
            false,
            &wasm_scripts,
            Some(&empty_scope),
            holder_empty.with_env(&env),
            frame,
        );
        assert!(planned_empty.proc_macros.is_empty());
        assert!(planned_empty.script_modules.is_empty());
        assert_eq!(planned_empty.leaf_id(), None);
        assert!(!holder_empty.c_probes_initialized());
        assert!(!holder_empty.spawn_setting_initialized());

        // 2. Scoped closure containing ONLY probe-free `pm_plain` & `bs_plain` (excluding
        //    `pm_dep_ring` & `bs_with_ring`) -> zero probe init, `leaf_id() == None`.
        let holder_plain = crate::scripts::SharedCommandProbes::new();
        let mut plain_macros = blaze_own::Vec::new_in(frame);
        plain_macros.push(pm_plain_subj);
        let mut plain_scripts = blaze_own::Vec::new_in(frame);
        plain_scripts.push(bs_plain_subj);
        let plain_scope = crate::engine_scripts::ScopedModuleSets {
            script_modules: plain_scripts,
            macro_modules: plain_macros,
        };
        let planned_plain = crate::engine_scripts::classify_dep_probe_tags(
            &cx,
            &graph,
            Some(&graph),
            true,
            &wasm_scripts,
            Some(&plain_scope),
            holder_plain.with_env(&env),
            frame,
        );
        assert!(planned_plain.proc_macros.is_empty());
        assert!(planned_plain.script_modules.is_empty());
        assert_eq!(planned_plain.leaf_id(), None, "out-of-scope probe-dependent macro/script must not record DepProbes leaf");
        assert!(!holder_plain.c_probes_initialized(), "out-of-scope macro/script must not initialize c_probes");
        assert!(!holder_plain.spawn_setting_initialized(), "out-of-scope macro/script must not initialize spawn_setting");

        // 3. Scoped closure including ONLY `pm_dep_ring` -> plans `pm_dep_ring` alone (not `bs_with_ring`),
        //    initializes probes, and produces `leaf_id().is_some()`.
        let holder_macro = crate::scripts::SharedCommandProbes::new();
        let mut macro_only = blaze_own::Vec::new_in(frame);
        macro_only.push(pm_dep_ring_subj);
        let macro_scope = crate::engine_scripts::ScopedModuleSets {
            script_modules: blaze_own::Vec::new_in(frame),
            macro_modules: macro_only,
        };
        let planned_macro = crate::engine_scripts::classify_dep_probe_tags(
            &cx,
            &graph,
            Some(&graph),
            true,
            &wasm_scripts,
            Some(&macro_scope),
            holder_macro.with_env(&env),
            frame,
        );
        assert_eq!(planned_macro.proc_macros.len(), 1);
        assert_eq!(planned_macro.proc_macros[0].0, pm_dep_ring_subj);
        assert!(planned_macro.script_modules.is_empty());
        assert!(planned_macro.leaf_id().is_some());
        assert!(holder_macro.spawn_setting_initialized());

        // 4. Whole-workspace (`scoped_sets = None`) -> plans both `pm_dep_ring` and `bs_with_ring`.
        let holder_whole = crate::scripts::SharedCommandProbes::new();
        let planned_whole = crate::engine_scripts::classify_dep_probe_tags(
            &cx,
            &graph,
            Some(&graph),
            true,
            &wasm_scripts,
            None,
            holder_whole.with_env(&env),
            frame,
        );
        assert_eq!(planned_whole.proc_macros.len(), 1);
        assert_eq!(planned_whole.script_modules.len(), 1);
        assert_eq!(planned_whole.script_modules[0].0, bs_with_ring_subj);
        assert!(planned_whole.leaf_id().is_some());
    }

    #[test]
    fn ensure_proc_macro_unit_rejects_drifted_probes_before_cache_hit() {
        let scratch = ScratchDir::new("nested-pm-drift");
        let tmp = scratch.path();

        let frame = Frame::with_reserve(8 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();
        let make_u = |pkg: u32, name: &str, kind: UnitKind<'static>, build_script: Option<u32>, deps: &[(&str, u32)]| -> Unit<'_> {
            let mut u = make_unit(pkg, name, name, kind, "2024", deps, a);
            u.version = Text::from_str_in("0.1.0", a);
            u.build_script = build_script.map(UnitId);
            u
        };
        // Graph where nested proc-macro `pm-dep-ring` (Unit 2) depends on `ring` (Unit 1, build script Unit 0).
        let graph = make_graph(
            [
                make_u(0, "ring", UnitKind::BuildScript, None, &[]),
                make_u(0, "ring", UnitKind::Lib, Some(0), &[]),
                make_u(1, "pm-dep-ring", UnitKind::ProcMacro, None, &[("ring", 1)]),
            ]
            .into(),
            a,
        );
        let lock_text = b"version = 4\n\n\
[[package]]\nname = \"ring\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"2222222222222222222222222222222222222222222222222222222222222222\"\n\n\
[[package]]\nname = \"pm-dep-ring\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"4444444444444444444444444444444444444444444444444444444444444444\"\n";
        let heap = blaze_own::testing::heap();
        let lock = crate::fetch::Lockfile::read(lock_text, heap, &frame).expect("lockfile");

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(82, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("sim cx");
        let fetch_env = crate::fetch::FetchEnv {
            clock: io.need_clock().expect("clock"),
            checkout: "",
            served: crate::engine_script_reads::Served::Simulated,
            cert_file: None,
            cert_dir: None,
            rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
            home: None,
            cargo_home: None,
            start: None,
            toolchain: blaze_toolchain::PINNED,
            fs: io.need_fs().expect("fs"),
            sdk: crate::sdk::NONE_IN_TESTS,
            exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
            lan_peer: crate::fetch::LanPeerConfig::DISABLED,
            heap,
        };
        let shared_probes = crate::scripts::SharedCommandProbes::new();
        let probes = shared_probes.with_env(&fetch_env);
        let live_hex = probes.dep_probe_identity_hex(&cx).expect("live hex");

        // Pre-populate a cached module record on disk for `live_hex` (tag B) so the cache-hit path
        // would succeed if `ensure_proc_macro_unit` skipped planned-probe drift validation!
        let locked = blaze_proc_macro::module::LockedPackages::of(lock.lock);
        let folders = blaze_world::procs::git_folders(tmp).expect("git folders");
        let identity_b = blaze_world::procs::identify(
            lock.lock,
            &locked,
            &folders,
            &graph,
            &graph.units[2],
            |_| Ok(None::<&str>),
            heap.alloc(),
        )
        .expect("identify")
        .expect("identified")
        .with_wasm_features(lock.lock, &graph, graph.units[2].package, |_| None::<&str>, heap.alloc())
        .expect("wasm features")
        .with_dep_probes(live_hex.as_str());
        let (mod_key, id_text) = identity_b.with_id(|id| {
            (
                blaze_proc_macro::module::module_key(id),
                blaze_proc_macro::module::identity(id),
            )
        });
        let fake_wasm = b"\0asm\x01\0\0\0";
        let fake_sha = sha256_hex(fake_wasm);
        publish_proc_macro_module(tmp, &mod_key, &id_text, fake_wasm, &fake_sha, &[], PROC_MACRO_DECLS_GLOBAL)
            .expect("publish cached nested proc-macro module for live probe B");

        // Now ask `ensure_proc_macro_unit` with a DIFFERENT planned probe tag A -> MUST refuse
        // drift BEFORE loading/returning the cached B module!
        let planned_a = Hex64::from_bytes([0xaa; 32]);
        assert_ne!(planned_a, live_hex);
        let producers = blaze_ids::producer::Producers::for_tests(b"nested-pm-drift");
        let checkout = blaze_proc_macro::script_sandbox::RealRoot::resolve(tmp).expect("real root");
        let err = ensure_proc_macro_unit(
            &cx,
            tmp,
            &graph,
            lock.lock,
            &checkout,
            &[],
            &producers,
            heap,
            DepScriptProbes { shared: Some(probes), expected_probes: Some(planned_a) },
            UnitId(2),
            0,
        )
        .expect_err("ensure_proc_macro_unit must refuse drifted live probe before cache hit");
        let msg = bstd::mem::format_in!(&frame, "{err}");
        assert!(
            msg.as_str().contains("changed") || msg.as_str().contains("planned"),
            "error must report planned-vs-live probe drift, got: {}",
            msg.as_str()
        );
    }

    #[test]
    fn wasm64_compile_proc_macro_with_real_toolchain_imports_env_var_and_reads_cargo_pkg_version() {
        let frame = Frame::with_reserve(16 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let a = erased.handle();

        let scratch = ScratchDir::new("pm-getenv-prod");
        let checkout_dir = scratch.mkdir("checkout");
        let store_dir = scratch.mkdir("store");
        let pkg_dir = scratch.mkdir("caller_pkg");
        let io = bstd::test::native(&checkout_dir).expect("native io");
        let home_var = bstd::env::VarName::new("HOME").expect("HOME var name");
        let host_env = io.need_env().expect("env");
        let Some(home) = host_env.get(&home_var).ok().flatten() else {
            return;
        };
        let real_shelf = PathBuf::from(home).join(".blaze/v2/toolchain");
        let tc_id = blaze_toolchain::PINNED;
        if !real_shelf.join(bstd::mem::format_in!(&frame, "{tc_id}").as_str()).exists() {
            eprintln!("skipping wasm64_compile_proc_macro test: pinned toolchain {tc_id} not on shelf");
            return;
        }

        #[cfg(unix)]
        std::os::unix::fs::symlink(&real_shelf, store_dir.join("toolchain")).expect("symlink toolchain");
        scratch.write(
            "checkout/Cargo.toml",
            "[package]\nname = \"demo_pm\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n",
        );
        scratch.write(
            "checkout/src/lib.rs",
            "extern crate proc_macro;\n\
use proc_macro::TokenStream;\n\
\n\
#[proc_macro]\n\
pub fn pkg_version(_input: TokenStream) -> TokenStream {\n\
    let ver = std::env::var(\"CARGO_PKG_VERSION\").expect(\"CARGO_PKG_VERSION\");\n\
    format!(\"\\\"{ver}\\\"\").parse().expect(\"tokens\")\n\
}\n",
        );

        let lock_text = "version = 4\n\n[[package]]\nname = \"demo_pm\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_text.as_bytes(), a).expect("parse lock");
        let mut pm_unit = make_unit(0, "demo_pm", "demo_pm", UnitKind::ProcMacro, "2024", &[], a);
        pm_unit.root = Text::from_str_in("src/lib.rs", a);
        let graph = make_graph([pm_unit].into(), a);
        let checkout = blaze_proc_macro::script_sandbox::RealRoot::of_start(
            &checkout_dir,
            blaze_own::planted::NoPlant,
        )
        .expect("open checkout");
        let members = [(LockId(0), "", blaze_world::PathKind::Member)];
        let producers = Producers::for_tests(b"wasm64-pm-getenv-test");
        let heap = blaze_own::testing::heap();
        let cx = io
            .cx(core::time::Duration::from_secs(120), bstd::mem::TASK_FRAME)
            .expect("cx");

        let compiled = compile_unit_to_wasm64(
            &cx,
            &store_dir,
            &graph,
            None,
            &lock,
            &checkout,
            &members,
            &producers,
            heap,
            DepScriptProbes::default(),
            UnitId(0),
            CompileMode::ProcMacro,
            0,
        )
        .expect("proc-macro compiles cleanly to wasm64 via production compile_unit_to_wasm64");

        let checked = check_wasm64(&compiled.wasm).expect("valid wasm64");
        assert!(checked.memory64);

        // Verify the emitted wasm64 module imports `blaze_proc_macro_64::env_var`.
        let mut has_env_var_import = false;
        let read_leb = |bytes: &[u8], pos: &mut usize| -> u64 {
            let mut v = 0u64;
            let mut s = 0u32;
            loop {
                let b = bytes[*pos];
                *pos += 1;
                v |= u64::from(b & 0x7f) << s;
                if b & 0x80 == 0 {
                    return v;
                }
                s += 7;
            }
        };
        let mut pos = 8usize;
        while pos < compiled.wasm.len() {
            let sec_id = compiled.wasm[pos];
            pos += 1;
            let sec_len = usize::try_from(read_leb(&compiled.wasm, &mut pos)).expect("sec len");
            let sec_end = pos + sec_len;
            if sec_id == 2 {
                let count = read_leb(&compiled.wasm, &mut pos);
                for _ in 0..count {
                    let mlen = usize::try_from(read_leb(&compiled.wasm, &mut pos)).expect("mlen");
                    let module = core::str::from_utf8(&compiled.wasm[pos..pos + mlen]).expect("mod");
                    pos += mlen;
                    let flen = usize::try_from(read_leb(&compiled.wasm, &mut pos)).expect("flen");
                    let field = core::str::from_utf8(&compiled.wasm[pos..pos + flen]).expect("fld");
                    pos += flen;
                    if module == "blaze_proc_macro_64" && field == "env_var" {
                        has_env_var_import = true;
                    }
                    let kind = compiled.wasm[pos];
                    pos += 1;
                    match kind {
                        0x00 => {
                            let _ = read_leb(&compiled.wasm, &mut pos);
                        }
                        0x01 => {
                            pos += 1;
                            let fl = compiled.wasm[pos];
                            pos += 1;
                            let _ = read_leb(&compiled.wasm, &mut pos);
                            if fl & 1 != 0 {
                                let _ = read_leb(&compiled.wasm, &mut pos);
                            }
                        }
                        0x02 => {
                            let fl = compiled.wasm[pos];
                            pos += 1;
                            let _ = read_leb(&compiled.wasm, &mut pos);
                            if fl & 1 != 0 {
                                let _ = read_leb(&compiled.wasm, &mut pos);
                            }
                        }
                        0x03 => pos += 2,
                        _ => break,
                    }
                }
                break;
            }
            pos = sec_end;
        }
        assert!(
            has_env_var_import,
            "production compile_unit_to_wasm64 proc-macro MUST import blaze_proc_macro_64::env_var"
        );

        // Execute LIVE through `blaze_proc_macro::host::Runtime`!
        let mod_dir = scratch.mkdir("mod");
        scratch.write("mod/module.wasm", &compiled.wasm);
        let digest = sha256_hex(&compiled.wasm);
        let record = blaze_proc_macro::module::ModuleRecord {
            key: digest.clone(),
            name: "demo_pm".into(),
            version: "0.1.0".into(),
            wasm_sha256: digest,
            macros: compiled.macros,
            decls: PROC_MACRO_DECLS_GLOBAL.into(),
            dir: mod_dir.clone(),
            compiled: mod_dir.join("compiled"),
        };
        let rt = blaze_proc_macro::host::Runtime::new(heap).expect("Runtime");
        let loaded = rt.load(&record).expect("load proc-macro");
        let env = blaze_proc_macro::package_env::PackageEnv::set_only(
            [("CARGO_PKG_VERSION".into(), "4.6.7-clap-test".into())].into(),
        )
        .expect("PackageEnv");
        let pkg = Arc::new(
            blaze_proc_macro::sandbox::Package::new(
                blaze_proc_macro::sandbox::Files::Folder(pkg_dir),
                env,
            )
            .expect("Package"),
        );
        let input = blaze_expand::lex("", blaze_expand::Edition::E2024, heap.alloc()).expect("lex");
        let call = blaze_expand::ProcCall {
            kind: blaze_expand::ProcKind::FnLike,
            input: &input,
            attr_args: None,
            file: Ok("src/lib.rs"),
            call_path: blaze_expand::CallPath::Written,
        };
        let ran = rt
            .expand(
                &loaded,
                &record.macros[0],
                &call,
                blaze_expand::Edition::E2024,
                pkg,
                blaze_proc_macro::host::Limits::STANDARD,
                heap.alloc(),
            )
            .expect("expand demo_pm::pkg_version");
        let mut rendered = blaze_own::AString::new_in(a);
        for t in ran.produced.tokens.tokens() {
            rendered.push_str(ran.produced.tokens.text_of(t));
        }
        assert_eq!(rendered.as_str(), "4.6.7-clap-test");
        assert!(
            ran.produced
                .reads
                .list()
                .iter()
                .any(|r| ran.produced.reads.subject(r) == "env:CARGO_PKG_VERSION"),
            "expected tracked env:CARGO_PKG_VERSION read"
        );
    }

    #[cfg(unix)]
    #[test]
    fn path_pkg_files_digest_handles_non_utf8_paths_on_unix() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt as _;
        let tmp = std::env::temp_dir().join(std::format!("blaze-non-utf8-pkg-digest-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let pkg_dir = tmp.join("dep");
        let bad_dir = pkg_dir.join(OsStr::from_bytes(b"dir_\xfe"));
        std::fs::create_dir_all(&bad_dir).expect("mkdir bad_dir");
        // Two distinct non-UTF-8 filenames that collapse to the same `to_string_lossy()` label
        // (`bad_\u{FFFD}.rs`), plus a nested non-UTF-8 directory/file.
        let bad_fe = pkg_dir.join(OsStr::from_bytes(b"bad_\xfe.rs"));
        let bad_ff = pkg_dir.join(OsStr::from_bytes(b"bad_\xff.rs"));
        let nested_file = bad_dir.join(OsStr::from_bytes(b"inner_\xfd.rs"));
        std::fs::write(pkg_dir.join("Cargo.toml"), b"[package]\nname = \"dep\"\n").expect("Cargo.toml");
        std::fs::write(&bad_ff, b"v1-non-utf8-ff").expect("write bad_ff");
        std::fs::write(&bad_fe, b"v1-non-utf8-fe").expect("write bad_fe");
        std::fs::write(&nested_file, b"v1-non-utf8-nested").expect("write nested_file");

        let checkout = blaze_proc_macro::script_sandbox::RealRoot::resolve(&tmp).expect("RealRoot");
        let members = [(LockId(0), "dep", blaze_world::PathKind::Member)];

        let got_v1 = path_pkg_files_digest(&checkout, &members, LockId(0))
            .expect("non-UTF-8 file/dir must still hash cleanly instead of returning an error")
            .expect("`dep` is a member of the checkout: it has a files digest");
        let alloc = blaze_own::testing::heap().alloc();
        let mod_v1 = blaze_proc_macro::module::package_files_digest_in(&pkg_dir, alloc)
            .expect("package_files_digest_in");
        assert_eq!(got_v1.as_str(), mod_v1.as_str(), "wasm64_compile must match blaze_proc_macro::module::package_files_digest_in");

        // Exact raw relative-path wire oracle (sorted strictly by raw encoded bytes).
        let mut wire = std::vec::Vec::new();
        for (rel, bytes) in [
            (&b"Cargo.toml"[..], &b"[package]\nname = \"dep\"\n"[..]),
            (&b"bad_\xfe.rs"[..], &b"v1-non-utf8-fe"[..]),
            (&b"bad_\xff.rs"[..], &b"v1-non-utf8-ff"[..]),
            (&b"dir_\xfe/inner_\xfd.rs"[..], &b"v1-non-utf8-nested"[..]),
        ] {
            wire.extend_from_slice(rel);
            wire.push(0);
            wire.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            wire.extend_from_slice(bytes);
        }
        assert_eq!(got_v1, blaze_proc_macro::module::sha256_hex(&wire));

        std::fs::write(&bad_ff, b"v2-non-utf8-ff").expect("update bad_ff");
        let got_v2 = path_pkg_files_digest(&checkout, &members, LockId(0))
            .expect("digest v2")
            .expect("`dep` is still a member: it has a files digest");
        assert_ne!(got_v1, got_v2, "editing either colliding non-UTF-8 file must invalidate path_pkg_files_digest");

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn compile_par_solve_scratch_reclaims_trims_and_controls_against_kept() {
        assert!(
            COMPILE_FRAME_RESERVE >= 8 << 30,
            "multi-crate wasm64 compile frame must reserve at least 8 GiB (got {COMPILE_FRAME_RESERVE})"
        );
        let par = CompilePar::new().expect("CompilePar::new");
        assert!(!par.track_by_place(), "CompilePar must disable Tables::by_place for record-only solves");

        const ITERATIONS: usize = 8;
        const SOLVE_BYTES: usize = 3 << 20;
        const CALL_BYTES: usize = 5 << 20;

        // Positive: `CompilePar::solve_scratch` runs in its own frame, allows nested `call_scratch`,
        // keeps 0 bytes in the caller's main `bump`, and trims committed pages back to 0.
        let main_frame = Frame::with_reserve(64 << 20, Tag::Other).expect("main frame");
        let main_erased = Erased::new(&main_frame);
        let main_alloc = main_erased.handle();
        let solve_hook = |work: &mut dyn FnMut(Alloc<'_>)| par.solve_scratch(work);
        let call_hook = |work: &mut dyn FnMut(blaze_own::Arena<'_>)| par.call_scratch(work);
        /// How `cells::solve_and_write` takes a solve hook (blaze-scope cells/switch.rs): `work`
        /// runs in the hook's scratch when it says `Reset`, else in `home`. `Scratch::run` takes
        /// a call hook (an `Arena`) only since 23f3e85b72, and `Par::solve_scratch` hands an
        /// `Alloc`, so the solve side is driven the way its one real caller drives it.
        fn run_solve<T>(
            hook: &dyn Fn(&mut dyn FnMut(Alloc<'_>)) -> Scratch,
            home: Alloc<'_>,
            mut work: impl FnMut(Alloc<'_>) -> T,
        ) -> T {
            let mut out = None;
            let mode = hook(&mut |scratch: Alloc<'_>| out = Some(work(scratch)));
            match (mode, out) {
                (Scratch::Kept, _) => work(home),
                (Scratch::Reset, Some(answer)) => answer,
                (Scratch::Reset, None) => panic!("a solve hook said Reset without running its work"),
            }
        }

        for i in 0..ITERATIONS {
            let mut ran_solve = false;
            let mut ran_nested_call = false;
            let solve_mode = par.solve_scratch(&mut |s_alloc| {
                ran_solve = true;
                let mut buf = OwnVec::<u8, Alloc<'_>>::with_capacity_in(SOLVE_BYTES, s_alloc);
                buf.resize(SOLVE_BYTES, u8::try_from(i).expect("iter byte"));
                core::hint::black_box(buf.as_slice());

                // Nested `call_scratch` inside `solve_scratch` (matches `lower_crate` and `solve_and_write`).
                let call_mode = par.call_scratch(&mut |c_arena: blaze_own::Arena<'_>| {
                    ran_nested_call = true;
                    let mut cbuf = OwnVec::<u8, Alloc<'_>>::with_capacity_in(CALL_BYTES, c_arena.alloc());
                    cbuf.resize(CALL_BYTES, 0xAB);
                    core::hint::black_box(cbuf.as_slice());
                });
                assert_eq!(call_mode, Scratch::Reset);
                assert_eq!(par.call_frame.borrow().used(), 0, "call_scratch must roll back after call");
                assert!(
                    par.call_frame.borrow().committed() <= COMPILE_CALL_SCRATCH_KEEP,
                    "oversized call_scratch ({CALL_BYTES} B) must trim back to <= {COMPILE_CALL_SCRATCH_KEEP} B (got {})",
                    par.call_frame.borrow().committed()
                );
            });
            assert_eq!(solve_mode, Scratch::Reset);
            assert!(ran_solve && ran_nested_call);
            assert_eq!(par.solve_frame.borrow().used(), 0, "solve_scratch must roll back after solve");
            assert_eq!(par.solve_frame.borrow().committed(), 0, "solve_scratch must trim(0) after solve");
            assert_eq!(par.call_frame.borrow().committed(), 0, "solve_scratch must trim call_frame to 0 per crate");
        }
        // Exercise `Scratch::run` with interleaved permanent output in `main_frame` (the exact
        // pattern of `cells::solve_and_write`, which writes solved scopes into `bump` while its
        // `Cells`/`WriteIndex`/`SolverScratch` are still alive in `solve_scratch`):
        // under `CompilePar`, solver/call scratch lives in separate frames so `main_frame` keeps
        // only the tiny permanent outputs.
        const OUTPUT_BYTES: usize = 64;
        for i in 0..ITERATIONS {
            let sum: usize = run_solve(&solve_hook, main_alloc, |s_alloc| {
                let mut buf = OwnVec::<u8, Alloc<'_>>::with_capacity_in(SOLVE_BYTES, s_alloc);
                buf.resize(SOLVE_BYTES, u8::try_from(i).expect("iter byte"));
                let nested = Scratch::run(&call_hook, main_erased.arena(), |c_arena| {
                    let mut cbuf = OwnVec::<u8, Alloc<'_>>::with_capacity_in(CALL_BYTES, c_arena.alloc());
                    cbuf.resize(CALL_BYTES, 2);
                    cbuf.len()
                });
                let kept_slice = main_frame.alloc_slice_copy(&[u8::try_from(i).expect("iter byte"); OUTPUT_BYTES]);
                core::hint::black_box(kept_slice);
                buf.len() + nested
            });
            assert_eq!(sum, SOLVE_BYTES + CALL_BYTES);
        }
        assert!(
            main_frame.used() <= ITERATIONS * OUTPUT_BYTES * 2,
            "CompilePar must keep only permanent outputs in main_frame, not solver scratch (used {} B)",
            main_frame.used()
        );
        assert_eq!(par.solve_frame.borrow().committed(), 0);
        assert_eq!(par.call_frame.borrow().committed(), 0);

        // Negative control: default `Serial` returns `Scratch::Kept`, so `Scratch::run` puts
        // solver scratch into `control_frame` right before the permanent output; the permanent
        // output pins the bump cursor so dropping solver scratch cannot reclaim it.
        let control_frame = Frame::with_reserve(64 << 20, Tag::Other).expect("control frame");
        let control_erased = Erased::new(&control_frame);
        let control_alloc = control_erased.handle();
        assert!(Serial.track_by_place(), "control Serial defaults track_by_place to true");
        let serial_solve_hook = |work: &mut dyn FnMut(Alloc<'_>)| Serial.solve_scratch(work);
        for i in 0..ITERATIONS {
            assert_eq!(Serial.solve_scratch(&mut |_| {}), Scratch::Kept);
            run_solve(&serial_solve_hook, control_alloc, |s_alloc| {
                let mut buf = OwnVec::<u8, Alloc<'_>>::with_capacity_in(SOLVE_BYTES, s_alloc);
                buf.resize(SOLVE_BYTES, u8::try_from(i).expect("iter byte"));
                let kept_slice = control_frame.alloc_slice_copy(&[u8::try_from(i).expect("iter byte"); OUTPUT_BYTES]);
                core::hint::black_box((buf.as_slice(), kept_slice));
            });
        }
        assert!(
            control_frame.used() >= ITERATIONS * SOLVE_BYTES,
            "negative control (Scratch::Kept) must accumulate solver scratch in main frame ({} < {})",
            control_frame.used(),
            ITERATIONS * SOLVE_BYTES
        );
    }

    #[test]
    fn compile_par_resolve_kept_multi_crate_skips_by_place_reclaims_solver_scratch_and_matches_records() {
        use core::fmt::Write as _;

        // Negative control reproducing pre-fix `CompilePar`: resets `call_scratch` only,
        // leaves `solve_scratch` as default `Scratch::Kept` and `track_by_place` as `true`.
        struct PreFixCompilePar {
            call_frame: RefCell<Frame>,
        }

        impl Par for PreFixCompilePar {
            fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut AVec<'_, T>) {
                Serial.map(n, f, out);
            }

            fn call_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
                let mut frame = self.call_frame.borrow_mut();
                frame.scope(|f| {
                    let erased = Erased::new(f);
                    work(erased.handle());
                });
                Scratch::Reset
            }
        }

        struct NoCacheKept;
        impl Kept for NoCacheKept {
            fn find(&self, _krate: usize) -> Option<(&[u8], &[u8], &[u8])> {
                None
            }
            fn made(&self, _krate: usize, _record: &[u8], _inner: &[u8], _read: &[u8]) {}
        }

        struct MultiSources<'a>(&'a [(&'a str, &'a str)]);
        impl<'a> SourceTexts<'a> for MultiSources<'a> {
            fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
                self.0.get(krate).and_then(|&(root, text)| (path == root).then_some(text))
            }
        }

        let mut dep_a_src = std::string::String::from(
            "#![no_core]\n\
pub trait Tag { fn id() -> u32; }\n\
#[macro_export]\n\
macro_rules! make_items {\n\
    ($name:ident, $n:literal) => {\n\
        pub struct $name { pub v: u32 }\n\
        impl $crate::Tag for $name { fn id() -> u32 { $n } }\n\
        impl $name { pub fn get(&self) -> u32 { self.v } }\n\
    };\n\
}\n",
        );
        for i in 0..80u32 {
            let _ = writeln!(dep_a_src, "make_items!(DepA{i}, {i});");
        }

        let mut dep_b_src = std::string::String::from("#![no_core]\npub use dep_a::Tag;\n");
        for i in 0..80u32 {
            let _ = writeln!(dep_b_src, "dep_a::make_items!(DepB{i}, {i});");
        }

        let mut root_src = std::string::String::from(
            "#![no_core]\npub use dep_a::Tag;\npub use dep_b::DepB0;\n",
        );
        for i in 0..80u32 {
            let _ = writeln!(root_src, "dep_a::make_items!(RootItem{i}, {i});");
        }

        let implicit_rust = blaze_unit_graph::Implicit {
            std: blaze_unit_graph::StdIs::Rust,
            prelude: blaze_unit_graph::Prelude::Rust(edition::Edition::Edition2021),
            proc_macro: false,
            entry: false,
        };
        let deps_b = [("dep_a", 0usize)];
        let deps_root = [("dep_a", 0usize), ("dep_b", 1usize)];
        let crates = [
            CrateInput {
                name: "dep_a",
                key: CrateItemKey(ContentId::of("wasm64-compile-par-test", b"dep_a")),
                edition: Edition::E2021,
                implicit: implicit_rust,
                root: "/dep_a/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &[],
                cfg: &[],
                script: None,
            },
            CrateInput {
                name: "dep_b",
                key: CrateItemKey(ContentId::of("wasm64-compile-par-test", b"dep_b")),
                edition: Edition::E2021,
                implicit: implicit_rust,
                root: "/dep_b/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &deps_b,
                cfg: &[],
                script: None,
            },
            CrateInput {
                name: "root_pm",
                key: CrateItemKey(ContentId::of("wasm64-compile-par-test", b"root_pm")),
                edition: Edition::E2021,
                implicit: implicit_rust,
                root: "/root_pm/lib.rs",
                shown_from: "/",
                features: &[],
                deps: &deps_root,
                cfg: &[],
                script: None,
            },
        ];
        let files = [
            ("/dep_a/lib.rs", dep_a_src.as_str()),
            ("/dep_b/lib.rs", dep_b_src.as_str()),
            ("/root_pm/lib.rs", root_src.as_str()),
        ];
        let sources = MultiSources(&files);

        type EncodedCrate = (
            std::vec::Vec<u8>,
            std::vec::Vec<u8>,
            std::vec::Vec<u8>,
            std::vec::Vec<u8>,
            usize,
        );
        let run_with = |par: &dyn Fn() -> (usize, std::vec::Vec<EncodedCrate>)| par();

        let (control_peak, control_records) = run_with(&|| {
            let home = Frame::with_reserve(128 << 20, Tag::Other).expect("control home");
            let erased = Erased::new(&home);
            let bump = erased.bump();
            let alloc = bump.alloc();
            let par = PreFixCompilePar {
                call_frame: RefCell::new(Frame::new(Tag::Expand).expect("control call frame")),
            };
            let ready = Ready::serial(core::time::Duration::from_secs(60));
            let (solved, _) = resolve_kept(&crates, Sysroot::default(), &sources, &par, &ready, &NoCacheKept, bump)
                .expect("control resolve_kept");
            let peak = home.peak();
            let mut out = std::vec::Vec::new();
            for entry in solved.iter() {
                let Solved::Solved(scope) = entry else { panic!("expected Solved"); };
                let nr = names_record::encode(blaze_own::Arena::of(bump), scope.names).expect("control names_record");
                let ir = items_record::encode(scope.names, alloc).expect("control items_record");
                out.push((
                    scope.record.as_slice().to_vec(),
                    scope.inner.as_slice().to_vec(),
                    nr.as_slice().to_vec(),
                    ir.as_slice().to_vec(),
                    scope.names.tables.by_place.len(),
                ));
            }
            (peak, out)
        });

        let (fixed_peak, fixed_records) = run_with(&|| {
            let home = Frame::with_reserve(128 << 20, Tag::Other).expect("fixed home");
            let erased = Erased::new(&home);
            let bump = erased.bump();
            let alloc = bump.alloc();
            let par = CompilePar::new().expect("CompilePar::new");
            let ready = Ready::serial(core::time::Duration::from_secs(60));
            let (solved, _) = resolve_kept(&crates, Sysroot::default(), &sources, &par, &ready, &NoCacheKept, bump)
                .expect("fixed resolve_kept");
            let peak = home.peak();
            assert_eq!(par.solve_frame.borrow().committed(), 0, "solve_frame must be trimmed to 0 after resolve_kept");
            assert!(
                par.call_frame.borrow().committed() <= COMPILE_CALL_SCRATCH_KEEP,
                "call_frame must stay bounded by COMPILE_CALL_SCRATCH_KEEP after resolve_kept"
            );
            let mut out = std::vec::Vec::new();
            for entry in solved.iter() {
                let Solved::Solved(scope) = entry else { panic!("expected Solved"); };
                let nr = names_record::encode(blaze_own::Arena::of(bump), scope.names).expect("fixed names_record");
                let ir = items_record::encode(scope.names, alloc).expect("fixed items_record");
                out.push((
                    scope.record.as_slice().to_vec(),
                    scope.inner.as_slice().to_vec(),
                    nr.as_slice().to_vec(),
                    ir.as_slice().to_vec(),
                    scope.names.tables.by_place.len(),
                ));
            }
            (peak, out)
        });

        assert_eq!(fixed_records.len(), crates.len());
        assert_eq!(control_records.len(), crates.len());
        for (idx, (ctrl, fixed)) in control_records.iter().zip(fixed_records.iter()).enumerate() {
            assert!(ctrl.4 > 0, "negative control crate {idx} must populate Tables::by_place");
            assert_eq!(fixed.4, 0, "CompilePar crate {idx} must skip Tables::by_place");
            assert_eq!(ctrl.0, fixed.0, "crate {idx} exports record must be byte-identical");
            assert_eq!(ctrl.1, fixed.1, "crate {idx} inner record must be byte-identical");
            assert_eq!(ctrl.2, fixed.2, "crate {idx} names_record must be byte-identical");
            assert_eq!(ctrl.3, fixed.3, "crate {idx} items_record must be byte-identical");
        }
        assert!(
            fixed_peak < control_peak,
            "CompilePar (solve_scratch + !track_by_place) must keep main frame peak strictly below pre-fix control ({fixed_peak} >= {control_peak})"
        );
    }
}
