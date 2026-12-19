//! D65, D69 and D71 on the real path: a build-script unit placed by [`placed`] (its dependency
//! closure and the command's mode, before anything runs) and, when native, run by
//! [`native_outputs`]: its host binary from the module records (`script.bin`, built by the
//! interim builder's `native` mode), the same environment the wasm path gives (the unit's own
//! features, the served unit's cfg), its run key with the pinned compiler, the SDK's version
//! and any granted host tool's digest, run confined ([`crate::native_script::run_script`];
//! nothing kept here: the `Script` task's record is the cache, D115). A native failure is a
//! typed error: it is never tried again as wasm (rule 3), and a wasm failure never native.

#![blaze::host_glue]

use std::{env::var_os, fs::{DirBuilder, symlink_metadata}, io::ErrorKind, path::Path, time::Duration};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, symlink as unix_symlink};

use blaze_build_script::{
    env::{DepMetadata, Given, PackageFacts},
    host_tools,
    key::{self, CMode, HostToolKey, KeyInputs, RunLimits, RunnerKey},
    native::{self, Runner},
    probe::Table,
    toolchain::{self, CInputs, Mode, Shelf, Sysroot},
};
use blaze_pins::{CLANG_JSON, CLANG_PATH};
use blaze_ids::ContentId;
use blaze_own::cap::String as CapString;
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_own::Alloc;

use blaze_unit_graph::{UnitGraph, UnitId};
use bstd::{
    fs::Durable,
    mem::{Bytes, TASK_FRAME},
};

use crate::{
    guarded::{Guarded, Scratch, format_scratch, guard, join_parts},
    native_facts,
    native_script::{ConfinedFiles, NativeScript, NativeScriptError, NativeScriptRun, list_files, listed_workspace_with_dirs, remove, run_script, walk_tree},
    record::subdir_for_abs,
    script::ScriptRun,
    script_sandbox::{
        NOT_A_FILE, Read, Tree, TreeRead, answer_now,
        dep_mount::{self, DepProducer, native::LayError},
    },
};

/// The deployment target every native script compiles for: its one home is blaze-build-script
/// toolchain.rs, which the keyed environment gives every script (the interim builder links the
/// scripts for the same).
pub use blaze_build_script::toolchain::MACOS_MIN;

/// Where `script` (a build-script unit) runs for `mode`: the closure's verdict
/// ([`native::closure`]: a crate of the toolchain class, and one that does not compile for
/// wasm) placed by the mode ([`toolchain::placement`], D69 (3)).
///
/// This is THE one place a script is given the native runner; nothing else chooses it.
/// D112: the scripts whose closure cannot be wasm (`native::NO_WASM_CLASS`: libclang's chain),
/// those named in `toolchain::NATIVE_EVERY_MODE`, and tikv-jemalloc-sys for build/run run in
/// the Seatbelt native runner until the deterministic
/// sandbox runs; records local. A script placed native runs with the command's
/// [`NativeSetting`] (made once by [`crate::native_setting::command_native_setting`]) or is
/// refused by name ([`NativeUnitError::NoNativeSetting`]); it is never tried as wasm (rule 3).
pub fn placed(graph: &UnitGraph<'_>, script: UnitId, mode: Mode, alloc: Alloc<'_>) -> Runner {
    let closure = native::closure(graph, script, alloc);
    match graph.units.get(script.index()) {
        Some(unit) => toolchain::placement(closure, mode, unit.name.as_str()),
        None => closure.runner,
    }
}

/// Places every build script on [`Runner::Native`] (preserving [`placed`]'s `because` unit),
/// since all build scripts run natively under `bstd::procs::hermetic`.
pub fn placed_in_store(
    _store: &Path,
    graph: &UnitGraph<'_>,
    script: UnitId,
    mode: Mode,
    _host: &str,
    alloc: Alloc<'_>,
) -> Runner {
    placed(graph, script, mode, alloc)
}

/// Zero-allocation, `Copy + Send + Sync` view over NUL-separated Linux runtime library search
/// directories (`-rpath`) or extra Landlock read paths.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Rpaths<'s>(pub(crate) &'s str);

impl<'s> Rpaths<'s> {
    /// Wraps a NUL-separated sequence of canonical paths produced by [`Self::as_nul`].
    pub const fn from_nul(nul: &'s str) -> Self {
        Self(nul)
    }

    /// Returns the underlying NUL-separated string for zero-copy storage across handles.
    pub const fn as_nul(self) -> &'s str {
        self.0
    }

    /// Iterates each non-empty canonical path in order.
    pub fn iter(self) -> impl Iterator<Item = &'s str> {
        self.0.split('\0').filter(|s| !s.is_empty())
    }

    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }
}

/// What a command gives its native scripts. Every path absolute and canonical (Seatbelt and
/// Landlock match resolved paths).
#[derive(Clone, Copy)]
pub struct NativeSetting<'s> {
    /// The unpacked pin, `<home>/.blaze/toolchain/clang/<sha256 hex>`: its name is the
    /// compiler's digest in the key.
    pub shelf: &'s str,
    /// The macOS SDK or Linux host sysroot folder, resolved once by the command.
    pub sdk: &'s str,
    /// Optional extra read-only root for split Linux kernel headers (NixOS `linux-headers`).
    pub sdk_extra: Option<&'s str>,
    /// Optional split Linux libc runtime library directory (NixOS `<glibc>/lib` or FHS multiarch).
    pub sdk_lib: Option<&'s str>,
    /// Optional host-architecture GCC runtime directory on FHS Linux (`<sdk>/lib/gcc/<triple>/<ver>`).
    pub sdk_gcc_lib: Option<&'s str>,
    /// Optional resolved ELF dynamic linker path (NixOS/FHS `ld-linux-*.so.*`).
    pub sdk_dynamic_linker: Option<&'s str>,
    /// Optional extra runtime library search directories (`-rpath`) preserved from Nix wrappers.
    pub sdk_rpaths: Rpaths<'s>,
    /// Canonical list of every Linux Landlock read path hashed beyond `<sdk>/include`
    /// (`<sdk_extra>/include`, NixOS `sdk_lib`/`sdk_rpaths`, keyed FHS libc/CRT files, external
    /// symlink targets, and external `sdk_dynamic_linker`), matching `sdk_version` 1:1.
    pub sdk_extra_reads: Rpaths<'s>,
    /// The SDK's `Version` (macOS) or complete Linux host sysroot SHA-256 hex (Rule 21).
    pub sdk_version: &'s str,
    /// Which sysroot model `pins/clang.json` selected for the host.
    pub sysroot: Sysroot,
    /// A folder of the command's own where packages held in records are written out and each
    /// run's `OUT_DIR` is made (`pkg/<key>`, `out/<key>`).
    pub work: &'s str,
    /// The deadline of one run (rule 18).
    pub deadline: Duration,
    /// The command's jobserver ([`crate::jobserver`]): each run's children share the command's
    /// workers through it. Never in a key (`blaze_build_script::env::Jobs`).
    pub jobs: &'s crate::jobserver::Jobserver,
    /// The canonical path of the content-addressed fact shim placed by this command
    /// ([`crate::native_facts::place_shim`]); `None` falls back to `placed_shim(work)`.
    pub shim: Option<&'s str>,
    /// Reusable filesystem-root capability opened once per command (`record::open_fs_root`),
    /// shared across all native build scripts so no nested `Io::native` / `io_uring` ring is made.
    pub fs_root: &'s bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// The native part of a run key, known before the run.
#[derive(Clone, Copy, Debug)]
pub struct NativeKeyParts<'k> {
    pub compiler: [u8; 32],
    pub target: &'k str,
    pub sysroot: &'k str,
    pub host_tools: &'k [HostToolKey<'k>],
}

/// The run key's runner for a placed native script: the compiler, target, headers and host tools.
pub fn runner_key<'k>(placed: Runner, parts: &NativeKeyParts<'k>) -> RunnerKey<'k> {
    let Runner::Native { .. } = placed;
    RunnerKey::Native { compiler: parts.compiler, target: parts.target, sysroot: parts.sysroot, host_tools: parts.host_tools }
}

/// Why a native script gave no outputs; each names the package.
#[derive(Debug)]
pub enum NativeUnitError {
    /// The command gave no native setting (no shelf, no SDK), so a native script cannot run.
    NoNativeSetting { package: String, because: String },
    /// No native module record (`script.bin`) of the package with exactly these features.
    NoModule { package: String, features: std::vec::Vec<String>, store: String },
    /// The module store could not answer the lookup.
    Lookup(crate::script_unit::ModuleLookupError),
    /// A file blaze reads to make the run (the module, the SDK's settings, a host tool).
    Read { path: String, why: String },
    /// The pin table does not say what the run needs.
    PinTable { package: String, why: String },
    /// A host tool's path in the pin table is not its resolved real path (D71).
    ToolNotReal { package: String, tool: String, path: String, real: String },
    /// The script requires a host tool (e.g. `cmake` or `perl`) that `pins/clang.json`'s
    /// `host_tools` table does not grant for this host (D71).
    MissingHostTool { package: String, tool: &'static str },
    /// The required shelf is absent, or its folder is not named by a SHA-256.
    Shelf { shelf: String, error: Option<blaze_hex::DecodeError> },
    /// The package's or the run's folder could not be made or read.
    Files { package: String, folder: String, why: String },
    /// The run itself: refused, failed, or its outputs.
    Run(NativeScriptError),
    /// A `VerifiedSafe` build script run through `blaze-comptime` (`comptime_script.rs`).
    Traced(crate::comptime_script::ComptimeScriptError),
    /// The fact shim could not be placed, prepared or read (D112, N7).
    Facts { package: String, why: String },
    /// The run failed after the fact shim refused questions, each named (D112, N7).
    FactRefused { package: String, refused: std::vec::Vec<String>, run: NativeScriptError },
    /// A `links` dependency's metadata could not be resolved or laid for the run (brief N8).
    DepLinks { package: String, why: LayError },
}

impl NativeUnitError {
    /// Whether this failure stems from a missing host tool, fact shim, SDK/shelf, jobserver, or
    /// host-environment capability rather than a deterministic crate/script failure (Issue #3075,
    /// Rule 21: host environment failures must never be persisted as cached module refusals).
    pub fn is_host_environment_failure(&self) -> bool {
        matches!(
            self,
            NativeUnitError::NoNativeSetting { .. }
                | NativeUnitError::Lookup(_)
                | NativeUnitError::Read { .. }
                | NativeUnitError::PinTable { .. }
                | NativeUnitError::ToolNotReal { .. }
                | NativeUnitError::MissingHostTool { .. }
                | NativeUnitError::Shelf { .. }
                | NativeUnitError::Files { .. }
                | NativeUnitError::Facts { .. }
                | NativeUnitError::Run(NativeScriptError::NoHost { .. } | NativeScriptError::Jobs { .. })
        )
    }
}

impl core::fmt::Display for NativeUnitError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NativeUnitError::NoNativeSetting { package, because } => write!(
                f,
                "the build script of {package} runs native (its closure holds {because}, D65) and this command gave no pinned C toolchain or SDK; it is not tried as wasm (rule 3)"
            ),
            NativeUnitError::NoModule { package, features, store } => write!(
                f,
                "no native build-script binary of {package} with features [{}] in {store}/build-script/modules: build it with proc_macro_modules' build-script mode and `native` (D69)",
                features.join(",")
            ),
            NativeUnitError::Lookup(error) => write!(f, "{error}"),
            NativeUnitError::Read { path, why } => write!(f, "{path}: {why}"),
            NativeUnitError::PinTable { package, why } => write!(f, "the native build script of {package}: {why}"),
            NativeUnitError::ToolNotReal { package, tool, path, real } => write!(
                f,
                "{}: host tool `{tool}` of {package}'s build script is at {path}, whose real path is {real}: the grant takes only a resolved path (D71)",
                CLANG_PATH
            ),
            NativeUnitError::MissingHostTool { package, tool } => {
                f.write_str(CLANG_PATH)?;
                f.write_str(": the native build script of ")?;
                f.write_str(package)?;
                f.write_str(" requires host tool `")?;
                f.write_str(tool)?;
                f.write_str("`, which is not granted in `host_tools` for this host (D71)")
            }
            NativeUnitError::Shelf { shelf, error: Some(error) } => write!(f, "{shelf}: invalid C toolchain shelf SHA-256: {error}"),
            NativeUnitError::Shelf { error: None, .. } => f.write_str("the native build script requires a C toolchain shelf"),
            NativeUnitError::Files { package, folder, why } => write!(f, "{folder} (the native build script of {package}): {why}"),
            NativeUnitError::Run(error) => write!(f, "{error}"),
            NativeUnitError::Traced(error) => write!(f, "{error}"),
            NativeUnitError::DepLinks { package, why } => write!(f, "the native build script of {package}: {why}"),
            NativeUnitError::Facts { package, why } => write!(f, "the native build script of {package}: {why}"),
            NativeUnitError::FactRefused { package, refused, run } => write!(
                f,
                "the native build script of {package} asked what no pinned fact answers (the fact shim refused with exit 127, D112): {}; then: {run}",
                refused.join("; ")
            ),
        }
    }
}

impl core::error::Error for NativeUnitError {}

/// The `Version` of an `SDKSettings.json`'s text as written: its top-level key's string, read
/// by the SDK's one home (blaze-apple-sdk), so the run key and the linker hold one identity.
pub fn sdk_version(settings: &str) -> Option<&str> {
    blaze_apple_sdk::settings_version(settings).map(|(written, _)| written)
}

/// The safety marker file written beside `script.bin` by `native_module_compile.rs`.
pub const SAFETY_MARKER_FILE: &str = "safety";

/// Safety marker value indicating the module was verified zero-`unsafe`.
pub const VERIFIED_SAFE_MARKER: &str = "verified-safe";

/// Safety marker value indicating the module uses only memory-level `unsafe` (zero FFI/asm).
pub const MEM_UNSAFE_ONLY_MARKER: &str = "mem-unsafe-only";

/// Safety marker value indicating the module uses native FFI/extern/link/asm.
pub const NATIVE_FFI_MARKER: &str = "native-ffi";

/// Published safety classification read from `<module_dir>/safety`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PublishedSafetyKind {
    VerifiedSafe,
    MemUnsafeOnly,
    NativeFfi,
    Unknown,
}

/// Execution tier selected upfront for a build script from its published safety classification
/// and linked transport artifact (Rules 3, 9, 74).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BuildScriptExecTier {
    /// Zero-`unsafe` build script with `script.dylib` / `script.so` (`InprocTransport`): fast
    /// in-process traced execution via [`crate::comptime_script::run_traced_inproc`].
    InProcVerifiedSafe,
    /// Pure-Rust `VerifiedSafe` or `MemUnsafeOnly` build script linked with `comptime-traced`:
    /// OS-confined zero-ambient-FS FD-4 child (`comptime_script::run_traced`) with exact read list.
    TracedConfinedChild,
    /// `NativeFfi` / C-compiling build script (e.g. `ring`, `blake3`) or build script without a
    /// comptime transport: OS-confined `OUT_DIR`-only write jail via `native_script::run_script`
    /// (`bstd::procs::hermetic`).
    HermeticNative,
}

/// Parses `<module_dir>/safety` text into a [`PublishedSafetyKind`].
pub fn parse_published_safety(text: &str) -> PublishedSafetyKind {
    let trimmed = text.trim();
    if is_verified_safe_marker(trimmed) {
        PublishedSafetyKind::VerifiedSafe
    } else if trimmed == MEM_UNSAFE_ONLY_MARKER {
        PublishedSafetyKind::MemUnsafeOnly
    } else if trimmed == NATIVE_FFI_MARKER {
        PublishedSafetyKind::NativeFfi
    } else {
        PublishedSafetyKind::Unknown
    }
}

/// Returns `true` when `text` is a valid `verified-safe` safety marker line: accepts either
/// `"verified-safe"` (legacy/test marker) or `"verified-safe <64-hex-closure-proof>"` written
/// by `native_module_compile.rs`.
pub fn is_verified_safe_marker(text: &str) -> bool {
    let trimmed = text.trim();
    if trimmed == VERIFIED_SAFE_MARKER {
        return true;
    }
    let Some(rest) = trimmed.strip_prefix(VERIFIED_SAFE_MARKER) else {
        return false;
    };
    let Some(proof_hex) = rest.strip_prefix(' ') else {
        return false;
    };
    proof_hex.len() == 64 && proof_hex.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Marker file written alongside `script.bin` ONLY when `native_module_compile.rs` linked
/// `blaze-comptime-sys` (`COMPTIME_EARLY_INIT_SYMBOL`) into the binary for FD 4 IPC.
pub const COMPTIME_TRACED_MARKER_FILE: &str = "comptime-traced";

/// Returns `true` iff `<module_dir>` carries a `blaze-comptime-sys` transport artifact
/// (`script.dylib` / `script.so` for in-process `InprocTransport`, or `comptime-traced` for
/// FD 4 `run_traced`).
pub fn module_has_comptime_transport(module_dir: &str) -> bool {
    let dir = Path::new(module_dir);
    [crate::comptime_script::INPROC_SCRIPT_LIB_FILE, COMPTIME_TRACED_MARKER_FILE]
        .iter().any(|name| symlink_metadata(dir.join(name)).map_or(false, |meta| meta.is_file()))
}

/// Reads `<module_dir>/safety` into a [`PublishedSafetyKind`]. Missing files return
/// [`PublishedSafetyKind::Unknown`] (fail-closed to hermetic native OS confinement); other I/O
/// errors are returned explicitly (Rule 3).
pub fn read_published_safety(module_dir: &str) -> Result<PublishedSafetyKind, NativeUnitError> {
    Ok(published_safety(module_dir)?.0)
}

// A legacy marker still describes the published classification, but cannot admit a
// dynamically loaded library without the current producer's closure proof.
fn published_safety(module_dir: &str) -> Result<(PublishedSafetyKind, bool), NativeUnitError> {
    use std::io::Read as _;
    let path = Path::new(module_dir).join(SAFETY_MARKER_FILE);
    let failed = |why: String| NativeUnitError::Read { path: path.display().to_string(), why };
    let (file, meta) = match crate::include_reads::open_artifact(&path) {
        Ok((file, meta)) if meta.len() <= 1024 => (file, meta),
        Ok(_) => return Err(failed("expected a regular safety marker of at most 1024 bytes".to_owned())),
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok((PublishedSafetyKind::Unknown, false)),
        Err(err) => return Err(failed(err.to_string())),
    };
    let mut input = file.take(meta.len() + 1);
    let mut text = String::new();
    input.read_to_string(&mut text).map_err(|err| failed(err.to_string()))?;
    crate::include_reads::verify_unchanged(&input, &meta).map_err(|err| failed(err.to_string()))?;
    let kind = parse_published_safety(&text);
    Ok((kind, kind == PublishedSafetyKind::VerifiedSafe && text.trim() != VERIFIED_SAFE_MARKER))
}

/// Returns `true` when `<module_dir>/safety` exists and contains `"verified-safe"` (with or
/// without its 64-hex closure proof digest).
pub fn module_is_verified_safe(module_dir: &str) -> Result<bool, NativeUnitError> {
    Ok(read_published_safety(module_dir)? == PublishedSafetyKind::VerifiedSafe)
}

fn script_closure_is_pure_rust(
    graph: &UnitGraph<'_>,
    script: UnitId,
    alloc: Alloc<'_>,
) -> bool {
    let Some(unit) = graph.units.get(script.index()) else {
        return false;
    };
    let name = unit.name.as_str();
    if native::TOOLCHAIN_CLASS.binary_search(&name).is_ok()
        || native::NO_WASM_CLASS.binary_search(&name).is_ok()
        || toolchain::NATIVE_EVERY_MODE.contains(&name)
    {
        return false;
    }
    matches!(native::closure(graph, script, alloc).runner, Runner::Native { because } if because == script)
}

/// Returns `true` iff the compiled build script `script` is statically proven
/// `PublishedSafetyKind::VerifiedSafe` (zero `unsafe`, zero FFI/asm), has no C-toolchain crate
/// (`cc`/`cmake`/`bindgen`/`clang-sys`/`pkg-config`/`libloading`) in its closure, and has no
/// granted host C/build tools in `pins/clang.json` — so it can run hermetically without
/// downloading or unpacking the 1.83 GiB pinned Clang archive (Rule 3, Rule 30).
pub fn script_can_skip_clang_shelf(
    store: &Path,
    graph: &UnitGraph<'_>,
    script: UnitId,
    host: &str,
    inputs: crate::script_unit::NativeInputs<'_>,
    alloc: Alloc<'_>,
) -> bool {
    let Some(unit) = graph.units.get(script.index()) else {
        return false;
    };
    if !script_closure_is_pure_rust(graph, script, alloc) {
        return false;
    }
    let table = match host_tools::host_tools(CLANG_JSON, host, alloc) {
        Ok(table) => table,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::SkipShelfProbe);
            return false;
        }
    };
    if !host_tools::granted(&table, unit.name.as_str(), alloc).is_empty() {
        return false;
    }
    let features = with alloc = alloc { crate::module::sorted_unit_features(unit) };
    let module_dir = match crate::script_unit::module_of_native_inputs(
        store,
        unit.name.as_str(),
        unit.version.as_str(),
        features.as_slice(),
        host,
        inputs,
    ) {
        Ok(Some((dir, _))) => dir,
        Ok(None) => return false,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::SkipShelfProbe);
            return false;
        }
    };
    let Some(module_str) = module_dir.to_str() else {
        return false;
    };
    match module_is_verified_safe(module_str) {
        Ok(safe) => safe,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::SkipShelfProbe);
            false
        }
    }
}

/// Selects the automatic sandbox execution tier for a build script module directory:
/// - `VerifiedSafe` + `script.dylib` -> [`BuildScriptExecTier::InProcVerifiedSafe`]
/// - `VerifiedSafe` + `comptime-traced` -> [`BuildScriptExecTier::TracedConfinedChild`]
/// - `MemUnsafeOnly` + `comptime-traced` -> [`BuildScriptExecTier::TracedConfinedChild`] (NEVER in-process)
/// - `NativeFfi` or no comptime transport -> [`BuildScriptExecTier::HermeticNative`]
pub fn select_build_script_tier(module_dir: &str) -> Result<BuildScriptExecTier, NativeUnitError> {
    let (safety, has_proof) = published_safety(module_dir)?;
    let dir = Path::new(module_dir);
    let artifact = |name: &str| {
        let path = dir.join(name);
        match symlink_metadata(&path) {
            Ok(meta) if meta.is_file() => Ok(true),
            Ok(_) => Err(NativeUnitError::Read { path: path.display().to_string(), why: "expected a regular transport artifact".to_owned() }),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
            Err(err) => Err(NativeUnitError::Read { path: path.display().to_string(), why: err.to_string() }),
        }
    };
    let has_inproc_lib = has_proof && artifact(crate::comptime_script::INPROC_SCRIPT_LIB_FILE)?;
    let has_comptime_traced = artifact(COMPTIME_TRACED_MARKER_FILE)?;
    Ok(match safety {
        PublishedSafetyKind::VerifiedSafe => {
            if has_inproc_lib {
                BuildScriptExecTier::InProcVerifiedSafe
            } else if has_comptime_traced {
                BuildScriptExecTier::TracedConfinedChild
            } else {
                BuildScriptExecTier::HermeticNative
            }
        }
        PublishedSafetyKind::MemUnsafeOnly => {
            if has_comptime_traced {
                BuildScriptExecTier::TracedConfinedChild
            } else {
                BuildScriptExecTier::HermeticNative
            }
        }
        PublishedSafetyKind::NativeFfi | PublishedSafetyKind::Unknown => BuildScriptExecTier::HermeticNative,
    })
}

/// Consume the frame's bytes in place before the read context expires.
fn read_file_on<R>(
    io: &bstd::io::Io,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    folder: &str,
    name: &str,
    consume: impl FnOnce(&[u8]) -> R,
) -> Result<R, NativeUnitError> {
    let failed = |why: String| NativeUnitError::Read { path: format!("{folder}/{name}"), why };
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|e| failed(e.to_string()))?;
    let mut bytes = Bytes::new_in(cx.frame(), "a native build script's input");
    let path = bstd::path::Path::new(name).map_err(|e| failed(e.to_string()))?;
    root.read_all_confined(&cx, &path, &mut bytes).map_err(|e| failed(e.to_string()))?;
    Ok(consume(bytes.as_slice()))
}

#[derive(Clone, Copy)]
pub(crate) enum UnitIgnore {
    WorkCleanup,
    CertifyFallback,
    SkipShelfProbe,
}

impl bstd::error::Why for UnitIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::WorkCleanup => "native-unit-work-cleanup: best-effort private scratch directory removal on drop",
            Self::CertifyFallback => "native-unit-certify-fallback: certification failure falls back to coarse whole-workspace read list",
            Self::SkipShelfProbe => "native-unit-skip-shelf-probe: conservative false falls through to standard clang-shelf native runner",
        }
    }
}

/// A file's bytes through the caller's reusable filesystem-root capability.
fn read_file<R>(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    folder: &str,
    name: &str,
    consume: impl FnOnce(&[u8]) -> R,
) -> Result<R, NativeUnitError> {
    let failed = |why: String| NativeUnitError::Read { path: format!("{folder}/{name}"), why };
    let root = subdir_for_abs(fs_root, folder).map_err(|e| failed(crate::record::home_why_str(&e.why).to_owned()))?;
    read_file_on(fs_root.world(), &root, folder, name, consume)
}

/// Deadline for staging or cleaning a native build-script work tree (`fresh_folder`,
/// `remove_tree_under`). Large C crates like `aws-lc-sys` write thousands of source files
/// concurrently with other workers, so 60s can trip under load; 300s remains a hard bound
/// against hangs (rule 18).
const WORK_TREE_DEADLINE: Duration = Duration::from_secs(300);

/// Removes `<work>/<rel>` (files, then nested directories deepest-first, then `<rel>` itself)
/// through an already-open `bstd` `(io, root)` handle.
fn remove_tree_under_on(
    io: &bstd::io::Io,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    rel: &str,
    alloc: Alloc<'_>,
) {
    let cx = match io.cx(WORK_TREE_DEADLINE, TASK_FRAME) {
        Ok(cx) => cx,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
            return;
        }
    };
    let rel_path = match bstd::path::Path::new(rel) {
        Ok(p) => p,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
            return;
        }
    };
    let sub_dir = root.subdir(&rel_path);
    let walked = match walk_tree(&sub_dir, alloc) {
        Ok(entries) => Some(entries),
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
            None
        }
    };
    if let Some((dirs, files)) = walked {
        for file in files.iter() {
            let sub = format_scratch(alloc, format_args!("{rel}/{}", file.0.as_str()));
            match bstd::path::Path::new(sub.0.as_str()) {
                Ok(path) => {
                    if let Err(err) = root.remove(&cx, &path, Durable::No) {
                        bstd::error::ignored(err, UnitIgnore::WorkCleanup);
                    }
                }
                Err(err) => bstd::error::ignored(err, UnitIgnore::WorkCleanup),
            }
        }
        // `walk_tree` sorts paths lexicographically by bytes, so reverse order visits every child
        // directory before its parent (`a/b` before `a`).
        for dir in dirs.iter().rev() {
            let sub = format_scratch(alloc, format_args!("{rel}/{}", dir.0.as_str()));
            match bstd::path::Path::new(sub.0.as_str()) {
                Ok(path) => {
                    if let Err(err) = root.remove_dir(&cx, &path, Durable::No) {
                        bstd::error::ignored(err, UnitIgnore::WorkCleanup);
                    }
                }
                Err(err) => bstd::error::ignored(err, UnitIgnore::WorkCleanup),
            }
        }
    }
    if let Err(err) = root.remove_dir(&cx, &rel_path, Durable::No) {
        bstd::error::ignored(err, UnitIgnore::WorkCleanup);
    }
}

/// Removes a single native build-script invocation's private work folders and lock files (each
/// named relative to `work`) when the run ends (whether `Ok` or `Err`). Must be declared before
/// any lock handle (`ShimRun`) so the lock fd closes before the lock file is unlinked.
pub(crate) struct RunWorkGuard<'w, 'a> {
    fs_root: &'w bstd::fs::Dir<bstd::fs::ReadWrite>,
    work_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
    dirs: Scratch<'a, Guarded<'a, CapString>>,
    external_dirs: Scratch<'a, (Guarded<'a, CapString>, Guarded<'a, CapString>)>,
    files: Scratch<'a, Guarded<'a, CapString>>,
    alloc: Alloc<'a>,
}

impl<'w, 'a> RunWorkGuard<'w, 'a> {
    pub(crate) fn with_world(
        fs_root: &'w bstd::fs::Dir<bstd::fs::ReadWrite>,
        work_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
        alloc: Alloc<'a>,
    ) -> Self {
        with alloc = alloc {
            Self { fs_root, work_root, dirs: Scratch::new(), external_dirs: Scratch::new(), files: Scratch::new(), alloc }
        }
    }

    fn world(&self) -> (&bstd::io::Io, &bstd::fs::Dir<bstd::fs::ReadWrite>) {
        (self.fs_root.world(), &self.work_root)
    }

    pub(crate) fn push_dir(&mut self, rel: &str) {
        with alloc = self.alloc {
            self.dirs.push(guard(CapString::from_str(rel), self.alloc));
        }
    }

    pub(crate) fn push_external_dir(&mut self, base: &str, rel: &str) {
        with alloc = self.alloc {
            let base = guard(CapString::from_str(base), self.alloc);
            let rel = guard(CapString::from_str(rel), self.alloc);
            self.external_dirs.push((base, rel));
        }
    }

    pub(crate) fn push_file(&mut self, rel: &str) {
        with alloc = self.alloc {
            self.files.push(guard(CapString::from_str(rel), self.alloc));
        }
    }
}

impl Drop for RunWorkGuard<'_, '_> {
    fn drop(&mut self) {
        let io = self.fs_root.world();
        for (base, rel) in self.external_dirs.iter() {
            match subdir_for_abs(self.fs_root, base.0.as_str()) {
                Ok(ext_root) => remove_tree_under_on(io, &ext_root, rel.0.as_str(), self.alloc),
                Err(err) => bstd::error::ignored(err, UnitIgnore::WorkCleanup),
            }
        }
        if self.dirs.is_empty() && self.files.is_empty() {
            return;
        }
        for rel in self.dirs.iter() {
            remove_tree_under_on(io, &self.work_root, rel.0.as_str(), self.alloc);
        }
        if !self.files.is_empty() {
            match io.cx(Duration::from_secs(60), TASK_FRAME) {
                Ok(cx) => {
                    for rel in self.files.iter() {
                        match bstd::path::Path::new(rel.0.as_str()) {
                            Ok(path) => {
                                if let Err(err) = self.work_root.remove(&cx, &path, Durable::No) {
                                    bstd::error::ignored(err, UnitIgnore::WorkCleanup);
                                }
                            }
                            Err(err) => bstd::error::ignored(err, UnitIgnore::WorkCleanup),
                        }
                    }
                }
                Err(err) => bstd::error::ignored(err, UnitIgnore::WorkCleanup),
            }
        }
    }
}

static NEXT_PRIVATE_CFG_SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Ensures `path` exists as a private mode-`0700` leaf directory (creating missing ancestor
/// directories first, never calling `remove_dir_all` on an existing path).
fn ensure_private_parent_dir(path: &str) -> std::io::Result<()> {
    if let Some(parent) = Path::new(path).parent() {
        let mut parents = DirBuilder::new();
        parents.recursive(true);
        parents.create(parent)?;
    }
    let mut leaf = DirBuilder::new();
    leaf.recursive(false);
    #[cfg(unix)]
    leaf.mode(0o700);
    match leaf.create(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => Ok(()),
        Err(error) => Err(error),
    }
}

/// Atomically creates a private mode-`0700` staging directory `<base>/<rel>` under the first
/// trusted user-owned whitespace-free candidate in `candidates` (`(base, create_leaf_if_missing)`),
/// requiring exact mode `0o700` AND ownership by `expected_uid` (`st_uid == geteuid()`).
/// Never touches shared `/tmp`, never probes `exists()` or removes an existing directory before
/// creation, and returns a typed error when no private whitespace-free parent is available.
fn create_private_cfg_dir_in<'a>(
    candidates: &[(&str, bool)],
    tag: &str,
    expected_uid: u32,
) -> Result<(Guarded<'a, CapString>, Guarded<'a, CapString>), Guarded<'a, CapString>> using alloc: Alloc<'a> {
    #[cfg(not(unix))]
    let _ = expected_uid;
    let mut last_error = None;
    for &(base, create_leaf) in candidates {
        if base.is_empty() || !base.starts_with('/') || base.bytes().any(|b| b.is_ascii_whitespace()) {
            continue;
        }
        if create_leaf {
            if let Err(error) = ensure_private_parent_dir(base) {
                last_error = Some((base, error));
                continue;
            }
        }
        let meta = match symlink_metadata(base) {
            Ok(meta) => meta,
            Err(error) => {
                last_error = Some((base, error));
                continue;
            }
        };
        if !meta.is_dir() {
            continue;
        }
        #[cfg(unix)]
        if (meta.mode() & 0o777) != 0o700 || meta.uid() != expected_uid {
            continue;
        }
        for attempt in 0u64..64 {
            let seq = NEXT_PRIVATE_CFG_SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            let mut rel = guard(CapString::from_str(tag), alloc);
            rel.0.push('-');
            rel.0.push_str(blaze_core::decimal::decimal(seq, &mut [0; 20]));
            rel.0.push('-');
            rel.0.push_str(blaze_core::decimal::decimal(attempt, &mut [0; 20]));
            let full = join_parts(&[base, "/", rel.0.as_str()]);
            let mut builder = DirBuilder::new();
            builder.recursive(false);
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(full.0.as_str()) {
                Ok(()) => return Ok((guard(CapString::from_str(base), alloc), rel)),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(error) => {
                    last_error = Some((base, error));
                    break;
                }
            }
        }
    }
    let reason = "no whitespace-free private user-owned directory ($XDG_RUNTIME_DIR or $HOME/.blaze/cfg-tmp) is available for Linux clang.cfg staging";
    Err(match last_error {
        Some((base, error)) => format_scratch(alloc, format_args!("{reason}. Last I/O failure under {base}: {error}")),
        None => guard(CapString::from_str(reason), alloc),
    })
}

/// Resolves the private `cfg-tmp` directory under `$BLAZE_HOME` (when set and non-empty,
/// without falling back to `$HOME` if invalid or non-UTF-8) or `<HOME>/.blaze/cfg-tmp`.
fn cfg_tmp_dir<'a>(
    blaze_home: Option<&std::ffi::OsStr>,
    home: Option<&std::ffi::OsStr>,
    alloc: Alloc<'a>,
) -> Option<Guarded<'a, CapString>> {
    let valid = |p: &str| p.starts_with('/') && !p.bytes().any(|b| b.is_ascii_whitespace());
    if let Some(raw) = blaze_home.filter(|p| !p.is_empty()) {
        let bh = raw.to_str()?;
        let trimmed = bh.trim_end_matches('/');
        if !valid(trimmed) {
            return None;
        }
        return Some(with alloc = alloc { join_parts(&[trimmed, "/cfg-tmp"]) });
    }
    let home = home.filter(|p| !p.is_empty())?.to_str()?.trim_end_matches('/');
    if !valid(home) {
        return None;
    }
    Some(with alloc = alloc { join_parts(&[home, "/", blaze_paths::home::ROOT, "/cfg-tmp"]) })
}

/// Atomically creates a private mode-`0700` whitespace-free directory under `$XDG_RUNTIME_DIR` or
/// `$BLAZE_HOME/cfg-tmp` / `$HOME/.blaze/cfg-tmp` (never shared `/tmp`) for staging Linux
/// `clang.cfg` when the command work directory contains ASCII whitespace.
pub(crate) fn create_private_cfg_dir<'a>(
    tag: &str,
    alloc: Alloc<'a>,
) -> Result<(Guarded<'a, CapString>, Guarded<'a, CapString>), Guarded<'a, CapString>> {
    let xdg = var_os("XDG_RUNTIME_DIR");
    let blaze_home = var_os(blaze_paths::env_vars::BLAZE_HOME);
    let home = var_os("HOME");
    let xdg = xdg.as_deref().and_then(|path| path.to_str()).map(|path| path.trim_end_matches('/'));
    let home_cfg = cfg_tmp_dir(blaze_home.as_deref(), home.as_deref(), alloc);
    #[cfg(unix)]
    let expected_uid = blaze_sys::posix::thread::geteuid();
    #[cfg(not(unix))]
    let expected_uid = 0u32;
    with alloc = alloc {
        let mut candidates = Scratch::with_capacity(2);
        if let Some(dir) = xdg {
            candidates.push((dir, false));
        }
        if let Some(dir) = &home_cfg {
            candidates.push((dir.0.as_str(), true));
        }
        create_private_cfg_dir_in(candidates.as_slice(), tag, expected_uid)
    }
}

/// Stages a Linux `clang.cfg` (and optional `ld.lld` symlink when the shelf only has `bin/lld`)
/// at a whitespace-free path for `CCC_OVERRIDE_OPTIONS` (`--config=<path>` splits on ASCII
/// whitespace in LLVM's `applyOverrideOptions`). When `<work>/cfg/<run_key>` has no whitespace,
/// stages directly under `work`; when `work` contains whitespace (e.g. `/home/Build User/.blaze`),
/// atomically creates a private mode-`0700` directory under `$XDG_RUNTIME_DIR` or
/// `$HOME/.blaze/cfg-tmp` (never shared `/tmp`) cleaned up on drop via `work_guard`.
fn stage_linux_clang_cfg<'a>(
    native: &NativeSetting<'_>,
    target: &str,
    run_key: &str,
    pkg_label: &str,
    shown_maps: &[(&str, &str)],
    shelf: Shelf<'_>,
    embed_runtime_paths: bool,
    work_guard: &mut RunWorkGuard<'_, 'a>,
) -> Result<Guarded<'a, CapString>, NativeUnitError> using alloc: Alloc<'a> {
    let default_rel = join_parts(&["cfg/", run_key]);
    let default_dir = join_parts(&[native.work, "/", default_rel.0.as_str()]);
    let (stage_base, stage_rel, cfg_dir) = if default_dir.0.as_str().bytes().any(|b| b.is_ascii_whitespace()) {
        let fifo_leaf = native
            .jobs
            .fifo()
            .rsplit('/')
            .next()
            .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_' || b == b'.'))
            .unwrap_or("run");
        let short_key = run_key.get(..16).unwrap_or(run_key);
        let tag = join_parts(&["blaze-clang-cfg-", fifo_leaf, "-", short_key]);
        let (base, rel) = create_private_cfg_dir(tag.0.as_str(), alloc).map_err(|why| NativeUnitError::Files {
            package: pkg_label.to_owned(),
            folder: default_dir.0.as_str().to_owned(),
            why: why.0.as_str().to_owned(),
        })?;
        work_guard.push_external_dir(base.0.as_str(), rel.0.as_str());
        let full = join_parts(&[base.0.as_str(), "/", rel.0.as_str()]);
        (base, rel, full)
    } else {
        work_guard.push_dir(default_rel.0.as_str());
        let (io, work_root) = work_guard.world();
        let created = fresh_folder_on(io, work_root, native.work, default_rel.0.as_str(), &[], pkg_label, alloc)?;
        (guard(CapString::from_str(native.work), alloc), default_rel, guard(CapString::from_str(&created), alloc))
    };
    let failed = |why: &str| NativeUnitError::Files {
        package: pkg_label.to_owned(),
        folder: cfg_dir.0.as_str().to_owned(),
        why: why.to_owned(),
    };
    let cfg_text = match native.sysroot {
        Sysroot::LinuxHost => {
            let ld_lld_path = {
                let shelf_ld = join_parts(&[native.shelf, "/bin/ld.lld"]);
                if Path::new(shelf_ld.0.as_str()).exists() {
                    Some(shelf_ld)
                } else {
                    #[cfg(unix)]
                    let shelf_lld = join_parts(&[native.shelf, "/bin/lld"]);
                    let staged_ld = join_parts(&[cfg_dir.0.as_str(), "/ld.lld"]);
                    #[cfg(unix)]
                    unix_symlink(shelf_lld.0.as_str(), staged_ld.0.as_str())
                        .map_err(|e| failed(format_scratch(alloc, format_args!("could not link ld.lld: {e}")).0.as_str()))?;
                    Some(staged_ld)
                }
            };
            let mut rpath_strs = Scratch::new();
            for rpath in native.sdk_rpaths.iter() {
                rpath_strs.push(rpath);
            }
            let link = toolchain::LinuxClangLink {
                lib_dir: native.sdk_lib,
                gcc_lib_dir: native.sdk_gcc_lib,
                dynamic_linker: native.sdk_dynamic_linker,
                rpaths: rpath_strs.as_slice(),
                ld_lld: ld_lld_path.as_ref().map(|path| path.0.as_str()),
                embed_runtime_paths,
            };
            toolchain::format_linux_clang_cfg(native.sdk, link, shown_maps, shelf, alloc)
        }
        Sysroot::Pinned { sha256 } => {
            let verified = toolchain::verify_pinned_sysroot(
                target,
                native.sdk,
                toolchain::PinnedSysrootSource::EnvVar,
                sha256,
                |_| Some(sha256),
            )
            .map_err(|err| with alloc = alloc { failed(err.format_message().as_str()) })?;
            toolchain::format_pinned_cross_clang_cfg(&verified, shown_maps, shelf, alloc)
        }
        Sysroot::MacosSdk => {
            return Err(failed("stage_linux_clang_cfg called for MacosSdk"));
        }
    };
    let cfg_path = join_parts(&[cfg_dir.0.as_str(), "/clang.cfg"]);
    let cfg_rel_file = join_parts(&[stage_rel.0.as_str(), "/clang.cfg"]);
    let io = native.fs_root.world();
    let stage_root = subdir_for_abs(native.fs_root, stage_base.0.as_str())
        .map_err(|e| failed(crate::record::home_why_str(&e.why)))?;
    let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|e| failed(&e.to_string()))?;
    let path = bstd::path::Path::new(cfg_rel_file.0.as_str()).map_err(|e| failed(&e.to_string()))?;
    let file = stage_root.create(&cx, &path).map_err(|e| failed(format_scratch(alloc, format_args!("clang.cfg: {e}")).0.as_str()))?;
    if let Err(e) = file.write_at(&cx, 0, cfg_text.as_bytes(), Durable::No) {
        let why = match file.close(&cx, Durable::No) {
            Ok(_) => format_scratch(alloc, format_args!("write clang.cfg: {e}")),
            Err(close) => format_scratch(alloc, format_args!("write clang.cfg: {e}. Close also failed: {close}")),
        };
        return Err(failed(why.0.as_str()));
    }
    file.close(&cx, Durable::No).map_err(|e| failed(format_scratch(alloc, format_args!("clang.cfg: {e}")).0.as_str()))?;
    Ok(cfg_path)
}

/// `work/<rel>/` made to hold exactly `files` (none when `files` is empty: an empty folder)
/// reusing an already-open `(io, root)` handle on `work`.
fn fresh_folder_on(
    io: &bstd::io::Io,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    work: &str,
    rel: &str,
    files: &[(String, std::vec::Vec<u8>)],
    package: &str,
    alloc: Alloc<'_>,
) -> Result<String, NativeUnitError> {
    let folder = format!("{work}/{rel}");
    let failed = |why: String| NativeUnitError::Files { package: package.to_owned(), folder: folder.clone(), why };
    bstd::path::Path::new(rel).map_err(|e| failed(e.to_string()))?;
    match symlink_metadata(&folder) {
        Ok(meta) if meta.is_dir() => {
            remove_tree_under_on(io, root, rel, alloc);
            if Path::new(&folder).try_exists().map_err(|e| failed(e.to_string()))? {
                return Err(failed("previous work folder could not be removed".to_owned()));
            }
        }
        Ok(_) => return Err(failed("work folder is not a direct directory".to_owned())),
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(failed(e.to_string())),
    }
    let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|e| failed(e.to_string()))?;
    let marker = ".blaze-made";
    let made: Option<(&str, &[u8])> = files.is_empty().then_some((marker, &[]));
    let all = files.iter().map(|(name, bytes)| (name.as_str(), bytes.as_slice())).chain(made);
    for (name, bytes) in all {
        let under = format!("{rel}/{name}");
        let path = bstd::path::Path::new(&under).map_err(|e| failed(e.to_string()))?;
        let file = root.create(&cx, &path).map_err(|e| failed(format!("{name}: {e}")))?;
        // A failed write closes the file before its error is told: the handle is linear, and
        // `?` on the write left it open, dropped.
        if let Err(e) = file.write_at(&cx, 0, bytes, Durable::No) {
            return Err(match file.close(&cx, Durable::No) {
                Ok(_) => failed(format!("{name}: {e}")),
                Err(closed) => failed(format!("{name}: {e}; and its close: {closed}")),
            });
        }
        file.close(&cx, Durable::No).map_err(|e| failed(format!("{name}: {e}")))?;
        #[cfg(unix)]
        if bytes.starts_with(b"#!") {
            use std::os::unix::fs::PermissionsExt as _;
            let full = format!("{work}/{under}");
            std::fs::set_permissions(&full, std::fs::Permissions::from_mode(0o755))
                .map_err(|e| failed(format!("{name}: {e}")))?;
        }
    }
    if files.is_empty() {
        let under_marker = format!("{rel}/{marker}");
        let marker_path = bstd::path::Path::new(&under_marker).map_err(|e| failed(e.to_string()))?;
        root.remove(&cx, &marker_path, Durable::No).map_err(|e| failed(e.to_string()))?;
    }
    Ok(folder)
}

/// `work/<rel>/` made to hold exactly `files` (none when `files` is empty: an empty folder):
/// what an earlier run left there is removed completely (subdirectories included) first, reusing
/// `work_root` with zero nested `Io::native` calls.
pub(crate) fn fresh_folder(work_root: &bstd::fs::Dir<bstd::fs::ReadWrite>, work: &str, rel: &str, files: &[(String, std::vec::Vec<u8>)], package: &str, alloc: Alloc<'_>) -> Result<String, NativeUnitError> {
    fresh_folder_on(work_root.world(), work_root, work, rel, files, package, alloc)
}

/// Content-addressed read-only cache of an immutable `Tree::Mem` package under
/// `<work>/pkg-cache/<digest>/` so crates like `libc` (1,500+ files) are staged once and reused
/// read-only across runs with zero repeated file writes or deletes (Seatbelt mounts `c.package`
/// strictly read-only).
fn cached_mem_pkg_folder(
    io: &bstd::io::Io,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    work: &str,
    run_key: &str,
    package: &str,
    files: &[(String, std::vec::Vec<u8>)],
    alloc: Alloc<'_>,
) -> Result<String, NativeUnitError> {
    let mut h = blaze_ids::Hasher::new("blaze-proc-macro native pkg-cache 1");
    h.update(&crate::wire_len(files.len()).to_le_bytes());
    for (name, bytes) in files {
        h.update(&crate::wire_len(name.len()).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&crate::wire_len(bytes.len()).to_le_bytes());
        h.update(bytes);
    }
    let digest = h.finish();
    let cache_hex = blaze_hex::Hex(&digest.0);
    let final_rel = format_scratch(alloc, format_args!("pkg-cache/{cache_hex}"));
    let final_dir = format!("{work}/{}", final_rel.0.as_str());
    let failed = |why: String| NativeUnitError::Files { package: package.to_owned(), folder: final_dir.clone(), why };
    let present = || match symlink_metadata(&final_dir) {
        Ok(meta) if meta.is_dir() => {
            let real = std::fs::canonicalize(&final_dir).map_err(|e| failed(e.to_string()))?;
            if real != Path::new(&final_dir) {
                return Err(failed("cached package path was redirected".to_owned()));
            }
            // Recheck the complete published tree, including empty directories.
            let path = bstd::path::Path::new(final_rel.0.as_str()).map_err(|e| failed(e.to_string()))?;
            let dir = root.subdir(&path);
            let entries = list_files(&dir, &final_dir, true, alloc, |_| true).map_err(|e| failed(e.to_string()))?;
            let mut expected = std::collections::BTreeMap::new();
            for (name, bytes) in files {
                for (end, _) in name.match_indices('/') {
                    let parent = name.get(..end).ok_or_else(|| failed(format!("invalid cached path: {name}")))?;
                    expected.entry(parent).or_insert(None);
                }
                expected.insert(name.as_str(), Some(bytes.as_slice()));
            }
            if expected.len() != entries.len() {
                return Err(failed("cached package entry count changed".to_owned()));
            }
            let matches_file = |name: &str, bytes: &[u8]| -> Result<bool, NativeUnitError> {
                let path = bstd::path::Path::new(name).map_err(|e| failed(e.to_string()))?;
                let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|e| failed(e.to_string()))?;
                let mut chunk = Bytes::new_in(cx.frame(), "cached package bytes");
                let mut at = 0usize;
                loop {
                    chunk.clear();
                    let n = dir.read_range_confined(&cx, &path, crate::wire_len(at), 64 << 10, &mut chunk)
                        .map_err(|e| failed(format!("{name}: {e}")))?;
                    if n != chunk.as_slice().len() {
                        return Err(failed(format!("{name}: inconsistent cached read length at {at}")));
                    }
                    if n == 0 {
                        return Ok(at == bytes.len());
                    }
                    let end = at.checked_add(n).ok_or_else(|| failed(format!("{name}: cached read offset overflow")))?;
                    if bytes.get(at..end) != Some(chunk.as_slice()) {
                        return Ok(false);
                    }
                    at = end;
                }
            };
            for entry in entries {
                let valid = match expected.get(entry.name.as_str()).copied() {
                    Some(None) => entry.kind == bstd::fs::EntryKind::Dir,
                    Some(Some(bytes)) => entry.kind == bstd::fs::EntryKind::File
                        && entry.len == crate::wire_len(bytes.len())
                        && (!cfg!(unix) || entry.executable == bytes.starts_with(b"#!"))
                        && matches_file(&entry.name, bytes)?,
                    None => false,
                };
                if !valid {
                    return Err(failed(format!("cached package entry changed: {}", entry.name)));
                }
            }
            Ok(true)
        }
        Ok(_) => Err(failed("cached package is not a direct directory".to_owned())),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(false),
        Err(err) => Err(failed(err.to_string())),
    };
    if present()? {
        return Ok(final_dir);
    }
    let stage_rel = format_scratch(alloc, format_args!("pkg-cache/.stage-{run_key}"));
    let _ = fresh_folder_on(io, root, work, stage_rel.0.as_str(), files, package, alloc)?;
    let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|e| failed(e.to_string()))?;
    let from = bstd::path::Path::new(stage_rel.0.as_str()).map_err(|e| failed(e.to_string()))?;
    let to = bstd::path::Path::new(final_rel.0.as_str()).map_err(|e| failed(e.to_string()))?;
    if let Err(error) = root.rename_replacing_unsynced(&cx, &from, &to, bstd::fs::Unsynced::No) {
        remove_tree_under_on(io, root, stage_rel.0.as_str(), alloc);
        if !present()? {
            return Err(failed(format!("could not publish cached package tree: {error}")));
        }
    }
    Ok(final_dir)
}

fn graph_unit<'g, 'u>(graph: &'g UnitGraph<'u>, id: UnitId) -> Result<&'g blaze_unit_graph::Unit<'u>, NativeUnitError> {
    graph.units.get(id.index()).ok_or_else(|| NativeUnitError::Read {
        path: "native build-script unit graph".to_owned(),
        why: format!("missing unit {}", id.index()),
    })
}

/// `script`'s outputs, run native and confined. `serves` is the unit it serves (its cfg is the
/// script's `CARGO_CFG_*`), `because` the toolchain-class unit that made it native (for the
/// error when no setting is given).
/// `producers` are the runs of its `links` dependencies, each with its `links` (brief N8):
/// `deps`' paths are resolved against them, laid read-only for the run.
pub fn native_outputs<'a>(
    setting: &crate::script_unit::Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    serves: UnitId,
    because: UnitId,
    tree: Tree,
    root: crate::script_sandbox::ScriptRoot,
    deps: &[DepMetadata<'_>],
    producers: &[(&str, &DepProducer)],
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, NativeUnitError> {
    let placement = NativePlacement { script, serves, because, target_cfg: graph_unit(graph, serves)?.cfg.as_slice() };
    with alloc = alloc { native_outputs_in(setting, graph, placement, tree, root, deps, producers) }
}

/// The selected side can override the served unit's cfg without changing the graph.
pub(crate) struct NativePlacement<'s, 'u> {
    pub(crate) script: UnitId,
    pub(crate) serves: UnitId,
    pub(crate) because: UnitId,
    pub(crate) target_cfg: &'s [blaze_unit_graph::CfgAtom<'u>],
}

/// The pure tier has no native store, SDK, binary, or try-compile capability.
/// Only the pinned version and replayable git questions are supported.
pub struct SourceInputs<'s> {
    pub target: &'s str,
    pub host: &'s str,
    pub c_mode: CMode,
    pub spawn: &'s crate::spawn_route::SpawnSetting,
    pub deadline: Duration,
}

pub fn source_outputs<'a>(
    inputs: SourceInputs<'_>, graph: &UnitGraph<'_>, script: UnitId,
    side_cfg: Option<&[blaze_unit_graph::CfgAtom<'_>]>,
    tree: &Tree, root: &crate::script_sandbox::ScriptRoot, alloc: Alloc<'a>,
) -> crate::patches::inproc_eval::InprocOutcome<ScriptRun<'a>> {
    use crate::patches::inproc_eval::{BailReason, InprocOutcome};
    let Some(unit) = graph.units.get(script.index()) else { return InprocOutcome::Bail(BailReason::Unsupported) };
    let Some(serves) = crate::script_unit::served(graph, script) else { return InprocOutcome::Bail(BailReason::Unsupported) };
    let Some(served) = graph.units.get(serves.index()) else { return InprocOutcome::Bail(BailReason::Unsupported) };
    // No metadata or dependency mounts are available here. Reject even an
    // unresolved edge instead of constructing a partial environment.
    if !unit.deps.is_empty() || unit.links.is_some() || served.links.is_some()
        || served.deps.iter().any(|dep| graph.units.get(dep.unit.index()).map_or(true, |dep| dep.links.is_some()))
    {
        return InprocOutcome::Bail(BailReason::BuildDependencies);
    }
    let target_cfg = side_cfg.unwrap_or(served.cfg.as_slice());
    let name = unit.name.as_str();
    let version = unit.version.as_str();
    let features = with alloc = alloc { crate::module::sorted_unit_features(unit) };
    let given = Given {
        package: PackageFacts { name, version, meta: graph.meta_of(unit.package).map(|meta| meta.vars()), links: None },
        seen: root.seen(), features: unit.features.as_slice(), target_cfg, target: inputs.target, host: inputs.host, deps: &[],
    };
    let env = blaze_build_script::env(&given, alloc);
    crate::script::source_run(
        unit, served, target_cfg, features.as_slice(), false,
        crate::comptime_script::TracedScript {
            key: ContentId::of("blaze build script source 1", blaze_pins::RUST_TXT.as_bytes()),
            package: &format!("{name} {version}"),
            program: unit.root.as_str(), tree, root, env: &env,
            deps: &dep_mount::DepViews::none(),
            target: inputs.target, host: inputs.host, c_mode: inputs.c_mode,
            pins: inputs.spawn.pins.as_ref(), table: &[], probes: None,
            limits: RunLimits::STANDARD, deadline: inputs.deadline, fuel: blaze_comptime::Fuel::SCRIPT,
        },
        alloc,
    )
}

pub(crate) fn native_outputs_in<'a>(
    setting: &crate::script_unit::Setting<'_>,
    graph: &UnitGraph<'_>,
    placement: NativePlacement<'_, '_>,
    tree: Tree,
    root: crate::script_sandbox::ScriptRoot,
    deps: &[DepMetadata<'_>],
    producers: &[(&str, &DepProducer)],
) -> Result<ScriptRun<'a>, NativeUnitError> using alloc: Alloc<'a> {
    let NativePlacement { script, serves, because, target_cfg } = placement;
    let unit = graph_unit(graph, script)?;
    let (name, version) = (unit.name.as_str(), unit.version.as_str());
    let pkg = || format!("{name} {version}");
    let Some(native) = setting.native else {
        let because = graph_unit(graph, because)?;
        return Err(NativeUnitError::NoNativeSetting { package: pkg(), because: format!("{} {}", because.name.as_str(), because.version.as_str()) });
    };
    // Use the same grants for the preflight, the run key and execution. A malformed
    // pin table cannot establish that all required tools were granted.
    let pin = |why: String| NativeUnitError::PinTable { package: pkg(), why };
    let table = host_tools::host_tools(CLANG_JSON, setting.host, alloc).map_err(|e| pin(e.to_string()))?;
    let tools = host_tools::granted(&table, name, alloc);
    if native::closure_has_crate(graph, script, "cmake", alloc) && !tools.iter().any(|tool| tool.name == "cmake") {
        return Err(NativeUnitError::MissingHostTool { package: pkg(), tool: "cmake" });
    }
    if let Some(missing) = host_tools::missing_for_target(CLANG_JSON, setting.host, name, alloc).map_err(|e| pin(e.to_string()))? {
        return Err(NativeUnitError::MissingHostTool { package: pkg(), tool: missing });
    }

    // Producer-bound calls already admitted a native module, including after
    // a source refusal. Never reinterpret the checkout on that path.
    if setting.producer.is_none() && deps.is_empty() && producers.is_empty() && unit.deps.is_empty()
        && crate::script_unit::served(graph, script) == Some(serves)
    {
        let inputs = SourceInputs {
            host: setting.host, target: setting.target, c_mode: setting.c_mode,
            spawn: &setting.spawn_setting, deadline: native.deadline,
        };
        if let crate::patches::inproc_eval::InprocOutcome::Done(run) =
            source_outputs(inputs, graph, script, Some(target_cfg), &tree, &root, alloc)
        {
            return Ok(run);
        }
    }
    let features = crate::module::sorted_unit_features(unit);
    let facts = PackageFacts { name, version, meta: graph.meta_of(unit.package).map(|meta| meta.vars()), links: unit.links.as_ref().map(|l| l.as_str()) };
    // Brief N8: the key holds each `links` value in the record's form (the wasm sight: a
    // function of the producers' records alone) and what the producers serve (`views.key`
    // below), as a wasm reader's key does; the run is given the values as IT sees them (laid
    // below). A value under neither of a producer's trees is refused here, naming it.
    let dep_error = |why: LayError| NativeUnitError::DepLinks { package: pkg(), why };
    let viewed = dep_mount::view_with_stored(&tree, producers, deps, alloc).map_err(|e| dep_error(LayError::View(e)))?;
    let mut keyed = Scratch::new();
    for (dep, value) in deps.iter().zip(viewed.values.iter()) {
        keyed.push(DepMetadata { links: dep.links, key: dep.key, value: value.as_str() });
    }
    let given = Given { package: facts, seen: root.seen(), features: unit.features.as_slice(), target_cfg, target: setting.target, host: setting.host, deps: &keyed };
    let env = blaze_build_script::env(&given, alloc);

    let pkg_label = pkg();
    let module = crate::script_unit::module_for_setting(setting, name, version, features.as_slice()).map_err(NativeUnitError::Lookup)?.ok_or_else(|| NativeUnitError::NoModule {
        package: pkg(),
        features: features.iter().map(|f| (*f).to_owned()).collect(),
        store: setting.store.display().to_string(),
    })?;
    // Seatbelt matches resolved paths: the store may be named through a link.
    let module = std::fs::canonicalize(&module).map_err(|e| NativeUnitError::Read { path: module.display().to_string(), why: e.to_string() })?;
    let module = module.to_str().ok_or_else(|| NativeUnitError::Read { path: module.display().to_string(), why: "not UTF-8".to_owned() })?.to_owned();
    let program = format!("{module}/script.bin");
    let module_digest = read_file(native.fs_root, &module, "script.bin", blaze_sha256::digest)?;
    if setting.producer.is_some() {
        let matches = read_file(native.fs_root, &module, "bin-sha256", |bytes| {
            core::str::from_utf8(bytes).map(|sha| blaze_hex::is_encoding(sha.trim(), &module_digest))
        })?.map_err(|error| NativeUnitError::Read { path: format!("{module}/bin-sha256"), why: error.to_string() })?;
        if !matches {
            return Err(NativeUnitError::Read {
                path: program,
                why: "the native build script no longer matches bin-sha256".to_owned(),
            });
        }
    }

    // D71: the host tools the table grants this package, each at its real path, by digest.
    if setting.target != setting.host && !matches!(native.sysroot, Sysroot::Pinned { .. }) {
        return Err(pin(format!("cross target {} requires a pinned sysroot, got host {}", setting.target, setting.host)));
    }
    // Every granted program is keyed at its real path: the tool under its name, then each
    // program it starts under `<tool>+<path>` (sorted after the tool's own name, in the table's
    // sorted order); a shelf row's program (nm-row: nm, the shelf's llvm-nm) under the shelf.
    let mut programs = Scratch::new();
    for tool in tools.iter() {
        for (at, program) in tool.programs_in(native.shelf, alloc).into_iter().enumerate() {
            let mut name = guard(CapString::from_str(tool.name), alloc);
            if at > 0 {
                name.0.push('+');
                name.0.push_str(program.as_str());
            }
            programs.push((name, program, *tool));
        }
    }
    let mut tool_keys = Scratch::new();
    for (name, program, tool) in programs.iter() {
        let program = program.as_str();
        let real = std::fs::canonicalize(program).map_err(|e| NativeUnitError::Read { path: program.to_owned(), why: e.to_string() })?;
        if real.as_os_str() != program {
            return Err(NativeUnitError::ToolNotReal { package: pkg(), tool: tool.name.to_owned(), path: program.to_owned(), real: real.display().to_string() });
        }
        let (dir, file) = program.rsplit_once('/').unwrap_or(("/", program));
        let digest = read_file(native.fs_root, if dir.is_empty() { "/" } else { dir }, file, blaze_sha256::digest)?;
        tool_keys.push(HostToolKey::of(tool, name.0.as_str(), digest));
    }

    // The key: the compiler by its shelf digest, the SDK by its version (D69), the tools.
    let sysroot_key = match native.sysroot {
        Sysroot::MacosSdk => {
            let sdk_root = subdir_for_abs(native.fs_root, native.sdk)
                .map_err(|e| NativeUnitError::Read { path: native.sdk.to_owned(), why: crate::record::home_why_str(&e.why).to_owned() })?;
            let sdk_io = native.fs_root.world();
            let text = |file: &str| -> Result<String, NativeUnitError> {
                read_file_on(sdk_io, &sdk_root, native.sdk, file, |bytes| core::str::from_utf8(bytes).map(str::to_owned))?
                    .map_err(|e| NativeUnitError::Read { path: format!("{}/{file}", native.sdk), why: e.to_string() })
            };
            let (settings, built) = (text(blaze_apple_sdk::SETTINGS)?, text(blaze_apple_sdk::SYSTEM_VERSION)?);
            let (_, id) = blaze_apple_sdk::identity_of(&settings, &built).map_err(|why| NativeUnitError::Read { path: native.sdk.to_owned(), why: format!("{why}, which a native script's key holds (D69)") })?;
            join_parts(&["macos-sdk ", &id.to_string()])
        }
        Sysroot::LinuxHost => {
            // `OwnedNativeSetting::sdk_version` covers the complete FHS `/usr` or NixOS split
            // header/lib/gcc/rpath/dynamic-linker content tree (Rule 21).
            join_parts(&["linux-host ", native.sdk_version])
        }
        Sysroot::Pinned { sha256 } => {
            let hex = blaze_hex::encode_in(&sha256, alloc);
            join_parts(&["pinned ", hex.as_str()])
        }
    };
    let compiler = if native.shelf.is_empty() {
        // Pure-Rust VerifiedSafe scripts with no C-toolchain closure or host tools may run without
        // unpacking the 1.83 GiB pinned Clang archive while preserving the exact canonical pin
        // digest in the run key (Rule 3, Rule 25). Every other script is refused loudly.
        if !tools.is_empty()
            || !script_closure_is_pure_rust(graph, script, alloc)
            || !module_is_verified_safe(&module)?
        {
            return Err(NativeUnitError::Shelf { shelf: native.shelf.to_owned(), error: None });
        }
        toolchain::clang_pin(CLANG_JSON, setting.host)
            .map_err(|e| pin(e.to_string()))?
            .sha256
    } else {
        let digest = native.shelf.rsplit('/').next().unwrap_or("");
        blaze_hex::decode_array::<32>(digest.as_bytes())
            .map_err(|error| NativeUnitError::Shelf { shelf: native.shelf.to_owned(), error: Some(error) })?
    };
    let parts = NativeKeyParts { compiler, target: setting.target, sysroot: sysroot_key.0.as_str(), host_tools: &tool_keys };
    let probe_table = Table { rows: setting.table.as_slice() };
    let answers = match &setting.probes {
        Some(probes) => {
            let mut h = blaze_ids::Hasher::new("blaze build-script answers with probes 1");
            h.id(&probe_table.id()).id(&probes.id().0);
            h.finish()
        }
        None => probe_table.id(),
    };
    // A traced script can execute a different artifact and observe a different C mode.
    // Key the exact choice used below, including the bytes of the in-process library.
    let tier = select_build_script_tier(&module)?;
    let mut execution = blaze_ids::Hasher::new("blaze native script execution 1");
    execution.id(&answers);
    let c_mode = match tier {
        BuildScriptExecTier::InProcVerifiedSafe => {
            let digest = read_file(native.fs_root, &module, crate::comptime_script::INPROC_SCRIPT_LIB_FILE, blaze_sha256::digest)?;
            execution.part(b"inproc").part(&digest);
            setting.c_mode
        }
        BuildScriptExecTier::TracedConfinedChild => {
            execution.part(b"traced");
            setting.c_mode
        }
        BuildScriptExecTier::HermeticNative => {
            execution.part(b"native");
            CMode::Built
        }
    };
    let inputs = KeyInputs {
        module: module_digest,
        env: &env,
        answers: execution.finish(),
        c_mode,
        limits: RunLimits::STANDARD,
        runner: runner_key(Runner::Native { because }, &parts),
    };
    let mut scratch = GuardedVec::new();
    // What the producers serve is in the key, as for a wasm reader (rule 21).
    let base: ContentId = viewed.views.key(key::base(&inputs, &mut scratch));

    // Automatic sandbox routing chosen once upfront from `<module>/safety` and transport artifacts
    // (Rules 3, 9, 74):
    // - `InProcVerifiedSafe`: fast in-process traced execution (`comptime_script::run_traced_inproc`)
    // - `TracedConfinedChild`: OS-confined zero-ambient-FS FD-4 child (`comptime_script::run_traced`)
    // - `HermeticNative`: OS-confined `OUT_DIR`-only write jail (`native_script::run_script`)
    match tier {
        tier @ (BuildScriptExecTier::InProcVerifiedSafe | BuildScriptExecTier::TracedConfinedChild) => {
            let area = setting.store.join(blaze_build_script::outputs::FILE_AREA);
            let dep_views = if area.exists() { viewed.views.with_file_area(area) } else { viewed.views };
            let traced = crate::comptime_script::TracedScript {
                key: base,
                package: &pkg_label,
                program: &program,
                tree: &tree,
                root: &root,
                env: &env,
                deps: &dep_views,
                target: setting.target,
                host: setting.host,
                c_mode: setting.c_mode,
                pins: setting.spawn_setting.pins.as_ref(),
                table: &setting.table,
                probes: setting.probes.as_ref(),
                limits: RunLimits::STANDARD,
                deadline: native.deadline,
                fuel: blaze_comptime::Fuel::SCRIPT,
            };
            return if tier == BuildScriptExecTier::InProcVerifiedSafe {
                let inproc_lib = format!("{module}/{}", crate::comptime_script::INPROC_SCRIPT_LIB_FILE);
                crate::comptime_script::run_traced_inproc(&traced, &inproc_lib, alloc)
            } else {
                crate::comptime_script::run_traced(&traced, alloc)
            }
            .map_err(NativeUnitError::Traced);
        }
        BuildScriptExecTier::HermeticNative => {}
    }

    // The package on disk (a workspace member's folder as it is; a fetched package written out
    // under its private run folder) and a private empty `OUT_DIR`. Each invocation uses its own
    // unique `run_key` (`<key_hex>-<cmd_id>-<seq>`) from the command's jobserver so concurrent
    // runs of the same build-script key (same command or separate processes) never collide on
    // `pkg/`, `out/`, `facts/`, or `deps/`.
    let key_hex = blaze_hex::Hex(&base.0);
    let (cmd_id, run_seq) = native.jobs.next_run_id();
    let run_key = format_scratch(alloc, format_args!("{key_hex}-{cmd_id}-{run_seq}"));
    let work_root = subdir_for_abs(native.fs_root, native.work).map_err(|e| NativeUnitError::Files {
        package: pkg(),
        folder: native.work.to_owned(),
        why: crate::record::home_why_str(&e.why).to_owned(),
    })?;
    let mut work_guard = RunWorkGuard::with_world(native.fs_root, work_root, alloc);
    // `written_root`: a fetched tree written out whose package is a folder in it (a git
    // dependency's repository, D230): granted read-only beside the package, as a member's
    // workspace root is, so `$CARGO_MANIFEST_DIR/../../vendor/x` reads the tree.
    let (package_dir, ws_root_dir, written_root): (String, Option<String>, Option<String>) = match &tree {
        // Already the resolved root (`RealRoot`, the edge's one realpath, as Seatbelt matches
        // paths): not resolved again. For a workspace member (`root.seen()` = `/workspace/<rel>`),
        // `package_dir` (CARGO_MANIFEST_DIR + cwd) is `<workspace>/<rel>`, while the workspace
        // root itself remains granted read-only so workspace-relative reads still succeed.
        // Walking and hashing the full workspace is deferred until after the run, and skipped
        // entirely when confined certification proves a smaller exact read set.
        Tree::Dir(dir) => {
            let ws_real = dir.path().to_str().ok_or_else(|| NativeUnitError::Files { package: pkg(), folder: dir.path().display().to_string(), why: "not UTF-8".to_owned() })?.to_owned();
            let rel = root.seen().folder();
            let requested = dir.path().join(rel);
            let pkg_path = std::fs::canonicalize(&requested).map_err(|e| NativeUnitError::Files {
                package: pkg(), folder: requested.display().to_string(), why: e.to_string(),
            })?;
            if !pkg_path.starts_with(dir.path()) {
                return Err(NativeUnitError::Files {
                    package: pkg(), folder: requested.display().to_string(), why: "package resolves outside its workspace".to_owned(),
                });
            }
            let pkg_real = pkg_path.to_str().ok_or_else(|| NativeUnitError::Files { package: pkg(), folder: pkg_path.display().to_string(), why: "not UTF-8".to_owned() })?.to_owned();
            (pkg_real, Some(ws_real), None)
        }
        Tree::Mem { files, submodules, .. } => {
            if let Some((sub, commit)) = submodules.first() {
                let hex = blaze_hex::Hex(commit);
                return Err(NativeUnitError::Files {
                    package: pkg(),
                    folder: sub.as_str().to_owned(),
                    why: format!("package contains unpopulated git submodule `{sub}` at commit {hex}; native build-script materialization refuses unpopulated submodules"),
                });
            }
            let (io, root_dir) = work_guard.world();
            let dir = cached_mem_pkg_folder(io, root_dir, native.work, run_key.0.as_str(), &pkg(), files, alloc)?;
            // The tree is cached read-only under `pkg-cache/<digest>/` and never deleted per run;
            // the package is at the root's folder in it (`""` for a registry crate, whose tree is
            // its package; a git package's dir, D230), the folder `CARGO_MANIFEST_DIR` and the cwd
            // name, never the written root.
            match root.seen().folder() {
                "" => (dir, None, None),
                folder => (format!("{dir}/{folder}"), None, Some(dir)),
            }
        }
    };
    let out_rel = format_scratch(alloc, format_args!("out/{}", run_key.0.as_str()));
    let out_dir = {
        let (io, root_dir) = work_guard.world();
        fresh_folder_on(io, root_dir, native.work, out_rel.0.as_str(), &[], &pkg(), alloc)?
    };
    work_guard.push_dir(out_rel.0.as_str());
    let clang_major = toolchain::clang_major(CLANG_JSON).map_err(|e| pin(e.to_string()))?;
    // N7: the fact shim the command placed in its work folder, and this run's facts folder.
    // A native run's probes are answered from the pins through the fact shim; the questions
    // asked become reads in the wasm path's fact form (native_facts::reads).
    let pins = setting.spawn_setting.pins.as_ref();
    let facts_error = |e: native_facts::NativeFactsError| NativeUnitError::Facts { package: pkg(), why: e.to_string() };
    let fallback_shim;
    let shim: &str = match native.shim {
        Some(path) => path,
        None => {
            fallback_shim = native_facts::placed_shim(native.work, None).map_err(facts_error)?;
            fallback_shim.as_str()
        }
    };
    let facts = native_facts::prepare_with_probes(
        shim,
        native.work,
        run_key.0.as_str(),
        pins,
        setting.host,
        &probe_table,
        alloc,
    )
    .map_err(facts_error)?;
    work_guard.push_dir(format_scratch(alloc, format_args!("facts/{}", run_key.0.as_str())).0.as_str());
    work_guard.push_file(format_scratch(alloc, format_args!("facts/{}.lock", run_key.0.as_str())).0.as_str());
    // The home's file area: each file the script leaves goes there by digest, renamed, never
    // read whole (librocksdb-sys's 810 MB archive); made once, canonical as Seatbelt's paths.
    let area = setting.store.join(blaze_build_script::outputs::FILE_AREA);
    let area_failed = |why: String| NativeUnitError::Files { package: pkg(), folder: area.display().to_string(), why };
    std::fs::create_dir_all(&area).map_err(|e| area_failed(e.to_string()))?;
    let area = std::fs::canonicalize(&area).map_err(|e| area_failed(e.to_string()))?;
    let area = area.to_str().ok_or_else(|| area_failed("not UTF-8".to_owned()))?.to_owned();
    // Brief N8: the producers' trees laid read-only under this run's own folder, each value as
    // this run sees it; what the script prints under them is kept in the record's form.
    let deps_rel = format_scratch(alloc, format_args!("deps/{}", run_key.0.as_str()));
    let laid = {
        let (_, work_dir) = work_guard.world();
        dep_mount::native::lay_with_area(work_dir, native.work, deps_rel.0.as_str(), Some(Path::new(&area)), producers, deps, alloc).map_err(dep_error)?
    };
    if !laid.folders.is_empty() {
        work_guard.push_dir(deps_rel.0.as_str());
    }
    let mut run_deps = Scratch::new();
    for (dep, value) in deps.iter().zip(laid.values.iter()) {
        run_deps.push(DepMetadata { links: dep.links, key: dep.key, value: value.as_str() });
    }
    let run_env = blaze_build_script::env(&Given { deps: &run_deps, ..given }, alloc);
    let mut laid_folders = Scratch::new();
    for folder in laid.folders.iter() {
        laid_folders.push(folder.as_str());
    }
    let mut dep_reads = Scratch::new();
    if let Some(ws) = ws_root_dir.as_deref().filter(|&ws| ws != package_dir.as_str()) {
        dep_reads.push(ws);
    }
    if let Some(written) = written_root.as_deref() {
        dep_reads.push(written);
    }
    dep_reads.extend_from_slice(&laid_folders);
    let mut dep_shown = Scratch::new();
    for (real, shown) in laid.shown.iter() {
        dep_shown.push((real.as_str(), shown.as_str()));
    }
    // Linux Landlock extra sysroot roots — exact 1:1 parity with `resolve_linux_sysroot`'s
    // `sdk_version` (`<sdk_extra>/include`, NixOS `sdk_lib`/`sdk_rpaths`, keyed FHS libc/CRT
    // files, external symlink targets, and external `sdk_dynamic_linker`) (Rule 21, Rule 30).
    let mut sysroot_extra_reads = Scratch::new();
    if native.sysroot == Sysroot::LinuxHost {
        for path in native.sdk_extra_reads.iter() {
            sysroot_extra_reads.push(path);
        }
    }
    let shelf = Shelf { dir: native.shelf, clang_major };
    let linux_clang_cfg = if !native.shelf.is_empty() && matches!(native.sysroot, Sysroot::LinuxHost | Sysroot::Pinned { .. }) {
        let mut shown_maps = Scratch::new();
        shown_maps.push(("/out", out_dir.as_str()));
        shown_maps.push((root.seen().mount(), package_dir.as_str()));
        for (real, shown) in dep_shown.iter() {
            shown_maps.push((*shown, *real));
        }
        shown_maps.push(("/sdk", native.sdk));
        if let Some(extra) = native.sdk_extra {
            shown_maps.push(("/sdk-headers", extra));
        }
        if let Some(lib) = native.sdk_lib {
            shown_maps.push(("/sdk-lib", lib));
        }
        if let Some(gcc_lib) = native.sdk_gcc_lib {
            shown_maps.push(("/sdk-gcc", gcc_lib));
        }
        for rpath in native.sdk_rpaths.iter() {
            shown_maps.push(("/sdk-rpath", rpath));
        }
        shown_maps.push(("/toolchain/clang", native.shelf));
        Some(stage_linux_clang_cfg(
            &native,
            setting.target,
            run_key.0.as_str(),
            &pkg(),
            shown_maps.as_slice(),
            shelf,
            host_tools::runs_out_dir(&tools),
            &mut work_guard,
        )?)
    } else {
        None
    };
    let c = CInputs {
        shelf,
        sysroot_kind: native.sysroot,
        sysroot: native.sdk,
        sysroot_extra_reads: sysroot_extra_reads.as_slice(),
        linux_clang_cfg: linux_clang_cfg.as_ref().map(|path| path.0.as_str()),
        out_dir: &out_dir,
        package: &package_dir,
        seen: root.seen(),
        macos_min: MACOS_MIN,
    };
    let run = NativeScript {
        key: base,
        files: &area,
        program: &program,
        c,
        env: &run_env,
        reads: &dep_reads,
        shown: &dep_shown,
        host_tools: &tools,
        facts: Some(&facts),
        jobs: Some(native.jobs),
        confined: None,
        limits: RunLimits::STANDARD,
        deadline: native.deadline,
        fs_root: native.fs_root,
    };
    let probe_rpc = match &setting.probes {
        Some(probes) => Some(
            native_facts::ProbeRpcServer::start(&facts, setting.host, probes.clone(), native.deadline)
                .map_err(facts_error)?,
        ),
        None => None,
    };
    let ran = run_script(&run, alloc);
    let rpc_report = match probe_rpc {
        Some(server) => Some(server.finish().map_err(facts_error)?),
        None => None,
    };
    let asked = native_facts::reads_with_rpc(&facts, pins, rpc_report.as_ref(), alloc).map_err(facts_error)?;
    let ran = match ran {
        Ok(ran) => ran,
        Err(run) if !asked.refused.is_empty() => return Err(NativeUnitError::FactRefused { package: pkg(), refused: asked.refused, run }),
        Err(run) => return Err(NativeUnitError::Run(run)),
    };

    // Prefer a kernel-confined certified read set for workspace members: proves that the script
    // produces byte-identical outputs when Seatbelt/Landlock grants ONLY the recorded paths,
    // avoiding walking/hashing the entire workspace and preventing spurious incremental wakes.
    let certified = match ws_root_dir.as_deref() {
        Some(ws_real) => certify_member_reads_in(
            CertifyInput {
                tree: &tree,
                ws_real,
                pkg_real: &package_dir,
                out_dir: &out_dir,
                work: native.work,
                key_hex: run_key.0.as_str(),
                package_label: name,
                run: &run,
                laid_folders: &laid_folders,
                shim: Some(shim),
                pins,
                host: setting.host,
                table: &probe_table,
                probes: setting.probes.as_ref(),
                ran: &ran,
                asked: &asked,
            },
        ),
        None => None,
    };
    let mut reads = std::vec::Vec::new();
    if let Some(specs) = certified {
        reads.reserve(specs.len());
        for (prefix, rel, digest) in specs.iter() {
            let subject = format!("{prefix}{rel}");
            reads.push(Read { subject, digest: *digest });
        }
    } else if let Some(ws_real) = ws_root_dir.as_deref() {
        // Fetched memory packages are pinned by the lock and base key. Only direct workspace
        // trees need a coarse read for each name when certification cannot narrow the set.
        let ws_dir = subdir_for_abs(native.fs_root, ws_real)
            .map_err(|e| NativeUnitError::Files { package: pkg(), folder: ws_real.to_owned(), why: crate::record::home_why_str(&e.why).to_owned() })?;
        let entries = listed_workspace_with_dirs(&ws_dir, ws_real, &tree, alloc)
            .map_err(|e| NativeUnitError::Files { package: pkg(), folder: ws_real.to_owned(), why: e.to_string() })?;
        // File digests alone cannot invalidate a negative lookup when a new name appears.
        reads.reserve(entries.len() + 1);
        let root_listing = TreeRead::Listing.answer(&tree, "")
            .map_err(|e| NativeUnitError::Files { package: pkg(), folder: ws_real.to_owned(), why: e.0 })?;
        reads.push(Read { subject: "dir:".to_owned(), digest: root_listing });
        for entry in entries {
            let kind = if entry.kind == bstd::fs::EntryKind::Dir { "dir" } else { "file" };
            let subject = format!("{kind}:{}", entry.name);
            let digest = match answer_now(&tree, &subject) {
                Ok(digest) => digest,
                Err(e) => return Err(NativeUnitError::Files { package: pkg(), folder: package_dir, why: e.0 }),
            };
            reads.push(Read { subject, digest });
        }
    }
    // The facts the script asked (N7), each with the pins' answer now (`None` where refused).
    reads.extend(asked.reads);
    Ok(ScriptRun { outputs: ran.outputs, base, reads, fuel: 0, peak_memory: 0, spawns: 0 })
}

enum RerunTarget<'a> {
    WorkspaceRel(Guarded<'a, CapString>),
    OutDir,
    WorkspaceRoot,
    Escape,
}

fn strip_dir_prefix<'p>(path: &'p str, dir: &str) -> Option<&'p str> {
    let rest = path.strip_prefix(dir)?;
    if rest.is_empty() {
        Some("")
    } else {
        rest.strip_prefix('/')
    }
}

fn normalize_under_workspace<'a>(base_rel: &str, raw_rel: &str) -> RerunTarget<'a> using alloc: Alloc<'a> {
    let mut segs = Scratch::new();
    if !base_rel.is_empty() {
        for seg in base_rel.split('/') {
            if !seg.is_empty() {
                segs.push(seg);
            }
        }
    }
    for seg in raw_rel.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if segs.pop().is_none() {
                    return RerunTarget::Escape;
                }
            }
            part => segs.push(part),
        }
    }
    if segs.is_empty() {
        return RerunTarget::WorkspaceRoot;
    }
    let mut out = guard(CapString::new(), alloc);
    for (idx, seg) in segs.iter().enumerate() {
        if idx > 0 {
            out.0.push('/');
        }
        out.0.push_str(seg);
    }
    RerunTarget::WorkspaceRel(out)
}

/// Resolves a `cargo:rerun-if-changed=<raw>` path to a normalized workspace-relative path.
/// Returns `WorkspaceRoot` or `Escape` when the path cannot be safely narrowed below the full
/// workspace root, causing certification to fall back to the coarse workspace read list.
fn resolve_rerun_path<'a>(raw: &str, ws_real: &str, pkg_rel: &str, out_dir: &str) -> RerunTarget<'a> using alloc: Alloc<'a> {
    if raw.is_empty() {
        return RerunTarget::Escape;
    }
    if raw.starts_with('/') {
        if let Some(rest) = strip_dir_prefix(raw, out_dir) {
            if rest.split('/').any(|part| part == "..") {
                return RerunTarget::Escape;
            }
            return RerunTarget::OutDir;
        }
        if let Some(rest) = strip_dir_prefix(raw, ws_real) {
            return normalize_under_workspace("", rest);
        }
        if let Some(rest) = strip_dir_prefix(raw, "/workspace") {
            return normalize_under_workspace("", rest);
        }
        return RerunTarget::Escape;
    }
    normalize_under_workspace(pkg_rel, raw)
}

fn covers_package(rel: &str, pkg_rel: &str) -> bool {
    if pkg_rel.is_empty() {
        return !rel.is_empty();
    }
    rel == pkg_rel || strip_dir_prefix(rel, pkg_rel).is_some()
}

fn join_rel<'a>(base: &str, sub: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    if base.is_empty() {
        GuardedString::from_str(sub)
    } else if sub.is_empty() {
        GuardedString::from_str(base)
    } else {
        let mut path = GuardedString::with_capacity(base.len() + 1 + sub.len());
        path.push_str(base);
        path.push('/');
        path.push_str(sub);
        path
    }
}

fn cleanup_cert_dir(fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>, dir: &str, alloc: Alloc<'_>) {
    let sub = match subdir_for_abs(fs_root, dir) {
        Ok(sub) => sub,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
            return;
        }
    };
    let entries = match list_files(&sub, dir, false, alloc, |_| true) {
        Ok(entries) => entries,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
            return;
        }
    };
    for entry in entries {
        if let Err(err) = remove(&sub, dir, &entry.name) {
            bstd::error::ignored(err, UnitIgnore::WorkCleanup);
        }
    }
}

pub struct CertifyInput<'a, 's> {
    pub tree: &'s Tree,
    pub ws_real: &'s str,
    pub pkg_real: &'s str,
    pub out_dir: &'s str,
    pub work: &'s str,
    pub key_hex: &'s str,
    pub package_label: &'s str,
    pub run: &'s NativeScript<'s>,
    pub laid_folders: &'s [&'s str],
    pub shim: Option<&'s str>,
    pub pins: Option<&'s crate::spawn_route::FactPins>,
    pub host: &'s str,
    pub table: &'s Table<'s>,
    pub probes: Option<&'s crate::script_probes::ScriptProbes>,
    pub ran: &'s NativeScriptRun<'a>,
    pub asked: &'s native_facts::Asked,
}

/// Certifies a narrow, exact read set for a native workspace-member build script by re-running it
/// under stricter OS confinement (Seatbelt literal file rules / Landlock) and verifying identical
/// outputs, headers, and fact queries. Returns `None` on any mismatch or edge case so the caller
/// falls back to the coarse whole-workspace read list (100% sound).
pub fn certify_member_reads<'a>(
    input: CertifyInput<'a, '_>,
    alloc: Alloc<'a>,
) -> Option<GuardedVec<'a, (&'static str, GuardedString<'a>, Option<ContentId>)>> {
    with alloc = alloc { certify_member_reads_in(input) }
}

type ReadSpec<'a> = (&'static str, GuardedString<'a>, Option<ContentId>);

/// A failed observation disqualifies the narrow read set. Record the reason at its call site.
#[track_caller]
fn certification_observation<T, E>(result: Result<T, E>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(error) => {
            bstd::error::ignored(error, UnitIgnore::CertifyFallback);
            None
        }
    }
}

fn certify_member_reads_in<'a>(input: CertifyInput<'a, '_>) -> Option<GuardedVec<'a, ReadSpec<'a>>> using alloc: Alloc<'a> {
    if input.ran.headers_read != 0 || !input.run.host_tools.is_empty() || !input.ran.outputs.errors.is_empty() {
        return None;
    }
    let pkg_rel = strip_dir_prefix(input.pkg_real, input.ws_real)?;
    let fs_root = input.run.fs_root;
    let work_root = match subdir_for_abs(fs_root, input.work) {
        Ok(dir) => dir,
        Err(err) => {
            bstd::error::ignored(err, UnitIgnore::CertifyFallback);
            return None;
        }
    };
    let mut cert_guard = RunWorkGuard::with_world(fs_root, work_root, alloc);
    let cert_key = match input.run.jobs {
        Some(jobs) => {
            let (cmd_id, seq) = jobs.next_run_id();
            format_scratch(alloc, format_args!("{}-cert-{cmd_id}-{seq}", input.key_hex))
        }
        None => format_scratch(alloc, format_args!("{}-cert", input.key_hex)),
    };
    let cert_out_rel = format_scratch(alloc, format_args!("out/{}", cert_key.0.as_str()));
    let cert_out_dir = {
        let (_, work_dir) = cert_guard.world();
        match fresh_folder(work_dir, input.work, cert_out_rel.0.as_str(), &[], input.package_label, alloc) {
            Ok(dir) => dir,
            Err(err) => {
                bstd::error::ignored(err, UnitIgnore::CertifyFallback);
                return None;
            }
        }
    };
    cert_guard.push_dir(cert_out_rel.0.as_str());
    let cert_facts = match input.shim {
        Some(shim) => {
            let f = certification_observation(native_facts::prepare_with_probes(
                shim,
                input.work,
                cert_key.0.as_str(),
                input.pins,
                input.host,
                input.table,
                alloc,
            ))?;
            cert_guard.push_dir(format_scratch(alloc, format_args!("facts/{}", cert_key.0.as_str())).0.as_str());
            cert_guard.push_file(format_scratch(alloc, format_args!("facts/{}.lock", cert_key.0.as_str())).0.as_str());
            Some(f)
        }
        None => None,
    };

    let certify = |run: &NativeScript<'_>| {
        let cert_rpc = match (&cert_facts, input.probes) {
            (Some(cf), Some(probes)) => {
                Some(certification_observation(native_facts::ProbeRpcServer::start(cf, input.host, probes.clone(), input.run.deadline))?)
            }
            (None, None) | (None, Some(_)) | (Some(_), None) => None,
        };
        let cert_res = run_script(run, alloc);
        let cert_rpc_report = match cert_rpc {
            Some(server) => Some(certification_observation(server.finish())?),
            None => None,
        };
        cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
        let cert = certification_observation(cert_res)?;
        if let Some(ref cf) = cert_facts {
            let cert_asked = certification_observation(native_facts::reads_with_rpc(cf, input.pins, cert_rpc_report.as_ref(), alloc))?;
            if !cert_asked.refused.is_empty()
                || cert_asked.reads != input.asked.reads
                || cert_asked.probes != input.asked.probes
            {
                return None;
            }
        }
        if cert.headers_read != 0 || cert.headers != input.ran.headers || cert.outputs != input.ran.outputs
            || cert.rerun_if_changed.as_slice() != input.ran.rerun_if_changed.as_slice()
        {
            return None;
        }
        Some(())
    };

    if !input.ran.rerun_if_changed.is_empty() {
        let mut candidates = Scratch::new();
        for raw in input.ran.rerun_if_changed.iter() {
            match resolve_rerun_path(raw.as_str(), input.ws_real, pkg_rel, input.out_dir) {
                RerunTarget::OutDir => {}
                RerunTarget::WorkspaceRoot | RerunTarget::Escape => {
                    cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                    return None;
                }
                RerunTarget::WorkspaceRel(rel) => candidates.push(rel),
            }
        }
        candidates.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));

        let mut confined_files = Scratch::new();
        let mut granted_dirs = Scratch::new();
        let mut granted_dir_rels = Scratch::new();
        let mut specs: GuardedVec<'a, ReadSpec<'a>> = GuardedVec::new();

        let mut previous = None;
        for rel_str in candidates.iter().map(|candidate| candidate.0.as_str()) {
            if previous == Some(rel_str) {
                continue;
            }
            previous = Some(rel_str);
            match TreeRead::File.answer(input.tree, rel_str) {
                Err(error) => {
                    bstd::error::ignored(error, UnitIgnore::CertifyFallback);
                    cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                    return None;
                }
                Ok(None) => {
                    specs.push(("file:", GuardedString::from_str(rel_str), None));
                }
                Ok(Some(digest)) if digest == NOT_A_FILE => {
                    if !input.tree.is_direct(rel_str) {
                        cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                        return None;
                    }
                    let listing = certification_observation(TreeRead::Listing.answer(input.tree, rel_str))?;
                    specs.push(("dir:", GuardedString::from_str(rel_str), listing));
                    let full_dir = format_scratch(alloc, format_args!("{}/{rel_str}", input.ws_real));
                    let sub_cap = match subdir_for_abs(fs_root, full_dir.0.as_str()) {
                        Ok(dir) => dir,
                        Err(err) => {
                            bstd::error::ignored(err, UnitIgnore::CertifyFallback);
                            return None;
                        }
                    };
                    let (sub_dirs, sub_files) = certification_observation(walk_tree(&sub_cap, alloc))?;
                    for sub in sub_dirs.iter() {
                        let sub_rel = join_rel(rel_str, sub.0.as_str());
                        if !input.tree.is_direct(sub_rel.as_str()) {
                            cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                            return None;
                        }
                        let sub_listing = certification_observation(TreeRead::Listing.answer(input.tree, sub_rel.as_str()))?;
                        specs.push(("dir:", sub_rel, sub_listing));
                    }
                    for file in sub_files.iter() {
                        let file_rel = join_rel(rel_str, file.0.as_str());
                        if !input.tree.is_direct(file_rel.as_str()) {
                            cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                            return None;
                        }
                        let file_digest = certification_observation(TreeRead::File.answer(input.tree, file_rel.as_str()))?;
                        specs.push(("file:", file_rel, file_digest));
                    }
                    granted_dirs.push(full_dir);
                    granted_dir_rels.push(guard(CapString::from_str(rel_str), alloc));
                }
                Ok(Some(digest)) => {
                    if !input.tree.is_direct(rel_str) {
                        cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                        return None;
                    }
                    confined_files.push(guard(CapString::from_str(rel_str), alloc));
                    specs.push(("file:", GuardedString::from_str(rel_str), Some(digest)));
                }
            }
        }

        // Ensure `c.package` (the child's cwd) gets ancestor `file-read-metadata` in the SBPL
        // profile by anchoring at least one existing direct file or directory under `pkg_rel`.
        let has_cwd_anchor = confined_files.iter().any(|f| covers_package(f.0.as_str(), pkg_rel))
            || granted_dir_rels.iter().any(|d| covers_package(d.0.as_str(), pkg_rel));
        if !has_cwd_anchor {
            let mut anchored = false;
            for name in ["build.rs", "Cargo.toml"] {
                let anchor = join_rel(pkg_rel, name);
                if input.tree.is_direct(anchor.as_str()) {
                    if let Ok(Some(digest)) = TreeRead::File.answer(input.tree, anchor.as_str()) {
                        if digest != NOT_A_FILE {
                            confined_files.push(guard(CapString::from_str(anchor.as_str()), alloc));
                            specs.push(("file:", anchor, Some(digest)));
                            anchored = true;
                            break;
                        }
                    }
                }
            }
            if !anchored {
                cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
                return None;
            }
        }

        let mut confined_refs = Scratch::with_capacity(confined_files.len());
        confined_refs.extend_from_iter(confined_files.iter().map(|file| file.0.as_str()));
        confined_refs.sort_unstable();
        confined_refs.dedup();
        let mut cert_reads = Scratch::new();
        cert_reads.extend_from_slice(input.laid_folders);
        for dir in granted_dirs.iter() {
            cert_reads.push(dir.0.as_str());
        }

        let cert_run = NativeScript {
            c: CInputs { out_dir: &cert_out_dir, ..input.run.c },
            reads: &cert_reads,
            facts: cert_facts.as_ref(),
            confined: Some(ConfinedFiles { workspace: input.ws_real, files: &confined_refs }),
            ..*input.run
        };
        certify(&cert_run)?;

        specs.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
        specs.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        return Some(specs);
    }

    // No `rerun-if-changed` emitted: for a member below the workspace root, try certifying with
    // ONLY `c.package` granted (not the whole workspace). If certified, record directory listings
    // and file digests under `pkg_rel` only, so edits in other crates never wake this script.
    if !pkg_rel.is_empty() && input.tree.is_direct(pkg_rel) {
        let cert_run = NativeScript {
            c: CInputs { out_dir: &cert_out_dir, ..input.run.c },
            reads: input.laid_folders,
            facts: cert_facts.as_ref(),
            confined: None,
            ..*input.run
        };
        certify(&cert_run)?;
        let pkg_listing = certification_observation(TreeRead::Listing.answer(input.tree, pkg_rel))?;
        let pkg_cap = match subdir_for_abs(fs_root, input.pkg_real) {
            Ok(dir) => dir,
            Err(err) => {
                bstd::error::ignored(err, UnitIgnore::CertifyFallback);
                return None;
            }
        };
        let (sub_dirs, sub_files) = certification_observation(walk_tree(&pkg_cap, alloc))?;
        let mut out = GuardedVec::with_capacity((1 + sub_dirs.len() + sub_files.len()).min(4096));
        out.push(("dir:", GuardedString::from_str(pkg_rel), pkg_listing));
        for sub in sub_dirs.iter() {
            let sub_rel = join_rel(pkg_rel, sub.0.as_str());
            if !input.tree.is_direct(sub_rel.as_str()) {
                return None;
            }
            let listing = certification_observation(TreeRead::Listing.answer(input.tree, sub_rel.as_str()))?;
            out.push(("dir:", sub_rel, listing));
        }
        for file in sub_files.iter() {
            let file_rel = join_rel(pkg_rel, file.0.as_str());
            if !input.tree.is_direct(file_rel.as_str()) {
                return None;
            }
            let digest = certification_observation(TreeRead::File.answer(input.tree, file_rel.as_str()))?;
            out.push(("file:", file_rel, digest));
        }
        return Some(out);
    }

    cleanup_cert_dir(fs_root, &cert_out_dir, alloc);
    None
}

#[cfg(test)]
pub(crate) mod tests {
    use crate::TestValue as _;
    #[cfg(unix)]
    use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};

    use blaze_build_script::{
        env::{Given, PackageFacts},
        key::{self, CMode, KeyInputs, RunLimits},
        native::Runner,
        probe::Table,
        toolchain::Mode,
    };
    use blaze_manifest::lock::LockId;
    use blaze_unit_graph::{CfgAtom, Resolver, Scratch, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
    use edition::PackageEdition;

    use super::{NativeKeyParts, placed, runner_key, sdk_version};
    use blaze_unit_graph::scratch as graph_column;

    #[test]
    fn cached_package_rechecks_nested_bytes_and_empty_directories() {
        let work = std::env::temp_dir().join(format!("blaze-pkg-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work);
        std::fs::create_dir_all(&work).required("work");
        let work = work.canonicalize().required("canonical work");
        let (io, fs_root) = crate::record::native_fs_root_for_test(&work).required("fs root");
        let name = work.to_str().required("utf8");
        let root = crate::record::subdir_for_abs(&fs_root, name).required("work root");
        let files = [("sub/.input".to_owned(), b"abc".to_vec())];
        let cached = || super::cached_mem_pkg_folder(&io, &root, name, "run", "pkg", &files, blaze_own::testing::heap().alloc());
        let folder = cached().required("publish");
        assert_eq!(cached().required("hit"), folder);
        let nested = std::path::Path::new(&folder).join("sub/.input");
        std::fs::write(&nested, b"xyz").required("mutate");
        assert!(cached().is_err());
        std::fs::write(&nested, b"abc").required("restore");
        std::fs::create_dir(std::path::Path::new(&folder).join(".extra")).required("empty dir");
        assert!(cached().is_err());
        std::fs::remove_dir_all(work).required("cleanup");
    }

    pub(crate) fn unit_text(s: &str) -> Text<'static> {
        Text::from_str_in(s, blaze_own::testing::heap().alloc())
    }

    pub(crate) fn unit(name: &str, kind: UnitKind<'static>, deps: &[u32], build_script: Option<u32>) -> Unit<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        Unit {
            package: LockId(0),
            name: unit_text(name),
            version: unit_text("1.0.0"),
            kind,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Target,
            edition: PackageEdition::of_manifest("2021").required("an edition"),
            crate_name: unit_text(name),
            root: unit_text("build.rs"),
            features: graph_column(alloc),
            cfg: graph_column(alloc),
            deps: with alloc = alloc {
                Scratch::from_iter(deps.iter().map(|&u| UnitDep { name: unit_text("dep"), unit: UnitId(u) }))
            },
            build_script: build_script.map(UnitId),
            links: None,
        }
    }

    /// The external unit graph owns its vectors. Fixtures supply fixed arrays.
    pub(crate) fn unit_graph<const N: usize>(resolver: Resolver, units: [Unit<'static>; N]) -> UnitGraph<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let units = with alloc = alloc { Scratch::from_iter(units) };
        UnitGraph { units, resolver, meta: graph_column(alloc), left_out: graph_column(alloc) }
    }

    /// Every build script is placed natively across `Check`, `Build`, and `Run`, preserving the
    /// toolchain-class `because` unit when present (else the script unit itself), and keying by
    /// the native compiler/sysroot parts.
    #[test]
    fn script_unit_places_a_native_class_script_native_for_build_and_keys_it_apart() {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = unit_graph(Resolver::V3, [
            unit("zstd-sys", UnitKind::BuildScript, &[1], None), // 0
            unit("cc", UnitKind::Lib, &[], None), // 1
            unit("pure", UnitKind::BuildScript, &[3], None), // 2
            unit("autocfg", UnitKind::Lib, &[], None), // 3
            unit("zstd-sys", UnitKind::Lib, &[], Some(0)), // 4
            unit("pure", UnitKind::Lib, &[], Some(2)), // 5
        ]);

        let native = placed(&graph, UnitId(0), Mode::Build, alloc);
        let pure_native = placed(&graph, UnitId(2), Mode::Build, alloc);
        assert_eq!(native, Runner::Native { because: UnitId(1) });
        assert_eq!(pure_native, Runner::Native { because: UnitId(2) });
        assert_eq!(placed(&graph, UnitId(0), Mode::Run, alloc), native);
        assert_eq!(placed(&graph, UnitId(0), Mode::Check, alloc), native);
        assert_eq!(placed(&graph, UnitId(2), Mode::Check, alloc), pure_native);

        let cfg = [CfgAtom::flag("unix", alloc)];
        let given = Given {
            package: PackageFacts { name: "zstd-sys", version: "1.0.0", ..PackageFacts::default() },
            seen: blaze_expand::seen::SeenRoot::Package,
            features: &[],
            target_cfg: &cfg,
            target: "aarch64-apple-darwin",
            host: "aarch64-apple-darwin",
            deps: &[],
        };
        let env = blaze_build_script::env(&given, alloc);
        let parts_a = NativeKeyParts { compiler: [4; 32], target: "aarch64-apple-darwin", sysroot: "macos-sdk 27.2", host_tools: &[] };
        let parts_b = NativeKeyParts { compiler: [5; 32], target: "aarch64-apple-darwin", sysroot: "macos-sdk 27.2", host_tools: &[] };
        let key_of = |runner: Runner, parts: &NativeKeyParts<'_>| {
            let inputs = KeyInputs {
                module: [1; 32],
                env: &env,
                answers: Table::EMPTY.id(),
                c_mode: CMode::Built,
                limits: RunLimits::STANDARD,
                runner: runner_key(runner, parts),
            };
            key::base(&inputs, &mut super::GuardedVec::new_in(alloc))
        };
        assert_ne!(key_of(native, &parts_a), key_of(native, &parts_b));
        println!("placed: zstd-sys build {native:?}, pure build {pure_native:?}");
    }

    /// Scripts whose closures hold bindgen/clang-sys/libloading or cc are placed natively across
    /// every mode, naming the least toolchain-class unit in their closure.
    #[test]
    fn a_script_whose_closure_cannot_be_wasm_is_native_in_check() {
        let alloc = blaze_own::testing::heap().alloc();
        let graph = unit_graph(Resolver::V3, [
            unit("turso_sdk_kit", UnitKind::BuildScript, &[1], None), // 0
            unit("bindgen", UnitKind::Lib, &[2], None), // 1
            unit("clang-sys", UnitKind::Lib, &[3], None), // 2
            unit("libloading", UnitKind::Lib, &[], None), // 3
            unit("pg_query", UnitKind::BuildScript, &[1, 5], None), // 4
            unit("cc", UnitKind::Lib, &[], None), // 5
            unit("spawns_only", UnitKind::BuildScript, &[5], None), // 6
        ]);
        for mode in [Mode::Check, Mode::Build, Mode::Run] {
            assert_eq!(placed(&graph, UnitId(0), mode, alloc), Runner::Native { because: UnitId(1) }, "{mode:?}");
            assert_eq!(placed(&graph, UnitId(4), mode, alloc), Runner::Native { because: UnitId(1) }, "{mode:?}");
            assert_eq!(placed(&graph, UnitId(6), mode, alloc), Runner::Native { because: UnitId(5) }, "{mode:?}");
        }
    }

    /// The SDK's version is read with or without spaces around the colon, and refused when
    /// absent.
    #[test]
    fn the_sdk_version_is_read_from_its_settings() {
        assert_eq!(sdk_version(r#"{"CanonicalName":"macosx27.2","Version":"27.2"}"#), Some("27.2"));
        assert_eq!(sdk_version("{\n  \"Version\" : \"15.0\",\n}"), Some("15.0"));
        assert_eq!(sdk_version(r#"{"CanonicalName":"macosx"}"#), None);
    }

    #[test]
    fn rerun_if_changed_path_resolution_handles_member_root_and_escapes() {
        let alloc = blaze_own::testing::heap().alloc();
        let ws = "/repo";
        let pkg = "crates/chainspec";
        let out = "/work/out/abc";
        let resolved = |raw: &str| with alloc = alloc { super::resolve_rerun_path(raw, ws, pkg, out) };
        assert!(matches!(resolved("build.rs"), super::RerunTarget::WorkspaceRel(path) if path.0.as_str() == "crates/chainspec/build.rs"));
        assert!(matches!(resolved("src/zone_verifier/pcrs.json"), super::RerunTarget::WorkspaceRel(path) if path.0.as_str() == "crates/chainspec/src/zone_verifier/pcrs.json"));
        assert!(matches!(resolved("../../mainnet-network-identity.json"), super::RerunTarget::WorkspaceRel(path) if path.0.as_str() == "mainnet-network-identity.json"));
        assert!(matches!(resolved("/repo/mainnet-network-identity.json"), super::RerunTarget::WorkspaceRel(path) if path.0.as_str() == "mainnet-network-identity.json"));
        assert!(matches!(resolved("/workspace/crates/chainspec/build.rs"), super::RerunTarget::WorkspaceRel(path) if path.0.as_str() == "crates/chainspec/build.rs"));
        assert!(matches!(resolved("/work/out/abc/gen.rs"), super::RerunTarget::OutDir));
        assert!(matches!(resolved("/work/out/abc/../input.rs"), super::RerunTarget::Escape));
        assert!(matches!(resolved("/repo"), super::RerunTarget::WorkspaceRoot));
        assert!(matches!(resolved("../.."), super::RerunTarget::WorkspaceRoot));
        assert!(matches!(resolved("../../../outside.txt"), super::RerunTarget::Escape));
        assert!(matches!(resolved("/etc/passwd"), super::RerunTarget::Escape));
        assert!(matches!(resolved(""), super::RerunTarget::Escape));
    }

    #[test]
    fn archive_only_scripts_cannot_be_replaced_by_an_interpretable_source() {
        use crate::patches::inproc_eval::{BailReason, InprocOutcome};
        let alloc = blaze_own::testing::heap().alloc();
        let tree = crate::script_sandbox::mem_tree([
            ("build.rs", b"fn main() {}".as_slice()),
            ("extra.rs", b"".as_slice()),
        ], "", None);
        let spawn = crate::spawn_route::SpawnSetting::off();
        let host = "aarch64-apple-darwin";
        for (name, version) in [
            ("crossbeam-deque", "0.8.8"), ("crossbeam-epoch", "0.9.21"),
            ("zmij", "1.0.23"), ("encoding_rs", "0.8.44"),
        ] {
            let mut build = unit(name, UnitKind::BuildScript, &[], None);
            let mut served = unit(name, UnitKind::Lib, &[], Some(0));
            build.version = unit_text(version);
            served.version = unit_text(version);
            let graph = unit_graph(Resolver::V2, [build, served]);
            let inputs = super::SourceInputs {
                host, target: host, c_mode: CMode::Deferred, spawn: &spawn,
                deadline: crate::native_setting::NATIVE_RUN_DEADLINE,
            };
            let result = super::source_outputs(
                inputs, &graph, UnitId(0), None, &tree, &crate::script_sandbox::ScriptRoot::package(), alloc,
            );
            assert!(matches!(result, InprocOutcome::Bail(BailReason::Unsupported)), "{name}");
        }
    }

    #[test]
    fn linux_reports_missing_host_tools_without_falling_back() {
        const LINUX: &str = "aarch64-unknown-linux-gnu";
        const MACOS: &str = "aarch64-apple-darwin";
        let alloc = blaze_own::testing::heap().alloc();
        let graph = unit_graph(Resolver::V3, [
            unit("libz-ng-sys", UnitKind::BuildScript, &[1], None), // 0: cmake
            unit("cmake", UnitKind::Lib, &[], None), // 1
            unit("sha3-asm", UnitKind::BuildScript, &[3], None), // 2: NATIVE_EVERY_MODE (perl)
            unit("cc", UnitKind::Lib, &[], None), // 3
            unit("zstd-sys", UnitKind::BuildScript, &[3], None), // 4: cc only
            unit("bindgen-cmake", UnitKind::BuildScript, &[1, 6], None), // 5: no_wasm + cmake
            unit("bindgen", UnitKind::Lib, &[], None), // 6
            unit("tikv-jemalloc-sys", UnitKind::BuildScript, &[3], None), // 7: cc + needed_by sh/make/nm/hostname/uname
            unit("pure", UnitKind::BuildScript, &[], None), // 8
            unit("pure", UnitKind::Lib, &[], Some(8)), // 9
        ]);

        let store = std::env::temp_dir().join(format!("blaze-nu-missing-{}", std::process::id()));
        let work = store.join("work");
        let _ = std::fs::remove_dir_all(&store);
        std::fs::create_dir_all(&work).required("work");
        let jobs = crate::jobserver::Jobserver::new(crate::jobserver::JobserverOpts {
            work: work.to_str().required("utf8"),
            workers: core::num::NonZeroU32::new(1).required("nz"),
            id: std::process::id(),
        })
        .required("jobserver");
        let (_fs_io, fs_root) = crate::record::native_fs_root_for_test(&work).required("fs root");
        let make_setting = |host: &'static str, sysroot| crate::script_unit::Setting {
            store: store.as_path(),
            target: host,
            host,
            table: std::sync::Arc::new(std::vec::Vec::new()),
            probes: None,
            c_probes: None,
            c_mode: blaze_build_script::key::CMode::Built,
            mode: Mode::Build,
            native: Some(super::NativeSetting {
                shelf: "/shelf",
                sdk: "/usr",
                sdk_extra: None,
                sdk_lib: None,
                sdk_gcc_lib: None,
                sdk_dynamic_linker: None,
                sdk_rpaths: super::Rpaths(""),
                sdk_extra_reads: super::Rpaths(""),
                sdk_version: "0000000000000000000000000000000000000000000000000000000000000000",
                sysroot,
                work: work.to_str().required("utf8"),
                deadline: core::time::Duration::from_secs(60),
                jobs: &jobs,
                shim: None,
                fs_root: &fs_root,
            }),
            spawn_setting: std::sync::Arc::new(crate::spawn_route::SpawnSetting::off()),
            files_digest: None,
            deps_digest: None,
            producer: None,
        };

        assert_eq!(placed(&graph, UnitId(0), Mode::Build, alloc), Runner::Native { because: UnitId(1) });
        assert_eq!(placed(&graph, UnitId(2), Mode::Check, alloc), Runner::Native { because: UnitId(3) });
        assert_eq!(placed(&graph, UnitId(7), Mode::Build, alloc), Runner::Native { because: UnitId(3) });
        assert_eq!(super::placed_in_store(store.as_path(), &graph, UnitId(7), Mode::Build, LINUX, alloc), Runner::Native { because: UnitId(3) });

        let linux_setting = make_setting(LINUX, blaze_build_script::toolchain::Sysroot::LinuxHost);
        let run_native = |setting: &crate::script_unit::Setting<'_>, script: UnitId, because: UnitId| {
            let tree = crate::script_sandbox::Tree::Mem {
                files: std::sync::Arc::new(std::vec::Vec::new()),
                submodules: std::sync::Arc::from([]),
                git: None,
            };
            super::native_outputs(setting, &graph, script, script, because, tree, crate::script_sandbox::ScriptRoot::package(), &[], &[], alloc)
        };
        assert!(matches!(run_native(&linux_setting, UnitId(0), UnitId(1)), Err(super::NativeUnitError::MissingHostTool { tool: "cmake", .. })));
        assert!(matches!(run_native(&linux_setting, UnitId(2), UnitId(3)), Err(super::NativeUnitError::MissingHostTool { tool: "perl", .. })));
        assert!(matches!(run_native(&linux_setting, UnitId(7), UnitId(3)), Err(super::NativeUnitError::MissingHostTool { tool: "hostname", .. })));
        assert!(matches!(run_native(&linux_setting, UnitId(5), UnitId(1)), Err(super::NativeUnitError::MissingHostTool { tool: "cmake", .. })));

        // Control: `cc`-only `zstd-sys` on Linux and `sha3-asm` / `tikv-jemalloc-sys` on macOS
        // proceed past the host-tool check (failing at `NoModule` on the empty test store).
        assert!(matches!(run_native(&linux_setting, UnitId(4), UnitId(3)), Err(super::NativeUnitError::NoModule { .. })));
        let mac_setting = make_setting(MACOS, blaze_build_script::toolchain::Sysroot::MacosSdk);
        assert!(matches!(run_native(&mac_setting, UnitId(2), UnitId(3)), Err(super::NativeUnitError::NoModule { .. })));
        assert!(matches!(run_native(&mac_setting, UnitId(7), UnitId(3)), Err(super::NativeUnitError::NoModule { .. })));

        // A supported script needs no module. Refusal must still require the
        // binary even when the script already emitted a valid instruction.
        let runtime = crate::script::ScriptRuntime::new(&store, blaze_own::Share::share(&fs_root)).required("runtime");
        let side_cfg = [CfgAtom::pair("target_os", "linux", alloc)];
        let run_source = |setting: &crate::script_unit::Setting<'_>, source: &str| {
            let tree = crate::script_sandbox::mem_tree([("build.rs", source.as_bytes())], "", None);
            crate::script_unit::outputs_given(
                &runtime, setting, &graph, UnitId(8), Some(&side_cfg), tree,
                crate::script_sandbox::ScriptRoot::package(), &[], alloc,
            )
        };
        // Only the selected side has target_os. Dropping side_cfg would bail
        // at unwrap() and incorrectly require a compiled module.
        let run = run_source(&linux_setting, r#"fn main() {
            let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap();
            println!("cargo:rustc-env=SOURCE={os}");
        }"#).required("source run");
        assert_eq!(run.outputs.env.len(), 1);
        assert_eq!(run.outputs.env[0].0.as_str(), "SOURCE");
        assert_eq!(run.outputs.env[0].1.as_str(), "linux");
        let refused = run_source(&linux_setting, r#"fn main() {
            println!("cargo:rustc-env=SOURCE=yes");
            let out = std::env::var_os("OUT_DIR");
        }"#);
        assert!(matches!(refused, Err(crate::script_unit::UnitScriptError::Native(super::NativeUnitError::NoModule { .. }))));
        let mut admitted = make_setting(LINUX, blaze_build_script::toolchain::Sysroot::LinuxHost);
        admitted.producer = Some("0000000000000000000000000000000000000000000000000000000000000000");
        let refused = run_source(&admitted, "fn main() {}");
        assert!(matches!(refused, Err(crate::script_unit::UnitScriptError::Native(super::NativeUnitError::NoModule { .. }))));

        jobs.end().required("end jobs");
        let _ = std::fs::remove_dir_all(&store);
    }

    #[test]
    fn stage_linux_clang_cfg_supports_whitespace_in_work_and_cleans_up_on_drop() {
        let alloc = blaze_own::testing::heap().alloc();
        let base = std::env::temp_dir().join(format!("blaze home with spaces {}", std::process::id()));
        let work = base.join(blaze_paths::home::NATIVE_WORK).join("check");
        let shelf = base.join(blaze_paths::home::TOOLCHAIN).join("clang/deadbeef");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&work).required("work with spaces");
        std::fs::create_dir_all(shelf.join("bin")).required("shelf bin");
        std::fs::write(shelf.join("bin/lld"), b"").required("shelf lld");
        let jobs = crate::jobserver::Jobserver::new(crate::jobserver::JobserverOpts {
            work: work.to_str().required("utf8"),
            workers: core::num::NonZeroU32::new(1).required("nz"),
            id: std::process::id(),
        })
        .required("jobserver");
        let work_canon = work.canonicalize().required("canon work");
        let (_fs_io, fs_root) = crate::record::native_fs_root_for_test(&work_canon).required("fs root");
        let work_root = crate::record::subdir_for_abs(&fs_root, work_canon.to_str().required("utf8")).required("work root");
        let native = super::NativeSetting {
            shelf: shelf.to_str().required("utf8"),
            sdk: "/usr",
            sdk_extra: None,
            sdk_lib: Some("/usr/lib/aarch64-linux-gnu"),
            sdk_gcc_lib: Some("/usr/lib/gcc/aarch64-linux-gnu/13"),
            sdk_dynamic_linker: None,
            sdk_rpaths: super::Rpaths(""),
            sdk_extra_reads: super::Rpaths(""),
            sdk_version: "0000000000000000000000000000000000000000000000000000000000000000",
            sysroot: blaze_build_script::toolchain::Sysroot::LinuxHost,
            work: work_canon.to_str().required("utf8"),
            deadline: core::time::Duration::from_secs(60),
            jobs: &jobs,
            shim: None,
            fs_root: &fs_root,
        };
        let staged_dir_path;
        {
            let mut guard = super::RunWorkGuard::with_world(&fs_root, work_root, alloc);
            let cfg_path = (with alloc = alloc {
                super::stage_linux_clang_cfg(
                    &native,
                    "aarch64-unknown-linux-gnu",
                    "0123456789abcdef0123456789abcdef",
                    "zstd-sys 2.0.0",
                    &[("/toolchain/clang", native.shelf)],
                    blaze_build_script::toolchain::Shelf { dir: native.shelf, clang_major: "23" },
                    false,
                    &mut guard,
                )
            })
            .unwrap_or_else(|e| panic!("whitespace home must stage clang.cfg cleanly: {e}"));
            assert!(
                !cfg_path.0.as_str().bytes().any(|b| b.is_ascii_whitespace()),
                "staged clang.cfg path for CCC_OVERRIDE_OPTIONS must be whitespace-free: {}",
                cfg_path.0.as_str()
            );
            let cfg_text = std::fs::read_to_string(cfg_path.0.as_str()).required("read staged clang.cfg");
            assert!(cfg_text.contains(native.shelf), "quoted shelf path with spaces must be preserved in clang.cfg: {cfg_text}");
            assert!(cfg_text.contains("\"--gcc-install-dir=/usr/lib/gcc/aarch64-linux-gnu/13\"\n"), "gcc_lib_dir must be written: {cfg_text}");
            staged_dir_path = std::path::Path::new(cfg_path.0.as_str()).parent().required("parent").to_path_buf();
            assert_ne!(
                staged_dir_path.parent(),
                Some(std::path::Path::new("/tmp")),
                "fallback clang.cfg staging dir must NEVER be created directly under shared /tmp: {}",
                staged_dir_path.display()
            );
            #[cfg(unix)]
            {
                let mode = std::fs::symlink_metadata(&staged_dir_path).required("staged dir meta").mode() & 0o777;
                assert_eq!(mode, 0o700, "fallback clang.cfg staging dir must be mode 0700, got {mode:#o}");
            }
            assert!(staged_dir_path.join("ld.lld").exists(), "ld.lld symlink staged beside clang.cfg");
        }
        assert!(!staged_dir_path.exists(), "RunWorkGuard drop must remove external clang.cfg staging dir");
        jobs.end().required("end jobs");
        let _ = std::fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn create_private_cfg_dir_in_enforces_0700_atomic_creation_and_refuses_shared_or_missing_parents() {
        let alloc = blaze_own::testing::heap().alloc();
        let root = std::env::temp_dir().join(format!("blaze-private-cfg-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let shared_dir = root.join("world-writable");
        let private_dir = root.join("private-0700");
        std::fs::create_dir_all(&shared_dir).required("shared dir");
        std::fs::set_permissions(&shared_dir, std::fs::Permissions::from_mode(0o755)).required("0755");
        let mut b = std::fs::DirBuilder::new();
        b.recursive(false).mode(0o700);
        b.create(&private_dir).required("private 0700 dir");

        let shared_s = shared_dir.to_str().required("utf8");
        let private_s = private_dir.to_str().required("utf8");
        let my_uid = std::fs::symlink_metadata(&private_dir).required("private meta").uid();

        // 1. Non-private (0o755) parent and whitespace parent are skipped; private 0o700 owned by
        //    `my_uid` succeeds.
        let (base, rel) = (with alloc = alloc {
            super::create_private_cfg_dir_in(
                &[("/tmp", false), (shared_s, false), ("/path with spaces", false), (private_s, false)],
                "blaze-test-cfg",
                my_uid,
            )
        })
        .ok()
        .required("private 0700 parent must succeed");
        assert_eq!(base.0.as_str(), private_s);
        let created = private_dir.join(rel.0.as_str());
        assert_eq!(std::fs::symlink_metadata(&created).required("meta").mode() & 0o777, 0o700);

        // 2. Subsequent call creates a distinct atomic dir without touching the earlier one.
        std::fs::write(created.join("sentinel"), b"keep").required("sentinel");
        let (base2, rel2) = (with alloc = alloc { super::create_private_cfg_dir_in(&[(private_s, false)], "blaze-test-cfg", my_uid) }).ok().required("second dir");
        assert_eq!(base2.0.as_str(), private_s);
        assert_ne!(rel.0.as_str(), rel2.0.as_str());
        assert_eq!(std::fs::read(created.join("sentinel")).required("sentinel intact"), b"keep");

        // 3. A mode-0700 parent owned by a different uid is refused loudly.
        let wrong_uid = my_uid.wrapping_add(1);
        let uid_err = (with alloc = alloc { super::create_private_cfg_dir_in(&[(private_s, false)], "blaze-test-cfg", wrong_uid) }).err()
            .required("mode-0700 directory owned by another uid must be refused");
        assert!(uid_err.0.as_str().contains("no whitespace-free private user-owned directory"), "unexpected error: {}", uid_err.0.as_str());

        // 4. When only shared/world-writable or whitespace paths are offered, refuses loudly.
        let err = (with alloc = alloc { super::create_private_cfg_dir_in(&[("/tmp", false), (shared_s, false), ("/has space", false)], "blaze-test-cfg", my_uid) }).err()
            .required("must refuse when no private whitespace-free parent exists");
        assert!(err.0.as_str().contains("no whitespace-free private user-owned directory"), "unexpected error: {}", err.0.as_str());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn cfg_tmp_dir_honors_blaze_home_without_falling_back_on_invalid_blaze_home() {
        use std::ffi::OsStr;

        let alloc = blaze_own::testing::heap().alloc();
        let bh = super::cfg_tmp_dir(Some(OsStr::new("/var/cache/blaze/")), Some(OsStr::new("/Users/dev")), alloc)
            .required("BLAZE_HOME cfg-tmp");
        assert_eq!(bh.0.as_str(), "/var/cache/blaze/cfg-tmp");

        assert!(
            super::cfg_tmp_dir(Some(OsStr::new("/var/has space")), Some(OsStr::new("/Users/dev")), alloc).is_none(),
            "invalid BLAZE_HOME must not fall back to HOME",
        );
        assert!(
            super::cfg_tmp_dir(Some(OsStr::new("relative/blaze")), Some(OsStr::new("/Users/dev")), alloc).is_none(),
            "relative BLAZE_HOME must not fall back to HOME",
        );
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt as _;
            let bad_utf8 = OsStr::from_bytes(b"/tmp/blaze-\xff");
            assert!(
                super::cfg_tmp_dir(Some(bad_utf8), Some(OsStr::new("/Users/dev")), alloc).is_none(),
                "non-UTF-8 BLAZE_HOME must not fall back to HOME",
            );
        }

        let home = super::cfg_tmp_dir(Some(OsStr::new("")), Some(OsStr::new("/Users/dev/")), alloc)
            .required("empty BLAZE_HOME falls back to HOME");
        assert_eq!(home.0.as_str(), "/Users/dev/.blaze/cfg-tmp");
        assert!(super::cfg_tmp_dir(None, None, alloc).is_none());
    }

    #[test]
    fn script_closure_is_pure_rust_allows_pure_scripts_and_blocks_cc_and_native_every_mode() {
        let alloc = blaze_own::testing::heap().alloc();
        let mk = |pkg: u32, name: &str, kind: UnitKind<'static>, deps: &[u32]| Unit {
            package: LockId(pkg),
            feature_side: blaze_unit_graph::HostFeatureSide::Host,
            crate_name: unit_text(&name.replace('-', "_")),
            ..unit(name, kind, deps, None)
        };

        // 0: pure-rust build script (serde-like)
        // 1: cc (toolchain class)
        // 2: C-compiling build script depending on cc
        // 3: sha3-asm (NATIVE_EVERY_MODE)
        let graph = unit_graph(Resolver::V2, [
            mk(0, "serde", UnitKind::BuildScript, &[]),
            mk(1, "cc", UnitKind::Lib, &[]),
            mk(2, "zstd-sys", UnitKind::BuildScript, &[1]),
            mk(3, "sha3-asm", UnitKind::BuildScript, &[]),
        ]);

        assert!(
            super::script_closure_is_pure_rust(&graph, UnitId(0), alloc),
            "pure-Rust build script without C-toolchain deps can skip clang shelf when VerifiedSafe"
        );
        assert!(
            !super::script_closure_is_pure_rust(&graph, UnitId(2), alloc),
            "build script depending on `cc` must NEVER skip clang shelf"
        );
        assert!(
            !super::script_closure_is_pure_rust(&graph, UnitId(3), alloc),
            "NATIVE_EVERY_MODE build script must NEVER skip clang shelf"
        );
    }
}
