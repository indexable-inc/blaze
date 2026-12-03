//! D65, D69 and D71 on the real path: a build-script unit placed by [`placed`] (its dependency
//! closure and the command's mode, before anything runs) and, when native, run by
//! [`native_outputs`]: its host binary from the module records (`script.bin`, built by the
//! interim builder's `native` mode), the same environment the wasm path gives (the unit's own
//! features, the served unit's cfg), its run key with the pinned compiler, the SDK's version
//! and any granted host tool's digest, run confined ([`crate::native_script::run_script`];
//! nothing kept here: the `Script` task's record is the cache, D115). A native failure is a
//! typed error: it is never tried again as wasm (rule 3), and a wasm failure never native.

use std::{path::Path, time::Duration};

use blaze_build_script::{
    env::{DepMetadata, Given, PackageFacts},
    host_tools::{self, HostTool},
    key::{self, CMode, HostToolKey, KeyInputs, RunLimits, RunnerKey},
    native::{self, Runner},
    probe::Table,
    toolchain::{self, CInputs, Mode, Shelf, Sysroot},
};
use blaze_pins::{CLANG_JSON, CLANG_PATH};
use blaze_ids::ContentId;
use blaze_own::{AString, AVec, Alloc, String as OwnString, Vec};
use blaze_unit_graph::{UnitGraph, UnitId};
use bstd::{
    fs::Durable,
    mem::{Bytes, TASK_FRAME},
};

use crate::{
    native_facts,
    native_script::{ConfinedFiles, NativeScript, NativeScriptError, NativeScriptRun, listed_under, remove, run_script, walk_tree},
    record::native_world,
    script::ScriptRun,
    script_sandbox::{
        NOT_A_FILE, Read, Tree, TreeRead, answer_now,
        dep_mount::{self, DepProducer, native::LayError},
    },
    script_unit::module_of_native,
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
    toolchain::placement(native::closure(graph, script, alloc), mode, graph.units[script.index()].name.as_str())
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

/// What a command gives its native scripts. Every path absolute and canonical (Seatbelt matches
/// resolved paths).
#[derive(Clone, Copy, Debug)]
pub struct NativeSetting<'s> {
    /// The unpacked pin, `<home>/.blaze/toolchain/clang/<sha256 hex>`: its name is the
    /// compiler's digest in the key.
    pub shelf: &'s str,
    /// The macOS SDK folder, resolved once by the command.
    pub sdk: &'s str,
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
    /// The shelf's folder is not named by a SHA-256.
    Shelf { shelf: String },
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
            NativeUnitError::Shelf { shelf } => write!(f, "{shelf}: the C toolchain's shelf folder is not named by its SHA-256 (D69)"),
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

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(char::from(HEX[usize::from(byte >> 4)]));
        out.push(char::from(HEX[usize::from(byte & 15)]));
    }
    out
}

fn hex32(text: &str) -> Option<[u8; 32]> {
    if text.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(text.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    Some(out)
}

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
    dir.join(crate::comptime_script::INPROC_SCRIPT_LIB_FILE).is_file()
        || dir.join(COMPTIME_TRACED_MARKER_FILE).is_file()
}

/// Reads `<module_dir>/safety` into a [`PublishedSafetyKind`]. Missing files return
/// [`PublishedSafetyKind::Unknown`] (fail-closed to hermetic native OS confinement); other I/O
/// errors are returned explicitly (Rule 3).
pub fn read_published_safety(module_dir: &str) -> Result<PublishedSafetyKind, NativeUnitError> {
    let path = Path::new(module_dir).join(SAFETY_MARKER_FILE);
    match std::fs::read_to_string(&path) {
        Ok(text) => Ok(parse_published_safety(&text)),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(PublishedSafetyKind::Unknown),
        Err(err) => Err(NativeUnitError::Read { path: path.display().to_string(), why: err.to_string() }),
    }
}

/// Returns `true` when `<module_dir>/safety` exists and contains `"verified-safe"` (with or
/// without its 64-hex closure proof digest).
pub fn module_is_verified_safe(module_dir: &str) -> Result<bool, NativeUnitError> {
    Ok(read_published_safety(module_dir)? == PublishedSafetyKind::VerifiedSafe)
}

/// Selects the automatic sandbox execution tier for a build script module directory:
/// - `VerifiedSafe` + `script.dylib` -> [`BuildScriptExecTier::InProcVerifiedSafe`]
/// - `VerifiedSafe` + `comptime-traced` -> [`BuildScriptExecTier::TracedConfinedChild`]
/// - `MemUnsafeOnly` + `comptime-traced` -> [`BuildScriptExecTier::TracedConfinedChild`] (NEVER in-process)
/// - `NativeFfi` or no comptime transport -> [`BuildScriptExecTier::HermeticNative`]
pub fn select_build_script_tier(module_dir: &str) -> Result<BuildScriptExecTier, NativeUnitError> {
    let safety = read_published_safety(module_dir)?;
    let dir = Path::new(module_dir);
    let has_inproc_lib = dir.join(crate::comptime_script::INPROC_SCRIPT_LIB_FILE).is_file();
    let has_comptime_traced = dir.join(COMPTIME_TRACED_MARKER_FILE).is_file();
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

/// A file's bytes through an already-open `bstd` `(io, root)` handle.
fn read_file_on(
    io: &bstd::io::Io,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    folder: &str,
    name: &str,
) -> Result<std::vec::Vec<u8>, NativeUnitError> {
    let failed = |why: String| NativeUnitError::Read { path: format!("{folder}/{name}"), why };
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|_| failed("its world stopped".to_owned()))?;
    let mut bytes = Bytes::new_in(cx.frame(), "a native build script's input");
    let path = bstd::path::Path::new(name).map_err(|_| failed("not a relative path".to_owned()))?;
    root.read_all(&cx, &path, &mut bytes).map_err(|e| failed(e.to_string()))?;
    Ok(bytes.as_slice().to_vec())
}

/// A file's bytes through the effect layer.
fn read_file(folder: &str, name: &str) -> Result<std::vec::Vec<u8>, NativeUnitError> {
    let failed = |why: String| NativeUnitError::Read { path: format!("{folder}/{name}"), why };
    let (io, root) = native_world(Path::new(folder)).map_err(|e| failed(e.to_string()))?;
    read_file_on(&io, &root, folder, name)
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
    work: &str,
    rel: &str,
    alloc: Alloc<'_>,
) {
    let Ok(cx) = io.cx(WORK_TREE_DEADLINE, TASK_FRAME) else { return };
    let full = blaze_own::format_in!(alloc, "{work}/{rel}");
    if let Some((dirs, files)) = walk_tree(full.as_str(), alloc) {
        for file in files.iter() {
            let sub = blaze_own::format_in!(alloc, "{rel}/{}", file.as_str());
            if let Ok(path) = bstd::path::Path::new(sub.as_str()) {
                let _ = root.remove(&cx, &path, Durable::No);
            }
        }
        // `walk_tree` sorts paths lexicographically by bytes, so reverse order visits every child
        // directory before its parent (`a/b` before `a`).
        for dir in dirs.iter().rev() {
            let sub = blaze_own::format_in!(alloc, "{rel}/{}", dir.as_str());
            if let Ok(path) = bstd::path::Path::new(sub.as_str()) {
                let _ = root.remove_dir(&cx, &path, Durable::No);
            }
        }
    }
    if let Ok(path) = bstd::path::Path::new(rel) {
        let _ = root.remove_dir(&cx, &path, Durable::No);
    }
}

/// Removes `<work>/<rel>` (files, then nested directories deepest-first, then `<rel>` itself)
/// through `bstd`, never touching ambient `std::fs`.
fn remove_tree_under(work: &str, rel: &str, alloc: Alloc<'_>) {
    let Ok((io, root)) = native_world(Path::new(work)) else { return };
    remove_tree_under_on(&io, &root, work, rel, alloc);
}

/// Removes a single native build-script invocation's private work folders and lock files (each
/// named relative to `work`) when the run ends (whether `Ok` or `Err`). Must be declared before
/// any lock handle (`ShimRun`) so the lock fd closes before the lock file is unlinked.
pub(crate) struct RunWorkGuard<'w, 'a> {
    work: &'w str,
    world: Option<(bstd::io::Io, bstd::fs::Dir<bstd::fs::ReadWrite>)>,
    dirs: AVec<'a, AString<'a>>,
    files: AVec<'a, AString<'a>>,
    alloc: Alloc<'a>,
}

impl<'w, 'a> RunWorkGuard<'w, 'a> {
    pub(crate) fn new(work: &'w str, alloc: Alloc<'a>) -> Self {
        Self { work, world: None, dirs: Vec::new_in(alloc), files: Vec::new_in(alloc), alloc }
    }

    pub(crate) fn with_world(
        work: &'w str,
        io: bstd::io::Io,
        root: bstd::fs::Dir<bstd::fs::ReadWrite>,
        alloc: Alloc<'a>,
    ) -> Self {
        Self { work, world: Some((io, root)), dirs: Vec::new_in(alloc), files: Vec::new_in(alloc), alloc }
    }

    fn world(&self) -> Option<(&bstd::io::Io, &bstd::fs::Dir<bstd::fs::ReadWrite>)> {
        self.world.as_ref().map(|(io, root)| (io, root))
    }

    pub(crate) fn push_dir(&mut self, rel: AString<'a>) {
        self.dirs.push(rel);
    }

    pub(crate) fn push_file(&mut self, rel: AString<'a>) {
        self.files.push(rel);
    }
}

impl Drop for RunWorkGuard<'_, '_> {
    fn drop(&mut self) {
        if self.dirs.is_empty() && self.files.is_empty() {
            return;
        }
        let opened;
        let (io, root) = match self.world.as_ref() {
            Some((io, root)) => (io, root),
            None => {
                let Ok(w) = native_world(Path::new(self.work)) else { return };
                opened = w;
                (&opened.0, &opened.1)
            }
        };
        for rel in self.dirs.iter() {
            remove_tree_under_on(io, root, self.work, rel.as_str(), self.alloc);
        }
        if !self.files.is_empty()
            && let Ok(cx) = io.cx(Duration::from_secs(60), TASK_FRAME)
        {
            for rel in self.files.iter() {
                if let Ok(path) = bstd::path::Path::new(rel.as_str()) {
                    let _ = root.remove(&cx, &path, Durable::No);
                }
            }
        }
    }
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
    if Path::new(&folder).exists() {
        remove_tree_under_on(io, root, work, rel, alloc);
    }
    let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|_| failed("its world stopped".to_owned()))?;
    let marker = ".blaze-made";
    let made: [(String, std::vec::Vec<u8>); 1] = [(marker.to_owned(), std::vec::Vec::new())];
    let all = if files.is_empty() { &made[..] } else { files };
    for (name, bytes) in all {
        let under = format!("{rel}/{name}");
        let path = bstd::path::Path::new(&under).map_err(|_| failed(format!("{name}: not a relative path")))?;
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
            let _ = std::fs::set_permissions(&full, std::fs::Permissions::from_mode(0o755));
        }
    }
    if files.is_empty() {
        let under_marker = format!("{rel}/{marker}");
        let marker_path = bstd::path::Path::new(&under_marker).map_err(|_| failed(format!("{marker}: not a relative path")))?;
        root.remove(&cx, &marker_path, Durable::No).map_err(|e| failed(e.to_string()))?;
    }
    Ok(folder)
}

/// `work/<rel>/` made to hold exactly `files` (none when `files` is empty: an empty folder):
/// what an earlier run left there is removed completely (subdirectories included) first.
pub(crate) fn fresh_folder(work: &str, rel: &str, files: &[(String, std::vec::Vec<u8>)], package: &str, alloc: Alloc<'_>) -> Result<String, NativeUnitError> {
    let folder = format!("{work}/{rel}");
    let failed = |why: String| NativeUnitError::Files { package: package.to_owned(), folder: folder.clone(), why };
    let (io, root) = native_world(Path::new(work)).map_err(|e| failed(e.to_string()))?;
    fresh_folder_on(&io, &root, work, rel, files, package, alloc)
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
    h.update(&(files.len() as u64).to_le_bytes());
    for (name, bytes) in files {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    }
    let digest = h.finish();
    let cache_hex = hex(&digest.0);
    let final_rel = blaze_own::format_in!(alloc, "pkg-cache/{cache_hex}");
    let final_dir = format!("{work}/{}", final_rel.as_str());
    if Path::new(&final_dir).is_dir() {
        return Ok(final_dir);
    }
    let stage_rel = blaze_own::format_in!(alloc, "pkg-cache/.stage-{run_key}");
    let _ = fresh_folder_on(io, root, work, stage_rel.as_str(), files, package, alloc)?;
    let failed = |why: String| NativeUnitError::Files { package: package.to_owned(), folder: final_dir.clone(), why };
    let cx = io.cx(WORK_TREE_DEADLINE, TASK_FRAME).map_err(|_| failed("its world stopped".to_owned()))?;
    let from = bstd::path::Path::new(stage_rel.as_str()).map_err(|_| failed("stage rel invalid".to_owned()))?;
    let to = bstd::path::Path::new(final_rel.as_str()).map_err(|_| failed("final rel invalid".to_owned()))?;
    if root.rename_replacing_unsynced(&cx, &from, &to, bstd::fs::Unsynced::No).is_err() {
        remove_tree_under_on(io, root, work, stage_rel.as_str(), alloc);
        if !Path::new(&final_dir).is_dir() {
            return Err(failed("could not publish cached package tree".to_owned()));
        }
    }
    Ok(final_dir)
}

/// `script`'s outputs, run native and confined. `serves` is the unit it serves (its cfg is the
/// script's `CARGO_CFG_*`), `because` the toolchain-class unit that made it native (for the
/// error when no setting is given).
/// `producers` are the runs of its `links` dependencies, each with its `links` (brief N8):
/// `deps`' paths are resolved against them, laid read-only for the run.
#[allow(clippy::too_many_arguments)]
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
    let unit = &graph.units[script.index()];
    let (name, version) = (unit.name.as_str(), unit.version.as_str());
    let pkg = || format!("{name} {version}");
    let Some(native) = setting.native else {
        let because = &graph.units[because.index()];
        return Err(NativeUnitError::NoNativeSetting { package: pkg(), because: format!("{} {}", because.name.as_str(), because.version.as_str()) });
    };

    // The host binary the interim builder made with exactly the unit's features.
    let features: std::vec::Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    let module = crate::script_unit::module_of_native_files(setting.store, name, version, &features, setting.host, setting.files_digest).map_err(NativeUnitError::Lookup)?.ok_or_else(|| NativeUnitError::NoModule {
        package: pkg(),
        features: features.iter().map(|f| (*f).to_owned()).collect(),
        store: setting.store.display().to_string(),
    })?;
    // Seatbelt matches resolved paths: the store may be named through a link.
    let module = std::fs::canonicalize(&module).map_err(|e| NativeUnitError::Read { path: module.display().to_string(), why: e.to_string() })?;
    let module = module.to_str().ok_or_else(|| NativeUnitError::Read { path: module.display().to_string(), why: "not UTF-8".to_owned() })?.to_owned();
    let program = format!("{module}/script.bin");
    let module_digest = blaze_sha256::digest(&read_file(&module, "script.bin")?);

    // The same environment as the wasm path: the unit's features, the served unit's cfg.
    let serves_unit = &graph.units[serves.index()];
    let facts = PackageFacts { name, version, meta: graph.meta_of(unit.package).map(|meta| meta.vars()), links: unit.links.as_ref().map(|l| l.as_str()) };
    // Brief N8: the key holds each `links` value in the record's form (the wasm sight: a
    // function of the producers' records alone) and what the producers serve (`views.key`
    // below), as a wasm reader's key does; the run is given the values as IT sees them (laid
    // below). A value under neither of a producer's trees is refused here, naming it.
    let dep_error = |why: LayError| NativeUnitError::DepLinks { package: pkg(), why };
    let viewed = dep_mount::view_with_stored(&tree, producers, deps, alloc).map_err(|e| dep_error(LayError::View(e)))?;
    let mut keyed: AVec<'a, DepMetadata<'_>> = Vec::new_in(alloc);
    for (dep, value) in deps.iter().zip(viewed.values.iter()) {
        keyed.push(DepMetadata { links: dep.links, key: dep.key, value: value.as_str() });
    }
    let given = Given { package: facts, seen: root.seen(), features: &unit.features, target_cfg: &serves_unit.cfg, target: setting.target, host: setting.host, deps: &keyed };
    let env = blaze_build_script::env(&given, alloc);

    // D71: the host tools the table grants this package, each at its real path, by digest.
    let pin = |why: String| NativeUnitError::PinTable { package: pkg(), why };
    let table = host_tools::host_tools(CLANG_JSON, setting.host, alloc).map_err(|e| pin(e.to_string()))?;
    let tools: AVec<'a, HostTool<'_>> = host_tools::granted(&table, name, alloc);
    // Every granted program is keyed at its real path: the tool under its name, then each
    // program it starts under `<tool>+<path>` (sorted after the tool's own name, in the table's
    // sorted order); a shelf row's program (nm-row: nm, the shelf's llvm-nm) under the shelf.
    let mut programs: AVec<'a, (blaze_own::AString<'a>, blaze_own::AString<'a>, HostTool<'_>)> = Vec::new_in(alloc);
    for tool in tools.iter() {
        for (at, program) in tool.programs_in(native.shelf, alloc).into_iter().enumerate() {
            let mut name: blaze_own::AString<'a> = blaze_own::String::from_str_in(tool.name, alloc);
            if at > 0 {
                name.push('+');
                name.push_str(program.as_str());
            }
            programs.push((name, program, *tool));
        }
    }
    let mut tool_keys: AVec<'a, HostToolKey<'_>> = Vec::new_in(alloc);
    for (name, program, tool) in programs.iter() {
        let program = program.as_str();
        let real = std::fs::canonicalize(program).map_err(|e| NativeUnitError::Read { path: program.to_owned(), why: e.to_string() })?;
        if real.as_os_str() != program {
            return Err(NativeUnitError::ToolNotReal { package: pkg(), tool: tool.name.to_owned(), path: program.to_owned(), real: real.display().to_string() });
        }
        let (dir, file) = program.rsplit_once('/').unwrap_or(("/", program));
        let digest = blaze_sha256::digest(&read_file(if dir.is_empty() { "/" } else { dir }, file)?);
        tool_keys.push(HostToolKey::of(tool, name.as_str(), digest));
    }

    // The key: the compiler by its shelf digest, the SDK by its version (D69), the tools.
    let sysroot_key = match toolchain::sysroot(CLANG_JSON, setting.host) {
        Ok(Sysroot::MacosSdk) => {
            let (sdk_io, sdk_root) = native_world(Path::new(native.sdk))
                .map_err(|e| NativeUnitError::Read { path: native.sdk.to_owned(), why: e.to_string() })?;
            let text = |file: &str| -> Result<String, NativeUnitError> {
                String::from_utf8(read_file_on(&sdk_io, &sdk_root, native.sdk, file)?).map_err(|_| NativeUnitError::Read { path: format!("{}/{file}", native.sdk), why: "it is not UTF-8".to_owned() })
            };
            let (settings, built) = (text(blaze_apple_sdk::SETTINGS)?, text(blaze_apple_sdk::SYSTEM_VERSION)?);
            let (_, id) = blaze_apple_sdk::identity_of(&settings, &built).map_err(|why| NativeUnitError::Read { path: native.sdk.to_owned(), why: format!("{why}, which a native script's key holds (D69)") })?;
            blaze_own::format_in!(alloc, "macos-sdk {id}")
        }
        Ok(Sysroot::LinuxHost) => {
            let bytes = read_file(native.sdk, toolchain::LINUX_HOST_SYSROOT_MARKER)?;
            let digest = hex(&blaze_sha256::digest(&bytes));
            blaze_own::format_in!(alloc, "linux-host {digest}")
        }
        Ok(Sysroot::Pinned { .. }) => return Err(pin(format!("{}: {}'s pinned sysroot is not fetched yet (D69)", CLANG_PATH, setting.host))),
        Err(error) => return Err(pin(error.to_string())),
    };
    let compiler = hex32(native.shelf.rsplit('/').next().unwrap_or("")).ok_or_else(|| NativeUnitError::Shelf { shelf: native.shelf.to_owned() })?;
    let parts = NativeKeyParts { compiler, target: setting.host, sysroot: sysroot_key.as_str(), host_tools: &tool_keys };
    let answers = match &setting.probes {
        Some(probes) => {
            let mut h = blaze_ids::Hasher::new("blaze build-script answers with probes 1");
            h.id(&Table { rows: &setting.table }.id()).id(&probes.id().0);
            h.finish()
        }
        None => Table { rows: &setting.table }.id(),
    };
    let inputs = KeyInputs {
        module: module_digest,
        env: &env,
        answers,
        c_mode: CMode::Built,
        limits: RunLimits::STANDARD,
        runner: runner_key(Runner::Native { because }, &parts),
    };
    let mut scratch: AVec<'_, u8> = Vec::new_in(alloc);
    // What the producers serve is in the key, as for a wasm reader (rule 21).
    let base: ContentId = viewed.views.key(key::base(&inputs, &mut scratch));

    // Automatic sandbox routing chosen once upfront from `<module>/safety` and transport artifacts
    // (Rules 3, 9, 74):
    // - `InProcVerifiedSafe`: fast in-process traced execution (`comptime_script::run_traced_inproc`)
    // - `TracedConfinedChild`: OS-confined zero-ambient-FS FD-4 child (`comptime_script::run_traced`)
    // - `HermeticNative`: OS-confined `OUT_DIR`-only write jail (`native_script::run_script`)
    match select_build_script_tier(&module)? {
        BuildScriptExecTier::InProcVerifiedSafe => {
            let area = setting.store.join(blaze_build_script::outputs::FILE_AREA);
            let dep_views = if area.exists() { viewed.views.with_file_area(area) } else { viewed.views };
            let pkg_label = pkg();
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
            let inproc_lib = format!("{module}/{}", crate::comptime_script::INPROC_SCRIPT_LIB_FILE);
            return crate::comptime_script::run_traced_inproc(&traced, &inproc_lib, alloc)
                .map_err(NativeUnitError::Traced);
        }
        BuildScriptExecTier::TracedConfinedChild => {
            let area = setting.store.join(blaze_build_script::outputs::FILE_AREA);
            let dep_views = if area.exists() { viewed.views.with_file_area(area) } else { viewed.views };
            let pkg_label = pkg();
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
            return crate::comptime_script::run_traced(&traced, alloc).map_err(NativeUnitError::Traced);
        }
        BuildScriptExecTier::HermeticNative => {}
    }

    // The package on disk (a workspace member's folder as it is; a fetched package written out
    // under its private run folder) and a private empty `OUT_DIR`. Each invocation uses its own
    // unique `run_key` (`<key_hex>-<cmd_id>-<seq>`) from the command's jobserver so concurrent
    // runs of the same build-script key (same command or separate processes) never collide on
    // `pkg/`, `out/`, `facts/`, or `deps/`.
    let key_hex = hex(&base.0);
    let (cmd_id, run_seq) = native.jobs.next_run_id();
    let run_key = blaze_own::format_in!(alloc, "{key_hex}-{cmd_id}-{run_seq}");
    let (work_io, work_root) = native_world(Path::new(native.work)).map_err(|e| NativeUnitError::Files {
        package: pkg(),
        folder: native.work.to_owned(),
        why: e.to_string(),
    })?;
    let mut work_guard = RunWorkGuard::with_world(native.work, work_io, work_root, alloc);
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
            let seen_str = root.seen().to_string();
            let rel = seen_str.strip_prefix("/workspace").unwrap_or("").trim_start_matches('/');
            let pkg_path = if rel.is_empty() { dir.path().to_path_buf() } else { std::fs::canonicalize(dir.path().join(rel)).unwrap_or_else(|_| dir.path().join(rel)) };
            let pkg_real = pkg_path.to_str().ok_or_else(|| NativeUnitError::Files { package: pkg(), folder: pkg_path.display().to_string(), why: "not UTF-8".to_owned() })?.to_owned();
            (pkg_real, Some(ws_real), None)
        }
        Tree::Mem { files, submodules, .. } => {
            if let Some((sub, commit)) = submodules.first() {
                let mut hex = blaze_own::AString::new_in(alloc);
                for byte in commit {
                    let _ = core::fmt::Write::write_fmt(&mut hex, format_args!("{byte:02x}"));
                }
                return Err(NativeUnitError::Files {
                    package: pkg(),
                    folder: sub.as_str().to_owned(),
                    why: format!("package contains unpopulated git submodule `{sub}` at commit {hex}; native build-script materialization refuses unpopulated submodules"),
                });
            }
            let (io, root_dir) = work_guard.world().expect("work world initialized above");
            let dir = cached_mem_pkg_folder(io, root_dir, native.work, run_key.as_str(), &pkg(), files, alloc)?;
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
    let out_rel = blaze_own::format_in!(alloc, "out/{}", run_key.as_str());
    let out_dir = {
        let (io, root_dir) = work_guard.world().expect("work world initialized above");
        fresh_folder_on(io, root_dir, native.work, out_rel.as_str(), &[], &pkg(), alloc)?
    };
    work_guard.push_dir(out_rel);
    let clang_major = toolchain::clang_major(CLANG_JSON).map_err(|e| pin(e.to_string()))?;
    let c = CInputs { shelf: Shelf { dir: native.shelf, clang_major }, sysroot: native.sdk, out_dir: &out_dir, package: &package_dir, seen: root.seen(), macos_min: MACOS_MIN };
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
    let facts = native_facts::prepare(shim, native.work, run_key.as_str(), pins, alloc).map_err(facts_error)?;
    work_guard.push_dir(blaze_own::format_in!(alloc, "facts/{}", run_key.as_str()));
    work_guard.push_file(blaze_own::format_in!(alloc, "facts/{}.lock", run_key.as_str()));
    // The home's file area: each file the script leaves goes there by digest, renamed, never
    // read whole (librocksdb-sys's 810 MB archive); made once, canonical as Seatbelt's paths.
    let area = setting.store.join(blaze_build_script::outputs::FILE_AREA);
    let area_failed = |why: String| NativeUnitError::Files { package: pkg(), folder: area.display().to_string(), why };
    std::fs::create_dir_all(&area).map_err(|e| area_failed(e.to_string()))?;
    let area = std::fs::canonicalize(&area).map_err(|e| area_failed(e.to_string()))?;
    let area = area.to_str().ok_or_else(|| area_failed("not UTF-8".to_owned()))?.to_owned();
    // Brief N8: the producers' trees laid read-only under this run's own folder, each value as
    // this run sees it; what the script prints under them is kept in the record's form.
    let deps_rel = blaze_own::format_in!(alloc, "deps/{}", run_key.as_str());
    let laid = dep_mount::native::lay_with_area(native.work, deps_rel.as_str(), Some(Path::new(&area)), producers, deps, alloc).map_err(dep_error)?;
    if !laid.folders.is_empty() {
        work_guard.push_dir(deps_rel);
    }
    let mut run_deps: AVec<'a, DepMetadata<'_>> = Vec::new_in(alloc);
    for (dep, value) in deps.iter().zip(laid.values.iter()) {
        run_deps.push(DepMetadata { links: dep.links, key: dep.key, value: value.as_str() });
    }
    let run_env = blaze_build_script::env(&Given { deps: &run_deps, ..given }, alloc);
    let mut laid_folders: AVec<'a, &str> = Vec::new_in(alloc);
    for folder in laid.folders.iter() {
        laid_folders.push(folder.as_str());
    }
    let mut dep_reads: AVec<'a, &str> = Vec::new_in(alloc);
    if let Some(ws) = ws_root_dir.as_deref().filter(|&ws| ws != package_dir.as_str()) {
        dep_reads.push(ws);
    }
    if let Some(written) = written_root.as_deref() {
        dep_reads.push(written);
    }
    dep_reads.extend_from_slice(&laid_folders);
    let mut dep_shown: AVec<'a, (&str, &str)> = Vec::new_in(alloc);
    for (real, shown) in laid.shown.iter() {
        dep_shown.push((real.as_str(), shown.as_str()));
    }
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
    };
    let ran = run_script(&run, alloc);
    let asked = native_facts::reads(&facts, pins, alloc).map_err(facts_error)?;
    let ran = match ran {
        Ok(ran) => ran,
        Err(run) if !asked.refused.is_empty() => return Err(NativeUnitError::FactRefused { package: pkg(), refused: asked.refused, run }),
        Err(run) => return Err(NativeUnitError::Run(run)),
    };

    // Prefer a kernel-confined certified read set for workspace members: proves that the script
    // produces byte-identical outputs when Seatbelt/Landlock grants ONLY the recorded paths,
    // avoiding walking/hashing the entire workspace and preventing spurious incremental wakes.
    let certified = match ws_root_dir.as_deref() {
        Some(ws_real) => certify_member_reads(
            CertifyInput {
                tree: &tree,
                ws_real,
                pkg_real: &package_dir,
                out_dir: &out_dir,
                work: native.work,
                key_hex: run_key.as_str(),
                package_label: name,
                run: &run,
                laid_folders: &laid_folders,
                shim: Some(shim),
                pins,
                ran: &ran,
                asked: &asked,
            },
            alloc,
        ),
        None => None,
    };
    let specs: AVec<'a, (&'static str, AString<'a>, Option<ContentId>)> = match certified {
        Some(specs) => specs,
        None => match ws_root_dir.as_deref() {
            // Fetched `Tree::Mem` packages are immutable and pinned by `Cargo.lock` + `base`:
            // `scripts.rs::pinned_reads` records zero `Given` cells for their files, so rehashing
            // every file (e.g. 1,500+ files in `libc`) only to discard them is pure waste.
            None => Vec::new_in(alloc),
            Some(ws_real) => {
                let names: AVec<'a, AString<'a>> = match listed_under(ws_real) {
                    Ok(entries) => {
                        let mut out = Vec::with_capacity_in(entries.len(), alloc);
                        for entry in entries {
                            out.push(OwnString::from_str_in(entry.name.as_str(), alloc));
                        }
                        out
                    }
                    Err(e) => return Err(NativeUnitError::Files { package: pkg(), folder: ws_real.to_owned(), why: e.to_string() }),
                };
                let mut out = Vec::with_capacity_in(names.len(), alloc);
                for rel in names {
                    let subject = blaze_own::format_in!(alloc, "file:{}", rel.as_str());
                    let digest = match answer_now(&tree, subject.as_str()) {
                        Ok(digest) => digest,
                        Err(e) => return Err(NativeUnitError::Files { package: pkg(), folder: package_dir, why: e.0 }),
                    };
                    out.push(("file:", rel, digest));
                }
                out
            }
        },
    };
    let mut reads: std::vec::Vec<Read> = std::vec::Vec::with_capacity(specs.len());
    for (prefix, rel, digest) in specs.iter() {
        let subject = format!("{prefix}{}", rel.as_str());
        reads.push(Read { subject, digest: *digest });
    }
    // The facts the script asked (N7), each with the pins' answer now (`None` where refused).
    reads.extend(asked.reads);
    Ok(ScriptRun { outputs: ran.outputs, base, reads, fuel: 0, peak_memory: 0, spawns: 0 })
}

#[derive(Debug, PartialEq, Eq)]
enum RerunTarget<'a> {
    WorkspaceRel(AString<'a>),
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

fn normalize_under_workspace<'a>(base_rel: &str, raw_rel: &str, alloc: Alloc<'a>) -> RerunTarget<'a> {
    let mut segs: AVec<'a, &str> = Vec::new_in(alloc);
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
    let mut out: AString<'a> = OwnString::new_in(alloc);
    for (idx, seg) in segs.iter().enumerate() {
        if idx > 0 {
            out.push('/');
        }
        out.push_str(seg);
    }
    RerunTarget::WorkspaceRel(out)
}

/// Resolves a `cargo:rerun-if-changed=<raw>` path to a normalized workspace-relative path.
/// Returns `WorkspaceRoot` or `Escape` when the path cannot be safely narrowed below the full
/// workspace root, causing certification to fall back to the coarse workspace read list.
fn resolve_rerun_path<'a>(raw: &str, ws_real: &str, pkg_rel: &str, out_dir: &str, alloc: Alloc<'a>) -> RerunTarget<'a> {
    if raw.is_empty() {
        return RerunTarget::Escape;
    }
    if raw.starts_with('/') {
        if strip_dir_prefix(raw, out_dir).is_some() {
            return RerunTarget::OutDir;
        }
        if let Some(rest) = strip_dir_prefix(raw, ws_real) {
            return normalize_under_workspace("", rest, alloc);
        }
        if let Some(rest) = strip_dir_prefix(raw, "/workspace") {
            return normalize_under_workspace("", rest, alloc);
        }
        return RerunTarget::Escape;
    }
    normalize_under_workspace(pkg_rel, raw, alloc)
}

fn covers_package(rel: &str, pkg_rel: &str) -> bool {
    if pkg_rel.is_empty() {
        return !rel.is_empty();
    }
    rel == pkg_rel || strip_dir_prefix(rel, pkg_rel).is_some()
}

fn join_rel<'a>(base: &str, sub: &str, alloc: Alloc<'a>) -> AString<'a> {
    if base.is_empty() {
        OwnString::from_str_in(sub, alloc)
    } else if sub.is_empty() {
        OwnString::from_str_in(base, alloc)
    } else {
        blaze_own::format_in!(alloc, "{base}/{sub}")
    }
}

fn cleanup_cert_dir(dir: &str) {
    if let Ok(entries) = listed_under(dir) {
        for entry in entries {
            let _ = remove(dir, &entry.name);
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
) -> Option<AVec<'a, (&'static str, AString<'a>, Option<ContentId>)>> {
    if input.ran.headers_read != 0 || !input.run.host_tools.is_empty() || !input.ran.outputs.errors.is_empty() {
        return None;
    }
    let pkg_rel = strip_dir_prefix(input.pkg_real, input.ws_real)?;
    let mut cert_guard = RunWorkGuard::new(input.work, alloc);
    let cert_key = match input.run.jobs {
        Some(jobs) => {
            let (cmd_id, seq) = jobs.next_run_id();
            blaze_own::format_in!(alloc, "{}-cert-{cmd_id}-{seq}", input.key_hex)
        }
        None => blaze_own::format_in!(alloc, "{}-cert", input.key_hex),
    };
    let cert_out_rel = blaze_own::format_in!(alloc, "out/{}", cert_key.as_str());
    let cert_out_dir = fresh_folder(input.work, cert_out_rel.as_str(), &[], input.package_label, alloc).ok()?;
    cert_guard.push_dir(cert_out_rel);
    let cert_facts = match input.shim {
        Some(shim) => {
            let f = native_facts::prepare(shim, input.work, cert_key.as_str(), input.pins, alloc).ok()?;
            cert_guard.push_dir(blaze_own::format_in!(alloc, "facts/{}", cert_key.as_str()));
            cert_guard.push_file(blaze_own::format_in!(alloc, "facts/{}.lock", cert_key.as_str()));
            Some(f)
        }
        None => None,
    };

    if !input.ran.rerun_if_changed.is_empty() {
        let mut candidates: AVec<'a, AString<'a>> = Vec::new_in(alloc);
        for raw in input.ran.rerun_if_changed.iter() {
            match resolve_rerun_path(raw.as_str(), input.ws_real, pkg_rel, input.out_dir, alloc) {
                RerunTarget::OutDir => {}
                RerunTarget::WorkspaceRoot | RerunTarget::Escape => {
                    cleanup_cert_dir(&cert_out_dir);
                    return None;
                }
                RerunTarget::WorkspaceRel(rel) => candidates.push(rel),
            }
        }
        candidates.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        candidates.dedup_by(|a, b| a.as_str() == b.as_str());

        let mut confined_files: AVec<'a, AString<'a>> = Vec::new_in(alloc);
        let mut granted_dirs: AVec<'a, AString<'a>> = Vec::new_in(alloc);
        let mut granted_dir_rels: AVec<'a, AString<'a>> = Vec::new_in(alloc);
        let mut specs: AVec<'a, (&'static str, AString<'a>, Option<ContentId>)> = Vec::new_in(alloc);

        for rel in candidates.iter() {
            let rel_str = rel.as_str();
            match TreeRead::File.answer(input.tree, rel_str) {
                Err(_) => {
                    cleanup_cert_dir(&cert_out_dir);
                    return None;
                }
                Ok(None) => {
                    specs.push(("file:", OwnString::from_str_in(rel_str, alloc), None));
                }
                Ok(Some(digest)) if digest == NOT_A_FILE => {
                    if !input.tree.is_direct(rel_str) {
                        cleanup_cert_dir(&cert_out_dir);
                        return None;
                    }
                    let listing = TreeRead::Listing.answer(input.tree, rel_str).ok()?;
                    specs.push(("dir:", OwnString::from_str_in(rel_str, alloc), listing));
                    let full_dir = blaze_own::format_in!(alloc, "{}/{rel_str}", input.ws_real);
                    let (sub_dirs, sub_files) = walk_tree(full_dir.as_str(), alloc)?;
                    for sub in sub_dirs.iter() {
                        let sub_rel = join_rel(rel_str, sub.as_str(), alloc);
                        if !input.tree.is_direct(sub_rel.as_str()) {
                            cleanup_cert_dir(&cert_out_dir);
                            return None;
                        }
                        let sub_listing = TreeRead::Listing.answer(input.tree, sub_rel.as_str()).ok()?;
                        specs.push(("dir:", sub_rel, sub_listing));
                    }
                    for file in sub_files.iter() {
                        let file_rel = join_rel(rel_str, file.as_str(), alloc);
                        if !input.tree.is_direct(file_rel.as_str()) {
                            cleanup_cert_dir(&cert_out_dir);
                            return None;
                        }
                        let file_digest = TreeRead::File.answer(input.tree, file_rel.as_str()).ok()?;
                        specs.push(("file:", file_rel, file_digest));
                    }
                    granted_dirs.push(full_dir);
                    granted_dir_rels.push(OwnString::from_str_in(rel_str, alloc));
                }
                Ok(Some(digest)) => {
                    if !input.tree.is_direct(rel_str) {
                        cleanup_cert_dir(&cert_out_dir);
                        return None;
                    }
                    confined_files.push(OwnString::from_str_in(rel_str, alloc));
                    specs.push(("file:", OwnString::from_str_in(rel_str, alloc), Some(digest)));
                }
            }
        }

        // Ensure `c.package` (the child's cwd) gets ancestor `file-read-metadata` in the SBPL
        // profile by anchoring at least one existing direct file or directory under `pkg_rel`.
        let has_cwd_anchor = confined_files.iter().any(|f| covers_package(f.as_str(), pkg_rel))
            || granted_dir_rels.iter().any(|d| covers_package(d.as_str(), pkg_rel));
        if !has_cwd_anchor {
            let mut anchored = false;
            for name in ["build.rs", "Cargo.toml"] {
                let anchor = join_rel(pkg_rel, name, alloc);
                if input.tree.is_direct(anchor.as_str()) {
                    if let Ok(Some(digest)) = TreeRead::File.answer(input.tree, anchor.as_str()) {
                        if digest != NOT_A_FILE {
                            confined_files.push(OwnString::from_str_in(anchor.as_str(), alloc));
                            specs.push(("file:", anchor, Some(digest)));
                            anchored = true;
                            break;
                        }
                    }
                }
            }
            if !anchored {
                cleanup_cert_dir(&cert_out_dir);
                return None;
            }
        }

        confined_files.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        confined_files.dedup_by(|a, b| a.as_str() == b.as_str());
        let mut confined_refs: AVec<'a, &str> = Vec::new_in(alloc);
        for f in confined_files.iter() {
            confined_refs.push(f.as_str());
        }
        let mut cert_reads: AVec<'a, &str> = Vec::new_in(alloc);
        cert_reads.extend_from_slice(input.laid_folders);
        for dir in granted_dirs.iter() {
            cert_reads.push(dir.as_str());
        }

        let cert_run = NativeScript {
            c: CInputs { out_dir: &cert_out_dir, ..input.run.c },
            reads: &cert_reads,
            facts: cert_facts.as_ref(),
            confined: Some(ConfinedFiles { workspace: input.ws_real, files: &confined_refs }),
            ..*input.run
        };
        let cert_res = run_script(&cert_run, alloc);
        cleanup_cert_dir(&cert_out_dir);
        let cert = cert_res.ok()?;
        if let Some(ref cf) = cert_facts {
            let cert_asked = native_facts::reads(cf, input.pins, alloc).ok()?;
            if !cert_asked.refused.is_empty() || cert_asked.reads != input.asked.reads {
                return None;
            }
        }
        if cert.headers_read != 0 || cert.headers != input.ran.headers || cert.outputs != input.ran.outputs {
            return None;
        }

        specs.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.as_str().cmp(b.1.as_str())));
        specs.dedup_by(|a, b| a.0 == b.0 && a.1.as_str() == b.1.as_str());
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
        let cert_res = run_script(&cert_run, alloc);
        cleanup_cert_dir(&cert_out_dir);
        let cert = cert_res.ok()?;
        if let Some(ref cf) = cert_facts {
            let cert_asked = native_facts::reads(cf, input.pins, alloc).ok()?;
            if !cert_asked.refused.is_empty() || cert_asked.reads != input.asked.reads {
                return None;
            }
        }
        if cert.headers_read != 0 || cert.headers != input.ran.headers || cert.outputs != input.ran.outputs {
            return None;
        }
        let pkg_listing = TreeRead::Listing.answer(input.tree, pkg_rel).ok()?;
        let (sub_dirs, sub_files) = walk_tree(input.pkg_real, alloc)?;
        let mut out = Vec::with_capacity_in(1 + sub_dirs.len() + sub_files.len(), alloc);
        out.push(("dir:", OwnString::from_str_in(pkg_rel, alloc), pkg_listing));
        for sub in sub_dirs.iter() {
            let sub_rel = join_rel(pkg_rel, sub.as_str(), alloc);
            if !input.tree.is_direct(sub_rel.as_str()) {
                return None;
            }
            let listing = TreeRead::Listing.answer(input.tree, sub_rel.as_str()).ok()?;
            out.push(("dir:", sub_rel, listing));
        }
        for file in sub_files.iter() {
            let file_rel = join_rel(pkg_rel, file.as_str(), alloc);
            if !input.tree.is_direct(file_rel.as_str()) {
                return None;
            }
            let digest = TreeRead::File.answer(input.tree, file_rel.as_str()).ok()?;
            out.push(("file:", file_rel, digest));
        }
        return Some(out);
    }

    cleanup_cert_dir(&cert_out_dir);
    None
}

#[cfg(test)]
mod tests {
    use blaze_build_script::{
        env::{Given, PackageFacts},
        key::{self, CMode, KeyInputs, RunLimits},
        native::Runner,
        probe::Table,
        toolchain::Mode,
    };
    use blaze_manifest::lock::LockId;
    use blaze_own::{AVec, Vec};
    use blaze_unit_graph::{CfgAtom, Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
    use edition::PackageEdition;

    use super::{NativeKeyParts, placed, runner_key, sdk_version};

    fn t(s: &str) -> Text<'static> {
        Text::from_str_in(s, blaze_own::testing::heap().alloc())
    }

    fn unit(name: &str, kind: UnitKind<'static>, deps: &[u32], build_script: Option<u32>) -> Unit<'static> {
        let mut d = AVec::new_in(blaze_own::testing::heap().alloc());
        for u in deps {
            d.push(UnitDep { name: t("dep"), unit: UnitId(*u) });
        }
        Unit {
            package: LockId(0),
            name: t(name),
            version: t("1.0.0"),
            kind,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Target,
            edition: PackageEdition::of_manifest("2021").expect("an edition"),
            crate_name: t(name),
            root: t("build.rs"),
            features: AVec::new_in(blaze_own::testing::heap().alloc()),
            cfg: AVec::new_in(blaze_own::testing::heap().alloc()),
            deps: d,
            build_script: build_script.map(UnitId),
            links: None,
        }
    }

    /// Every build script is placed natively across `Check`, `Build`, and `Run`, preserving the
    /// toolchain-class `because` unit when present (else the script unit itself), and keying by
    /// the native compiler/sysroot parts.
    #[test]
    fn script_unit_places_a_native_class_script_native_for_build_and_keys_it_apart() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut units = AVec::new_in(alloc);
        units.push(unit("zstd-sys", UnitKind::BuildScript, &[1], None)); // 0
        units.push(unit("cc", UnitKind::Lib, &[], None)); // 1
        units.push(unit("pure", UnitKind::BuildScript, &[3], None)); // 2
        units.push(unit("autocfg", UnitKind::Lib, &[], None)); // 3
        units.push(unit("zstd-sys", UnitKind::Lib, &[], Some(0))); // 4
        units.push(unit("pure", UnitKind::Lib, &[], Some(2))); // 5
        let graph = UnitGraph { units, resolver: Resolver::V3, meta: AVec::new_in(alloc), left_out: AVec::new_in(alloc) };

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
            key::base(&inputs, &mut Vec::new_in(blaze_own::testing::heap().alloc()))
        };
        assert_ne!(key_of(native, &parts_a), key_of(native, &parts_b));
        println!("placed: zstd-sys build {native:?}, pure build {pure_native:?}");
    }

    /// Scripts whose closures hold bindgen/clang-sys/libloading or cc are placed natively across
    /// every mode, naming the least toolchain-class unit in their closure.
    #[test]
    fn a_script_whose_closure_cannot_be_wasm_is_native_in_check() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut units = AVec::new_in(alloc);
        units.push(unit("turso_sdk_kit", UnitKind::BuildScript, &[1], None)); // 0
        units.push(unit("bindgen", UnitKind::Lib, &[2], None)); // 1
        units.push(unit("clang-sys", UnitKind::Lib, &[3], None)); // 2
        units.push(unit("libloading", UnitKind::Lib, &[], None)); // 3
        units.push(unit("pg_query", UnitKind::BuildScript, &[1, 5], None)); // 4
        units.push(unit("cc", UnitKind::Lib, &[], None)); // 5
        units.push(unit("spawns_only", UnitKind::BuildScript, &[5], None)); // 6
        let graph = UnitGraph { units, resolver: Resolver::V3, meta: AVec::new_in(alloc), left_out: AVec::new_in(alloc) };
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
        let resolved = |raw: &str| super::resolve_rerun_path(raw, ws, pkg, out, alloc);
        assert_eq!(resolved("build.rs"), super::RerunTarget::WorkspaceRel(super::OwnString::from_str_in("crates/chainspec/build.rs", alloc)));
        assert_eq!(resolved("src/zone_verifier/pcrs.json"), super::RerunTarget::WorkspaceRel(super::OwnString::from_str_in("crates/chainspec/src/zone_verifier/pcrs.json", alloc)));
        assert_eq!(resolved("../../mainnet-network-identity.json"), super::RerunTarget::WorkspaceRel(super::OwnString::from_str_in("mainnet-network-identity.json", alloc)));
        assert_eq!(resolved("/repo/mainnet-network-identity.json"), super::RerunTarget::WorkspaceRel(super::OwnString::from_str_in("mainnet-network-identity.json", alloc)));
        assert_eq!(resolved("/workspace/crates/chainspec/build.rs"), super::RerunTarget::WorkspaceRel(super::OwnString::from_str_in("crates/chainspec/build.rs", alloc)));
        assert_eq!(resolved("/work/out/abc/gen.rs"), super::RerunTarget::OutDir);
        assert_eq!(resolved("/repo"), super::RerunTarget::WorkspaceRoot);
        assert_eq!(resolved("../.."), super::RerunTarget::WorkspaceRoot);
        assert_eq!(resolved("../../../outside.txt"), super::RerunTarget::Escape);
        assert_eq!(resolved("/etc/passwd"), super::RerunTarget::Escape);
        assert_eq!(resolved(""), super::RerunTarget::Escape);
    }
}
