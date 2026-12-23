#![blaze::host_glue]
//! Native build-script runtime: loads and runs compiled native host build-script binaries
//! confined under `bstd::procs::hermetic` (macOS Seatbelt / Linux Landlock + seccomp) with zero
//! Wasmtime and zero WASI.
//!
//! - The run's base is [`blaze_build_script::key::base`]: the binary's SHA-256, the environment,
//!   probe answers, C mode and limits.
//! - The answer is [`Outputs`]: the instructions, the files of `OUT_DIR`, and any deferred C
//!   requests. A failed run gives a [`ScriptError`] naming the package.
//! - Nothing is kept here: the only cache of a run is the command's `Script` task record (D115).

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _};
use std::{
    fs,
    io::Write as _,
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

use blaze_build_script::{
    Env, Outputs,
    guarded::GuardedVec,
    instr::{OutputError, OutputLimits},
    key::{self, KeyInputs, RunnerKey},
    outputs::{FileError, FileLimits},
    probe::{self, Table},
};
use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_core::wait::Deadline;
use blaze_own::cap::Vec as CapVec;
use blaze_roots::{Digest, Mount, Root, RootId, RootKind, Roots};
use bstd::{
    mem::TASK_FRAME,
    procs::{
        Exit,
        hermetic::{
            Budget, Capture, ClockSpec, Hermetic, HermeticCapOpts, HermeticOpts, HermeticSpec,
            HermeticStreams, Level, Program, ReportSpec,
        },
    },
};

use crate::guarded::{Scratch, guard};

use crate::{
    module::sha256_hex,
    patches::{build_scripts, inproc_eval::{BailReason, InprocOutcome}},
    script_sandbox::{Read, Refusal, Script, ScriptSandbox, Tree},
};

/// Which limit stopped a script.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScriptLimit {
    Fuel,
    Memory,
    OutDir,
    Output,
}

/// Why a script gave no record.
#[derive(Debug)]
pub enum ScriptWhy {
    /// It ran past a limit.
    Limit(ScriptLimit, String),
    /// It did what the sandbox refuses: a path out, a spawn blaze does not answer, a wait.
    Refused(Refusal),
    /// It exited with a code other than 0: the last of its standard error.
    Exit { code: u32, stderr: String },
    /// It aborted or failed abnormally: the last of its standard error.
    Trapped { why: String, stderr: String },
    /// It failed after asking a native tool `check` defers (D53).
    NeedsDeferred { request: String, failure: String, stderr: String },
    /// Its output is not instructions within the limits.
    Output(OutputError),
    /// A file of `OUT_DIR` the record does not take.
    File { name: String, error: FileError },
    /// The native binary does not load or could not be staged.
    Load(String),
    /// The store directory can be written by group or others, or has another owner than its
    /// parent store: no native binary is staged or run from it.
    OpenStore { dir: PathBuf, mode: u32 },
}

/// A [`ScriptWhy`] with the package it is about.
#[derive(Debug)]
pub struct ScriptError {
    /// `name version`.
    pub package: String,
    pub why: ScriptWhy,
}

impl core::fmt::Display for ScriptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let package = &self.package;
        match &self.why {
            ScriptWhy::Limit(limit, why) => write!(f, "the build script of {package} ran past its {limit:?} limit: {why}"),
            ScriptWhy::Refused(refusal) => write!(f, "the build script of {package} was stopped: {refusal}"),
            ScriptWhy::Exit { code, stderr } => write!(f, "the build script of {package} exited with code {code}; its standard error ends:\n{stderr}"),
            ScriptWhy::Trapped { why, stderr } => write!(f, "the build script of {package} failed: {why}; its standard error ends:\n{stderr}"),
            ScriptWhy::NeedsDeferred { request, failure, stderr } => write!(
                f,
                "the build script of {package} cannot produce outputs in check mode: after `{request}`, a native tool check defers (D53) whose answer or files it may need, it {failure}; its standard error ends:\n{stderr}"
            ),
            ScriptWhy::Output(error) => write!(f, "the build script of {package} printed what blaze does not take: {error:?}"),
            ScriptWhy::File { name, error } => write!(f, "the build script of {package} left OUT_DIR/{name}, which the record does not take: {error:?}"),
            ScriptWhy::Load(why) => write!(f, "the build script of {package} does not load: {why}"),
            ScriptWhy::OpenStore { dir, mode } => write!(
                f,
                "the build script of {package} refused {}: mode {mode:o} lets group or others write it (or owner mismatch), so no native binary is staged or run from it",
                dir.display()
            ),
        }
    }
}

impl core::error::Error for ScriptError {}

/// Why the runtime could not be made.
#[derive(Debug)]
pub enum RuntimeError {
    /// Runtime initialization failed.
    Engine(String),
    /// Host preparation failed.
    Link(String),
}

impl core::fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RuntimeError::Engine(error) => write!(f, "the build-script runtime could not initialize: {error}"),
            RuntimeError::Link(error) => write!(f, "the build-script runtime could not be prepared: {error}"),
        }
    }
}

impl core::error::Error for RuntimeError {}

/// Native build-script runtime backed by confined host execution (`bstd::procs::hermetic`).
pub struct ScriptRuntime {
    code_id: String,
    store: PathBuf,
    fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// A compiled native host build-script binary ready to execute.
pub struct LoadedScript {
    /// Path to the native host executable (`script.bin`).
    pub program: PathBuf,
    /// The SHA-256 of the binary's bytes, which the run's key holds.
    pub sha256: [u8; 32],
    /// Whether this load materialized the binary on disk (false on cache hit or `load_path`).
    pub compiled: bool,
}

/// What one run gave.
#[derive(Debug)]
pub struct ScriptRun<'a> {
    pub outputs: Outputs<'a>,
    /// The run's base key.
    pub base: ContentId,
    /// What it read.
    pub reads: Vec<Read>,
    pub fuel: u64,
    pub peak_memory: usize,
    pub spawns: u32,
}

/// Try the opened package before looking up its binary. The source replaces the
/// binary in this tier's identity. Env includes the virtual cwd, host and target.
pub(crate) fn source_run<'a>(
    unit: &blaze_unit_graph::Unit<'_>,
    served: &blaze_unit_graph::Unit<'_>,
    target_cfg: &[blaze_unit_graph::CfgAtom<'_>],
    features: &[&str],
    has_deps: bool,
    mut script: crate::comptime_script::TracedScript<'_>,
    alloc: Alloc<'a>,
) -> InprocOutcome<ScriptRun<'a>> {
    if has_deps || !script.deps.is_empty() || !unit.deps.is_empty() || unit.links.is_some() {
        return InprocOutcome::Bail(BailReason::BuildDependencies);
    }
    if script.env.get("HOST") != Some(script.host) || script.env.get("TARGET") != Some(script.target) {
        return InprocOutcome::Bail(BailReason::Host);
    }
    if unit.kind != blaze_unit_graph::UnitKind::BuildScript
        || unit.root.as_str() != "build.rs"
        || unit.package != served.package
        || unit.name != served.name
        || unit.version != served.version
        || unit.features != served.features
        || !unit.features.iter().map(|feature| feature.as_str()).eq(features.iter().copied())
    {
        return InprocOutcome::Bail(BailReason::Unsupported);
    }
    // Only the archive admission site can attest the entire package. A script
    // with a missing proof must not pass through the generic interpreter.
    if build_scripts::requires_archive(unit.name.as_str()) {
        return InprocOutcome::Bail(BailReason::Unsupported);
    }
    // Preserve the native materializer's refusal of unpopulated submodules.
    if matches!(script.tree, Tree::Mem { submodules, .. } if !submodules.is_empty()) {
        return InprocOutcome::Bail(BailReason::Host);
    }
    let seen = script.root.seen();
    let relative = |name: &str| {
        if seen.folder().is_empty() { name.to_owned() } else { format!("{}/{name}", seen.folder()) }
    };
    let path = relative("build.rs");
    // Enforce the interpreter's input limit on the opened file before reading
    // it. An in-memory package already owns the bytes and needs no copy.
    const SOURCE_LIMIT: u64 = 64 * 1024;
    let tree = script.tree;
    let snapshot_file = |path: &str| {
        let Tree::Mem { files, .. } = tree else { return None };
        let Ok(at) = files.binary_search_by(|(name, _)| name.as_str().cmp(path)) else { return None };
        files.get(at).map(|(_, data)| data.as_slice())
    };
    let disk_bytes;
    let bytes: &[u8] = match tree {
        Tree::Dir(root) => {
            let Ok(Some((real, _))) = crate::script_sandbox::disk_node(root, &path, blaze_own::planted::NoPlant)
                else { return InprocOutcome::Bail(BailReason::Host) };
            let Ok((file, meta)) = crate::include_reads::open_resolved(&real)
                else { return InprocOutcome::Bail(BailReason::Host) };
            if meta.len() > SOURCE_LIMIT { return InprocOutcome::Bail(BailReason::Limit); }
            let Ok(data) = crate::include_reads::read_bytes(file, &meta)
                else { return InprocOutcome::Bail(BailReason::Host) };
            disk_bytes = data;
            &disk_bytes
        }
        Tree::Mem { .. } => {
            let Some(data) = snapshot_file(&path) else { return InprocOutcome::Bail(BailReason::Host) };
            if !matches!(u64::try_from(data.len()), Ok(len) if len <= SOURCE_LIMIT) {
                return InprocOutcome::Bail(BailReason::Limit);
            }
            data
        }
    };
    let digest = blaze_sha256::digest(bytes);
    // Only version probes are admitted. Table::EMPTY still keys all pinned
    // version strings, without hashing unrelated try-compile answers.
    let inputs = KeyInputs {
        module: digest,
        env: script.env,
        answers: Table::EMPTY.id(),
        c_mode: script.c_mode,
        limits: script.limits,
        runner: RunnerKey::Native {
            compiler: script.key.0,
            target: script.host,
            sysroot: "",
            host_tools: &[],
        },
    };
    let mut scratch = blaze_build_script::guarded::GuardedVec::new_in(alloc);
    let base = key::base(&inputs, &mut scratch);
    // Revision 3 invalidates results from the old branch and chain evaluator.
    script.key = script.deps.key(ContentId::of("blaze source script output 3", &base.0));

    // Only the immutable package case has the archive lane's guarantees
    // about sibling inputs. A workspace script still gets the pure interpreter.
    let recipe = matches!(script.tree, Tree::Mem { git: None, .. })
        && crate::patches::registry_entry(crate::patches::PatchKind::BuildScript, unit.name.as_str()).is_some();
    if let Some((defaults, (rustc_minor, is_nightly))) = recipe.then(|| {
        build_scripts::default_target_cfg(script.target).zip(build_scripts::pinned_rustc_info())
    }).flatten() {
        // Check the actual spelling served to env::var. Distinct cfg atoms can
        // map to the same variable, and an omitted atom is significant too
        // (serde_json unwraps both arch and pointer width).
        let target_override = defaults.iter().any(|&(name, value)| {
            let key = format!("CARGO_CFG_{}", name.to_ascii_uppercase());
            script.env.get(&key) != Some(value)
        });
        let env_override = script.env.get("RUSTC") != Some("rustc")
            || script.env.get("CARGO_ENCODED_RUSTFLAGS") != Some("")
            || script.env.vars.iter().any(|(key, _)| {
                let name = key.as_str();
                name.starts_with("RUST_LIBC_UNSTABLE_")
                    || name.starts_with("CARGO_CFG_LIBC_UNSTABLE_")
                    || matches!(name,
                        "LIBC_CI" | "LIBC_BUILD_VERBOSE" | "WIND_RELEASE_ID"
                        | "CARGO_FEATURE_RUSTC_DEP_OF_STD" | "CARGO_CFG_SANITIZE"
                        | "RUSTC_STAGE" | "RUSTC_BOOTSTRAP" | "RUSTC_WRAPPER"
                        | "RUSTC_WORKSPACE_WRAPPER" | "RUSTFLAGS")
            });
        let custom = target_override || env_override || unit.cfg.iter().chain(target_cfg.iter()).any(|atom| {
            let name = atom.name.as_str();
            matches!(name, "sanitize" | "procmacro2_semver_exempt") || name.starts_with("libc_unstable_")
                || (name == "feature" && !atom.value.as_ref().map_or(false, |v| features.contains(&v.as_str())))
        });
        let input = build_scripts::BuildScriptPatchInput {
            crate_name: unit.name.as_str(), version: unit.version.as_str(), rustc_minor, is_nightly,
            target: script.target, features, has_custom_env_override: custom,
        };
        let file = |name: &str| snapshot_file(&relative(name));
        if let Some(patch) = build_scripts::try_patch_digest(&input, &digest, file) {
            let Some(out) = script.env.get("OUT_DIR") else { return InprocOutcome::Bail(BailReason::Host) };
            let (Ok(line), Ok(output), Ok(files)) = (
                usize::try_from(script.limits.line),
                usize::try_from(script.limits.output),
                usize::try_from(script.limits.out_dir_files),
            ) else { return InprocOutcome::Bail(BailReason::Limit) };
            let limits = OutputLimits { line, output };
            let Ok(mut outputs) = Outputs::read(patch.to_cargo_instructions().as_bytes(), out, limits, alloc)
                else { return InprocOutcome::Bail(BailReason::Output) };
            let limits = FileLimits { bytes: script.limits.out_dir_bytes, files };
            for (name, source) in patch.files {
                if outputs.add_file(name, source.as_bytes(), limits, alloc).is_err() {
                    return InprocOutcome::Bail(BailReason::Output);
                }
            }
            return InprocOutcome::Done(ScriptRun {
                outputs, base: script.key, reads: Vec::new(), spawns: 0, fuel: 0, peak_memory: 0,
            });
        }
    }
    let source = match core::str::from_utf8(bytes) {
        Ok(source) => source,
        Err(error) => return InprocOutcome::Bail(BailReason::Utf8(error)),
    };
    let mut outcome = crate::comptime_script::evaluate_source(source, false, &script, alloc);
    // The scheduler saves reads separately from the base. Record the actual
    // bytes interpreted, never a second read that could race a checkout edit.
    if let (InprocOutcome::Done(run), Tree::Dir(..)) = (&mut outcome, script.tree) {
        let subject = format!("file:{path}");
        let at = run.reads.partition_point(|read| read.subject < subject);
        run.reads.insert(at, Read {
            subject,
            digest: Some(crate::script_sandbox::file_answer(bytes)),
        });
    }
    outcome
}

/// Default wall-clock deadline for one direct `ScriptRuntime::run` invocation (Rule 18).
const DIRECT_RUN_DEADLINE: Duration = Duration::from_secs(300);

/// Bound retries when stale files or a competing writer occupy sequential names.
const TEMP_NAME_ATTEMPTS: usize = 1024;

/// Verifies that `dir` is not writable by group or others (`mode & 0o022 == 0`) and on macOS has
/// no extended ACL (`ACL_TYPE_EXTENDED`, issue #1617), returning its owner uid or a typed refusal.
fn private_dir(package: &str, dir: &Path) -> Result<u32, ScriptError> {
    let meta = fs::symlink_metadata(dir).map_err(|error| ScriptError {
        package: package.to_owned(),
        why: ScriptWhy::Load(format!("{}: {error}", dir.display())),
    })?;
    #[cfg(not(unix))]
    {
        if !meta.is_dir() {
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir: dir.to_owned(), mode: 0 },
            });
        }
        return Ok(0);
    }
    #[cfg(unix)]
    {
        if !meta.is_dir() || meta.mode() & 0o022 != 0 {
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir: dir.to_owned(), mode: meta.mode() & 0o7777 },
            });
        }
        #[cfg(target_os = "macos")]
        {
            let cpath = std::ffi::CString::new(crate::sandbox::os_bytes(dir.as_os_str())).map_err(|error| ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::Load(format!("{}: path contains NUL at {}", dir.display(), error.nul_position())),
            })?;
            match blaze_sys::macos::has_extended_acl(&cpath) {
                Ok(false) => {}
                Ok(true) => {
                    return Err(ScriptError {
                        package: package.to_owned(),
                        why: ScriptWhy::Load(format!(
                            "{}: has a macOS extended ACL that may grant access beyond 0700 (remove it with `chmod -N {}`)",
                            dir.display(),
                            dir.display()
                        )),
                    });
                }
                Err(errno) => {
                    return Err(ScriptError {
                        package: package.to_owned(),
                        why: ScriptWhy::Load(format!(
                            "{}: checking macOS extended ACL failed: {}",
                            dir.display(),
                            std::io::Error::from_raw_os_error(i32::from(errno.raw()))
                        )),
                    });
                }
            }
        }
        Ok(meta.uid())
    }
}

/// Refuses stale WebAssembly modules (`\0asm` magic) cleanly so old Wasm build-script artifacts
/// are never executed as native host binaries (Rule 3).
fn reject_wasm_magic(package: &str, bytes: &[u8]) -> Result<(), ScriptError> {
    if bytes.starts_with(b"\0asm") {
        return Err(ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::Load("stale WebAssembly (.wasm) build-script binary cannot run natively; rebuild as a native host binary".to_owned()),
        });
    }
    Ok(())
}

impl ScriptRuntime {
    /// Creates a native build-script runtime keeping staged binaries and work dirs under `store`,
    /// reusing the caller's existing filesystem-root capability `fs_root` instead of opening a
    /// fresh native world (Rule 75).
    pub fn new(store: &Path, fs_root: bstd::fs::Dir<bstd::fs::ReadWrite>) -> Result<ScriptRuntime, RuntimeError> {
        // Resolve once, before keying any guest-visible staging path. A fresh
        // store may not exist yet when the caller supplies its directory.
        let store = fs::create_dir_all(store).and_then(|()| fs::canonicalize(store))
            .map_err(|e| RuntimeError::Link(format!("{}: {e}", store.display())))?;
        let code_id = sha256_hex(
            format!(
                "blaze build-script host native 1\n{}\n{}\n",
                std::env::consts::ARCH,
                std::env::consts::OS,
            )
            .as_bytes(),
        );
        Ok(ScriptRuntime {
            code_id,
            store,
            fs_root,
        })
    }

    /// Host architecture/OS identity hashed into staged binary keys.
    pub fn code_id(&self) -> &str {
        &self.code_id
    }

    /// Store directory backing this runtime.
    pub fn store(&self) -> &Path {
        &self.store
    }

    /// Staged directory key for `binary` under this runtime's [`Self::code_id`].
    #[cfg(test)]
    pub fn code_key(&self, binary: &[u8]) -> String {
        sha256_hex(format!("{}\n{}\n", sha256_hex(binary), self.code_id).as_bytes())
    }

    fn verify_includes(package: &str, program: &Path) -> Result<(), ScriptError> {
        if let Some(dir) = program.parent() {
            crate::include_reads::verify_sidecar(dir).map_err(|error| ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::Load(format!("{}: {error}", dir.join(crate::include_reads::SIDECAR).display())),
            })?;
        }
        Ok(())
    }

    /// Loads an existing native host binary at `program`, verifying it is not stale Wasm bytecode.
    pub fn load_path(&self, package: &str, program: &Path) -> Result<LoadedScript, ScriptError> {
        let program = executable_path(program).map_err(|why| ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::Load(why),
        })?;
        Self::verify_includes(package, &program)?;
        let bytes = crate::include_reads::read_artifact(&program).map_err(|error| ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::Load(format!("{}: {error}", program.display())),
        })?;
        reject_wasm_magic(package, &bytes)?;
        let sha256 = blaze_sha256::digest(&bytes);
        Ok(LoadedScript {
            program,
            sha256,
            compiled: false,
        })
    }

    /// Stages native host binary `bytes` under `<store>/build-script/native/<key>/script.bin`
    /// (verifying directory permissions and refusing stale `\0asm` bytecode).
    pub fn load(&self, package: &str, bytes: &[u8]) -> Result<LoadedScript, ScriptError> {
        let failed = |why: String| ScriptError { package: package.to_owned(), why: ScriptWhy::Load(why) };
        reject_wasm_magic(package, bytes)?;
        let sha256 = blaze_sha256::digest(bytes);
        let hex_digest = blaze_hex::Hex(&sha256);
        let key = sha256_hex(format!("{hex_digest}\n{}\n", self.code_id).as_bytes());
        let root = self.store.join("build-script/native");
        let dir = root.join(&key);
        let io = |path: &Path, error: std::io::Error| failed(format!("{}: {error}", path.display()));
        fs::create_dir_all(&root).map_err(|e| io(&root, e))?;
        let root_owner = private_dir(package, &root)?;
        fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
        let dir_owner = private_dir(package, &dir)?;
        if dir_owner != root_owner {
            #[cfg(unix)]
            let mode = fs::symlink_metadata(&dir).map_err(|e| io(&dir, e))?.mode() & 0o7777;
            #[cfg(not(unix))]
            let mode = 0u32;
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir, mode },
            });
        }
        let program = dir.join("script.bin");
        let compiled = stage_executable(&program, bytes, dir_owner).map_err(|e| io(&program, e))?;
        Ok(LoadedScript { program, sha256, compiled })
    }

    /// The record's base key of `script` run by `loaded` with `env`.
    /// `alloc` holds the key's scratch encoding for the call.
    pub fn base(&self, loaded: &LoadedScript, script: &Script, env: &Env<'_>, alloc: Alloc<'_>) -> ContentId {
        let inputs = KeyInputs {
            module: loaded.sha256,
            env,
            answers: match &script.probes {
                Some(probes) => probes.id().0,
                None => Table { rows: &script.table }.id(),
            },
            c_mode: script.c_mode,
            limits: script.limits,
            runner: RunnerKey::Native {
                compiler: blaze_sha256::digest(self.code_id.as_bytes()),
                target: &script.host,
                sysroot: "",
                host_tools: &[],
            },
        };
        let mut scratch = blaze_build_script::guarded::GuardedVec::new_in(alloc);
        // Brief S1: the `links` dependencies' files the sandbox serves are not text of this
        // script; their content is in the key (`DepViews::key`: the base itself with none).
        // Direct facts cover the full live checkout and executable permissions.
        let mut run = blaze_ids::Hasher::new("blaze direct native build script 6");
        // The direct runner exposes these spellings through OUT_DIR, RUSTC
        // and argv[0]. A guest can write them into arbitrary binary outputs.
        run.part(crate::sandbox::os_bytes(self.store.as_os_str()))
            .part(crate::sandbox::os_bytes(loaded.program.as_os_str()));
        for (name, value) in blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV {
            run.part(name.as_bytes()).part(value.as_bytes());
        }
        match &script.tree {
            Tree::Dir(root) => { run.part(b"workspace").part(crate::sandbox::os_bytes(root.path().as_os_str())); }
            Tree::Mem { files, .. } => {
                let mut tree = blaze_ids::Hasher::new("blaze direct materialized package 1");
                for (path, bytes) in files.iter() {
                    tree.part(path.as_bytes()).part(bytes);
                }
                run.part(b"package").id(&tree.finish());
            }
        }
        run.id(&key::base(&inputs, &mut scratch))
            .part(script.target.as_bytes())
            .part(script.root.seen().to_string().as_bytes())
            .part(PINNED_RUSTC_SH_BODY.as_bytes());
        // The public caller supplies a keyed Env separately from the actual
        // execution pairs. Key both, including duplicate order.
        for (name, value) in &script.env {
            run.part(name.as_bytes()).part(value.as_bytes());
        }
        script.deps.key(run.finish())
    }

    /// Stages a deterministic, zero-rustc hermetic `pinned-rustc-<sha256>.sh` shim under
    /// `<store>/build-script/` (mode `0o755`, content-addressed by the pinned toolchain answers)
    /// so confined native build scripts can invoke `$RUSTC` without ever touching host `rustc`
    /// (Rule 1 + Rule 9).
    pub(crate) fn stage_pinned_rustc_shim(&self, package: &str, script: &Script) -> Result<PathBuf, ScriptError> {
        let dir = self.store.join("build-script");
        stage_pinned_rustc_shim_in(
            &dir,
            &script.host,
            &script.target,
            script.env.iter().map(|(k, v)| (k.as_str(), v.as_str())),
        )
        .map_err(|err| match err {
            PinnedRustcStageError::OpenStore { dir, mode } => ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir, mode },
            },
            PinnedRustcStageError::Io { path, why } => ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::Load(format!("{}: {why}", path.display())),
            },
        })
    }

    /// Runs native build script `loaded` confined under `bstd::procs::hermetic` via
    /// `run_native_build_script`, parsing its `cargo:` directives and `OUT_DIR` files into
    /// [`ScriptRun`].
    pub fn run<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, env: &Env<'_>, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        let base = self.base(loaded, &script, env, alloc);
        self.fresh(loaded, script, base, alloc)
    }

    /// Runs `loaded` under pre-computed `base`.
    pub(crate) fn fresh<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, base: ContentId, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        // Serialize identical runs across processes. Guest-visible directories
        // must not depend on the host PID or the order jobs reached this worker.
        let failed = |why| ScriptError { package: script.package.clone(), why: ScriptWhy::Load(why) };
        let store = self.store.to_str().ok_or_else(|| failed("non-UTF-8 build-script store".to_owned()))?;
        let dir = crate::record::subdir_for_abs(&self.fs_root, store).map_err(|e| failed(e.to_string()))?;
        let records = crate::record::DirStore::build_scripts(dir.world().spawner(), None, &dir);
        let key = ContentId::of("blaze direct work directory", &base.0);
        let (result, unlocked) = records.with_spawn_lock(&key, || self.run_locked(loaded, &script, base, alloc))
            .map_err(|e| failed(format!("locking direct build-script directory: {e}")))?;
        match (result, unlocked) {
            (result, Ok(())) => result,
            (Ok(_), Err(e)) => Err(failed(format!("unlocking direct build-script directory: {e}"))),
            (Err(run), Err(e)) => Err(failed(format!("{run}, unlocking direct build-script directory also failed: {e}"))),
        }
    }

    fn run_locked<'a>(&self, loaded: &LoadedScript, script: &Script, base: ContentId, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        Self::verify_includes(&script.package, &loaded.program)?;
        let package = script.package.clone();
        let named = |why: ScriptWhy| ScriptError { package: package.clone(), why };
        let limits = script.limits;
        let seen_out_dir = script.out_dir().to_owned();
        let seen_root = script.root.seen().to_string();

        if seen_out_dir.is_empty() || script.host.is_empty() || script.target.is_empty() {
            return Err(named(ScriptWhy::Load("missing OUT_DIR, HOST or TARGET".to_owned())));
        }
        let io = |path: &Path, e: std::io::Error| named(ScriptWhy::Load(format!("{}: {e}", path.display())));
        let canonical = |path: &Path| fs::canonicalize(path).map_err(|e| io(path, e));
        let utf8 = |path: &Path| path.to_str().map(str::to_owned)
            .ok_or_else(|| named(ScriptWhy::Load(format!("non-UTF-8 path: {}", path.display()))));
        let work = self.store.join("build-script/work");
        fs::create_dir_all(&work).map_err(|e| io(&work, e))?;
        private_dir(&package, &work)?;
        let work_dir = work.join(format!("direct-{}", blaze_hex::Hex(&base.0)));
        // Never reuse or arm cleanup on an existing tree left by a previous run.
        fs::create_dir(&work_dir).map_err(|e| io(&work_dir, e))?;
        let _cleanup = TempDirGuard(work_dir.clone());
        let real_out = work_dir.join("out");
        fs::create_dir(&real_out).map_err(|e| io(&real_out, e))?;

        let tree_root = match &script.tree {
            Tree::Dir(root) => root.path().to_owned(),
            Tree::Mem { files, submodules, .. } => {
                let tree_root = work_dir.join("pkg");
                fs::create_dir(&tree_root).map_err(|e| io(&tree_root, e))?;
                if !submodules.is_empty() {
                    return Err(named(ScriptWhy::Load("unpopulated package submodules".to_owned())));
                }
                for (rel, content) in files.iter() {
                    if !blaze_expand::is_root_relative(rel)
                        || !Path::new(rel).components().all(|c| matches!(c, std::path::Component::Normal(_)))
                    {
                        return Err(named(ScriptWhy::Refused(Refusal::Path(rel.clone()))));
                    }
                    let target = tree_root.join(rel);
                    if let Some(parent) = target.parent() {
                        fs::create_dir_all(parent).map_err(|e| io(parent, e))?;
                    }
                    fs::OpenOptions::new().write(true).create_new(true).open(&target)
                        .and_then(|mut file| file.write_all(content)).map_err(|e| io(&target, e))?;
                }
                canonical(&tree_root)?
            }
        };
        let canon_manifest = canonical(&tree_root.join(script.root.seen().folder()))?;
        if !canon_manifest.starts_with(&tree_root) {
            return Err(named(ScriptWhy::Refused(Refusal::Path(seen_root))));
        }
        let extra_reads = [tree_root.as_path()];
        let pinned_rustc = self.stage_pinned_rustc_shim(&package, script)?;
        let pinned_rustc_str = utf8(&pinned_rustc)?;
        let canon_out = canonical(&real_out)?;
        let manifest_str = utf8(&canon_manifest)?;
        let manifest_path = utf8(&canon_manifest.join("Cargo.toml"))?;
        let out_str = utf8(&canon_out)?;

        let mut saw_rustc = false;
        let mut env_pairs = guard(CapVec::new(), alloc);
        with alloc = alloc { env_pairs.0.try_reserve_exact(script.env.len().saturating_add(3)) }
            .map_err(|e| named(ScriptWhy::Limit(ScriptLimit::Memory, format!("script environment: {e}"))))?;
        for (k, v) in &script.env {
            let mapped = if k == "CARGO_MANIFEST_DIR" {
                manifest_str.as_str()
            } else if k == "CARGO_MANIFEST_PATH" {
                manifest_path.as_str()
            } else if k == "OUT_DIR" {
                out_str.as_str()
            } else if k == "RUSTC" {
                saw_rustc = true;
                pinned_rustc_str.as_str()
            } else {
                v.as_str()
            };
            with alloc = alloc { env_pairs.0.push((k.as_str(), mapped)); }
        }
        if !saw_rustc {
            with alloc = alloc { env_pairs.0.push(("RUSTC", pinned_rustc_str.as_str())); }
        }
        for (name, value) in [("HOST", &script.host), ("TARGET", &script.target)] {
            if !script.env.iter().any(|(key, _)| key == name) {
                with alloc = alloc { env_pairs.0.push((name, value.as_str())); }
            }
        }

        let snapshot = || match &script.tree {
            Tree::Dir(root) => direct_reads_in(root, crate::script_sandbox::READS_CAP, alloc).map_err(named),
            Tree::Mem { .. } => Ok(GuardedVec::new_in(alloc)),
        };
        let before = snapshot()?;
        let ran = with alloc = alloc {
            run_native_build_script_in(
                &self.fs_root,
                &loaded.program,
                Some(&loaded.sha256),
                &canon_manifest,
                &canon_out,
                if canon_manifest != tree_root { &extra_reads } else { &[] },
                env_pairs.0.as_slice(),
                DIRECT_RUN_DEADLINE,
            )
        }
        .map_err(|why| named(ScriptWhy::Trapped { why, stderr: String::new() }))?;

        if ran.exit_code != 0 {
            let Ok(code) = u32::try_from(ran.exit_code) else {
                return Err(named(ScriptWhy::Trapped {
                    why: format!("terminated by signal {}", ran.exit_code.unsigned_abs()), stderr: ran.stderr,
                }));
            };
            return Err(named(ScriptWhy::Exit { code, stderr: ran.stderr }));
        }

        if before != snapshot()? {
            return Err(named(ScriptWhy::Load("workspace changed during direct build script execution".to_owned())));
        }
        let reads = before.into_iter().map(|(read, _)| read).collect();
        let output_limits = OutputLimits {
            line: usize::try_from(limits.line).map_err(|e| named(ScriptWhy::Limit(ScriptLimit::Output, format!("line: {e}"))))?,
            output: usize::try_from(limits.output).map_err(|e| named(ScriptWhy::Limit(ScriptLimit::Output, format!("output: {e}"))))?,
        };
        // Bound expansion before allocating. The capture already bounds the
        // input, and a shorter virtual path can bring it under the script's
        // output limit, which Outputs::read applies to the final spelling.
        let remap = |text: &str, from: &str, to: &str, limit: usize| {
            let growth = to.len().saturating_sub(from.len());
            if growth != 0 {
                let len = text.matches(from).count().checked_mul(growth)
                    .and_then(|extra| text.len().checked_add(extra))
                    .ok_or_else(|| named(ScriptWhy::Limit(ScriptLimit::Output, "remapped stdout length overflow".to_owned())))?;
                if len > limit {
                    return Err(named(ScriptWhy::Output(OutputError::TooLarge { len, limit })));
                }
            }
            Ok(text.replace(from, to))
        };
        let intermediate = output_limits.output.max(OutputLimits::DEFAULT.output);
        let remapped_stdout = remap(&ran.stdout, &out_str, &seen_out_dir, intermediate)?;
        let remapped_stdout = remap(&remapped_stdout, &manifest_str, &seen_root, output_limits.output)?;
        let mut outputs = Outputs::read(remapped_stdout.as_bytes(), &seen_out_dir, output_limits, alloc)
            .map_err(|e| named(ScriptWhy::Output(e)))?;
        let file_limits = FileLimits {
            bytes: limits.out_dir_bytes,
            files: usize::try_from(limits.out_dir_files)
                .map_err(|e| named(ScriptWhy::Limit(ScriptLimit::OutDir, format!("files: {e}"))))?,
        };
        if let Some((name, _, _)) = ran.output_files.get(file_limits.files) {
            return Err(named(ScriptWhy::File {
                name: name.clone(), error: FileError::TooMany { limit: file_limits.files },
            }));
        }
        let out_root = crate::include_reads::open_root(&canon_out).map_err(|e| io(&canon_out, e))?;
        let mut total = 0u64;
        for (rel, digest, len) in ran.output_files.iter() {
            total = total.checked_add(*len).ok_or_else(|| named(ScriptWhy::Limit(
                ScriptLimit::OutDir, "combined output length overflow".to_owned(),
            )))?;
            if total > file_limits.bytes {
                return Err(named(ScriptWhy::File {
                    name: rel.clone(), error: FileError::TooLarge { bytes: total, limit: file_limits.bytes },
                }));
            }
            if !blaze_expand::is_root_relative(rel)
                || !Path::new(rel).components().all(|c| matches!(c, std::path::Component::Normal(_)))
            {
                return Err(named(ScriptWhy::File { name: rel.clone(), error: FileError::BadName }));
            }
            let full = canon_out.join(rel);
            let file = crate::include_reads::open_relative(&out_root, rel).map_err(|e| io(&full, e))?
                .ok_or_else(|| named(ScriptWhy::Load(format!("{} disappeared after output listing", full.display()))))?;
            let meta = file.metadata().map_err(|e| io(&full, e))?;
            if meta.len() != *len {
                return Err(named(ScriptWhy::Load(format!("{} changed after output listing", full.display()))));
            }
            let bytes = crate::include_reads::read_bytes(file, &meta).map_err(|e| io(&full, e))?;
            if Digest(bstd::digest::blake3(&bytes)) != *digest {
                return Err(named(ScriptWhy::Load(format!("{} changed after output listing", full.display()))));
            }
            outputs
                .add_file(rel, &bytes, file_limits, alloc)
                .map_err(|error| named(ScriptWhy::File { name: rel.clone(), error }))?;
        }
        Ok(ScriptRun { outputs, base, reads, fuel: 0, peak_memory: 0, spawns: 0 })
    }
}

#[cfg(all(test, unix))]
pub(crate) fn direct_reads(
    root: &crate::script_sandbox::RealRoot,
    cap: usize,
) -> Result<GuardedVec<'static, (Read, Option<[u8; 32]>)>, ScriptWhy> {
    direct_reads_in(root, cap, Alloc::global())
}

/// Direct execution grants the entire live root, including .blaze and tagged
/// target trees. Keep this view separate from the filtered virtual filesystem.
/// Bracketing execution detects persistent edits, not transient ones.
fn direct_reads_in<'a>(
    root: &crate::script_sandbox::RealRoot,
    cap: usize,
    alloc: Alloc<'a>,
) -> Result<GuardedVec<'a, (Read, Option<[u8; 32]>)>, ScriptWhy> {
    let source = crate::include_reads::open_root(root.path())
        .map_err(|e| ScriptWhy::Load(format!("{}: {e}", root.path().display())))?;
    let mut pending = GuardedVec::new_in(alloc);
    pending.push(String::new());
    let mut answers = GuardedVec::new_in(alloc);
    while let Some(rel) = pending.pop() {
        let remaining = cap.checked_sub(answers.len()).and_then(|n| n.checked_sub(pending.len())).and_then(|n| n.checked_sub(1))
            .ok_or_else(|| ScriptWhy::Load(format!("workspace exceeds READS_CAP ({cap} entries including the root)")))?;
        let (digest, sha) = direct_answer(root, &source, &rel, remaining, alloc, |child| pending.push(child))?;
        answers.push((Read { subject: format!("direct:{rel}"), digest: Some(digest) }, sha));
    }
    answers.sort_unstable_by(|a, b| a.0.subject.cmp(&b.0.subject));
    Ok(answers)
}

/// Answer exactly one fact, queuing children only during discovery. A link
/// contributes its own spelling. Its target has a separate row in the same
/// walk, so cycles and fan-out never multiply file reads.
pub(crate) fn direct_answer(
    root: &crate::script_sandbox::RealRoot,
    source: &fs::File,
    rel: &str,
    remaining: usize,
    alloc: Alloc<'_>,
    mut enqueue: impl FnMut(String),
) -> Result<(ContentId, Option<[u8; 32]>), ScriptWhy> {
    use std::io::Read as _;
    let refused = || ScriptWhy::Refused(Refusal::Path(rel.to_owned()));
    if !rel.is_empty() && (!blaze_expand::is_root_relative(rel) || rel.contains(':')) {
        return Err(refused());
    }
    let path = root.path().join(rel);
    let io = |error: std::io::Error| ScriptWhy::Load(format!("{}: {error}", path.display()));
    let kind = fs::symlink_metadata(&path).map_err(io)?.file_type();
    if kind.is_symlink() {
        let parent = path.parent().ok_or_else(refused)?;
        if fs::canonicalize(parent).map_err(io)? != parent {
            return Err(refused());
        }
        match fs::canonicalize(&path) {
            Ok(target) if !target.starts_with(root.path()) => return Err(refused()),
            Ok(_) => {}
            Err(e) if matches!(e.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory) => {}
            Err(e) => return Err(io(e)),
        }
        let target = fs::read_link(&path).map_err(io)?;
        return Ok((ContentId::of("blaze direct link", crate::sandbox::os_bytes(target.as_os_str())), None));
    }
    if kind.is_dir() {
        if fs::canonicalize(&path).map_err(io)? != path {
            return Err(refused());
        }
        let mut listing = GuardedVec::new_in(alloc);
        for entry in fs::read_dir(&path).map_err(io)? {
            if listing.len() == remaining {
                return Err(ScriptWhy::Load(format!("workspace exceeds READS_CAP under {}", path.display())));
            }
            listing.push(entry.map_err(io)?.file_name());
        }
        // Each child's own domain identifies its kind.
        listing.sort_unstable();
        let mut names = blaze_ids::Hasher::new("blaze direct directory");
        for name in listing {
            // Discovery order also determines which invalid path is reported first.
            let name = name.into_string()
                .map_err(|name| ScriptWhy::Load(format!("non-UTF-8 entry {name:?} in {}", path.display())))?;
            names.update(name.as_bytes()).update(&[0]);
            enqueue(if rel.is_empty() { name } else { format!("{rel}/{name}") });
        }
        return Ok((names.finish(), None));
    }
    if !kind.is_file() {
        return Err(refused());
    }
    let file = crate::include_reads::open_relative(source, rel).map_err(io)?
        .ok_or_else(|| ScriptWhy::Load(format!("{} disappeared during scan", path.display())))?;
    let before = file.metadata().map_err(io)?;
    #[cfg(unix)]
    let executable = before.mode() & 0o111;
    #[cfg(not(unix))]
    let executable = 0u32;
    let mut input = file.take(before.len().saturating_add(1));
    let mut cell = blaze_ids::Hasher::new("blaze direct file");
    let mut sha = blaze_sha256::Sha256::new();
    cell.update(&executable.to_le_bytes());
    sha.update(b"blaze direct file\0");
    sha.update(&executable.to_le_bytes());
    let mut chunk = [0; 32 * 1024];
    loop {
        let n = input.read(&mut chunk).map_err(io)?;
        if n == 0 {
            break;
        }
        let read = chunk.get(..n).ok_or_else(|| ScriptWhy::Load(format!("{}: invalid read length {n}", path.display())))?;
        cell.update(read);
        sha.update(read);
    }
    crate::include_reads::verify_unchanged(&input, &before).map_err(io)?;
    Ok((cell.finish(), Some(sha.finish())))
}

/// Parsed output of running a native host build-script binary under `bstd::procs::hermetic`.
struct NativeScriptOutput<'a> {
    exit_code: i32,
    #[cfg(all(test, unix))]
    cfgs: Vec<String>,
    #[cfg(all(test, unix))]
    rustc_envs: Vec<(String, String)>,
    output_files: GuardedVec<'a, (String, Digest, u64)>,
    stdout: String,
    stderr: String,
}

/// Runs a native host build-script binary directly through Blaze's cross-platform hermetic
/// sandbox (`bstd::procs::hermetic`: macOS Seatbelt / Linux Landlock + seccomp) with
/// deterministic clock (`SOURCE_DATE_EPOCH=0`) and explicit read/output roots.
#[cfg(all(test, unix))]
fn run_native_build_script(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    binary: &Path,
    expected: Option<&[u8; 32]>,
    manifest_dir: &Path,
    out_dir: &Path,
    extra_read_dirs: &[&Path],
    env_vars: &[(&str, &str)],
    deadline_dur: Duration,
) -> Result<NativeScriptOutput<'static>, String> {
    with alloc = Alloc::global() {
        run_native_build_script_in(fs_root, binary, expected, manifest_dir, out_dir, extra_read_dirs, env_vars, deadline_dur)
    }
}

// Preserve the final name for no-follow verification and execution.
fn executable_path(path: &Path) -> Result<PathBuf, String> {
    let name = path.file_name().ok_or_else(|| format!("invalid executable path: {}", path.display()))?;
    let parent = path.parent().filter(|dir| !dir.as_os_str().is_empty()).unwrap_or(Path::new("."));
    fs::canonicalize(parent).map(|dir| dir.join(name)).map_err(|e| format!("{}: {e}", path.display()))
}

fn run_native_build_script_in<'a>(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    binary: &Path,
    expected: Option<&[u8; 32]>,
    manifest_dir: &Path,
    out_dir: &Path,
    extra_read_dirs: &[&Path],
    env_vars: &[(&str, &str)],
    deadline_dur: Duration,
) -> Result<NativeScriptOutput<'a>, String> using alloc: Alloc<'a> {
    fs::create_dir_all(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    let canon_bin = executable_path(binary)?;
    let canon_manifest = fs::canonicalize(manifest_dir).map_err(|e| format!("{}: {e}", manifest_dir.display()))?;
    let canon_out = fs::canonicalize(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    let bin_str = canon_bin.to_str().ok_or_else(|| "non-UTF-8 binary path".to_owned())?;
    let manifest_str = canon_manifest.to_str().ok_or_else(|| "non-UTF-8 manifest_dir path".to_owned())?;
    let out_str = canon_out.to_str().ok_or_else(|| "non-UTF-8 out_dir path".to_owned())?;

    let mut canon_extra = GuardedVec::with_capacity(extra_read_dirs.len());
    for dir in extra_read_dirs {
        let c = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let s = c.to_str().ok_or_else(|| "non-UTF-8 extra read dir".to_owned())?.to_owned();
        canon_extra.push(s);
    }

    let bin_bytes = crate::include_reads::read_artifact(&canon_bin).map_err(|e| format!("{}: {e}", canon_bin.display()))?;
    if expected.map_or(false, |digest| *digest != blaze_sha256::digest(&bin_bytes)) {
        return Err(format!("{bin_str}: build script changed after load"));
    }
    let bin_digest = Digest(bstd::digest::blake3(&bin_bytes));

    let blaze_tmp = canon_out.join(crate::native_script::BLAZE_TMP_DIR);
    fs::create_dir_all(&blaze_tmp).map_err(|e| format!("{}: {e}", blaze_tmp.display()))?;
    let blaze_tmp_str = blaze_tmp.to_str().ok_or_else(|| "non-UTF-8 .blaze-tmp path".to_owned())?;
    let zsh_tmp_prefix = format!("{blaze_tmp_str}/zsh");

    let det = blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV;
    let mut env = Scratch::new();
    env.try_reserve_exact(env_vars.len().saturating_add(det.len()).saturating_add(4))
        .map_err(|e| format!("native script environment: {e}"))?;
    env.push(("CARGO_MANIFEST_DIR", manifest_str));
    env.push(("OUT_DIR", out_str));
    for (k, v) in det {
        env.push((k, v));
    }
    env.push(("TMPDIR", blaze_tmp_str));
    env.push(("TMPPREFIX", zsh_tmp_prefix.as_str()));
    for &(k, v) in env_vars {
        env.push((k, v));
    }
    env.sort_by(|a, b| a.0.cmp(b.0));
    let mut dedup_env = Scratch::<(&str, &str)>::new();
    dedup_env.try_reserve_exact(env.len()).map_err(|e| format!("deduplicated script environment: {e}"))?;
    for &pair in env.iter() {
        match dedup_env.last_mut() {
            Some(last) if last.0 == pair.0 => {
                if last.1 != pair.1 {
                    return Err(format!("conflicting direct build-script environment values for {:?}", pair.0));
                }
            }
            Some(_) | None => dedup_env.push(pair),
        }
    }

    let mut helper_paths = GuardedVec::new();
    let mut needs_sh = bin_bytes.starts_with(b"#!");
    if let Some(&(_, value)) = dedup_env.iter().find(|&&(k, _)| k == "RUSTC") {
        let path = executable_path(Path::new(value)).map_err(|e| format!("RUSTC {e}"))?;
        // Access::Exec already grants read access to this file. Granting
        // the whole staging directory exposes other runs' files and outputs.
        let helper = path.to_str().ok_or_else(|| "non-UTF-8 RUSTC path".to_owned())?;
        let bytes = crate::include_reads::read_artifact(&path).map_err(|e| format!("RUSTC {helper}: {e}"))?;
        let expected = format!("pinned-rustc-{}.sh", sha256_hex(&bytes));
        if path.file_name().and_then(|name| name.to_str()) != Some(expected.as_str()) {
            return Err(format!("RUSTC {helper}: shim content differs from its staged digest"));
        }
        helper_paths.push(helper.to_owned());
        needs_sh = true;
    }
    if needs_sh {
        append_posix_sh_confinement(&mut helper_paths, &mut canon_extra);
    }
    let mut helper_refs = Scratch::with_capacity(helper_paths.len());
    helper_refs.extend_from_iter(helper_paths.iter().map(String::as_str));

    let world = fs_root.world();
    let spawner = world
        .need_host()
        .and_then(|h| h.spawner())
        .map_err(|e| format!("missing host spawner: {}", e.capability))?;
    let clock = world
        .need_clock()
        .map_err(|e| format!("missing clock: {}", e.capability))?;
    let deadline = Deadline::after(clock.now().since_start(), deadline_dur);
    let cx = world
        .cx(deadline_dur.saturating_add(Duration::from_secs(60)), TASK_FRAME)
        .map_err(|error| format!("hermetic world stopped: {error:?}"))?;
    let tree = RootKind::Tree { tree: bin_digest };
    let mut roots = guard(CapVec::new(), alloc);
    let mut spellings = guard(CapVec::new(), alloc);
    roots.0.push(Root { name: "manifest_dir", kind: tree });
    spellings.0.push(manifest_str);
    for extra in canon_extra.iter() {
        if !spellings.0.contains(&extra.as_str()) && extra.as_str() != out_str {
            roots.0.push(Root { name: "extra_read", kind: tree });
            spellings.0.push(extra.as_str());
        }
    }
    let roots_err = |e: blaze_roots::RootsError| format!("hermetic roots error: {e:?}");
    let output_id = RootId::from_index(roots.0.len()).map_err(roots_err)?;
    let mut mounts = guard(CapVec::new(), alloc);
    roots.0.push(Root { name: "OUT_DIR", kind: RootKind::Output });
    spellings.0.push(out_str);

    for (idx, spelling) in spellings.0.iter().enumerate() {
        let id = RootId::from_index(idx).map_err(roots_err)?;
        mounts.0.push(Mount { spelling: spelling.as_bytes(), root: id });
    }
    let roots = Roots::new(&roots.0).map_err(roots_err)?;

    let clock_spec = match dedup_env.iter().find(|(name, _)| *name == "SOURCE_DATE_EPOCH") {
        Some((_, value)) => ClockSpec::Fixed {
            unix_secs: value.parse::<u64>().map_err(|e| format!("invalid SOURCE_DATE_EPOCH {value:?}: {e}"))?,
        },
        None => return Err("missing SOURCE_DATE_EPOCH in direct build-script environment".to_owned()),
    };

    let spec = HermeticSpec::new(HermeticOpts {
        program: Program::Stored { name: bin_str, digest: bin_digest, path: bin_str },
        args: &[],
        env: &dedup_env,
        roots,
        mounts: &mounts.0,
        cwd: manifest_str,
        helpers: &helper_refs,
        helper_folders: &[],
        channels: &[],
        clock: clock_spec,
        seed: 0,
        budget: Budget { cpu: deadline_dur.saturating_mul(16), memory: 16 << 30, steps: None },
        deadline,
        streams: HermeticStreams {
            stdout: Capture::Keep { most: 16 << 20 },
            stderr: Capture::Keep { most: 4 << 20 },
        },
        level: Level::Inputs,
        report: ReportSpec::WholeRoots,
    })
    .map_err(|e| format!("hermetic spec refused: {:?}", e.fault))?;

    let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock });
    let out_cap = crate::record::subdir_for_abs(fs_root, out_str)
        .map_err(|why| why.to_string())?;
    let files = crate::native_script::OutDir { root: output_id, folder: out_str, dir: out_cap, package_root: None, alloc };
    let ran = hermetic.run(&cx, &spec, &files, alloc);
    let held = guard(ran.map_err(|e| format!("hermetic run failed: {:?}", e.fault))?, alloc);
    let ran = &held.0;

    match fs::remove_dir_all(&blaze_tmp) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("removing {}: {e}", blaze_tmp.display())),
    }
    let stdout = core::str::from_utf8(&ran.stdout).map_err(|e| format!("invalid build-script stdout: {e}"))?.to_owned();
    let stderr = String::from_utf8_lossy(&ran.stderr).into_owned();
    let exit_code = match ran.exit {
        Exit::Exited(code) => code,
        Exit::Signaled(sig) => sig.checked_neg().ok_or_else(|| format!("invalid signal {sig}"))?,
    };
    let tmp_prefix = format!("{}/", crate::native_script::BLAZE_TMP_DIR);
    let mut output_files = GuardedVec::new();
    output_files.extend_from_iter(ran.outputs.entries()
        .filter(|o| !o.path.as_str().starts_with(tmp_prefix.as_str()))
        .map(|o| (o.path.as_str().to_owned(), o.digest, o.len)));

    #[cfg(all(test, unix))]
    let (cfgs, rustc_envs) = {
        let mut cfgs = Vec::new();
        let mut rustc_envs = Vec::new();
        for line in stdout.lines() {
            let rest = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:"));
            let Some(directive) = rest else { continue };
            if let Some(v) = directive.strip_prefix("rustc-cfg=") {
                cfgs.push(v.to_owned());
            } else if let Some((k, val)) = directive.strip_prefix("rustc-env=").and_then(|v| v.split_once('=')) {
                rustc_envs.push((k.to_owned(), val.to_owned()));
            }
        }
        (cfgs, rustc_envs)
    };

    Ok(NativeScriptOutput {
        exit_code,
        #[cfg(all(test, unix))]
        cfgs,
        #[cfg(all(test, unix))]
        rustc_envs,
        output_files,
        stdout,
        stderr,
    })
}

/// Quotes `text` as a single-quoted POSIX shell literal (every character literal; `'` becomes `'\''`).
fn sh_single_quote(text: &str) -> Result<String, String> {
    let len = text.matches('\'').count().checked_mul(3)
        .and_then(|extra| text.len().checked_add(extra))
        .and_then(|quoted| quoted.checked_add(2))
        .ok_or_else(|| "quoted shell literal length overflow".to_owned())?;
    let mut out = String::new();
    out.try_reserve_exact(len).map_err(|e| format!("quoted shell literal: {e}"))?;
    out.push('\'');
    for ch in text.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
    Ok(out)
}

/// The same cfg + nightly_cfg + panic records used by toolchain/cut.rs. Keep
/// only the small per-target projections, shared by shell and in-process probes.
struct PrintTarget {
    cfg: Vec<String>,
    file_names: std::collections::BTreeMap<String, String>,
}

type PrintTargets = std::collections::BTreeMap<String, PrintTarget>;

fn print_targets(alloc: Alloc<'_>) -> Result<&'static PrintTargets, String> {
    static TARGETS: std::sync::OnceLock<Result<PrintTargets, String>> = std::sync::OnceLock::new();
    TARGETS.get_or_init(|| {
        let mut targets = PrintTargets::new();
        for (path, bytes) in [
            (blaze_pins::ANSWERS_PATH, key::RUSTC_ANSWERS.as_bytes()),
            ("tools/pins/answers/own_targets.json", key::OWN_TARGET_ANSWERS.as_bytes()),
        ] {
            let data = bstd::json::read_in(bytes, bstd::json::Limits::SHIPPED, alloc)
                .map_err(|e| format!("{path}: {e}"))?;
            let rows = data.get("targets").and_then(|v| v.as_map())
                .ok_or_else(|| format!("{path}: missing targets"))?;
            for (triple, row) in rows.iter() {
                let invalid = |field: &str| format!("{path}: invalid {triple}.{field}");
                let panic = row.get("panic").and_then(|v| v.as_str()).ok_or_else(|| invalid("panic"))?;
                let mut cfg = vec![format!("panic=\"{panic}\"")];
                for field in ["cfg", "nightly_cfg"] {
                    let lines = row.get(field).and_then(|v| v.as_list()).ok_or_else(|| invalid(field))?;
                    for line in lines {
                        cfg.push(line.as_str().ok_or_else(|| invalid(field))?.to_owned());
                    }
                }
                cfg.sort_unstable();
                cfg.dedup();
                let mut file_names = std::collections::BTreeMap::new();
                let names = row.get("file_names").and_then(|v| v.as_map()).ok_or_else(|| invalid("file_names"))?;
                for (kind, value) in names.iter() {
                    if !value.is_null() {
                        let name = value.as_str().filter(|s| s.contains("___")).ok_or_else(|| invalid(kind))?;
                        file_names.insert(kind.to_owned(), name.to_owned());
                    }
                }
                if targets.insert(triple.to_owned(), PrintTarget { cfg, file_names }).is_some() {
                    return Err(invalid("duplicate target"));
                }
            }
        }
        Ok(targets)
    }).as_ref().map_err(Clone::clone)
}

/// Cargo's cfg belongs to the served unit only. Validate fixed identity
/// fields, and replace whole multi-valued sets (especially target_feature)
/// so a disabled feature cannot leak back in from the pinned defaults.
fn pinned_cfg_text(env: &[(&str, &str)], target: &str, alloc: Alloc<'_>) -> Result<String, String> {
    let pins = print_targets(alloc)?.get(target).ok_or_else(|| format!("no pinned cfg for {target}"))?;
    let mut overrides = std::collections::BTreeMap::new();
    for &(key, value) in env {
        let Some(raw) = key.strip_prefix("CARGO_CFG_") else { continue };
        if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Err(format!("invalid cfg name {key:?}"));
        }
        let name = raw.to_ascii_lowercase();
        if matches!(name.as_str(), "target_arch" | "target_os" | "target_env" | "target_abi"
            | "target_pointer_width" | "target_endian" | "target_vendor" | "target_family" | "unix" | "windows")
        {
            let expected = if matches!(name.as_str(), "unix" | "windows") && value.is_empty() {
                name
            } else {
                format!("{name}={value:?}")
            };
            if pins.cfg.binary_search(&expected).is_err() {
                return Err(format!("{key}={value:?} contradicts {target}"));
            }
        } else if overrides.insert(name, value).is_some() {
            return Err(format!("repeated {key}"));
        }
    }
    let mut lines = pins.cfg.clone();
    lines.retain(|line| match line.split_once('=') {
        Some((key, _)) => !overrides.contains_key(key),
        None => true,
    });
    // A comma-separated override repeats its name on every generated line.
    let charge_line = |room: usize, line: &str| {
        room.checked_sub(line.len()).and_then(|left| left.checked_sub(1))
            .ok_or_else(|| "cfg probe exceeds output limit".to_owned())
    };
    let mut room = OutputLimits::DEFAULT.output;
    for line in &lines {
        room = charge_line(room, line)?;
    }
    for (name, values) in overrides {
        if values.is_empty() {
            if name != "target_feature" {
                room = charge_line(room, &name)?;
                lines.push(name);
            }
        } else {
            // Charge each distinct line once, before expanding its name.
            let mut seen = std::collections::BTreeSet::new();
            for value in values.split(',').filter(|value| seen.insert(*value)) {
                room = room.checked_sub(name.len()).and_then(|left| left.checked_sub(2))
                    .filter(|left| *left >= value.len()).ok_or_else(|| "cfg probe exceeds output limit".to_owned())?;
                let quoted = format!("{value:?}");
                room = room.checked_sub(quoted.len()).ok_or_else(|| "cfg probe exceeds output limit".to_owned())?;
                lines.push(format!("{name}={quoted}"));
            }
        }
    }
    lines.sort_unstable();
    lines.dedup();
    Ok(format!("{}\n", lines.join("\n")))
}

fn validate_triples(host: &str, target: &str, env: &[(&str, &str)]) -> Result<(), String> {
    for &(name, value) in env {
        if (name == "HOST" && value != host) || (name == "TARGET" && value != target) {
            return Err(format!("{name}={value:?} disagrees with host {host} / target {target}"));
        }
    }
    Ok(())
}

/// Deterministic sorted list of targets for `rustc --print=target-list` from `blaze_pins::ARCHIVES`.
fn pinned_target_list_text(host: &str, target: &str, alloc: Alloc<'_>) -> Result<String, String> {
    let mut targets = GuardedVec::new_in(alloc);
    targets.extend_from_iter(print_targets(alloc)?.keys().map(String::as_str));
    for row in blaze_pins::ARCHIVES {
        if !row.host.is_empty() {
            targets.push(row.host);
        }
        if !row.target.is_empty() {
            targets.push(row.target);
        }
    }
    if !host.is_empty() {
        targets.push(host);
    }
    if !target.is_empty() {
        targets.push(target);
    }
    targets.sort_unstable();
    targets.dedup();
    let mut out = String::new();
    for triple in targets {
        out.push_str(triple);
        out.push('\n');
    }
    Ok(out)
}

/// Answers a `rustc --print=<what>` request deterministically from blaze's pinned toolchain
/// facts and the script's `CARGO_CFG_*` environment (Rule 1 + Rule 30: one canonical home
/// shared by `comptime_script.rs`, `script_sandbox.rs`, and `PINNED_RUSTC_SH_BODY`).
///
/// Supported print kinds:
/// - `cfg`
/// - `target-list`
/// - `file-names` (respecting `--crate-name` and `--crate-type` on `args`)
/// - `sysroot`
/// - `target-libdir`
/// - `crate-name`
///
/// Returns `Err(what)` for any print request blaze does not answer (Rule 3: never guess).
pub(crate) fn answer_rustc_print<'e>(
    what: &str,
    req_target: Option<&str>,
    host: &str,
    default_target: &str,
    env: &[(&'e str, &'e str)],
    args: &[&str],
) -> Result<String, String> {
    // rustc defaults to its host, even when Cargo is cross-compiling.
    validate_triples(host, default_target, env)?;
    let mut target_arg = None;
    if args.iter().filter(|arg| **arg == "--print" || arg.starts_with("--print=")).count() > 1 {
        return Err("multiple --print requests".to_owned());
    }
    if what == "cfg" && args.iter().any(|a| {
        a.starts_with("-C") || a.starts_with("-Z") || a.starts_with("--codegen")
            || matches!(*a, "--test" | "--cfg") || a.starts_with("--cfg=")
            || a.strip_prefix('-').map_or(false, |flags| {
                flags.bytes().take_while(|b| matches!(*b, b'V' | b'v' | b'O' | b'g')).any(|b| b == b'O')
            })
    }) {
        return Err("unsupported cfg-changing rustc flags".to_owned());
    }

    // Extract `--crate-name` and `--crate-type` flags (matching `PINNED_RUSTC_SH_BODY`).
    let mut crate_name: Option<&str> = None;
    let alloc = Alloc::global();
    let mut crate_types = GuardedVec::new_in(alloc);
    let mut args = args.iter().copied();
    while let Some(arg) = args.next() {
        let (flag, value) = match arg.split_once('=') {
            Some(pair) => pair,
            None if matches!(arg, "--crate-name" | "--crate-type" | "--target") => {
                let value = args.next().ok_or_else(|| format!("missing value for {arg}"))?;
                (arg, value)
            }
            None => continue,
        };
        match flag {
            "--target" => {
                if target_arg.replace(value).is_some() {
                    return Err("repeated --target".to_owned());
                }
            }
            "--crate-name" => {
                if value.is_empty() || !value.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') || crate_name.replace(value).is_some() {
                    return Err(format!("invalid or repeated --crate-name {value:?}"));
                }
            }
            "--crate-type" => {
                for kind in value.split(',') {
                    if !matches!(kind, "bin" | "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro") {
                        return Err(format!("invalid --crate-type {kind:?}"));
                    }
                    crate_types.push(kind);
                }
            }
            _ => {}
        }
    }
    if let (Some(classified), Some(raw)) = (req_target, target_arg) {
        if classified != raw {
            return Err(format!("classified target {classified} differs from --target {raw}"));
        }
    }
    let eff_target = req_target.or(target_arg).unwrap_or(host);
    if eff_target.is_empty() || eff_target.starts_with('-') {
        return Err(format!("invalid rustc target {eff_target:?}"));
    }
    let cn = crate_name.filter(|s| !s.is_empty()).unwrap_or("rust_out");

    match what {
        "cfg" => pinned_cfg_text(if eff_target == default_target { env } else { &[] }, eff_target, alloc),
        "target-list" => pinned_target_list_text(host, default_target, alloc),
        "target-features" => {
            if !print_targets(alloc)?.contains_key(eff_target) {
                return Err(format!("no pinned target features for {eff_target}"));
            }
            let features = with alloc = alloc { probe::target_features(eff_target) };
            features.map(|text| text.as_str().to_owned())
                .ok_or_else(|| format!("unsupported target for --print=target-features: {eff_target}"))
        }
        "crate-name" => Ok(format!("{cn}\n")),
        "sysroot" => Ok("/blaze-pinned-sysroot\n".to_owned()),
        "target-libdir" => {
            if !print_targets(alloc)?.contains_key(eff_target) {
                return Err(format!("no pinned target libdir for {eff_target}"));
            }
            Ok(format!("/blaze-pinned-sysroot/lib/rustlib/{eff_target}/lib\n"))
        }
        "file-names" => {
            let pins = print_targets(alloc)?.get(eff_target)
                .ok_or_else(|| format!("no pinned file names for {eff_target}"))?;
            if crate_types.is_empty() {
                crate_types.push("bin");
            }
            let mut out = String::new();
            for ct in crate_types {
                let name = pins.file_names.get(ct)
                    .ok_or_else(|| format!("unsupported crate type {ct} for {eff_target}"))?;
                let (prefix, suffix) = name.split_once("___").ok_or_else(|| format!("invalid name {name}"))?;
                let len = out.len().checked_add(prefix.len())
                    .and_then(|n| n.checked_add(cn.len()))
                    .and_then(|n| n.checked_add(suffix.len()))
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(|| "file-names probe length overflow".to_owned())?;
                if len > OutputLimits::DEFAULT.output {
                    return Err("file-names probe exceeds output limit".to_owned());
                }
                out.push_str(prefix);
                out.push_str(cn);
                out.push_str(suffix);
                out.push('\n');
            }
            Ok(out)
        }
        _ => Err(format!("unknown print request: `{what}`")),
    }
}

/// Pure-POSIX-builtin body of `pinned-rustc-<sha256>.sh` (spawns zero external utilities).
const PINNED_RUSTC_SH_BODY: &str = r#"
want_version=0
want_verbose=0
print_kind=""
req_target=""
cfg_changed=0
fail() { printf 'error: %s\n' "$1" >&2; exit 1; }
crate_name=""
crate_types=""
edition=""
emits=""
out_file=""
out_dir=""
has_stdin=0
input_file=""
unsupported_compile=0

while [ "$#" -gt 0 ]; do
    arg="$1"
    shift
    case "$arg" in
        --version|-V)
            want_version=1
            ;;
        --verbose|-v)
            want_verbose=1
            ;;
        -[VvOg]*)
            rest="${arg#-}"
            while [ -n "$rest" ]; do
                ch="${rest%"${rest#?}"}"
                rest="${rest#?}"
                case "$ch" in
                    V) want_version=1 ;;
                    v) want_verbose=1 ;;
                    O) cfg_changed=1 ;;
                    g) ;;
                    *) fail "unsupported rustc flag $arg" ;;
                esac
            done
            ;;
        --print=*|--print)
            [ -z "$print_kind" ] || fail "multiple --print requests"
            if [ "$arg" = --print ]; then
                [ "$#" -gt 0 ] || fail "missing --print value"
                print_kind="$1"
                shift
            else
                print_kind="${arg#--print=}"
            fi
            [ -n "$print_kind" ] || fail "empty --print value"
            ;;
        --target=*|--target)
            [ -z "$req_target" ] || fail "repeated --target"
            if [ "$arg" = --target ]; then
                [ "$#" -gt 0 ] || fail "missing --target value"
                req_target="$1"
                shift
            else
                req_target="${arg#--target=}"
            fi
            case "$req_target" in ""|-*) fail "invalid --target value" ;; esac
            ;;
        --crate-name=*|--crate-name)
            [ -z "$crate_name" ] || fail "repeated --crate-name"
            if [ "$arg" = --crate-name ]; then
                [ "$#" -gt 0 ] || fail "missing --crate-name value"
                crate_name="$1"
                shift
            else
                crate_name="${arg#--crate-name=}"
            fi
            case "$crate_name" in ""|*[!a-zA-Z0-9_]*) fail "invalid crate name" ;; esac
            ;;
        --crate-type=*|--crate-type)
            if [ "$arg" = --crate-type ]; then
                [ "$#" -gt 0 ] || fail "missing --crate-type value"
                val="$1"
                shift
            else
                val="${arg#--crate-type=}"
            fi
            case "$val" in ""|,*|*,|*,,*|*[!a-z,-]*) fail "invalid --crate-type" ;; esac
            old_ifs="$IFS"
            IFS=,
            for kind in $val; do
                case "$kind" in
                    bin|lib|rlib|dylib|cdylib|staticlib|proc-macro) ;;
                    *) fail "invalid --crate-type" ;;
                esac
            done
            IFS="$old_ifs"
            if [ -n "$crate_types" ]; then
                crate_types="${crate_types},${val}"
            else
                crate_types="$val"
            fi
            ;;
        --edition=*|--edition)
            [ -z "$edition" ] || fail "repeated --edition"
            if [ "$arg" = --edition ]; then
                [ "$#" -gt 0 ] || fail "missing --edition value"
                edition="$1"
                shift
            else
                edition="${arg#--edition=}"
            fi
            [ -n "$edition" ] || fail "empty --edition value"
            ;;
        --emit=*)
            val="${arg#--emit=}"
            [ -n "$val" ] || fail "empty --emit"
            if [ -n "$emits" ]; then
                emits="${emits},${val}"
            else
                emits="$val"
            fi
            ;;
        --emit)
            [ "$#" -gt 0 ] && [ -n "$1" ] || fail "missing --emit value"
            val="$1"
            shift
            if [ -n "$emits" ]; then
                emits="${emits},${val}"
            else
                emits="$val"
            fi
            ;;
        --out-dir=*|--out-dir)
            [ -z "$out_dir" ] || fail "repeated --out-dir"
            if [ "$arg" = --out-dir ]; then
                [ "$#" -gt 0 ] || fail "missing --out-dir value"
                out_dir="$1"
                shift
            else
                out_dir="${arg#--out-dir=}"
            fi
            [ -n "$out_dir" ] || fail "empty --out-dir value"
            ;;
        -o*)
            [ -z "$out_file" ] || fail "repeated -o"
            if [ "$arg" = -o ]; then
                [ "$#" -gt 0 ] || fail "missing -o value"
                out_file="$1"
                shift
            else
                out_file="${arg#-o}"
            fi
            [ -n "$out_file" ] || fail "empty -o value"
            ;;
        --cfg|--codegen|-C|-Z)
            [ "$#" -gt 0 ] || fail "missing $arg value"
            cfg_changed=1
            shift
            ;;
        --cfg=*|--codegen=*|-C*|-Z*|--test)
            cfg_changed=1
            ;;
        --check-cfg|--cap-lints|--allow|--warn|--deny|--forbid|--extern|--sysroot|--error-format|--json|--color|--diagnostic-width|--remap-path-prefix|--explain|-A|-W|-D|-F|-L|-l)
            unsupported_compile=1
            if [ "$#" -gt 0 ]; then
                shift
            fi
            ;;
        --*=*|-A*|-W*|-D*|-F*|-L*|-l*|-g)
            unsupported_compile=1
            ;;
        -)
            [ "$has_stdin" -eq 0 ] || fail "multiple stdin inputs"
            has_stdin=1
            ;;
        -*)
            fail "unknown rustc option $arg"
            ;;
        *)
            input_file="$arg"
            ;;
    esac
done

if [ -n "$print_kind" ]; then
    eff_target="${req_target:-$BLAZE_DEFAULT_TARGET}"
    case "$print_kind" in
        cfg|target-features)
            if [ "$print_kind" = cfg ] && [ "$cfg_changed" -eq 1 ]; then
                fail "unsupported cfg-changing rustc flags"
            fi
            pinned_answer "$print_kind" "$eff_target"
            exit 0
            ;;
        target-list)
            printf '%s' "$BLAZE_TARGET_LIST"
            exit 0
            ;;
        crate-name)
            printf '%s\n' "${crate_name:-rust_out}"
            exit 0
            ;;
        sysroot)
            printf '/blaze-pinned-sysroot\n'
            exit 0
            ;;
        target-libdir)
            pinned_answer cfg "$eff_target" >/dev/null
            printf '/blaze-pinned-sysroot/lib/rustlib/%s/lib\n' "$eff_target"
            exit 0
            ;;
        file-names)
            cn="${crate_name:-rust_out}"
            rem="${crate_types:-bin}"
            while [ -n "$rem" ]; do
                case "$rem" in
                    *,*)
                        ct="${rem%%,*}"
                        rem="${rem#*,}"
                        ;;
                    *)
                        ct="$rem"
                        rem=""
                        ;;
                esac
                pinned_answer "file-$ct" "$eff_target" "$cn"
            done
            exit 0
            ;;
        *)
            printf 'error: unknown print request: `%s`\n' "$print_kind" >&2
            exit 1
            ;;
    esac
fi

if [ "$want_version" -eq 1 ]; then
    if [ "$want_verbose" -eq 1 ]; then
        printf '%s' "$BLAZE_VERSION_VERBOSE"
    else
        printf '%s' "$BLAZE_VERSION_SHORT"
    fi
    exit 0
fi

if [ -n "$edition" ]; then
    case "$edition" in
        2015|2018|2021|2024) ;;
        *)
            printf 'error: argument for `--edition` must be one of: 2015|2018|2021|2024. (instead was `%s`)\n' "$edition" >&2
            exit 1
            ;;
    esac
fi

# This standalone shim has no compiler. Only answer the empty library
# metadata probe. A nonempty program or codegen request needs the real
# probe checker and must never produce a successful dummy object.
[ "$unsupported_compile" -eq 0 ] && [ "$cfg_changed" -eq 0 ] || fail "unsupported compile flags"
[ "$has_stdin" -eq 1 ] && [ -z "$input_file" ] || fail "expected a stdin probe"
case "$crate_types" in lib|rlib) ;; *) fail "expected a library probe" ;; esac
[ "$emits" = metadata ] || fail "only metadata probes are supported"
case "$crate_name" in ""|[0-9]*|*[!a-zA-Z0-9_]*) fail "invalid crate name" ;; esac
pinned_answer cfg "${req_target:-$BLAZE_DEFAULT_TARGET}" >/dev/null
while IFS= read -r _line || [ -n "$_line" ]; do
    case "$_line" in
        ""|'#![no_std]') ;;
        '#![feature(backtrace)]') fail "feature has been removed" ;;
        *) fail "unsupported compiler probe source" ;;
    esac
done
# A probe's existence marker is never a linkable artifact.
if [ -n "$out_file" ]; then
    [ "$out_file" != "-" ] || fail "cannot emit metadata to stdout"
    : > "$out_file"
elif [ -n "$out_dir" ]; then
    : > "${out_dir}/lib${crate_name}.rmeta"
fi
exit 0
"#;

/// Why staging the hermetic `pinned-rustc-<sha256>.sh` shim failed.
pub(crate) enum PinnedRustcStageError {
    /// The staging directory is writable by group or others (Rule 9 / Trust).
    OpenStore { dir: PathBuf, mode: u32 },
    /// An I/O error staging or canonicalizing the shim.
    Io { path: PathBuf, why: String },
}

/// Monotonic sequence for atomic temporary files when staging `pinned-rustc-<sha256>.sh`.
static SHIM_STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Stages a deterministic, zero-rustc hermetic `pinned-rustc-<sha256>.sh` shim under `dir`
/// (mode `0o755`, content-addressed by the pinned toolchain answers) so confined native build
/// scripts can invoke `$RUSTC` without ever touching host `rustc` (Rule 1 + Rule 9).
pub(crate) fn stage_pinned_rustc_shim_in<'e>(
    dir: &Path,
    host: &str,
    target: &str,
    env: impl IntoIterator<Item = (&'e str, &'e str)>,
) -> Result<PathBuf, PinnedRustcStageError> {
    let io = |path: &Path, error: std::io::Error| PinnedRustcStageError::Io {
        path: path.to_owned(),
        why: error.to_string(),
    };
    let shim_text = render_pinned_rustc_shim_from(host, target, env)
        .map_err(|why| PinnedRustcStageError::Io { path: dir.to_owned(), why })?;
    let shim_bytes = shim_text.as_bytes();
    let hash = sha256_hex(shim_bytes);

    fs::create_dir_all(dir).map_err(|e| io(dir, e))?;
    let dir_meta = fs::symlink_metadata(dir).map_err(|e| io(dir, e))?;
    if !dir_meta.is_dir() {
        return Err(PinnedRustcStageError::Io { path: dir.to_owned(), why: "expected a real directory".to_owned() });
    }
    #[cfg(unix)]
    if dir_meta.mode() & 0o022 != 0 {
        return Err(PinnedRustcStageError::OpenStore {
            dir: dir.to_owned(),
            mode: dir_meta.mode() & 0o7777,
        });
    }
    #[cfg(unix)]
    let dir_owner = dir_meta.uid();
    #[cfg(not(unix))]
    let dir_owner = 0;
    let dest = fs::canonicalize(dir).map_err(|e| io(dir, e))?.join(format!("pinned-rustc-{hash}.sh"));

    stage_executable(&dest, shim_bytes, dir_owner).map_err(|e| io(&dest, e))?;
    Ok(dest)
}

/// A cache hit is a regular, private executable with the exact expected
/// contents. Publish completed bytes atomically, never truncate a live file.
fn stage_executable(dest: &Path, bytes: &[u8], owner: u32) -> std::io::Result<bool> {
    let trusted = |meta: &fs::Metadata| {
        #[cfg(unix)]
        let executable = meta.uid() == owner && meta.mode() & 0o7777 == 0o755;
        #[cfg(not(unix))]
        let executable = { let _ = owner; true };
        meta.is_file() && executable && u64::try_from(bytes.len()) == Ok(meta.len())
    };
    match fs::symlink_metadata(dest) {
        Ok(entry) if trusted(&entry) => {
            let (file, meta) = crate::include_reads::open_artifact(dest)?;
            if trusted(&meta) && crate::include_reads::read_bytes(file, &meta)?.as_slice() == bytes {
                return Ok(false);
            }
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o700);
    // PID reuse after a crash can leave an earlier writer's temporary file.
    let mut attempts = 0;
    let (tmp, mut file) = loop {
        attempts += 1;
        let seq = SHIM_STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = dest.with_file_name(format!(".stage-{}-{seq}.tmp", std::process::id()));
        match opts.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && attempts < TEMP_NAME_ATTEMPTS => {}
            Err(e) => return Err(e),
        }
    };
    let staged = (|| -> std::io::Result<()> {
        file.write_all(bytes)?;
        #[cfg(unix)]
        file.set_permissions(fs::Permissions::from_mode(0o755))?;
        drop(file);
        fs::rename(&tmp, dest)
    })();
    if let Err(error) = staged {
        if let Err(cleanup) = fs::remove_file(&tmp) {
            return Err(std::io::Error::new(error.kind(), format!("{error}; removing {}: {cleanup}", tmp.display())));
        }
        return Err(error);
    }
    Ok(true)
}

/// Appends the executable helper paths (and, on macOS, `/private/var/select` read folder)
/// required by OS confinement (Seatbelt / Landlock) to run a `#!/bin/sh` script such as
/// `pinned-rustc-<sha256>.sh`.
pub(crate) fn append_posix_sh_confinement(helpers: &mut GuardedVec<'_, String>, read_dirs: &mut GuardedVec<'_, String>) {
    let push_unique = |list: &mut GuardedVec<'_, String>, path: &str| {
        if !list.iter().any(|existing| existing == path) {
            list.push(path.to_owned());
        }
    };
    if Path::new("/bin/sh").exists() {
        push_unique(helpers, "/bin/sh");
        match fs::canonicalize("/bin/sh") {
            Ok(path) => {
                if let Some(s) = path.to_str() {
                    push_unique(helpers, s);
                }
            }
            Err(e) => eprintln!("cannot resolve /bin/sh for build-script confinement: {e}"),
        }
    }
    #[cfg(target_os = "macos")]
    {
        // macOS `/bin/sh` reads `/private/var/select/sh` and execs the selected shell
        // (`/bin/bash`, `/bin/dash`, or `/bin/zsh`) — matching `blaze-std` `process_tests.rs`.
        for shell in ["/bin/bash", "/bin/dash", "/bin/zsh"] {
            if Path::new(shell).exists() {
                push_unique(helpers, shell);
            }
        }
        match fs::canonicalize("/private/var/select/sh") {
            Ok(path) => {
                if let Some(s) = path.to_str().filter(|_| path.is_file()) {
                    push_unique(helpers, s);
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => eprintln!("cannot resolve /private/var/select/sh for build-script confinement: {e}"),
        }
        if Path::new("/private/var/select").is_dir() {
            push_unique(read_dirs, "/private/var/select");
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        let _ = read_dirs;
    }
}

/// Renders the deterministic, zero-rustc POSIX `/bin/sh` shim answering `$RUSTC` probes from
/// blaze's pinned toolchain facts (`blaze_build_script::probe`, `blaze_pins`, and `env`).
fn render_pinned_rustc_shim_from<'e>(
    host: &str,
    target: &str,
    env: impl IntoIterator<Item = (&'e str, &'e str)>,
) -> Result<String, String> {
    let alloc = Alloc::global();
    let mut env_pairs = GuardedVec::new_in(alloc);
    env_pairs.extend_from_iter(env);
    validate_triples(host, target, &env_pairs)?;
    // Standalone callers can stage without a compiler identity. Refuse an
    // actual probe in that case, never infer the machine's architecture.
    if host.is_empty() {
        return Ok("#!/bin/sh\nprintf 'missing rustc HOST\\n' >&2\nexit 1\n".to_owned());
    }
    let mut out = String::from("#!/bin/sh\nset -eu\nset -f\n");
    for (name, value) in [
        ("BLAZE_VERSION_SHORT", probe::version(false, host, alloc).as_str().to_owned()),
        ("BLAZE_VERSION_VERBOSE", probe::version(true, host, alloc).as_str().to_owned()),
        ("BLAZE_TARGET_LIST", pinned_target_list_text(host, target, alloc)?),
        ("BLAZE_DEFAULT_TARGET", host.to_owned()),
    ] {
        out.push_str(&format!("{name}={}\n", sh_single_quote(&value)?));
    }
    out.push_str("pinned_answer() {\n    case \"$1:$2\" in\n");
    for (triple, pins) in print_targets(alloc)? {
        let triple = triple.as_str();
        let cfg = answer_rustc_print("cfg", Some(triple), host, target, &env_pairs, &[])?;
        out.push_str(&format!("        {}) printf '%s' {} ;;\n",
            sh_single_quote(&format!("cfg:{triple}"))?, sh_single_quote(&cfg)?));
        if probe::target_features_list(triple).is_some() {
            let features = answer_rustc_print("target-features", Some(triple), host, target, &env_pairs, &[])?;
            out.push_str(&format!("        {}) printf '%s' {} ;;\n",
                sh_single_quote(&format!("target-features:{triple}"))?, sh_single_quote(&features)?));
        }
        for (kind, name) in &pins.file_names {
            let (prefix, suffix) = name.split_once("___").ok_or_else(|| format!("invalid name {name}"))?;
            out.push_str(&format!("        {}) printf '%s%s%s\\n' {} \"$3\" {} ;;\n",
                sh_single_quote(&format!("file-{kind}:{triple}"))?, sh_single_quote(prefix)?, sh_single_quote(suffix)?));
        }
    }
    out.push_str("        *) fail \"no pinned $1 for $2\" ;;\n    esac\n}\n");
    out.push_str(PINNED_RUSTC_SH_BODY);
    Ok(out)
}

/// Removes a temporary direct-run work directory when the run finishes.
struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.0) {
            if error.kind() != std::io::ErrorKind::NotFound {
                if let Err(report) = writeln!(std::io::stderr(), "cannot remove build-script work directory {}: {error}", self.0.display()) {
                    bstd::error::ignored(report, crate::native_unit::UnitIgnore::WorkCleanup);
                }
            }
        }
    }
}

/// The sandbox's deferred requests and the `OUT_DIR` states they saw, into `outputs`, after
/// its files (blaze-build-script outputs.rs, THE C INPUTS): a state's file whose bytes are the
/// record's own file of that name is [`Snap::Final`], any other held once by digest.
pub(crate) fn c_inputs<'a>(sandbox: &ScriptSandbox, outputs: &mut Outputs<'a>, alloc: Alloc<'a>) {
    use blaze_build_script::guarded::{GuardedString, GuardedVec};
    use blaze_build_script::outputs::{CRequest, CState, CTree, Snap, snap_digest};
    for (argv, state) in &sandbox.c_requests {
        outputs.c_requests.push(CRequest { argv: GuardedString::from_str_in(argv, alloc), state: *state });
    }
    // Each process tree's folder and environment, by ascending request (outputs.rs `CTree`).
    for (request, cwd, env) in &sandbox.c_trees {
        let mut owned = GuardedVec::with_capacity_in(env.len(), alloc);
        for (name, value) in env {
            owned.push((GuardedString::from_str_in(name, alloc), GuardedString::from_str_in(value, alloc)));
        }
        outputs.c_trees.push(CTree { request: *request, cwd: GuardedString::from_str_in(cwd, alloc), env: owned });
    }
    // Each final file's digest, taken once and only for a name a state holds.
    let mut finals: std::collections::BTreeMap<&str, Option<[u8; 32]>> = std::collections::BTreeMap::new();
    for state in sandbox.c_states.0.iter() {
        let mut entries = GuardedVec::with_capacity_in(state.len(), alloc);
        for (name, digest) in state {
            let snap = match digest {
                None => Snap::Folder,
                Some(digest) => {
                    let last = *finals.entry(name.as_str()).or_insert_with(|| outputs.file(name).map(snap_digest));
                    if last == Some(*digest) {
                        Snap::Final
                    } else if let Some(bytes) = sandbox.c_held.get(digest) {
                        outputs.hold_c_bytes(*digest, bytes, alloc);
                        Snap::Held(*digest)
                    } else {
                        Snap::Held(*digest)
                    }
                }
            };
            entries.push((GuardedString::from_str_in(name, alloc), snap));
        }
        outputs.c_states.push(CState { entries });
    }
}

#[cfg(all(test, unix))]
mod pinned_rustc_tests {
    use crate::TestValue as _;
    use std::{
        fs,
        os::unix::fs::{MetadataExt as _, PermissionsExt as _},
        sync::{
            Arc,
            atomic::{AtomicU64, Ordering},
        },
        time::Duration,
    };

    use blaze_build_script::key::{CMode, RunLimits};
    use blaze_ids::ContentId;

    use super::{ScriptRuntime, TempDirGuard, run_native_build_script};
    use crate::{
        script_sandbox::{Script, ScriptRoot, Tree, dep_mount::DepViews},
        spawn_route::SpawnSetting,
    };

    const LIMITS: RunLimits = RunLimits {
        fuel: 500_000,
        memory: 2 << 20,
        out_dir_bytes: 64 << 10,
        out_dir_files: 32,
        line: 4096,
        output: 64 << 10,
    };

    fn fresh_dir(tag: &str) -> TempDirGuard {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("blaze-pinned-rustc-{tag}-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).required("create test dir");
        TempDirGuard(fs::canonicalize(&path).required("resolve test dir"))
    }

    fn test_script(env: Vec<(String, String)>) -> Arc<Script> {
        Arc::new(Script {
            package: "demo 0.1.0".to_owned(),
            tree: Tree::Mem {
                files: Arc::new(vec![("Cargo.toml".to_owned(), b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\n".to_vec())]),
                submodules: Arc::from([]),
                git: None,
            },
            root: ScriptRoot::package(),
            env,
            target: "aarch64-apple-darwin".to_owned(),
            host: "aarch64-apple-darwin".to_owned(),
            c_mode: CMode::Deferred,
            limits: LIMITS,
            table: Arc::new(Vec::new()),
            probes: None,
            c_probes: None,
            spawner: None,
            step: ContentId::default(),
            spawn_setting: Arc::new(SpawnSetting::off()),
            deps: Arc::new(DepViews::none()),
        })
    }

    #[test]
    fn rustc_print_separates_host_served_and_other_triples() {
        let host = "aarch64-apple-darwin";
        let target = "wasm32-wasip1";
        let env = [
            ("HOST", host), ("TARGET", target),
            ("CARGO_CFG_TARGET_ARCH", "wasm32"), ("CARGO_CFG_TARGET_FEATURE", "simd128,bulk-memory"),
        ];
        let cfg = |requested: Option<&str>| super::answer_rustc_print("cfg", requested, host, target, &env, &[]);
        let native = cfg(None).required("native default");
        assert_eq!(native, cfg(Some(host)).required("explicit host"));
        assert!(native.contains("target_arch=\"aarch64\"\n"));
        assert!(!native.contains("simd128"));
        let served = cfg(Some(target)).required("served cfg");
        assert_eq!(served, super::answer_rustc_print("cfg", None, host, target, &env,
            &["--target", target, "--print=cfg"]).required("raw --target"));
        assert!(super::answer_rustc_print("cfg", Some(host), host, target, &env,
            &["--target=wasm32-wasip1"]).is_err());
        for line in ["target_arch=\"wasm32\"", "target_os=\"wasi\"", "target_env=\"p1\"",
            "target_pointer_width=\"32\"", "target_feature=\"simd128\"", "target_feature=\"bulk-memory\""]
        {
            assert!(served.lines().any(|s| s == line), "{line} absent from {served}");
        }
        assert!(!served.contains("crt-static"));
        let other = cfg(Some("x86_64-unknown-linux-gnu")).required("other target");
        assert!(other.contains("target_feature=\"sse2\"\n"));
        assert!(!other.contains("simd128"));
        assert!(cfg(Some("")).is_err());
        assert!(cfg(Some("wasm32-invalid")).is_err());
        assert!(super::answer_rustc_print("cfg", Some(target), host, target,
            &[("CARGO_CFG_TARGET_OS", "macos")], &[]).is_err());
        assert!(super::answer_rustc_print("cfg", Some(target), host, target,
            &env, &["-Ctarget-feature=+atomics"]).is_err());
        assert!(super::answer_rustc_print("cfg", Some(target), host, target,
            &env, &["-gO"]).is_err());
    }

    #[test]
    fn pinned_rustc_shim_runs_under_hermetic_native_build_script() {
        let base = fresh_dir("shim");
        let store = base.0.join("store");
        let manifest = base.0.join("pkg");
        let out_dir = base.0.join("out");
        fs::create_dir_all(&store).required("create store");
        fs::create_dir_all(&manifest).required("create manifest");
        fs::create_dir_all(&out_dir).required("create out_dir");

        let (_world, fs_root) = crate::record::native_fs_root_for_test(&out_dir).required("native fs root");
        let rt = ScriptRuntime::new(&store, blaze_own::Share::share(&fs_root)).required("ScriptRuntime::new");
        let script = test_script(vec![
            ("CARGO_CFG_TARGET_ARCH".to_owned(), "aarch64".to_owned()),
            ("CARGO_CFG_TARGET_OS".to_owned(), "macos".to_owned()),
            ("CARGO_CFG_UNIX".to_owned(), String::new()),
            ("CARGO_MANIFEST_DIR".to_owned(), "/package".to_owned()),
            ("OUT_DIR".to_owned(), "/target/debug/build/demo-0/out".to_owned()),
            ("RUSTC".to_owned(), "rustc".to_owned()),
        ]);

        let shim = rt.stage_pinned_rustc_shim("demo 0.1.0", &script).required("stage pinned-rustc shim");
        let shim_name = shim.file_name().and_then(|n| n.to_str()).required("shim filename");
        assert!(shim_name.starts_with("pinned-rustc-") && shim_name.ends_with(".sh"), "unexpected shim name: {shim_name}");
        assert_eq!(fs::metadata(&shim).required("shim meta").mode() & 0o777, 0o755);
        assert_eq!(
            rt.stage_pinned_rustc_shim("demo 0.1.0", &script).required("second stage hits cache"),
            shim
        );

        let build_script = base.0.join("build-script-probe.sh");
        let probe_body = br#"#!/bin/sh
set -eu
v="$("$RUSTC" --version)"
v_short="$("$RUSTC" -V)"
vv="$("$RUSTC" -vV)"
vv_long="$("$RUSTC" --version --verbose)"
cfg_eq="$("$RUSTC" --print=cfg)"
cfg_sp="$("$RUSTC" --print cfg)"
wasm="$("$RUSTC" --target wasm32-wasip1 --print=cfg)"
[ "$wasm" = "$("$RUSTC" --print cfg --target=wasm32-wasip1)" ] || exit 44
case "$wasm" in
    *'target_arch="wasm32"'*'target_env="p1"'*'target_os="wasi"'*'target_pointer_width="32"'*) ;;
    *) exit 45 ;;
esac
if "$RUSTC" --target unknown-target --print cfg 2>/dev/null; then exit 46; fi
if "$RUSTC" --print cfg --target 2>/dev/null; then exit 47; fi
tlist="$("$RUSTC" --print=target-list)"
fnames="$("$RUSTC" --print=file-names --crate-name demo --crate-type=lib)"
printf '#![no_std]\n' | "$RUSTC" --crate-name probe0 --crate-type=lib --emit=metadata -o "$OUT_DIR/probe.rmeta" -
if printf '#![no_std]\n' | "$RUSTC" --crate-name probe1 --crate-type=lib --emit=metadata --edition=9999 - 2>/dev/null; then
    exit 42
fi
if printf '#![feature(backtrace)]\n' | "$RUSTC" --crate-name probe2 --crate-type=lib --emit=metadata - 2>/dev/null; then
    exit 43
fi
if printf 'invalid source\n' | "$RUSTC" --crate-name bad --crate-type=lib --emit=metadata - 2>/dev/null; then
    exit 48
fi
printf 'cargo::rustc-env=PINNED_V=%s\n' "$v"
printf 'cargo::rustc-env=PINNED_V_SHORT=%s\n' "$v_short"
printf 'cargo::rustc-env=PINNED_FN=%s\n' "$fnames"
case "$vv" in
    *"commit-hash: "*) printf 'cargo::rustc-cfg=has_commit_hash\n' ;;
esac
case "$vv_long" in
    *"LLVM version: "*) printf 'cargo::rustc-cfg=has_llvm_version\n' ;;
esac
case "$cfg_eq" in
    *'target_arch="aarch64"'*) printf 'cargo::rustc-cfg=has_cfg_eq\n' ;;
esac
case "$cfg_sp" in
    *'target_os="macos"'*) printf 'cargo::rustc-cfg=has_cfg_sp\n' ;;
esac
case "$tlist" in
    *'aarch64-apple-darwin'*) printf 'cargo::rustc-cfg=has_target_list\n' ;;
esac
if [ -f "$OUT_DIR/probe.rmeta" ]; then
    printf 'cargo::rustc-cfg=has_probe_out\n'
fi
"#;
        fs::write(&build_script, probe_body).required("write test build script");
        fs::set_permissions(&build_script, fs::Permissions::from_mode(0o755)).required("chmod build script");

        let shim_str = shim.to_string_lossy().into_owned();
        let res = run_native_build_script(
            &fs_root,
            &build_script,
            None,
            &manifest,
            &out_dir,
            &[],
            &[("RUSTC", shim_str.as_str())],
            Duration::from_secs(15),
        )
        .required("pinned-rustc.sh must run cleanly inside run_native_build_script");

        assert_eq!(res.exit_code, 0, "stderr: {}\nstdout: {}", res.stderr, res.stdout);
        assert!(
            res.rustc_envs.iter().any(|(k, v)| k == "PINNED_V" && v == blaze_pins::RUSTC_V),
            "expected PINNED_V={}, got {:?}",
            blaze_pins::RUSTC_V,
            res.rustc_envs
        );
        assert!(
            res.rustc_envs.iter().any(|(k, v)| k == "PINNED_V_SHORT" && v == blaze_pins::RUSTC_V),
            "expected PINNED_V_SHORT={}, got {:?}",
            blaze_pins::RUSTC_V,
            res.rustc_envs
        );
        assert!(
            res.rustc_envs.iter().any(|(k, v)| k == "PINNED_FN" && v == "libdemo.rlib"),
            "expected PINNED_FN=libdemo.rlib, got {:?}",
            res.rustc_envs
        );
        for expected_cfg in ["has_commit_hash", "has_llvm_version", "has_cfg_eq", "has_cfg_sp", "has_target_list", "has_probe_out"] {
            assert!(
                res.cfgs.iter().any(|c| c == expected_cfg),
                "missing cfg `{expected_cfg}` in {:?}",
                res.cfgs
            );
        }

        // Also verify `ScriptRuntime::fresh` injects `RUSTC` even when `script.env` omits it.
        let loaded = rt.load("demo 0.1.0", probe_body).required("load script");
        let script_no_rustc = test_script(vec![
            ("CARGO_CFG_TARGET_ARCH".to_owned(), "aarch64".to_owned()),
            ("CARGO_CFG_TARGET_OS".to_owned(), "macos".to_owned()),
            ("CARGO_MANIFEST_DIR".to_owned(), "/package".to_owned()),
            ("OUT_DIR".to_owned(), "/target/debug/build/demo-0/out".to_owned()),
        ]);
        let alloc = blaze_own::testing::heap().alloc();
        let env = blaze_build_script::Env { vars: blaze_build_script::guarded::GuardedVec::new_in(alloc) };
        let base = rt.base(&loaded, &script_no_rustc, &env, alloc);
        let other = ScriptRuntime::new(&manifest, blaze_own::Share::share(&fs_root)).required("other store");
        assert_ne!(base, other.base(&loaded, &script_no_rustc, &env, alloc));
        let alias = super::LoadedScript { program: manifest.join("other"), sha256: loaded.sha256, compiled: false };
        assert_ne!(base, rt.base(&alias, &script_no_rustc, &env, alloc));
        let mut changed = Script::clone(&script_no_rustc);
        changed.target = "wasm32-wasip1".to_owned();
        assert_ne!(base, rt.base(&loaded, &changed, &env, alloc));
        changed.target = script_no_rustc.target.clone();
        changed.env.push(("CARGO_CFG_TARGET_FEATURE".to_owned(), "neon".to_owned()));
        assert_ne!(base, rt.base(&loaded, &changed, &env, alloc));
        changed.tree = Tree::Mem {
            files: Arc::new(vec![("../escaped".to_owned(), vec![0])]), submodules: Arc::from([]), git: None,
        };
        assert!(matches!(rt.fresh(&loaded, Arc::new(changed), base, alloc),
            Err(super::ScriptError { why: super::ScriptWhy::Refused(super::Refusal::Path(_)), .. })));
        let occupied = store.join("build-script/work").join(format!("direct-{}", blaze_hex::Hex(&base.0)));
        fs::create_dir(&occupied).required("simulate interrupted run");
        assert!(matches!(rt.fresh(&loaded, Arc::clone(&script_no_rustc), base, alloc),
            Err(super::ScriptError { why: super::ScriptWhy::Load(_), .. })));
        fs::remove_dir(&occupied).required("a failed claim leaves the previous directory intact");
        let ran = rt
            .fresh(&loaded, script_no_rustc, base, alloc)
            .required("ScriptRuntime::fresh must inject pinned RUSTC shim even when omitted");
        assert!(
            ran.outputs.env.iter().any(|(k, v)| k.as_str() == "PINNED_V" && v.as_str() == blaze_pins::RUSTC_V),
            "expected PINNED_V={} from ScriptRuntime::fresh, got {:?}",
            blaze_pins::RUSTC_V,
            ran.outputs.env
        );
    }

    #[test]
    fn pinned_rustc_shim_runs_under_native_script_run_script() {
        use blaze_build_script::{
            Env,
            toolchain::{CInputs, Shelf},
        };
        use blaze_build_script::guarded::GuardedString as OwnString;
        use blaze_build_script::guarded::GuardedVec as OwnVec;

        use crate::native_script::{NativeScript, run_script};

        let base = fresh_dir("native-script-rustc");
        let store_bs = base.0.join("store/build-script");
        let files_dir = store_bs.join("files");
        let pkg_dir = base.0.join("pkg");
        let out_dir = base.0.join("out");
        let shelf_dir = base.0.join("shelf");
        let sdk_dir = base.0.join("sdk");
        let sdk_include = sdk_dir.join("include");
        for dir in [&files_dir, &pkg_dir, &out_dir, &shelf_dir, &sdk_dir, &sdk_include] {
            fs::create_dir_all(dir).required("create test dir");
        }
        let canon = |p: &std::path::Path| fs::canonicalize(p).required("canonicalize").to_str().required("UTF-8").to_owned();
        let files = canon(&files_dir);
        let package = canon(&pkg_dir);
        let out = canon(&out_dir);
        let shelf = canon(&shelf_dir);
        let sdk = canon(&sdk_dir);

        let script_bin = base.0.join("script.bin");
        let body = br#"#!/bin/sh
set -eu
case "$RUSTC" in
    */pinned-rustc-*.sh) ;;
    *) printf 'unexpected RUSTC=%s\n' "$RUSTC" >&2; exit 2 ;;
esac
v="$("$RUSTC" --version)"
vv="$("$RUSTC" -vV)"
cfg="$("$RUSTC" --print=cfg)"
printf 'cargo::rustc-env=LIBC_RUSTC_V=%s\n' "$v"
case "$vv" in
    *"commit-hash: "*) printf 'cargo::rustc-cfg=has_vv\n' ;;
esac
case "$cfg" in
    *'target_arch="aarch64"'*) printf 'cargo::rustc-cfg=has_cfg\n' ;;
esac
"#;
        fs::write(&script_bin, body).required("write script.bin");
        fs::set_permissions(&script_bin, fs::Permissions::from_mode(0o755)).required("chmod script.bin");
        let program = canon(&script_bin);

        let alloc = blaze_own::testing::heap().alloc();
        let mut vars = OwnVec::new_in(alloc);
        for (k, v) in [
            ("CARGO_CFG_TARGET_ARCH", "aarch64"),
            ("CARGO_CFG_TARGET_OS", "macos"),
            ("CARGO_MANIFEST_DIR", "/package"),
            ("HOST", "aarch64-apple-darwin"),
            ("OUT_DIR", "/target/debug/build/libc-0/out"),
            ("RUSTC", "rustc"),
            ("TARGET", "aarch64-apple-darwin"),
        ] {
            vars.push((OwnString::from_str_in(k, alloc), OwnString::from_str_in(v, alloc)));
        }
        vars.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        let env = Env { vars };
        let c = CInputs {
            shelf: Shelf { dir: &shelf, clang_major: "23" },
            sysroot_kind: if cfg!(target_os = "macos") {
                blaze_build_script::toolchain::Sysroot::MacosSdk
            } else {
                blaze_build_script::toolchain::Sysroot::LinuxHost
            },
            sysroot: &sdk,
            sysroot_extra_reads: &[],
            linux_clang_cfg: None,
            out_dir: &out,
            package: &package,
            seen: blaze_expand::seen::SeenRoot::Package,
            macos_min: "11.0",
        };
        let (_fs_io, fs_root) = crate::record::native_fs_root_for_test(super::Path::new(&out)).required("native fs root");
        let native = NativeScript {
            key: ContentId([9; 32]),
            program: &program,
            c,
            env: &env,
            reads: &[],
            shown: &[],
            host_tools: &[],
            facts: None,
            jobs: None,
            confined: None,
            limits: LIMITS,
            deadline: Duration::from_secs(30),
            files: &files,
            fs_root: &fs_root,
        };
        let ran = run_script(&native, alloc).required("confined native_script::run_script must answer $RUSTC --version");
        assert!(
            ran.outputs.env.iter().any(|(k, v)| k.as_str() == "LIBC_RUSTC_V" && v.as_str() == blaze_pins::RUSTC_V),
            "expected LIBC_RUSTC_V={}, got {:?}",
            blaze_pins::RUSTC_V,
            ran.outputs.env
        );
        assert!(
            ran.outputs.cfgs.iter().any(|(k, _)| k.as_str() == "has_vv"),
            "missing has_vv in {:?}",
            ran.outputs.cfgs
        );
        assert!(
            ran.outputs.cfgs.iter().any(|(k, _)| k.as_str() == "has_cfg"),
            "missing has_cfg in {:?}",
            ran.outputs.cfgs
        );
        let staged_shim = fs::read_dir(&store_bs)
            .required("read store/build-script")
            .filter_map(Result::ok)
            .find(|entry| {
                entry
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("pinned-rustc-") && n.ends_with(".sh"))
            })
            .required("pinned-rustc-<sha256>.sh must be staged under <store>/build-script/");
        assert_eq!(fs::metadata(staged_shim.path()).required("shim meta").mode() & 0o777, 0o755);
    }

    #[test]
    fn run_native_build_script_sets_step_a_deterministic_env() {
        use std::os::unix::fs::PermissionsExt as _;

        let root = std::env::temp_dir().join(format!(
            "blaze-step-a-det-env-test-{}",
            std::process::id(),
        ));
        let _guard = TempDirGuard(root.clone());
        let manifest = root.join("pkg");
        let out = root.join("out");
        let bin = root.join("script.sh");
        fs::create_dir_all(&manifest).required("mkdir manifest");
        fs::create_dir_all(&out).required("mkdir out");
        fs::write(
            &bin,
            "#!/bin/sh\necho \"cargo:rustc-env=DET=${LANG}:${LC_ALL}:${SOURCE_DATE_EPOCH}:${TZ}:${ZERO_AR_DATE}\"\n",
        )
        .required("write script");
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).required("chmod script");

        let (_world, fs_root) = crate::record::native_fs_root_for_test(&out).required("native fs root");
        for name in ["TZ", "SOURCE_DATE_EPOCH", "OUT_DIR", "TMPDIR"] {
            let result = run_native_build_script(
                &fs_root, &bin, None, &manifest, &out, &[], &[(name, "conflict")], Duration::from_secs(30),
            );
            assert!(matches!(result, Err(why) if why.contains("conflicting") && why.contains(name)));
        }
        let res = run_native_build_script(&fs_root, &bin, None, &manifest, &out, &[], &[], Duration::from_secs(30))
            .required("run_native_build_script");
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
        assert!(
            res.rustc_envs.iter().any(|(k, v)| k == "DET" && v == "C:C:0:UTC0:1"),
            "expected DET=C:C:0:UTC0:1, got {:?}",
            res.rustc_envs
        );
    }
}
