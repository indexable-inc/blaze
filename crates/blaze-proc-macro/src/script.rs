//! Native build-script runtime: loads and runs compiled native host build-script binaries
//! confined under `bstd::procs::hermetic` (macOS Seatbelt / Linux Landlock + seccomp) with zero
//! Wasmtime and zero WASI.
//!
//! - The run's base is [`blaze_build_script::key::base`]: the binary's SHA-256, the environment,
//!   probe answers, C mode and limits.
//! - The answer is [`Outputs`]: the instructions, the files of `OUT_DIR`, and any deferred C
//!   requests. A failed run gives a [`ScriptError`] naming the package.
//! - Nothing is kept here: the only cache of a run is the command's `Script` task record (D115).

use std::{
    fs,
    os::unix::fs::{MetadataExt as _, PermissionsExt as _},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

use blaze_build_script::{
    Env, Outputs,
    instr::{OutputError, OutputLimits},
    key::{self, KeyInputs, RunnerKey},
    outputs::{FileError, FileLimits},
    probe::Table,
};
use blaze_ids::ContentId;
use blaze_own::Alloc;

use crate::{
    module::sha256_hex,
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

impl std::fmt::Display for ScriptError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let package = &self.package;
        match &self.why {
            ScriptWhy::Limit(limit, why) => write!(f, "the build script of {package} ran past its {limit:?} limit: {why}"),
            ScriptWhy::Refused(refusal) => write!(f, "the build script of {package} was stopped: {refusal:?}"),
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

impl std::error::Error for ScriptError {}

/// Why the runtime could not be made.
#[derive(Debug)]
pub enum RuntimeError {
    /// Runtime initialization failed.
    Engine(String),
    /// Host preparation failed.
    Link(String),
}

impl std::fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RuntimeError::Engine(error) => write!(f, "the build-script runtime could not initialize: {error}"),
            RuntimeError::Link(error) => write!(f, "the build-script runtime could not be prepared: {error}"),
        }
    }
}

impl std::error::Error for RuntimeError {}

/// Native build-script runtime backed by confined host execution (`bstd::procs::hermetic`).
pub struct ScriptRuntime {
    code_id: String,
    store: PathBuf,
    run_seq: AtomicU64,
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

/// Default wall-clock deadline for one direct `ScriptRuntime::run` invocation (Rule 18).
const DIRECT_RUN_DEADLINE: Duration = Duration::from_secs(300);

/// Verifies that `dir` is not writable by group or others (`mode & 0o022 == 0`), returning its
/// owner uid, or a typed `ScriptWhy::OpenStore` refusal (Rule 9 / Trust).
fn private_dir(package: &str, dir: &Path) -> Result<u32, ScriptError> {
    let meta = fs::metadata(dir).map_err(|error| ScriptError {
        package: package.to_owned(),
        why: ScriptWhy::Load(format!("{}: {error}", dir.display())),
    })?;
    if meta.mode() & 0o022 != 0 {
        return Err(ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::OpenStore { dir: dir.to_owned(), mode: meta.mode() & 0o7777 },
        });
    }
    Ok(meta.uid())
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
    /// Creates a native build-script runtime keeping staged binaries and work dirs under `store`.
    pub fn new(store: &Path) -> Result<ScriptRuntime, RuntimeError> {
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
            store: store.to_owned(),
            run_seq: AtomicU64::new(0),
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

    /// Loads an existing native host binary at `program`, verifying it is not stale Wasm bytecode.
    pub fn load_path(&self, package: &str, program: &Path) -> Result<LoadedScript, ScriptError> {
        let bytes = fs::read(program).map_err(|error| ScriptError {
            package: package.to_owned(),
            why: ScriptWhy::Load(format!("{}: {error}", program.display())),
        })?;
        reject_wasm_magic(package, &bytes)?;
        let sha256 = blaze_sha256::digest(&bytes);
        Ok(LoadedScript {
            program: program.to_path_buf(),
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
        let hex_digest = crate::module::hex(&sha256);
        let key = sha256_hex(format!("{hex_digest}\n{}\n", self.code_id).as_bytes());
        let root = self.store.join("build-script/native");
        let dir = root.join(&key);
        let io = |path: &Path, error: std::io::Error| failed(format!("{}: {error}", path.display()));
        fs::create_dir_all(&root).map_err(|e| io(&root, e))?;
        let root_owner = private_dir(package, &root)?;
        fs::create_dir_all(&dir).map_err(|e| io(&dir, e))?;
        let dir_owner = private_dir(package, &dir)?;
        if dir_owner != root_owner {
            let mode = fs::metadata(&dir).map(|m| m.mode() & 0o7777).unwrap_or(0);
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir, mode },
            });
        }
        let program = dir.join("script.bin");
        if program.is_file() {
            let existing = fs::read(&program).map_err(|e| io(&program, e))?;
            if blaze_sha256::digest(&existing) == sha256 {
                return Ok(LoadedScript { program, sha256, compiled: false });
            }
        }
        blaze_core::fs::write_unsynced(&program, bytes).map_err(|e| io(&program, e))?;
        fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).map_err(|e| io(&program, e))?;
        Ok(LoadedScript { program, sha256, compiled: true })
    }

    /// The record's base key of `script` run by `loaded` with `env`.
    pub fn base(&self, loaded: &LoadedScript, script: &Script, env: &Env<'_>) -> ContentId {
        let inputs = KeyInputs {
            module: loaded.sha256,
            env,
            answers: match &script.probes {
                Some(probes) => probes.id().0,
                None => Table { rows: &script.table }.id(),
            },
            c_mode: script.c_mode,
            limits: script.limits,
            runner: RunnerKey::Wasm,
        };
        let mut scratch = blaze_own::Vec::new_in(Alloc::global());
        script.deps.key(key::base(&inputs, &mut scratch))
    }

    /// Runs native build script `loaded` confined under `bstd::procs::hermetic` via
    /// [`crate::native_bridge::run_native_build_script`], parsing its `cargo:` directives and
    /// `OUT_DIR` files into [`ScriptRun`].
    pub fn run<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, env: &Env<'_>, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        let base = self.base(loaded, &script, env);
        self.fresh(loaded, script, base, alloc)
    }

    /// Runs `loaded` under pre-computed `base`.
    pub(crate) fn fresh<'a>(&self, loaded: &LoadedScript, script: Arc<Script>, base: ContentId, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ScriptError> {
        let package = script.package.clone();
        let named = |why: ScriptWhy| ScriptError { package: package.clone(), why };
        let limits = script.limits;
        let seen_out_dir = script.out_dir().to_owned();
        let seen_root = script.root.seen().to_string();

        let seq = self.run_seq.fetch_add(1, Ordering::Relaxed);
        let work_dir = self
            .store
            .join("build-script/work")
            .join(format!("direct-{}-{seq}", std::process::id()));
        let _cleanup = TempDirGuard(work_dir.clone());
        let real_out = work_dir.join("out");
        fs::create_dir_all(&real_out).map_err(|e| named(ScriptWhy::Load(format!("{}: {e}", real_out.display()))))?;

        let (manifest_dir, extra_reads): (PathBuf, Vec<PathBuf>) = match &script.tree {
            Tree::Dir(root) => {
                let rel = seen_root.strip_prefix("/workspace").unwrap_or("").trim_start_matches('/');
                if rel.is_empty() {
                    (root.path().to_path_buf(), Vec::new())
                } else {
                    (root.path().join(rel), vec![root.path().to_path_buf()])
                }
            }
            Tree::Mem { files, .. } => {
                let pkg_dir = work_dir.join("pkg");
                fs::create_dir_all(&pkg_dir).map_err(|e| named(ScriptWhy::Load(format!("{}: {e}", pkg_dir.display()))))?;
                for (rel, content) in files.iter() {
                    let target = pkg_dir.join(rel);
                    if let Some(parent) = target.parent() {
                        fs::create_dir_all(parent).map_err(|e| named(ScriptWhy::Load(format!("{}: {e}", parent.display()))))?;
                    }
                    fs::write(&target, content).map_err(|e| named(ScriptWhy::Load(format!("{}: {e}", target.display()))))?;
                }
                (pkg_dir, Vec::new())
            }
        };

        let canon_manifest = fs::canonicalize(&manifest_dir).unwrap_or(manifest_dir);
        let canon_out = fs::canonicalize(&real_out).unwrap_or(real_out);
        let manifest_str = canon_manifest.to_string_lossy().into_owned();
        let manifest_path = canon_manifest.join("Cargo.toml").to_string_lossy().into_owned();
        let out_str = canon_out.to_string_lossy().into_owned();

        let mut env_pairs: Vec<(String, String)> = Vec::with_capacity(script.env.len() + 2);
        for (k, v) in &script.env {
            let mapped = if k == "CARGO_MANIFEST_DIR" {
                manifest_str.clone()
            } else if k == "CARGO_MANIFEST_PATH" {
                manifest_path.clone()
            } else if k == "OUT_DIR" {
                out_str.clone()
            } else {
                v.clone()
            };
            env_pairs.push((k.clone(), mapped));
        }
        let env_refs: Vec<(&str, &str)> = env_pairs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
        let extra_refs: Vec<&Path> = extra_reads.iter().map(PathBuf::as_path).collect();

        let ran = crate::native_bridge::run_native_build_script(
            &loaded.program,
            &canon_manifest,
            &canon_out,
            &extra_refs,
            &env_refs,
            DIRECT_RUN_DEADLINE,
        )
        .map_err(|err| named(ScriptWhy::Trapped { why: err.to_string(), stderr: String::new() }))?;

        if ran.exit_code != 0 {
            let code = u32::try_from(ran.exit_code).unwrap_or(1);
            return Err(named(ScriptWhy::Exit { code, stderr: ran.stderr }));
        }

        let remapped_stdout = ran
            .stdout
            .replace(&out_str, &seen_out_dir)
            .replace(&manifest_str, &seen_root);
        let output_limits = OutputLimits {
            line: usize::try_from(limits.line).unwrap_or(usize::MAX),
            output: usize::try_from(limits.output).unwrap_or(usize::MAX),
        };
        let mut outputs = Outputs::read(remapped_stdout.as_bytes(), &seen_out_dir, output_limits, alloc)
            .map_err(|e| named(ScriptWhy::Output(e)))?;
        let file_limits = FileLimits {
            bytes: limits.out_dir_bytes,
            files: usize::try_from(limits.out_dir_files).unwrap_or(usize::MAX),
        };
        for rel in &ran.output_files {
            let full = canon_out.join(rel);
            let bytes = fs::read(&full).map_err(|e| named(ScriptWhy::Load(format!("{}: {e}", full.display()))))?;
            outputs
                .add_file(rel, &bytes, file_limits, alloc)
                .map_err(|error| named(ScriptWhy::File { name: rel.clone(), error }))?;
        }
        Ok(ScriptRun { outputs, base, reads: Vec::new(), fuel: 0, peak_memory: 0, spawns: 0 })
    }
}

/// Removes a temporary direct-run work directory when the run finishes.
struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The sandbox's deferred requests and the `OUT_DIR` states they saw, into `outputs`, after
/// its files (blaze-build-script outputs.rs, THE C INPUTS): a state's file whose bytes are the
/// record's own file of that name is [`Snap::Final`], any other held once by digest.
pub(crate) fn c_inputs<'a>(sandbox: &ScriptSandbox, outputs: &mut Outputs<'a>, alloc: Alloc<'a>) {
    use blaze_build_script::outputs::{CRequest, CState, CTree, Snap, snap_digest};
    for (argv, state) in &sandbox.c_requests {
        outputs.c_requests.push(CRequest { argv: blaze_own::String::from_str_in(argv, alloc), state: *state });
    }
    // Each process tree's folder and environment, by ascending request (outputs.rs `CTree`).
    for (request, cwd, env) in &sandbox.c_trees {
        let mut owned = blaze_own::Vec::with_capacity_in(env.len(), alloc);
        for (name, value) in env {
            owned.push((blaze_own::String::from_str_in(name, alloc), blaze_own::String::from_str_in(value, alloc)));
        }
        outputs.c_trees.push(CTree { request: *request, cwd: blaze_own::String::from_str_in(cwd, alloc), env: owned });
    }
    // Each final file's digest, taken once and only for a name a state holds.
    let mut finals: std::collections::BTreeMap<&str, Option<[u8; 32]>> = std::collections::BTreeMap::new();
    for state in &sandbox.c_states {
        let mut entries = blaze_own::Vec::with_capacity_in(state.len(), alloc);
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
            entries.push((blaze_own::String::from_str_in(name, alloc), snap));
        }
        outputs.c_states.push(CState { entries });
    }
}
