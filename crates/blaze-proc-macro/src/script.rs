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
    instr::{OutputError, OutputLimits},
    key::{self, KeyInputs, RunnerKey},
    outputs::{FileError, FileLimits},
    probe::{self, Table},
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

/// Default wall-clock deadline for one direct `ScriptRuntime::run` invocation (Rule 18).
const DIRECT_RUN_DEADLINE: Duration = Duration::from_secs(300);

/// Verifies that `dir` is not writable by group or others (`mode & 0o022 == 0`) and on macOS has
/// no extended ACL (`ACL_TYPE_EXTENDED`, issue #1617), returning its owner uid or a typed refusal.
fn private_dir(package: &str, dir: &Path) -> Result<u32, ScriptError> {
    let meta = fs::metadata(dir).map_err(|error| ScriptError {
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
        if meta.mode() & 0o022 != 0 {
            return Err(ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::OpenStore { dir: dir.to_owned(), mode: meta.mode() & 0o7777 },
            });
        }
        #[cfg(target_os = "macos")]
        {
            let cpath = std::ffi::CString::new(dir.as_os_str().as_encoded_bytes()).map_err(|_| ScriptError {
                package: package.to_owned(),
                why: ScriptWhy::Load(format!("{}: path contains NUL", dir.display())),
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
            fs_root,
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
            let mode = fs::metadata(&dir).map(|m| m.mode() & 0o7777).unwrap_or(0);
            #[cfg(not(unix))]
            let mode = 0u32;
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
        #[cfg(unix)]
        fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).map_err(|e| io(&program, e))?;
        Ok(LoadedScript { program, sha256, compiled: true })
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
        let mut scratch = blaze_own::Vec::new_in(alloc);
        // Brief S1: the `links` dependencies' files the sandbox serves are not text of this
        // script; their content is in the key (`DepViews::key`: the base itself with none).
        script.deps.key(key::base(&inputs, &mut scratch))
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

        let (manifest_dir, mut extra_reads): (PathBuf, Vec<PathBuf>) = match &script.tree {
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

        let pinned_rustc = self.stage_pinned_rustc_shim(&package, &script)?;
        if let Some(shim_dir) = pinned_rustc.parent() {
            extra_reads.push(shim_dir.to_path_buf());
        }
        let pinned_rustc_str = pinned_rustc.to_string_lossy().into_owned();

        let canon_manifest = fs::canonicalize(&manifest_dir).unwrap_or(manifest_dir);
        let canon_out = fs::canonicalize(&real_out).unwrap_or(real_out);
        let manifest_str = canon_manifest.to_string_lossy().into_owned();
        let manifest_path = canon_manifest.join("Cargo.toml").to_string_lossy().into_owned();
        let out_str = canon_out.to_string_lossy().into_owned();

        let mut saw_rustc = false;
        let mut env_pairs: Vec<(String, String)> = Vec::with_capacity(script.env.len() + 3);
        for (k, v) in &script.env {
            let mapped = if k == "CARGO_MANIFEST_DIR" {
                manifest_str.clone()
            } else if k == "CARGO_MANIFEST_PATH" {
                manifest_path.clone()
            } else if k == "OUT_DIR" {
                out_str.clone()
            } else if k == "RUSTC" {
                saw_rustc = true;
                pinned_rustc_str.clone()
            } else {
                v.clone()
            };
            env_pairs.push((k.clone(), mapped));
        }
        if !saw_rustc {
            env_pairs.push(("RUSTC".to_owned(), pinned_rustc_str));
        }
        let env_refs: Vec<(&str, &str)> = env_pairs.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect();
        let extra_refs: Vec<&Path> = extra_reads.iter().map(PathBuf::as_path).collect();

        let ran = run_native_build_script(
            &self.fs_root,
            &loaded.program,
            &canon_manifest,
            &canon_out,
            &extra_refs,
            &env_refs,
            DIRECT_RUN_DEADLINE,
        )
        .map_err(|why| named(ScriptWhy::Trapped { why, stderr: String::new() }))?;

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

/// Parsed output of running a native host build-script binary under `bstd::procs::hermetic`.
struct NativeScriptOutput {
    exit_code: i32,
    #[cfg(test)]
    cfgs: Vec<String>,
    #[cfg(test)]
    rustc_envs: Vec<(String, String)>,
    output_files: Vec<String>,
    stdout: String,
    stderr: String,
}

/// Runs a native host build-script binary directly through Blaze's cross-platform hermetic
/// sandbox (`bstd::procs::hermetic`: macOS Seatbelt / Linux Landlock + seccomp) with
/// deterministic clock (`SOURCE_DATE_EPOCH=0`) and explicit read/output roots.
fn run_native_build_script(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    binary: &Path,
    manifest_dir: &Path,
    out_dir: &Path,
    extra_read_dirs: &[&Path],
    env_vars: &[(&str, &str)],
    deadline_dur: Duration,
) -> Result<NativeScriptOutput, String> {
    use blaze_core::wait::Deadline;
    use blaze_own::{AVec, Vec as OVec};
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

    fs::create_dir_all(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    let canon_bin = fs::canonicalize(binary).map_err(|e| format!("{}: {e}", binary.display()))?;
    let canon_manifest = fs::canonicalize(manifest_dir).map_err(|e| format!("{}: {e}", manifest_dir.display()))?;
    let canon_out = fs::canonicalize(out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    let bin_str = canon_bin.to_str().ok_or_else(|| "non-UTF-8 binary path".to_owned())?;
    let manifest_str = canon_manifest.to_str().ok_or_else(|| "non-UTF-8 manifest_dir path".to_owned())?;
    let out_str = canon_out.to_str().ok_or_else(|| "non-UTF-8 out_dir path".to_owned())?;

    let mut canon_extra = Vec::with_capacity(extra_read_dirs.len() + 1);
    for dir in extra_read_dirs {
        let c = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let s = c.to_str().ok_or_else(|| "non-UTF-8 extra read dir".to_owned())?.to_owned();
        canon_extra.push(s);
    }

    let bin_bytes = fs::read(&canon_bin).map_err(|e| format!("{}: {e}", canon_bin.display()))?;
    let bin_digest = Digest(bstd::digest::blake3(&bin_bytes));

    let blaze_tmp = canon_out.join(crate::native_script::BLAZE_TMP_DIR);
    fs::create_dir_all(&blaze_tmp).map_err(|e| format!("{}: {e}", blaze_tmp.display()))?;
    let blaze_tmp_str = blaze_tmp.to_str().ok_or_else(|| "non-UTF-8 .blaze-tmp path".to_owned())?;
    let zsh_tmp_prefix = format!("{blaze_tmp_str}/zsh");

    let det = blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV;
    let mut env: Vec<(&str, &str)> = Vec::with_capacity(env_vars.len() + det.len() + 4);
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
    let mut dedup_env: Vec<(&str, &str)> = Vec::with_capacity(env.len());
    for pair in env {
        match dedup_env.last_mut() {
            Some(last) if last.0 == pair.0 => *last = pair,
            _ => dedup_env.push(pair),
        }
    }

    let mut helper_paths: Vec<String> = Vec::new();
    let push_helper = |list: &mut Vec<String>, path: &str| {
        if !list.iter().any(|existing| existing == path) {
            list.push(path.to_owned());
        }
    };
    let mut needs_sh = bin_bytes.starts_with(b"#!");
    if let Some(&(_, rustc_val)) = dedup_env.iter().find(|&&(k, _)| k == "RUSTC")
        && rustc_val.starts_with('/')
        && let Ok(canon_rustc) = fs::canonicalize(rustc_val)
        && canon_rustc.is_file()
        && let Some(canon_rustc_str) = canon_rustc.to_str()
    {
        let under_root = canon_extra.iter().any(|dir| {
            canon_rustc_str.starts_with(dir.as_str())
                && canon_rustc_str.as_bytes().get(dir.len()) == Some(&b'/')
        }) || (canon_rustc_str.starts_with(manifest_str)
            && canon_rustc_str.as_bytes().get(manifest_str.len()) == Some(&b'/'));
        if under_root {
            push_helper(&mut helper_paths, canon_rustc_str);
            if let Ok(rustc_bytes) = fs::read(&canon_rustc)
                && rustc_bytes.starts_with(b"#!")
            {
                needs_sh = true;
            }
        }
    }
    if needs_sh {
        append_posix_sh_confinement(&mut helper_paths, &mut canon_extra);
    }
    #[cfg(target_os = "linux")]
    if bin_bytes.starts_with(b"\x7fELF") {
        append_nix_elf_interp_helper(&canon_bin, &mut |interp| push_helper(&mut helper_paths, interp));
    }
    let helper_refs: Vec<&str> = helper_paths.iter().map(String::as_str).collect();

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
        .map_err(|_| "hermetic world stopped".to_owned())?;
    let alloc = Alloc::global();

    let tree = RootKind::Tree { tree: bin_digest };
    let mut roots: AVec<'_, Root<'_>> = OVec::new_in(alloc);
    let mut spellings: Vec<&str> = Vec::new();
    roots.push(Root { name: "manifest_dir", kind: tree });
    spellings.push(manifest_str);
    for extra in &canon_extra {
        if !spellings.contains(&extra.as_str()) && extra.as_str() != out_str {
            roots.push(Root { name: "extra_read", kind: tree });
            spellings.push(extra.as_str());
        }
    }
    let roots_err = |e: blaze_roots::RootsError| format!("hermetic roots error: {e:?}");
    let output_id = RootId::from_index(roots.len()).map_err(roots_err)?;
    roots.push(Root { name: "OUT_DIR", kind: RootKind::Output });
    spellings.push(out_str);

    let mut mounts: AVec<'_, Mount<'_>> = OVec::new_in(alloc);
    for (idx, spelling) in spellings.iter().enumerate() {
        let id = RootId::from_index(idx).map_err(roots_err)?;
        mounts.push(Mount { spelling: spelling.as_bytes(), root: id });
    }
    let roots = Roots::new(&roots).map_err(roots_err)?;

    let clock_spec = match dedup_env.iter().find(|(name, _)| *name == "SOURCE_DATE_EPOCH") {
        Some((_, value)) => value
            .parse::<u64>()
            .map_or(ClockSpec::NeverAsks, |unix_secs| ClockSpec::Fixed { unix_secs }),
        None => ClockSpec::NeverAsks,
    };

    let spec = HermeticSpec::new(HermeticOpts {
        program: Program::Stored { name: bin_str, digest: bin_digest, path: bin_str },
        args: &[],
        env: &dedup_env,
        roots,
        mounts: &mounts,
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
    let files = crate::native_script::OutDir { root: output_id, folder: out_str, dir: out_cap, package_root: None };
    let ran = hermetic.run(&cx, &spec, &files, alloc);
    let _ = fs::remove_dir_all(&blaze_tmp);
    let ran = ran.map_err(|e| format!("hermetic run failed: {:?}", e.fault))?;

    let stdout = String::from_utf8_lossy(&ran.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&ran.stderr).into_owned();
    let exit_code = match ran.exit {
        Exit::Exited(code) => code,
        Exit::Signaled(sig) => -(sig as i32),
    };
    let output_files: Vec<String> = ran.outputs.entries().map(|o| o.path.as_str().to_owned()).collect();

    #[cfg(test)]
    let (cfgs, rustc_envs) = {
        let mut cfgs = Vec::new();
        let mut rustc_envs = Vec::new();
        for line in stdout.lines() {
            let rest = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:"));
            let Some(directive) = rest else { continue };
            if let Some(v) = directive.strip_prefix("rustc-cfg=") {
                cfgs.push(v.to_owned());
            } else if let Some(v) = directive.strip_prefix("rustc-env=")
                && let Some((k, val)) = v.split_once('=')
            {
                rustc_envs.push((k.to_owned(), val.to_owned()));
            }
        }
        (cfgs, rustc_envs)
    };

    Ok(NativeScriptOutput {
        exit_code,
        #[cfg(test)]
        cfgs,
        #[cfg(test)]
        rustc_envs,
        output_files,
        stdout,
        stderr,
    })
}

/// Quotes `text` as a single-quoted POSIX shell literal (every character literal; `'` becomes `'\''`).
fn sh_single_quote(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('\'');
    for ch in text.chars() {
        if ch == '\'' {
            out.push_str("'\\''");
        } else {
            out.push(ch);
        }
    }
    out.push('\'');
    out
}

/// Reconstructs deterministic `rustc --print=cfg` lines from `env`'s `CARGO_CFG_*`
/// variables (or synthesizes minimal triple cfgs when `env` carries none).
fn pinned_cfg_text(env: &[(&str, &str)], target: &str) -> String {
    let mut lines: Vec<String> = Vec::new();
    for &(k, v) in env {
        let Some(raw) = k.strip_prefix("CARGO_CFG_") else {
            continue;
        };
        if raw.is_empty() {
            continue;
        }
        let name = raw.to_ascii_lowercase();
        if v.is_empty() {
            if matches!(name.as_str(), "target_abi" | "target_env") {
                lines.push(format!("{name}=\"\""));
            } else {
                lines.push(name);
            }
        } else {
            for val in v.split(',') {
                lines.push(format!("{name}=\"{val}\""));
            }
        }
    }
    if lines.is_empty() {
        let parts: Vec<&str> = target.split('-').collect();
        let arch = parts.first().copied().unwrap_or(std::env::consts::ARCH);
        let vendor = parts.get(1).copied().unwrap_or("unknown");
        let os_raw = parts.get(2).copied().unwrap_or(std::env::consts::OS);
        let os = if os_raw == "darwin" { "macos" } else { os_raw };
        let env_name = parts.get(3).copied().unwrap_or("");
        let ptr_width = if matches!(arch, "wasm32" | "arm" | "i686" | "i586" | "i386") { "32" } else { "64" };
        let family = if os == "windows" {
            "windows"
        } else if matches!(os, "macos" | "linux" | "freebsd" | "ios" | "netbsd" | "openbsd") {
            "unix"
        } else {
            ""
        };
        lines.push("target_abi=\"\"".to_owned());
        lines.push(format!("target_arch=\"{arch}\""));
        lines.push("target_endian=\"little\"".to_owned());
        lines.push(format!("target_env=\"{env_name}\""));
        if !family.is_empty() {
            lines.push(format!("target_family=\"{family}\""));
            lines.push(family.to_owned());
        }
        lines.push(format!("target_os=\"{os}\""));
        lines.push(format!("target_pointer_width=\"{ptr_width}\""));
        lines.push(format!("target_vendor=\"{vendor}\""));
    }
    lines.sort();
    lines.dedup();
    let mut out = String::new();
    for line in lines {
        out.push_str(&line);
        out.push('\n');
    }
    out
}

/// Deterministic sorted list of targets for `rustc --print=target-list` from `blaze_pins::ARCHIVES`.
fn pinned_target_list_text(host: &str, target: &str) -> String {
    let mut targets: Vec<&str> = Vec::new();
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
    out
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
    let eff_target = req_target
        .filter(|t| !t.is_empty())
        .unwrap_or_else(|| if !default_target.is_empty() { default_target } else { host });

    // Extract `--crate-name` and `--crate-type` flags (matching `PINNED_RUSTC_SH_BODY`).
    let mut crate_name: Option<&str> = None;
    let mut crate_types: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i];
        if let Some(val) = arg.strip_prefix("--crate-name=") {
            crate_name = Some(val);
        } else if arg == "--crate-name" {
            if let Some(&val) = args.get(i + 1) {
                crate_name = Some(val);
                i += 1;
            }
        } else if let Some(val) = arg.strip_prefix("--crate-type=") {
            for ct in val.split(',').filter(|s| !s.is_empty()) {
                crate_types.push(ct);
            }
        } else if arg == "--crate-type" {
            if let Some(&val) = args.get(i + 1) {
                for ct in val.split(',').filter(|s| !s.is_empty()) {
                    crate_types.push(ct);
                }
                i += 1;
            }
        }
        i += 1;
    }

    match what {
        "cfg" => {
            let same_target = req_target.is_none_or(|t| t.is_empty() || t == default_target);
            if same_target {
                Ok(pinned_cfg_text(env, eff_target))
            } else {
                Ok(pinned_cfg_text(&[], eff_target))
            }
        }
        "target-list" => Ok(pinned_target_list_text(host, eff_target)),
        "crate-name" => {
            let cn = crate_name.filter(|s| !s.is_empty()).unwrap_or("rust_out");
            Ok(format!("{cn}\n"))
        }
        "sysroot" => Ok("/blaze-pinned-sysroot\n".to_owned()),
        "target-libdir" => Ok(format!("/blaze-pinned-sysroot/lib/rustlib/{eff_target}/lib\n")),
        "file-names" => {
            let cn = crate_name.filter(|s| !s.is_empty()).unwrap_or("rust_out");
            let (lib_prefix, dylib_ext, bin_ext) = if eff_target.contains("apple-darwin") || eff_target.contains("apple-ios") {
                ("lib", "dylib", "")
            } else if eff_target.contains("windows") {
                ("", "dll", ".exe")
            } else {
                ("lib", "so", "")
            };
            if crate_types.is_empty() {
                crate_types.push("bin");
            }
            let mut out = String::new();
            for ct in crate_types {
                match ct {
                    "lib" | "rlib" => {
                        out.push_str("lib");
                        out.push_str(cn);
                        out.push_str(".rlib\n");
                    }
                    "staticlib" => {
                        out.push_str("lib");
                        out.push_str(cn);
                        out.push_str(".a\n");
                    }
                    "cdylib" | "dylib" | "proc-macro" => {
                        out.push_str(lib_prefix);
                        out.push_str(cn);
                        out.push('.');
                        out.push_str(dylib_ext);
                        out.push('\n');
                    }
                    "bin" => {
                        out.push_str(cn);
                        out.push_str(bin_ext);
                        out.push('\n');
                    }
                    _ => {}
                }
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
crate_name=""
crate_types=""
edition=""
emits=""
out_file=""
out_dir=""
has_stdin=0
input_file=""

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
                    O|g) ;;
                    *) break ;;
                esac
            done
            ;;
        --print=*)
            if [ -z "$print_kind" ]; then
                print_kind="${arg#--print=}"
            fi
            ;;
        --print)
            if [ "$#" -gt 0 ]; then
                if [ -z "$print_kind" ]; then
                    print_kind="$1"
                fi
                shift
            fi
            ;;
        --target=*)
            req_target="${arg#--target=}"
            ;;
        --target)
            if [ "$#" -gt 0 ]; then
                req_target="$1"
                shift
            fi
            ;;
        --crate-name=*)
            crate_name="${arg#--crate-name=}"
            ;;
        --crate-name)
            if [ "$#" -gt 0 ]; then
                crate_name="$1"
                shift
            fi
            ;;
        --crate-type=*)
            val="${arg#--crate-type=}"
            if [ -n "$crate_types" ]; then
                crate_types="${crate_types},${val}"
            else
                crate_types="$val"
            fi
            ;;
        --crate-type)
            if [ "$#" -gt 0 ]; then
                val="$1"
                shift
                if [ -n "$crate_types" ]; then
                    crate_types="${crate_types},${val}"
                else
                    crate_types="$val"
                fi
            fi
            ;;
        --edition=*)
            edition="${arg#--edition=}"
            ;;
        --edition)
            if [ "$#" -gt 0 ]; then
                edition="$1"
                shift
            fi
            ;;
        --emit=*)
            val="${arg#--emit=}"
            if [ -n "$emits" ]; then
                emits="${emits},${val}"
            else
                emits="$val"
            fi
            ;;
        --emit)
            if [ "$#" -gt 0 ]; then
                val="$1"
                shift
                if [ -n "$emits" ]; then
                    emits="${emits},${val}"
                else
                    emits="$val"
                fi
            fi
            ;;
        --out-dir=*)
            out_dir="${arg#--out-dir=}"
            ;;
        --out-dir)
            if [ "$#" -gt 0 ]; then
                out_dir="$1"
                shift
            fi
            ;;
        -o)
            if [ "$#" -gt 0 ]; then
                out_file="$1"
                shift
            fi
            ;;
        -o*)
            out_file="${arg#-o}"
            ;;
        --cfg|--check-cfg|--codegen|--cap-lints|--allow|--warn|--deny|--forbid|--extern|--sysroot|--error-format|--json|--color|--diagnostic-width|--remap-path-prefix|--explain|-C|-Z|-A|-W|-D|-F|-L|-l)
            if [ "$#" -gt 0 ]; then
                shift
            fi
            ;;
        --*=*|-C*|-Z*|-A*|-W*|-D*|-F*|-L*|-l*|--test|-O|-g)
            ;;
        -)
            has_stdin=1
            ;;
        -*)
            ;;
        *)
            input_file="$arg"
            ;;
    esac
done

if [ -n "$print_kind" ]; then
    eff_target="${req_target:-$BLAZE_DEFAULT_TARGET}"
    case "$print_kind" in
        cfg)
            printf '%s' "$BLAZE_PINNED_CFG"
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
            printf '/blaze-pinned-sysroot/lib/rustlib/%s/lib\n' "$eff_target"
            exit 0
            ;;
        file-names)
            cn="${crate_name:-rust_out}"
            case "$eff_target" in
                *apple-darwin*|*apple-ios*)
                    lib_prefix="lib"
                    dylib_ext="dylib"
                    bin_ext=""
                    ;;
                *windows*)
                    lib_prefix=""
                    dylib_ext="dll"
                    bin_ext=".exe"
                    ;;
                *)
                    lib_prefix="lib"
                    dylib_ext="so"
                    bin_ext=""
                    ;;
            esac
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
                case "$ct" in
                    lib|rlib)
                        printf 'lib%s.rlib\n' "$cn"
                        ;;
                    staticlib)
                        printf 'lib%s.a\n' "$cn"
                        ;;
                    cdylib|dylib|proc-macro)
                        if [ -n "$lib_prefix" ]; then
                            printf '%s%s.%s\n' "$lib_prefix" "$cn" "$dylib_ext"
                        else
                            printf '%s.%s\n' "$cn" "$dylib_ext"
                        fi
                        ;;
                    bin)
                        printf '%s%s\n' "$cn" "$bin_ext"
                        ;;
                esac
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

rejected=0
if [ "$has_stdin" -eq 1 ]; then
    while IFS= read -r _line || [ -n "$_line" ]; do
        case "$_line" in
            *'#![feature(backtrace)]'*) rejected=1 ;;
        esac
    done
elif [ -n "$input_file" ]; then
    if [ ! -f "$input_file" ]; then
        printf 'error: couldn'\''t read `%s`: No such file or directory\n' "$input_file" >&2
        exit 1
    fi
    while IFS= read -r _line || [ -n "$_line" ]; do
        case "$_line" in
            *'#![feature(backtrace)]'*) rejected=1 ;;
        esac
    done < "$input_file"
fi

if [ "$rejected" -eq 1 ]; then
    printf 'error[E0557]: feature has been removed\n' >&2
    exit 1
fi

if [ -n "$out_file" ] && [ "$out_file" != "-" ]; then
    : > "$out_file" 2>/dev/null || :
elif [ -n "$out_dir" ] && [ -d "$out_dir" ] && [ -n "$crate_name" ]; then
    rem_e="${emits:-metadata}"
    while [ -n "$rem_e" ]; do
        case "$rem_e" in
            *,*)
                item="${rem_e%%,*}"
                rem_e="${rem_e#*,}"
                ;;
            *)
                item="$rem_e"
                rem_e=""
                ;;
        esac
        case "$item" in
            *=*)
                epath="${item#*=}"
                if [ -n "$epath" ] && [ "$epath" != "-" ]; then
                    : > "$epath" 2>/dev/null || :
                fi
                ;;
            metadata)
                : > "${out_dir}/lib${crate_name}.rmeta" 2>/dev/null || :
                ;;
            dep-info)
                : > "${out_dir}/${crate_name}.d" 2>/dev/null || :
                ;;
            llvm-ir)
                : > "${out_dir}/${crate_name}.ll" 2>/dev/null || :
                ;;
            obj)
                : > "${out_dir}/${crate_name}.o" 2>/dev/null || :
                ;;
        esac
    done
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
    let shim_text = render_pinned_rustc_shim_from(host, target, env);
    let shim_bytes = shim_text.as_bytes();
    let hash = sha256_hex(shim_bytes);

    fs::create_dir_all(dir).map_err(|e| io(dir, e))?;
    let dir_meta = fs::metadata(dir).map_err(|e| io(dir, e))?;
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
    let _ = dir_meta;
    let dest = dir.join(format!("pinned-rustc-{hash}.sh"));

    #[cfg(unix)]
    let already_valid = match fs::metadata(&dest) {
        Ok(meta)
            if meta.is_file()
                && meta.uid() == dir_owner
                && (meta.mode() & 0o022) == 0
                && (meta.mode() & 0o111) == 0o111 =>
        {
            match fs::read(&dest) {
                Ok(bytes) => bytes.as_slice() == shim_bytes,
                Err(_err) => false,
            }
        }
        _ => false,
    };
    #[cfg(not(unix))]
    let already_valid = match fs::metadata(&dest) {
        Ok(meta) if meta.is_file() => match fs::read(&dest) {
            Ok(bytes) => bytes.as_slice() == shim_bytes,
            Err(_err) => false,
        },
        _ => false,
    };
    if already_valid {
        return fs::canonicalize(&dest).map_err(|e| io(&dest, e));
    }

    let seq = SHIM_STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".pinned-rustc-{hash}.{}-{seq}.tmp", std::process::id()));
    let staged = (|| -> std::io::Result<()> {
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        opts.mode(0o755);
        let mut file = opts.open(&tmp)?;
        file.write_all(shim_bytes)?;
        drop(file);
        #[cfg(unix)]
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755))?;
        fs::rename(&tmp, &dest)?;
        Ok(())
    })();
    if let Err(error) = staged {
        let _ = fs::remove_file(&tmp);
        return Err(io(&dest, error));
    }
    fs::canonicalize(&dest).map_err(|e| io(&dest, e))
}

#[cfg(target_os = "linux")]
#[derive(Clone, Copy)]
enum NixInterpIgnore {
    OpenFailed,
    ReadFailed,
    OffsetOverflow,
    InvalidPath,
}

#[cfg(target_os = "linux")]
impl bstd::error::Why for NixInterpIgnore {
    fn id(self) -> &'static str {
        match self {
            Self::OpenFailed => "nix-pt-interp-open: helper is absent or unreadable; Landlock reports any missing binary loudly",
            Self::ReadFailed => "nix-pt-interp-read: ELF header/program-header pread failed; Landlock reports any missing loader loudly",
            Self::OffsetOverflow => "nix-pt-interp-offset: ELF offset exceeds usize; falls back to pread or skips",
            Self::InvalidPath => "nix-pt-interp-path: path or PT_INTERP is not valid UTF-8/C string",
        }
    }
}

#[cfg(target_os = "linux")]
fn elf_u16_le(buf: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes([*buf.get(off)?, *buf.get(off + 1)?]))
}

#[cfg(target_os = "linux")]
fn elf_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes([*buf.get(off)?, *buf.get(off + 1)?, *buf.get(off + 2)?, *buf.get(off + 3)?]))
}

#[cfg(target_os = "linux")]
fn elf_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes([
        *buf.get(off)?,
        *buf.get(off + 1)?,
        *buf.get(off + 2)?,
        *buf.get(off + 3)?,
        *buf.get(off + 4)?,
        *buf.get(off + 5)?,
        *buf.get(off + 6)?,
        *buf.get(off + 7)?,
    ]))
}

#[cfg(target_os = "linux")]
fn parse_elf64_pt_interp_phdr(ph: &[u8]) -> Option<(u64, usize)> {
    if elf_u32_le(ph, 0)? != 3 {
        return None;
    }
    let p_offset = elf_u64_le(ph, 8)?;
    let p_filesz = elf_u64_le(ph, 32)?;
    let clamped = p_filesz.min(512);
    let len = match usize::try_from(clamped) {
        Ok(len) => len,
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::OffsetOverflow);
            512
        }
    };
    Some((p_offset, len))
}

#[cfg(target_os = "linux")]
fn pread_all(fd: blaze_sys::Fd, dst: &mut [u8], base_off: u64) -> Option<usize> {
    let mut got = 0usize;
    while got < dst.len() {
        let step = match u64::try_from(got) {
            Ok(v) => v,
            Err(err) => {
                bstd::error::ignored(err, NixInterpIgnore::OffsetOverflow);
                break;
            }
        };
        let Some(off) = base_off.checked_add(step) else {
            break;
        };
        let Some(rem) = dst.get_mut(got..) else {
            break;
        };
        match blaze_sys::linux::pread(fd, rem, off) {
            Ok(0) => break,
            Ok(n) => got += n,
            Err(err) => {
                bstd::error::ignored(err, NixInterpIgnore::ReadFailed);
                return None;
            }
        }
    }
    Some(got)
}

/// Reads an ELF64 executable's `PT_INTERP` path into `out` (zero-alloc via `blaze_sys::linux`)
/// so Linux Landlock can grant single-file `READ_FILE | EXECUTE` on a direct
/// `/nix/store/.../ld-linux-*.so.*` loader without granting `/nix/store` as a directory.
#[cfg(target_os = "linux")]
fn read_elf64_pt_interp<'b>(path: &Path, out: &'b mut [u8; 512]) -> Option<&'b str> {
    let bytes = path.to_str()?.as_bytes();
    if bytes.is_empty() || bytes.len() >= 4096 || bytes.contains(&0) {
        return None;
    }
    let mut path_buf = [0u8; 4096];
    if let Some(dst) = path_buf.get_mut(..bytes.len()) {
        dst.copy_from_slice(bytes);
    }
    let c_path = match core::ffi::CStr::from_bytes_until_nul(path_buf.get(..=bytes.len())?) {
        Ok(c) => c,
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::InvalidPath);
            return None;
        }
    };
    let fd = match blaze_sys::linux::openat(
        blaze_sys::linux::CWD,
        blaze_sys::Path::new(c_path),
        blaze_sys::linux::OpenFlags::CLOSE_ON_EXEC,
        0,
    ) {
        Ok(fd) => fd,
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::OpenFailed);
            return None;
        }
    };
    let mut head = [0u8; 4096];
    let head_n = pread_all(fd.fd(), &mut head, 0)?;
    if head_n < 64 || head.get(..6) != Some(&[0x7f, b'E', b'L', b'F', 2, 1]) {
        return None;
    }
    let (Some(e_phoff), Some(e_phentsize_u16), Some(e_phnum_u16)) =
        (elf_u64_le(&head, 32), elf_u16_le(&head, 54), elf_u16_le(&head, 56))
    else {
        return None;
    };
    let e_phentsize = usize::from(e_phentsize_u16);
    let e_phnum = usize::from(e_phnum_u16);
    if e_phentsize < 56 || e_phnum == 0 || e_phnum > 64 {
        return None;
    }
    let mut interp_span: Option<(u64, usize)> = None;
    let ph_total = e_phnum.checked_mul(e_phentsize);
    let head_base = match usize::try_from(e_phoff) {
        Ok(base) => ph_total.and_then(|tot| base.checked_add(tot)).filter(|&end| end <= head_n).map(|_| base),
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::OffsetOverflow);
            None
        }
    };
    if let Some(base) = head_base {
        for i in 0..e_phnum {
            let start = base + i * e_phentsize;
            let Some(ph) = head.get(start..start + 56) else {
                break;
            };
            if let Some(span) = parse_elf64_pt_interp_phdr(ph) {
                interp_span = Some(span);
                break;
            }
        }
    } else {
        let mut ph = [0u8; 56];
        let phentsize_u64 = u64::from(e_phentsize_u16);
        for i in 0..e_phnum_u16 {
            let Some(off) = u64::from(i).checked_mul(phentsize_u64).and_then(|delta| e_phoff.checked_add(delta)) else {
                break;
            };
            if pread_all(fd.fd(), &mut ph, off)? < 56 {
                break;
            }
            if let Some(span) = parse_elf64_pt_interp_phdr(&ph) {
                interp_span = Some(span);
                break;
            }
        }
    }
    let (off, len) = interp_span?;
    if len == 0 {
        return None;
    }
    let dst = out.get_mut(..len)?;
    let in_head_interp = match usize::try_from(off) {
        Ok(start) => start.checked_add(len).map(|end| (start, end)).filter(|&(_, end)| end <= head_n),
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::OffsetOverflow);
            None
        }
    };
    let read_n = if let Some((start, end)) = in_head_interp {
        dst.copy_from_slice(head.get(start..end)?);
        len
    } else {
        pread_all(fd.fd(), dst, off)?
    };
    let raw = out.get(..read_n)?;
    let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
    match core::str::from_utf8(raw.get(..end)?) {
        Ok(s) if !s.is_empty() => Some(s),
        Ok(_) => None,
        Err(err) => {
            bstd::error::ignored(err, NixInterpIgnore::InvalidPath);
            None
        }
    }
}

/// Grants single-file `READ_FILE | EXECUTE` (via Landlock `helpers`) on an ELF executable's
/// direct `/nix/store/.../ld-linux-*.so.*` `PT_INTERP` loader on NixOS Linux (never granting
/// `/nix/store` as a directory).
#[cfg(target_os = "linux")]
fn append_nix_elf_interp_helper(binary: &Path, push_helper: &mut dyn FnMut(&str)) {
    let mut interp_buf = [0u8; 512];
    let Some(interp) = read_elf64_pt_interp(binary, &mut interp_buf) else {
        return;
    };
    if interp.starts_with("/nix/store/") && Path::new(interp).is_file() {
        push_helper(interp);
    }
}

/// Appends the executable helper paths (and, on macOS, `/private/var/select` read folder)
/// required by OS confinement (Seatbelt / Landlock) to run a `#!/bin/sh` script such as
/// `pinned-rustc-<sha256>.sh`.
pub(crate) fn append_posix_sh_confinement(helpers: &mut Vec<String>, read_dirs: &mut Vec<String>) {
    let push_unique = |list: &mut Vec<String>, path: &str| {
        if !list.iter().any(|existing| existing == path) {
            list.push(path.to_owned());
        }
    };
    if Path::new("/bin/sh").exists() {
        push_unique(helpers, "/bin/sh");
        if let Ok(real_sh) = fs::canonicalize("/bin/sh")
            && let Some(s) = real_sh.to_str()
        {
            push_unique(helpers, s);
            #[cfg(target_os = "linux")]
            append_nix_elf_interp_helper(&real_sh, &mut |interp| push_unique(helpers, interp));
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
        if let Ok(selected) = fs::canonicalize("/private/var/select/sh")
            && selected.is_file()
            && let Some(s) = selected.to_str()
        {
            push_unique(helpers, s);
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
    host_given: &str,
    target_given: &str,
    env: impl IntoIterator<Item = (&'e str, &'e str)>,
) -> String {
    let env_pairs: Vec<(&'e str, &'e str)> = env.into_iter().collect();
    let host_fallback;
    let host: &str = if !host_given.is_empty() {
        host_given
    } else if let Some(&(_, v)) = env_pairs.iter().find(|&&(k, _)| k == "HOST") {
        v
    } else {
        host_fallback = format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS);
        host_fallback.as_str()
    };
    let target: &str = if !target_given.is_empty() {
        target_given
    } else if let Some(&(_, v)) = env_pairs.iter().find(|&&(k, _)| k == "TARGET") {
        v
    } else {
        host
    };
    let version_short = probe::version(false, host, Alloc::global());
    let version_verbose = probe::version(true, host, Alloc::global());
    let cfg_text = pinned_cfg_text(&env_pairs, target);
    let target_list_text = pinned_target_list_text(host, target);

    let mut out = String::with_capacity(
        PINNED_RUSTC_SH_BODY.len()
            + version_short.len()
            + version_verbose.len()
            + cfg_text.len()
            + target_list_text.len()
            + 256,
    );
    out.push_str("#!/bin/sh\n# Auto-generated zero-rustc pinned toolchain shim (Rule 1 + Rule 9).\nset -eu\nset -f\n");
    out.push_str("BLAZE_VERSION_SHORT=");
    out.push_str(&sh_single_quote(version_short.as_str()));
    out.push('\n');
    out.push_str("BLAZE_VERSION_VERBOSE=");
    out.push_str(&sh_single_quote(version_verbose.as_str()));
    out.push('\n');
    out.push_str("BLAZE_PINNED_CFG=");
    out.push_str(&sh_single_quote(&cfg_text));
    out.push('\n');
    out.push_str("BLAZE_TARGET_LIST=");
    out.push_str(&sh_single_quote(&target_list_text));
    out.push('\n');
    out.push_str("BLAZE_DEFAULT_TARGET=");
    out.push_str(&sh_single_quote(target));
    out.push('\n');
    out.push_str(PINNED_RUSTC_SH_BODY);
    out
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

#[cfg(test)]
mod pinned_rustc_tests {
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
        fs::create_dir_all(&path).expect("create test dir");
        TempDirGuard(fs::canonicalize(&path).unwrap_or(path))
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
    fn pinned_rustc_shim_runs_under_hermetic_native_build_script() {
        let base = fresh_dir("shim");
        let store = base.0.join("store");
        let manifest = base.0.join("pkg");
        let out_dir = base.0.join("out");
        fs::create_dir_all(&store).expect("create store");
        fs::create_dir_all(&manifest).expect("create manifest");
        fs::create_dir_all(&out_dir).expect("create out_dir");

        let (_world, fs_root) = crate::record::native_fs_root_for_test(&out_dir).expect("native fs root");
        let rt = ScriptRuntime::new(&store, blaze_own::Share::share(&fs_root)).expect("ScriptRuntime::new");
        let script = test_script(vec![
            ("CARGO_CFG_TARGET_ARCH".to_owned(), "aarch64".to_owned()),
            ("CARGO_CFG_TARGET_OS".to_owned(), "macos".to_owned()),
            ("CARGO_CFG_UNIX".to_owned(), String::new()),
            ("CARGO_MANIFEST_DIR".to_owned(), "/package".to_owned()),
            ("OUT_DIR".to_owned(), "/target/debug/build/demo-0/out".to_owned()),
            ("RUSTC".to_owned(), "rustc".to_owned()),
        ]);

        let shim = rt.stage_pinned_rustc_shim("demo 0.1.0", &script).expect("stage pinned-rustc shim");
        let shim_name = shim.file_name().and_then(|n| n.to_str()).expect("shim filename");
        assert!(shim_name.starts_with("pinned-rustc-") && shim_name.ends_with(".sh"), "unexpected shim name: {shim_name}");
        assert_eq!(fs::metadata(&shim).expect("shim meta").mode() & 0o777, 0o755);
        assert_eq!(
            rt.stage_pinned_rustc_shim("demo 0.1.0", &script).expect("second stage hits cache"),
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
tlist="$("$RUSTC" --print=target-list)"
fnames="$("$RUSTC" --print=file-names --crate-name demo --crate-type=lib)"
printf '#![no_std]\n' | "$RUSTC" --crate-name probe0 --crate-type=lib --emit=metadata -o "$OUT_DIR/probe.rmeta" -
if printf '#![no_std]\n' | "$RUSTC" --crate-name probe1 --crate-type=lib --emit=metadata --edition=9999 - 2>/dev/null; then
    exit 42
fi
if printf '#![feature(backtrace)]\n' | "$RUSTC" --crate-name probe2 --crate-type=lib --emit=metadata - 2>/dev/null; then
    exit 43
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
        fs::write(&build_script, probe_body).expect("write test build script");
        fs::set_permissions(&build_script, fs::Permissions::from_mode(0o755)).expect("chmod build script");

        let shim_str = shim.to_string_lossy().into_owned();
        let shim_parent = shim.parent().expect("shim parent");
        let res = run_native_build_script(
            &fs_root,
            &build_script,
            &manifest,
            &out_dir,
            &[shim_parent],
            &[("RUSTC", shim_str.as_str())],
            Duration::from_secs(15),
        )
        .expect("pinned-rustc.sh must run cleanly inside run_native_build_script");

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
        let loaded = rt.load("demo 0.1.0", probe_body).expect("load script");
        let script_no_rustc = test_script(vec![
            ("CARGO_CFG_TARGET_ARCH".to_owned(), "aarch64".to_owned()),
            ("CARGO_CFG_TARGET_OS".to_owned(), "macos".to_owned()),
            ("CARGO_MANIFEST_DIR".to_owned(), "/package".to_owned()),
            ("OUT_DIR".to_owned(), "/target/debug/build/demo-0/out".to_owned()),
        ]);
        let alloc = blaze_own::testing::heap().alloc();
        let ran = rt
            .fresh(&loaded, script_no_rustc, ContentId::default(), alloc)
            .expect("ScriptRuntime::fresh must inject pinned RUSTC shim even when omitted");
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
        use blaze_own::{AString, AVec, String as OwnString, Vec as OwnVec};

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
            fs::create_dir_all(dir).expect("create test dir");
        }
        let canon = |p: &std::path::Path| fs::canonicalize(p).expect("canonicalize").to_str().expect("UTF-8").to_owned();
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
        fs::write(&script_bin, body).expect("write script.bin");
        fs::set_permissions(&script_bin, fs::Permissions::from_mode(0o755)).expect("chmod script.bin");
        let program = canon(&script_bin);

        let alloc = blaze_own::testing::heap().alloc();
        let mut vars: AVec<'_, (AString<'_>, AString<'_>)> = OwnVec::new_in(alloc);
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
        let (_fs_io, fs_root) = crate::record::native_fs_root_for_test(super::Path::new(&out)).expect("native fs root");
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
        let ran = run_script(&native, alloc).expect("confined native_script::run_script must answer $RUSTC --version");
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
            .expect("read store/build-script")
            .filter_map(Result::ok)
            .find(|entry| {
                entry
                    .file_name()
                    .to_str()
                    .is_some_and(|n| n.starts_with("pinned-rustc-") && n.ends_with(".sh"))
            })
            .expect("pinned-rustc-<sha256>.sh must be staged under <store>/build-script/");
        assert_eq!(fs::metadata(staged_shim.path()).expect("shim meta").mode() & 0o777, 0o755);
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
        fs::create_dir_all(&manifest).expect("mkdir manifest");
        fs::create_dir_all(&out).expect("mkdir out");
        fs::write(
            &bin,
            "#!/bin/sh\necho \"cargo:rustc-env=DET=${LANG}:${LC_ALL}:${SOURCE_DATE_EPOCH}:${TZ}:${ZERO_AR_DATE}\"\n",
        )
        .expect("write script");
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("chmod script");

        let (_world, fs_root) = crate::record::native_fs_root_for_test(&out).expect("native fs root");
        let res = run_native_build_script(&fs_root, &bin, &manifest, &out, &[], &[], Duration::from_secs(30))
            .expect("run_native_build_script");
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
        assert!(
            res.rustc_envs.iter().any(|(k, v)| k == "DET" && v == "C:C:0:UTC0:1"),
            "expected DET=C:C:0:UTC0:1, got {:?}",
            res.rustc_envs
        );
    }
}
