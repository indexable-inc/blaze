//! The blaze a harness measures, behind one interface: `harness/v2/engine.py` ported whole
//! (docs/plan/design/scripts.md, "The engine and the report"), with what it takes from
//! `harness/storelib.py` (`Layout`, `work_dir`, `blaze status --json`).
//!
//! Every harness takes, in its typed input, an `engine` ([`EngineSpec`]):
//!
//! ```text
//! {"kind": "v2", "blaze": "target/release/blaze"}
//! ```
//!
//! and does everything through [`Engine`]. Builds, runs and tests go through the `blaze`
//! command line. What only an engine's insides can say is a method here. Python's two exceptions
//! are [`Fault`]: `Unmeasurable` (the engine has no answer, a failure of the run) and `Failed` (a
//! step the harness could not do, an error of the run, never a finding about the compiler).
//! Every message is the Python's, word for word.
//!
//! Not here yet: `digest`, `digests` and `outputs`, which hash with BLAKE3; they come with the
//! first harness that uses them (`proof.py`).

use std::{
    collections::BTreeMap,
    io::Read,
    path::{Path, PathBuf},
    sync::Mutex,
    time::{Duration, Instant},
};

use crate::{
    input::{Fields, Input, InputError},
    json::{self, Map, Value},
    pyfmt::{repr, repr_str},
    pyjson::dumps,
    pystr,
};

mod process;
mod status;
mod storage;
#[cfg(test)]
mod tests;

use self::process::run_to_end;
pub(crate) use self::process::{Ended, Unran, capture};
pub use self::process::{Ran, argv, cargo, first_chars, last_chars, reference_env, repr_cut, run, scrubbed, text};
pub use self::status::{
    BlazeStatus, DaemonStatus, Mark, Table, Work, blaze_status, blaze_status_of, json_answer,
    report_lines, required, work_count, worked_lines,
};
pub(crate) use self::storage::unique;
use self::storage::{make_dirs, remove_file_if_there, remove_tree};
pub use self::storage::{
    CLONES, Layout, build_dir_name, cannot_clone, default_build_dir, empty_home, layout, seed_store, store_of,
    work_bases, work_dir,
};

/// The environment of a command: every variable, by name.
pub type Env = BTreeMap<String, String>;

/// Format version expected in `blaze status --json`.
pub const STATUS_FORMAT: i64 = 1;

/// `.exe` on Windows, else nothing: a program's file name.
pub const EXE: &str = if cfg!(windows) { ".exe" } else { "" };

/// Read from the caller's environment by cargo, rustc or blaze, and set by the harness alone.
pub const SCRUBBED: &[&str] = &[
    "RUSTFLAGS",
    "CARGO_ENCODED_RUSTFLAGS",
    "RUSTDOCFLAGS",
    "RUSTC",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "CARGO_TARGET_DIR",
    "CARGO_BUILD_TARGET",
    "CARGO_BUILD_JOBS",
    "CARGO_INCREMENTAL",
    "BLAZE_HOME",
    "BLAZE_BIN",
    "BLAZE_BACKEND",
    "BLAZE_OPT",
    "BLAZE_EMIT",
    // A memory limit nothing reads any more (the daemon's is BLAZE_DAEMON_MEMORY_GB, which a
    // caller keeps): dropped so a stale export says nothing.
    "BLAZE_MEMORY_BUDGET",
    // Where the socket goes without BLAZE_HOME (blaze_api::client::home); every command here has one.
    "XDG_RUNTIME_DIR",
];

/// The commands whose request ends in `Response::Work` (crates/blaze-api/src/build.rs), which
/// the command line prints under `--message-format=json` as a `blaze-work` line.
pub const WORKING: &[&str] = &["build", "test", "run"];
pub const WORK_COUNTS: &[&str] = &["reran", "green", "compiled", "found", "critical_path_us"];

pub const DEV_BACKENDS: &[&str] = &["default", "stencil", "cranelift"];

/// What the v2 daemon lacks for a forced dev backend; [`Engine::of`] refuses one until it has it.
pub const DEV_BACKEND_MISSING: &str = concat!(
    "the v2 daemon has no setting for the dev tier's backend yet: cargo's `codegen-backend` profile key ",
    "(`-Zcodegen-backend --config 'profile.dev.codegen-backend=\"stencil\"'`) is parsed by blaze-manifest and ",
    "not read into `blaze_codegen::plan::Policy`, which compiles opt-level 0 and 1 with Cranelift whatever it says; ",
    "requested in fed1eb428d:docs/v2/requests/requests-backend-axis.md (codegen: `Profile::codegen_backend` in plan.rs; cargo: ",
    "`serve/unit/codegen.rs::policy` reading it; coordinator: blaze-manifest's `-Zcodegen-backend` gate)"
);

/// The commands the v2 scripts run, each as `blaze --help` lists it (crates/blaze-cargo/src/cli.rs,
/// `HELP`): the preflight refuses a binary that lists one of them otherwise.
pub const HELP_LISTS: &[&str] = &[
    "build",
    "check",
    "run",
    "test",
    "stop",
    "status",
    "toolchain",
    "daemon",
    "codegen-inputs --format=json",
    "trace --out PATH",
    "tables --format=json",
    "debug sql",
];

/// The checkout root: walks upward from this crate's `CARGO_MANIFEST_DIR` to the workspace
/// root marker (`Cargo.toml` + `crates/`), regardless of crate nesting depth.
pub fn root() -> PathBuf {
    crate::repo_root()
}

/// The pinned nightly (`tools/pins/toolchain`, read at compile time by blaze-pins).
pub fn toolchain() -> String {
    blaze_pins::TOOLCHAIN.to_owned()
}

/// What went wrong, as the Python raised it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fault {
    /// What was asked has no answer in this engine.
    Unmeasurable(String),
    /// A step the harness could not do, said whole: the command, its status, what it said.
    Failed(String),
    /// An `OSError` the Python let through, as `f"{type(e).__name__}: {e}"` says it.
    Os(String),
}

impl Fault {
    /// The message, as `str(e)` gives it (an `Os` with its type's name in front).
    pub fn said(&self) -> &str {
        match self {
            Fault::Unmeasurable(it) | Fault::Failed(it) | Fault::Os(it) => it,
        }
    }

    /// An I/O error as `f"{type(e).__name__}: {e}"` prints Python's, `path` its file name.
    pub fn os(e: &std::io::Error, path: &Path) -> Fault {
        Fault::Os(format!("{}: {}", os_error_name(e), crate::os_error(e, &path.display().to_string())))
    }
}

/// [`Fault::os`] of an error about `path`, for `map_err`.
pub fn os_at(path: &Path) -> impl FnOnce(std::io::Error) -> Fault + '_ {
    move |e| Fault::os(&e, path)
}

/// The name of the `OSError` subclass Python raises for `e`.
pub fn os_error_name(e: &std::io::Error) -> &'static str {
    match e.raw_os_error() {
        Some(2) => "FileNotFoundError",
        Some(17) => "FileExistsError",
        Some(1 | 13) => "PermissionError",
        Some(20) => "NotADirectoryError",
        Some(21) => "IsADirectoryError",
        None | Some(_) => "OSError",
    }
}

fn failed<T>(message: String) -> Result<T, Fault> {
    Err(Fault::Failed(message))
}

/// The `engine` field of every script's input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EngineSpec {
    pub kind: String,
    /// The `blaze` command line client.
    pub blaze: String,
    pub backend: String,
    /// The backend of every function the dev tier compiles: "default" leaves it to blaze, the
    /// others force it.
    pub dev_backend: String,
}

impl Input for EngineSpec {
    const FIELDS: &'static [&'static str] = &["kind", "blaze", "backend", "dev_backend"];

    fn parse(f: &Fields<'_>) -> Result<EngineSpec, InputError> {
        Ok(EngineSpec {
            kind: f.one_of("kind", &["v2"], None)?,
            blaze: f.str("blaze", None)?,
            backend: f.one_of("backend", &["cranelift", "llvm"], Some("cranelift"))?,
            dev_backend: f.one_of("dev_backend", DEV_BACKENDS, Some("default"))?,
        })
    }
}

impl EngineSpec {
    /// `dataclasses.asdict(spec)`.
    pub fn to_value(&self) -> Value {
        crate::json!({"kind": self.kind, "blaze": self.blaze, "backend": self.backend, "dev_backend": self.dev_backend})
    }
}

fn utf8_path(path: &Path) -> Result<&str, Fault> {
    path.to_str().ok_or_else(|| Fault::Failed(format!("non-UTF-8 path: {path:?}")))
}

fn shown(path: &Path) -> String {
    path.display().to_string()
}

/// Where two files first differ: the byte offset and the two bytes, or which is longer, or
/// "the same". A megabyte of each at a time.
pub fn first_difference(a: &Path, b: &Path) -> Result<String, Fault> {
    fn fill(f: &mut std::fs::File, buffer: &mut [u8]) -> std::io::Result<usize> {
        let mut got = 0;
        while got < buffer.len() {
            let n = f.read(&mut buffer[got..])?;
            if n == 0 {
                break;
            }
            got += n;
        }
        Ok(got)
    }
    let size = 1 << 20;
    let (mut x, mut y) = (vec![0u8; size], vec![0u8; size]);
    let mut fa = std::fs::File::open(a).map_err(|e| Fault::os(&e, a))?;
    let mut fb = std::fs::File::open(b).map_err(|e| Fault::os(&e, b))?;
    let mut at = 0u128;
    loop {
        let nx = fill(&mut fa, &mut x).map_err(|e| Fault::os(&e, a))?;
        let ny = fill(&mut fb, &mut y).map_err(|e| Fault::os(&e, b))?;
        let n = nx.min(ny);
        if let Some(i) = (0..n).find(|&i| x[i] != y[i]) {
            return Ok(format!("byte {:#x}: {:#04x} against {:#04x}", at + i as u128, x[i], y[i]));
        }
        if nx != ny {
            return Ok(format!("one ends at byte {:#x}", at + n as u128));
        }
        if nx == 0 {
            return Ok("the same".to_owned());
        }
        at += nx as u128;
    }
}

/// The `blaze-v2-proof` binary built beside the blaze at `blaze`.
pub fn proof_beside(blaze: &str) -> PathBuf {
    Path::new(blaze).parent().unwrap_or(Path::new("")).join(format!("blaze-v2-proof{EXE}"))
}

// Resolve relative inputs before changing the child's working directory. In particular,
// the executable must be the file we inspected, never a PATH lookup or a file in the tree.
fn absolute_argument(path: &Path) -> Result<String, Fault> {
    let absolute = std::path::absolute(path).map_err(os_at(path))?;
    Ok(utf8_path(&absolute)?.to_owned())
}

fn proof_answer(step: &str, proof: &Path, cwd: &Path, given: &Value) -> Result<(i32, Value), Fault> {
    let executable = absolute_argument(proof)?;
    if !Path::new(&executable).is_file() {
        return failed(format!("{step}: no `blaze-v2-proof` at {executable}"));
    }
    match run_to_end(&[executable, dumps(given)], cwd, &scrubbed(), 600.0) {
        Err(Unran::Start(e)) => failed(format!("{step}: starting `blaze-v2-proof`: {e}")),
        Err(Unran::After { what, error }) => failed(format!("{step}: {what}: {error}")),
        Ok(Ended::TimedOut { .. }) => failed(format!("{step}: `blaze-v2-proof` timed out")),
        Ok(Ended::Exited { status, stdout, .. }) => {
            if status != 0 && status != 1 {
                return failed(format!("{step}: `blaze-v2-proof` exited {status}"));
            }
            let answer = json::parse_bytes(&stdout)
                .map_err(|e| Fault::Failed(format!("{step}: invalid proof JSON: {e}")))?;
            Ok((status, answer))
        }
    }
}

/// The BLAKE3 hash of a source tree, from `blaze-v2-proof` at `proof`
/// (`blaze_v2_proof::tree`); the directories named in `skip` at the top are left out.
pub fn tree_digest(root: &Path, skip: &[String], proof: &Path) -> Result<String, Fault> {
    let tree = absolute_argument(root)?;
    let given = crate::json!({"tree": tree, "skip": skip});
    let step = format!("tree digest of {}", shown(root));
    let (status, said) = proof_answer(&step, proof, root, &given)?;
    if status != 0 {
        return failed(format!("{step}: `blaze-v2-proof` exited {status}"));
    }
    let Some(digest) = said.get("digest").and_then(Value::as_str) else {
        return failed(format!("{step}: `blaze-v2-proof` printed no digest"));
    };
    if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_hexdigit()) {
        return failed(format!("{step}: expected a 64-hex-digit BLAKE3 digest"));
    }
    Ok(digest.to_ascii_lowercase())
}

/// [`first_difference`]'s answer, worded as it words it, found by `blaze-v2-proof` at `proof`
/// (`blaze_v2_proof::bytes`), then the two bytes at that offset read.
pub fn first_difference_by(proof: &Path, a: &Path, b: &Path) -> Result<String, Fault> {
    let step = format!("where {} and {} first differ", shown(a), shown(b));
    let first = absolute_argument(a)?;
    let second = absolute_argument(b)?;
    let given = crate::json!({"first": first, "second": second});
    let cwd = Path::new(&first).parent().ok_or_else(|| Fault::Failed(format!("{step}: missing parent directory")))?;
    let (status, said) = proof_answer(&step, proof, cwd, &given)?;
    let Some(difference) = said.get("differs_at") else {
        return failed(format!("{step}: `blaze-v2-proof` printed no `differs_at`"));
    };
    if difference.is_null() && status == 0 {
        return Ok("the same".to_owned());
    }
    let Some(at) = difference.as_u64() else {
        return failed(format!("{step}: invalid `differs_at` for exit status {status}"));
    };
    let byte_at = |path: &Path| -> Result<Option<u8>, Fault> {
        use std::io::{Seek, SeekFrom};
        let mut f = std::fs::File::open(path).map_err(|e| Fault::os(&e, path))?;
        if at > f.metadata().map_err(os_at(path))?.len() {
            return failed(format!("{step}: offset {at:#x} is past the end of {}", shown(path)));
        }
        f.seek(SeekFrom::Start(at)).map_err(|e| Fault::os(&e, path))?;
        let mut one = [0u8; 1];
        let n = f.read(&mut one).map_err(|e| Fault::os(&e, path))?;
        Ok((n == 1).then_some(one[0]))
    };
    match (byte_at(Path::new(&first))?, byte_at(Path::new(&second))?) {
        (Some(x), Some(y)) if x != y => Ok(format!("byte {at:#x}: {x:#04x} against {y:#04x}")),
        (None, Some(_)) | (Some(_), None) => Ok(format!("one ends at byte {at:#x}")),
        (Some(_), Some(_)) | (None, None) => failed(format!("{step}: files agree at reported offset {at:#x}")),
    }
}

/// What blaze says its toolchain is (`blaze toolchain --json`), for a result to name.
pub fn toolchain_identity(blaze: &Path, env: &Env) -> Result<String, Fault> {
    let step = format!("`{} toolchain --json`", shown(blaze));
    // A bare program name uses PATH. Anchor explicit paths before switching to the root.
    let program = if utf8_path(blaze)?.contains('/') { absolute_argument(blaze)? } else { utf8_path(blaze)?.to_owned() };
    let words = vec![program, "toolchain".to_owned(), "--json".to_owned()];
    Ok(pystr::strip(&run(&step, &words, &root(), env, 900.0, true)?.stdout).to_owned())
}

/// Whether `blaze --help`'s text `listed` has a line for the command `name`: the line starts
/// with it, whole (`build, b`, `debug sql QUERY`; `tables` is not `tables-of`).
pub fn help_lists(listed: &str, name: &str) -> bool {
    pystr::splitlines(listed).into_iter().any(|line| {
        let text = pystr::strip(line);
        text.starts_with(name) && (text.len() == name.len() || matches!(text.as_bytes()[name.len()], b' ' | b','))
    })
}

/// The cargo profile `blaze COMMAND ARGS` builds with, as cargo picks it: `--profile`,
/// `--release`, else `test` for `test` and `bench` for `bench`, else `dev`.
pub fn profile_of(command: &str, args: &[String]) -> String {
    let words = match args.iter().position(|it| it == "--") {
        Some(at) => &args[..at],
        None => args,
    };
    let mut named: Option<String> = None;
    for (at, word) in words.iter().enumerate() {
        if word == "--release" || word == "-r" {
            named = named.or_else(|| Some("release".to_owned()));
        } else if word == "--profile" && at + 1 < words.len() {
            named = Some(words[at + 1].clone());
        } else if let Some(rest) = word.strip_prefix("--profile=") {
            named = Some(rest.to_owned());
        }
    }
    named.unwrap_or_else(|| match command {
        "test" => "test".to_owned(),
        "bench" => "bench".to_owned(),
        _ => "dev".to_owned(),
    })
}

/// `args` of `blaze COMMAND`, with the dev tier forced to `dev_backend` through cargo's own
/// setting, before any `--`; "default" and a command that compiles nothing leave them as they are.
pub fn dev_backend_args(dev_backend: &str, command: &str, args: &[String]) -> Vec<String> {
    if dev_backend == "default" || !WORKING.contains(&command) {
        return args.to_vec();
    }
    let profile = profile_of(command, args);
    let forced =
        ["-Zcodegen-backend".to_owned(), "--config".to_owned(), format!("profile.{profile}.codegen-backend=\"{dev_backend}\"")];
    let at = args.iter().position(|it| it == "--").unwrap_or(args.len());
    let mut out = args[..at].to_vec();
    out.extend(forced);
    out.extend_from_slice(&args[at..]);
    out
}

/// `json.dumps(value, sort_keys=True)`.
pub fn dumps_sorted(value: &Value) -> String {
    crate::pyjson::dumps_sort_keys(value)
}

pub fn platform_name() -> &'static str {
    match std::env::consts::OS {
        "linux" => "linux",
        "macos" => "macos",
        "windows" => "windows",
        other => other,
    }
}

/// What each build, test and run through [`Engine::build`] did, by its daemon's home.
#[derive(Debug, Default)]
struct Records {
    /// Its label and its `blaze-work` line, or None where it printed none.
    worked: BTreeMap<String, Vec<(String, Option<Map>)>>,
    /// Beside each of those, the `blaze-report` lines the command printed.
    reported: BTreeMap<String, Vec<Vec<String>>>,
    /// Every command through `build`, in order: its step and its seconds.
    took: Vec<(String, f64)>,
}

/// The blaze under test: blaze v2, one daemon per machine whose only interface is the agent API;
/// the command line is its client. Every build is its own, so a build that exits 0 was blaze's.
/// Shared by threads as the Python's is under the GIL: its records sit behind a lock.
#[derive(Debug)]
pub struct Engine {
    pub spec: EngineSpec,
    /// The client, its path resolved.
    pub blaze: PathBuf,
    /// `blaze --version`'s line, once the preflight has asked.
    pub version: String,
    records: Mutex<Records>,
}

/// [`real_path`]: the real path, or `abspath` of a path that is not there.
fn real_or_lexical(path: &Path) -> Result<PathBuf, Fault> {
    match std::fs::canonicalize(path) {
        Ok(real) => Ok(real),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(PathBuf::from(crate::pypath::abspath(&shown(path)))),
        Err(e) => Err(Fault::os(&e, path)),
    }
}

impl Engine {
    /// The engine of `spec`, its assumptions about the binary checked (the preflight).
    pub fn of(spec: &EngineSpec) -> Result<Engine, Fault> {
        let blaze = std::fs::canonicalize(&spec.blaze).map_err(os_at(Path::new(&spec.blaze)))?;
        utf8_path(&blaze)?;
        if !blaze.is_file() {
            return failed(format!("engine.blaze: no file {}", shown(&blaze)));
        }
        if spec.backend != "cranelift" {
            return failed(format!(
                "engine.backend {}: v2 picks each unit's backend from its profile (opt-level), and BLAZE_BACKEND, BLAZE_OPT and BLAZE_EMIT are gone: the code generator refuses every unit while one is set (CHANGES_CODE in crates/hir-ty-codegen/v2/backend.rs); build with `--release` for LLVM",
                repr_str(&spec.backend)
            ));
        }
        if spec.dev_backend != "default" {
            return failed(format!("engine.dev_backend {}: {DEV_BACKEND_MISSING}", repr_str(&spec.dev_backend)));
        }
        let mut eng = Engine { spec: spec.clone(), blaze, version: String::new(), records: Mutex::default() };
        eng.preflight()?;
        Ok(eng)
    }

    pub fn kind(&self) -> &str {
        &self.spec.kind
    }

    fn records(&self) -> std::sync::MutexGuard<'_, Records> {
        // A thread that panicked holding it left whole records: each push is one statement.
        self.records.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// The environment of a `blaze` command whose daemon lives in `home`; the build directory is
    /// the daemon's default under the home unless `target` is given (`CARGO_TARGET_DIR`).
    pub fn env(&self, home: &Path, target: Option<&Path>, extra: &[(&str, &str)]) -> Result<Env, Fault> {
        make_dirs(home, true).map_err(|e| Fault::os(&e, home))?;
        let mut env = scrubbed();
        env.insert("BLAZE_HOME".to_owned(), utf8_path(home)?.to_owned());
        env.insert("BLAZE_STATS".to_owned(), "1".to_owned());
        let dir = self.blaze.parent().filter(|p| p.is_absolute())
            .ok_or_else(|| Fault::Failed("expected an absolute engine path".to_owned()))?;
        let inherited = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(dir.to_owned()).chain(std::env::split_paths(&inherited).filter(|p| !p.as_os_str().is_empty()));
        let path = std::env::join_paths(paths).map_err(|e| Fault::Failed(format!("building PATH: {e}")))?;
        env.insert("PATH".to_owned(), path.into_string().map_err(|_| Fault::Failed("non-UTF-8 PATH".to_owned()))?);
        if let Some(target) = target {
            env.insert("CARGO_TARGET_DIR".to_owned(), utf8_path(target)?.to_owned());
        }
        for (k, v) in extra {
            env.insert((*k).to_owned(), (*v).to_owned());
        }
        Ok(env)
    }

    /// `blaze COMMAND ARGS` in `ws`.
    pub fn command(&self, step: &str, command: &str, args: &[String], ws: &Path, env: &Env, timeout: f64) -> Result<Ran, Fault> {
        let mut words = vec![utf8_path(&self.blaze)?.to_owned(), command.to_owned()];
        words.extend_from_slice(args);
        run(step, &words, ws, env, timeout, false)
    }

    pub fn stop(&self, ws: &Path, env: &Env) -> Result<(), Fault> {
        self.command("stopping the daemon", "stop", &[], ws, env, 300.0)?.checked("stopping the daemon").map(|_| ())
    }

    /// Where the builds of `ws` under `env` put their outputs: the `CARGO_TARGET_DIR` `env`
    /// names, else the daemon's default for `ws` under its home.
    pub fn build_dir(&self, ws: &Path, env: &Env) -> Result<PathBuf, Fault> {
        if let Some(named) = env.get("CARGO_TARGET_DIR").filter(|it| !it.is_empty()) {
            return Ok(PathBuf::from(named));
        }
        default_build_dir(Path::new(env.get("BLAZE_HOME").map_or("", String::as_str)), ws)
    }

    /// What this harness assumes of the binary, held to the binary before any build; each miss
    /// is a `Failed` naming the assumption and what the binary said instead.
    fn preflight(&mut self) -> Result<(), Fault> {
        // The probe's home holds a daemon socket: under the short `/tmp` where there is one, as
        // engine.py chose. The error names the directory.
        let tmp = work_bases()[0].join(unique("bz-pre-"));
        make_dirs(&tmp, false).map_err(os_at(&tmp))?;
        let answer = self.preflight_in(&tmp);
        remove_tree(&tmp)?;
        answer
    }

    fn preflight_in(&mut self, tmp: &Path) -> Result<(), Fault> {
        // The directory was just made: a real path that cannot be read is said, never the
        // path as given (the layout check below compares real paths).
        let home = std::fs::canonicalize(tmp).map_err(|e| Fault::os(&e, tmp))?.join("h");
        let env = self.env(&home, None, &[])?;
        let blaze = shown(&self.blaze);
        let what = format!("preflight of {blaze}");
        let said = run(&format!("{what}: `blaze --version`"), &[blaze.clone(), "--version".to_owned()], &home, &env, 60.0, true)?.stdout;
        let words = pystr::split_whitespace(&said);
        if words.len() < 2 || words[0] != "blaze" {
            return failed(format!("{what}: `blaze --version` said {}, not `blaze <version> ...`", repr_str(pystr::strip(&said))));
        }
        self.version = pystr::strip(&said).to_owned();
        let version = self.version.clone();
        let listed = run(&format!("{what}: `blaze --help`"), &[blaze.clone(), "--help".to_owned()], &home, &env, 60.0, true)?.stdout;
        let missing: Vec<String> =
            HELP_LISTS.iter().filter(|name| !help_lists(&listed, name)).map(|name| format!("`{name}`")).collect();
        if !missing.is_empty() {
            return failed(format!(
                "{what} ({version}): `blaze --help` lists no {}, which the harness runs (engine.py and the scripts over it); the harness is written against another blaze's commands",
                missing.join(", ")
            ));
        }
        let status = blaze_status(&blaze, &env, &home, 60.0).map_err(|(_, e)| {
            Fault::Failed(format!("{what} ({version}): `blaze status --json` with BLAZE_HOME={}: {e}", shown(&home)))
        })?;
        if let Some(daemon) = &status.daemon {
            return failed(format!("{what}: a daemon (pid {}) answers in the new home {}", daemon.pid, shown(&home)));
        }
        let want = layout(&home);
        for (name, got, wanted) in
            [("home", &status.home, &want.home), ("state", &status.state, &want.state), ("socket", &status.socket, &want.socket)]
        {
            if real_path(Path::new(got))? != real_path(wanted)? {
                return failed(format!(
                    "{what} ({version}): with BLAZE_HOME={}, `blaze status --json` says its {name} is {got}, and the harness lays out {} (storelib.layout): the daemon's rule for where it keeps things moved, and the layout has to follow it",
                    shown(&home),
                    shown(wanted)
                ));
            }
        }
        Ok(())
    }

    /// None when blaze built what `ran` asked for; otherwise who did, and why. v2 has no path to
    /// cargo, so always None.
    pub fn not_blazes(&self, _ran: &Ran) -> Option<String> {
        None
    }

    /// `blaze COMMAND ARGS` (build, run, test, check), with what it did recorded by its home. A
    /// command that fails is returned as it is; what it said is the caller's to compare.
    pub fn build(&self, step: &str, ws: &Path, env: &Env, args: &[String], command: &str, timeout: f64) -> Result<Ran, Fault> {
        let args = dev_backend_args(&self.spec.dev_backend, command, args);
        let ran = self.command(step, command, &args, ws, env, timeout)?;
        let home = env.get("BLAZE_HOME").cloned().unwrap_or_default();
        let mut records = self.records();
        records.took.push((step.to_owned(), ran.seconds));
        if WORKING.contains(&command) {
            let mut words = vec!["blaze".to_owned(), command.to_owned()];
            words.extend(args.iter().cloned());
            let label = format!("{step} (`{}`)", words.join(" "));
            let mut lines = if args.iter().any(|it| it == "--message-format=json") { worked_lines(&ran.stdout) } else { Vec::new() };
            if lines.len() > 1 {
                return failed(format!("{label}: {} `blaze-work` lines; a request reports what it did once", lines.len()));
            }
            let line = lines.pop();
            records.worked.entry(home.clone()).or_default().push((label, line));
            records.reported.entry(home).or_default().push(report_lines(&ran.stdout));
        }
        drop(records);
        Ok(ran)
    }

    /// `build` with no arguments, the command `build` and the default timeout.
    pub fn build_plain(&self, step: &str, ws: &Path, env: &Env) -> Result<Ran, Fault> {
        self.build(step, ws, env, &[], "build", 7200.0)
    }

    /// Every command through `build`, in order: its step and its seconds.
    pub fn took(&self) -> Vec<(String, f64)> {
        self.records().took.clone()
    }

    /// Seconds until the daemon has `ws` loaded and can serve it: `blaze status --json`'s
    /// `daemon` asked until it is there.
    pub fn wait_ready(&self, ws: &Path, env: &Env, timeout: f64) -> Result<f64, Fault> {
        let began = Instant::now();
        let mut said = "it was not asked".to_owned();
        let blaze = shown(&self.blaze);
        let limit = Duration::try_from_secs_f64(timeout).map_err(|e| Fault::Failed(format!("invalid ready timeout: {e}")))?;
        while began.elapsed() < limit {
            let left = limit.saturating_sub(began.elapsed());
            match blaze_status(&blaze, env, ws, left.as_secs_f64().min(300.0)) {
                Ok(status) if status.daemon.is_some() => return Ok(began.elapsed().as_secs_f64()),
                Ok(_) => said = "`blaze status --json` says no daemon is running".to_owned(),
                Err((name, e)) => said = format!("{name}: {e}"),
            }
            std::thread::sleep(Duration::from_millis(100).min(limit.saturating_sub(began.elapsed())));
        }
        failed(format!("the daemon did not answer `blaze status --json` for {} in {timeout:.0} s: {said}", shown(ws)))
    }

    /// Where the record of what the daemon of `home` did is now.
    pub fn mark(&self, home: &Path) -> Mark {
        let n = self.records().worked.get(&shown(home)).map_or(0, Vec::len);
        Mark { sizes: BTreeMap::from([("requests".to_owned(), n)]) }
    }

    /// What the builds since `mark` did.
    pub fn work_since(&self, home: &Path, mark: &Mark) -> Result<Work, Fault> {
        let key = shown(home);
        let from = mark.sizes.get("requests").copied().unwrap_or(0);
        let records = self.records();
        let since: Vec<(String, Option<Map>)> =
            records.worked.get(&key).map(|all| all.iter().skip(from).cloned().collect()).unwrap_or_default();
        let reports: Vec<String> =
            records.reported.get(&key).map(|all| all.iter().skip(from).flatten().cloned().collect()).unwrap_or_default();
        drop(records);
        if since.is_empty() {
            return failed(format!("what the daemon of {key} did: no build, test or run since the mark"));
        }
        let mut lines: Vec<(&str, &Map)> = Vec::new();
        for (label, line) in &since {
            lines.push((label, required(label, line.as_ref())?));
        }
        let total = |field: &str| -> Result<u64, Fault> {
            let mut sum = 0u64;
            for (label, line) in &lines {
                sum = sum.checked_add(work_count(label, line, field)?)
                    .ok_or_else(|| Fault::Failed(format!("{label}: total {field} exceeds u64")))?;
            }
            Ok(sum)
        };
        let mut links: Vec<(&str, &Map)> = Vec::new();
        for (label, line) in &lines {
            let items: &[Value] = match line.get("links") {
                None => &[],
                Some(value) => value.as_list().ok_or_else(|| Fault::Failed(format!("{label}: expected a list of links")))?,
            };
            for it in items {
                let Value::Map(it) = it else {
                    return failed(format!("{label}: expected a link object"));
                };
                if it.get("how").and_then(Value::as_str).is_none() || it.get("path").and_then(Value::as_str).is_none() {
                    return failed(format!("{label}: expected link method and path"));
                }
                links.push((label, it));
            }
        }
        let how = |it: &Map| it.get("how").and_then(Value::as_str).map(str::to_owned);
        let path = |it: &Map| crate::pyfmt::py_str(it.get("path").unwrap_or(&Value::Null));
        let link = if let Some((label, it)) = links.iter().find(|(_, it)| how(it).as_deref() == Some("full")) {
            let why: Vec<String> =
                it.get("why").and_then(Value::as_list).into_iter().flatten().map(crate::pyfmt::py_str).collect();
            format!("placed whole: {label}: {} ({})", path(it), why.join(", "))
        } else if let Some((label, it)) = links.iter().find(|(_, it)| how(it).as_deref() == Some("first")) {
            format!("first link: {label}: {}", path(it))
        } else if lines.iter().any(|(_, line)| line.get("link").and_then(Value::as_str) == Some("placed")) {
            "placed".to_owned()
        } else {
            "patched in place".to_owned()
        };
        let mut said: Vec<String> = lines.iter().map(|(_, line)| dumps_sorted(&Value::Map((*line).clone()))).collect();
        said.extend(reports.iter().cloned());
        Ok(Work {
            compiled: Some(total("compiled")?),
            reran: Some(total("reran")?),
            found: Some(total("found")?),
            link: Some(link),
            said: said.join("\n"),
            green: Some(total("green")?),
            reports: Some(reports.len() as u64),
            causes: reports,
        })
    }

    /// The input of every function's code generation in the last build of `ws`, by the
    /// instance's content key (`blaze codegen-inputs --format=json`).
    pub fn codegen_inputs(&self, ws: &Path, env: &Env) -> Result<BTreeMap<String, String>, Fault> {
        let ran = self.command("the codegen inputs", "codegen-inputs", &["--format=json".to_owned()], ws, env, 600.0)?;
        let said = ran.said(3000);
        let answer = json_answer("the codegen inputs", ran)?;
        let mut out = BTreeMap::new();
        let Value::Map(inputs) = &answer else {
            return failed(format!("`blaze codegen-inputs --format=json` printed no object of hex strings:\n{said}"));
        };
        for (k, v) in inputs.iter() {
            let Some(hex) = v.as_str() else {
                return failed(format!("`blaze codegen-inputs --format=json` printed no object of hex strings:\n{said}"));
            };
            out.insert(k.to_owned(), hex.to_owned());
        }
        Ok(out)
    }

    /// The length in seconds of the longest chain of work the last cold build of `ws` waited on.
    pub fn critical_path_s(&self, ws: &Path, env: &Env) -> Result<f64, Fault> {
        let home = env.get("BLAZE_HOME").cloned().unwrap_or_default();
        let last = self.records().worked.get(&home).and_then(|kept| kept.last().cloned());
        let Some((label, line)) = last else {
            return failed(format!("the critical path of the last build of {}: no build of it went through the harness", shown(ws)));
        };
        let line = required(&label, line.as_ref())?;
        Ok(work_count(&label, line, "critical_path_us")? as f64 / 1e6)
    }

    /// The daemon's tables for `ws` by name (`blaze tables --format=json`).
    pub fn tables(&self, ws: &Path, env: &Env) -> Result<BTreeMap<String, Table>, Fault> {
        let ran = self.command("the tables", "tables", &["--format=json".to_owned()], ws, env, 600.0)?;
        let said = ran.said(3000);
        let answer = json_answer("the tables", ran)?;
        let Value::Map(answer) = &answer else {
            return failed(format!("`blaze tables --format=json` printed no object:\n{said}"));
        };
        let mut out = BTreeMap::new();
        for (name, sizes) in answer.iter() {
            let label = format!("`blaze tables` table {name}");
            let Value::Map(sizes) = sizes else {
                return failed(format!("{label}: {} is not {{\"elements\": N, \"bytes\": N}}", repr(sizes)));
            };
            out.insert(name.to_owned(), Table { elements: work_count(&label, sizes, "elements")?, bytes: work_count(&label, sizes, "bytes")? });
        }
        Ok(out)
    }

    /// Writes to `to` what the last build of `ws` left in the query database (`blaze trace`).
    pub fn trace(&self, ws: &Path, env: &Env, to: &Path) -> Result<(), Fault> {
        let to = std::path::absolute(to).map_err(os_at(to))?;
        let to = to.as_path();
        let output = utf8_path(to)?;
        // A trace left from before is removed, or said: else the check below finds it.
        remove_file_if_there(to).map_err(|e| Fault::os(&e, to))?;
        self.command("the trace", "trace", &["--out".to_owned(), output.to_owned()], ws, env, 600.0)?.checked("the trace")?;
        if !to.is_file() {
            return failed(format!("`blaze trace --out {}` exited 0 and wrote no file", shown(to)));
        }
        Ok(())
    }
}

/// `os.path.realpath`: the real path where the path is there, else (nothing there) as given,
/// made absolute; any other error is said ([`real_or_lexical`]).
fn real_path(path: &Path) -> Result<PathBuf, Fault> {
    real_or_lexical(path)
}
