//! Host-side `blaze-comptime` traced build-script runner for `VerifiedSafe` native build scripts.
//!
//! Spawns a `VerifiedSafe` `script.bin` (linked with `blaze-comptime-sys`'s C interceptor and
//! early initializer) with **zero ambient filesystem roots** (macOS Seatbelt SBPL / Linux
//! Landlock + seccomp `Filter { processes: false }` + `Rlimit`s, defense in depth) and an
//! inherited Unix `socketpair` on FD 4. Every file lookup (`open`, `stat`, `read_dir`),
//! environment read (`getenv`), working-directory query (`getcwd`), `OUT_DIR` write, stdout/stderr
//! write, and subprocess spawn (`Command::spawn`) crosses FD 4 into [`blaze_comptime::Host`],
//! producing an exact, minimal, checked read-list ([`blaze_roots::Checked`]) and fact list
//! ([`blaze_comptime::Facts`]) without staging temporary package copies, without double-running
//! `certify_member_reads`, and without ever falling back to hashing the whole workspace.

use core::fmt;
use std::{
    ffi::{CStr, CString, OsString, c_void},
    fs,
    os::{
        fd::{AsFd as _, AsRawFd as _, FromRawFd as _, OwnedFd},
        unix::{ffi::OsStrExt as _, fs::MetadataExt as _},
    },
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use blaze_build_script::{
    Env,
    facts,
    git,
    instr::{OutputError, OutputLimits},
    key::{CMode, RunLimits},
    outputs::{FileError, FileLimits, Outputs},
    probe::{self, Row, Table},
    probe_ask::{self, Ask, Snippet, Verdict},
};
use blaze_comptime::{
    BuildScriptOpts, Call, CallKey, Crash, Deadline as ComptimeDeadline, Done, Effect, Ended, EnvGrant, EnvValue,
    Event, FactKind, Found, Fuel, Grants, GrantsError, Host, HostError, HostOpts, HostState, Nanos, OutputCaps, Spawns,
    WireError, WireLimits, Words,
    wire::{split_frame, write_call},
};
use blaze_core::{
    linked::run::{ParentDeath, RunLink, Streams, start_run},
    wait::Clock as _,
};
use blaze_ids::ContentId;
use blaze_own::{
    AString, AVec, Alloc, String as OwnString, Vec as OwnVec,
    planted::{NoPlant, Planted, Plants},
};
use blaze_roots::{Checked, Digest, Mount, Mounts, MountsError, Root, RootId, RootKind, Roots, RootsError, Seen};

use crate::{
    script::ScriptRun,
    script_probes::{self, ScriptProbes},
    script_sandbox::{
        Node, Read, ScriptRoot, Tree, TreeFault, TreeRead, answer_digest,
        dep_mount::DepViews,
        git_question, git_subject, git_words, scope_answer, stat_answer, status_scope,
    },
    spawn_route::{FactPins, Route, absent_digest, absent_subject, program_found, reply_digest, route_with_stdin},
};

/// FD number inherited by the `VerifiedSafe` child for `blaze-comptime-sys`'s `Pipe` transport
/// (`crates/blaze-comptime-sys/src/c_export.rs` `COMPTIME_FD`).
pub const COMPTIME_FD: u32 = 4;

/// Shared library filename beside `script.bin` when a `VerifiedSafe` build script is built for
/// direct in-process execution via `InprocTransport` (`dlopen` + `dlsym`, zero `fork`/`exec`).
pub const INPROC_SCRIPT_LIB_FILE: &str = if cfg!(target_os = "macos") { "script.dylib" } else { "script.so" };

/// C-ABI entry symbol exported by an in-process `VerifiedSafe` build-script shared library.
pub const INPROC_SCRIPT_ENTRY_SYMBOL: &str = "blaze_script_main";

/// C-ABI installer symbol exported by `blaze-comptime-sys` (`c_export.rs`).
pub const INPROC_INSTALL_SYMBOL: &str = "__blaze_comptime_install_inproc";

/// C-ABI teardown symbol exported by `blaze-comptime-sys` (`c_export.rs`).
pub const INPROC_CLEAR_SYMBOL: &str = "__blaze_comptime_clear_inproc";

/// C-ABI frame exchange callback matching `blaze_comptime_sys::c_export::InprocFrameFn`.
pub type InprocFrameFn = unsafe extern "C" fn(
    ctx: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int;

/// C-ABI installer matching `blaze_comptime_sys::c_export::__blaze_comptime_install_inproc`.
pub type InprocInstallFn = unsafe extern "C" fn(cb: InprocFrameFn, ctx: *mut u8) -> core::ffi::c_int;

/// C-ABI teardown matching `blaze_comptime_sys::c_export::__blaze_comptime_clear_inproc`.
pub type InprocClearFn = unsafe extern "C" fn();

/// C-ABI entry point exported by an in-process `VerifiedSafe` build-script shared library
/// (`blaze_script_main`), returning the process exit code (`0` on normal return).
pub type InprocScriptMainFn = unsafe extern "C-unwind" fn() -> core::ffi::c_int;

/// `RootId` of the script's main served tree (`/package`, `/repo`, or `/workspace`).
pub const TREE_ROOT: RootId = RootId(0);

/// `RootId` of the script's virtual writable `OUT_DIR`.
pub const OUT_ROOT: RootId = RootId(1);

/// First `RootId` assigned to read-only `links` dependency mounts (`RootId(2 + i)`).
pub const FIRST_DEP_ROOT: u8 = 2;

/// Bounded poll slice while driving the child socketpair so deadline & fuel metering stay
/// responsive without busy-spinning (Rule 18).
const POLL_SLICE: Duration = Duration::from_millis(10);

/// Bounded grace period waiting for a finished child to exit after `HostState::Finished` before
/// force-killing its process group (Rule 18).
const FINISH_WAIT: Duration = Duration::from_secs(2);

/// Maximum bytes drained from the child's raw stderr/stdout pipes for crash diagnostics.
const STDERR_CAP: usize = 64 << 10;

/// Maximum non-blocking read iterations per poll tick on raw stderr/stdout pipes (Rule 18).
const MOST_PIPE_READS: usize = 32;

/// Planted bugs for DST controls (`comptime_script_tests.rs`, Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComptimePlant {
    /// Production behavior.
    None,
    /// Drops one recorded read during `Done.reads` conversion so a mutation of that file is
    /// missed by the read-list oracle.
    OmitRead,
    /// Answers an out-of-tree symlink escape (`TreeFault::Outside`) with leaked bytes instead of
    /// stopping the run.
    LeakUngranted,
}

impl Plants for ComptimePlant {}

/// Inputs for one traced `VerifiedSafe` build-script run.
pub struct TracedScript<'a> {
    /// Content-addressed base key of the run (used both in `ScriptRun::base` and `CallKey`).
    pub key: ContentId,
    /// `name version`, for errors.
    pub package: &'a str,
    /// Canonical absolute path to the compiled `VerifiedSafe` `script.bin`.
    pub program: &'a str,
    /// Served checkout or fetched package tree.
    pub tree: &'a Tree,
    /// Root mount spelling (`/package`, `/repo/<dir>`, `/workspace/<dir>`).
    pub root: &'a ScriptRoot,
    /// Keyed build-script environment (virtual paths: `OUT_DIR`, `CARGO_MANIFEST_DIR`, etc.).
    pub env: &'a Env<'a>,
    /// Read-only `links` dependency views (already keyed into `key`).
    pub deps: &'a DepViews,
    /// Target triple.
    pub target: &'a str,
    /// Host triple.
    pub host: &'a str,
    /// Whether C/native tools are deferred (`CMode::Deferred`) or refused (`CMode::Built`).
    pub c_mode: CMode,
    /// Derived-fact pins (`pkg-config`, `sw_vers`, `cc-version`), when configured.
    pub pins: Option<&'a FactPins>,
    /// Pinned `rustc` probe answer table.
    pub table: &'a [Row],
    /// Front-end `rustc` probe checker + CAS store for probes not answered by `table` (Issue #2909).
    pub probes: Option<&'a ScriptProbes>,
    /// Output / `OUT_DIR` limits.
    pub limits: RunLimits,
    /// Wall-clock deadline for the run (Rule 18).
    pub deadline: Duration,
    /// Instruction / CPU / call fuel cap.
    pub fuel: Fuel,
}

/// Why a traced `VerifiedSafe` build-script run failed (Rule 3: typed, naming what and where).
#[derive(Debug)]
pub enum ComptimeScriptError {
    MissingVar { package: String, name: &'static str },
    Grants { package: String, why: String },
    Confinement { package: String, why: String },
    Socket { package: String, op: &'static str, errno: i32 },
    SpawnChild { package: String, why: String },
    Io { package: String, op: &'static str, errno: i32 },
    Wire { package: String, error: WireError },
    HostProtocol { package: String, error: HostError },
    PathEscape { package: String, path: String },
    Tree { package: String, path: String, why: String },
    SpawnRefused { package: String, program: String, args: Vec<String>, why: String },
    UnexpectedBridge { package: String, method: u8 },
    Fuel { package: String, instructions: u64, cpu_ns: u64, calls: u32 },
    Deadline { package: String, after_ns: u64 },
    Crashed { package: String, crash: Crash, stderr: String },
    ReadsRefused { package: String, why: String },
    Exit { package: String, code: i32, stderr: String },
    Output { package: String, error: OutputError },
    OutFile { package: String, name: String, error: FileError },
    OutFileName { package: String, why: String },
    ReadDigest { package: String, subject: String, why: String },
    Inproc { package: String, why: String },
}

impl fmt::Display for ComptimeScriptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingVar { package, name } => write!(
                f,
                "the traced build script of {package} lacks `{name}` in its environment (comptime_script.rs)"
            ),
            Self::Grants { package, why } => write!(f, "the traced build script of {package}: invalid grants: {why}"),
            Self::Confinement { package, why } => write!(f, "the traced build script of {package}: confinement failed: {why}"),
            Self::Socket { package, op, errno } => write!(
                f,
                "the traced build script of {package}: socketpair {op} failed (errno {errno})"
            ),
            Self::SpawnChild { package, why } => write!(f, "the traced build script of {package}: could not start child: {why}"),
            Self::Io { package, op, errno } => write!(
                f,
                "the traced build script of {package}: channel {op} failed (errno {errno})"
            ),
            Self::Wire { package, error } => write!(f, "the traced build script of {package}: wire error: {error:?}"),
            Self::HostProtocol { package, error } => write!(f, "the traced build script of {package}: host protocol error: {error:?}"),
            Self::PathEscape { package, path } => write!(
                f,
                "the traced build script of {package} tried to read `{path}`, which escapes its served tree"
            ),
            Self::Tree { package, path, why } => write!(
                f,
                "the traced build script of {package}: reading `{path}`: {why}"
            ),
            Self::SpawnRefused { package, program, args, why } => write!(
                f,
                "the traced build script of {package}: spawn `{program}` {:?} refused: {why}",
                args
            ),
            Self::UnexpectedBridge { package, method } => write!(
                f,
                "the traced build script of {package}: unexpected proc-macro bridge call {method}"
            ),
            Self::Fuel { package, instructions, cpu_ns, calls } => write!(
                f,
                "the traced build script of {package} exhausted its fuel (instructions={instructions}, cpu_ns={cpu_ns}, calls={calls})"
            ),
            Self::Deadline { package, after_ns } => write!(
                f,
                "the traced build script of {package} exceeded its deadline after {} ms",
                after_ns / 1_000_000
            ),
            Self::Crashed { package, crash, stderr } => {
                write!(f, "the traced build script of {package} crashed ({crash:?})")?;
                if !stderr.is_empty() {
                    write!(f, "; stderr:\n{stderr}")?;
                }
                Ok(())
            }
            Self::ReadsRefused { package, why } => write!(
                f,
                "the traced build script of {package}: read list refused: {why}"
            ),
            Self::Exit { package, code, stderr } => {
                write!(f, "the traced build script of {package} exited with code {code}")?;
                if !stderr.is_empty() {
                    write!(f, "; stderr:\n{stderr}")?;
                }
                Ok(())
            }
            Self::Output { package, error } => write!(
                f,
                "the traced build script of {package}: invalid cargo output: {error:?}"
            ),
            Self::OutFile { package, name, error } => write!(
                f,
                "the traced build script of {package}: OUT_DIR/{name}: {error:?}"
            ),
            Self::OutFileName { package, why } => write!(
                f,
                "the traced build script of {package}: invalid OUT_DIR filename: {why}"
            ),
            Self::ReadDigest { package, subject, why } => write!(
                f,
                "the traced build script of {package}: computing read digest for `{subject}`: {why}"
            ),
            Self::Inproc { package, why } => write!(
                f,
                "the in-process traced build script of {package}: {why}"
            ),
        }
    }
}

impl core::error::Error for ComptimeScriptError {}

/// Backing storage for `Roots`, `Mounts`, and `EnvGrant` slices borrowed by `Grants<'g>`.
pub struct TracedGrantBacking<'a> {
    pub tree_mount: AString<'a>,
    pub out_mount: AString<'a>,
    pub cwd: AString<'a>,
    pub dep_mounts: AVec<'a, AString<'a>>,
    pub dep_labels: AVec<'a, AString<'a>>,
    pub env_pairs: AVec<'a, (AString<'a>, AString<'a>)>,
}

impl<'a> TracedGrantBacking<'a> {
    /// Prepares canonical mount spellings and sorted environment entries for a traced script.
    pub fn prepare(
        package: &str,
        root: &ScriptRoot,
        env: &Env<'_>,
        deps: &DepViews,
        alloc: Alloc<'a>,
    ) -> Result<Self, ComptimeScriptError> {
        let out_dir = env
            .get("OUT_DIR")
            .ok_or_else(|| ComptimeScriptError::MissingVar { package: package.to_owned(), name: "OUT_DIR" })?;
        let seen = root.seen();
        let tree_mount = OwnString::from_str_in(seen.mount(), alloc);
        let out_mount = OwnString::from_str_in(out_dir, alloc);
        let cwd_text = seen.to_string();
        let cwd = OwnString::from_str_in(&cwd_text, alloc);

        let mut dep_mounts = OwnVec::new_in(alloc);
        let mut dep_labels = OwnVec::new_in(alloc);
        for i in 0..deps.mount_count() {
            if let (Some(at), Some(label)) = (deps.mount_at(i), deps.mount_links(i)) {
                dep_mounts.push(OwnString::from_str_in(&at, alloc));
                dep_labels.push(OwnString::from_str_in(label, alloc));
            }
        }

        // Keyed environment plus `NUM_JOBS=1` (a traced build script has no threads/jobserver)
        // and Step-A deterministic defaults (`DETERMINISTIC_SCRIPT_ENV`), sorted bytewise by
        // variable name and deduplicated (later wins, so explicit keyed vars override defaults).
        let run_env = env.for_run(blaze_build_script::Jobs::One, alloc);
        let det = blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV;
        let mut env_pairs: AVec<'a, (AString<'a>, AString<'a>)> =
            OwnVec::with_capacity_in(run_env.vars.len() + det.len(), alloc);
        for (k, v) in det {
            env_pairs.push((OwnString::from_str_in(k, alloc), OwnString::from_str_in(v, alloc)));
        }
        for (k, v) in run_env.vars.iter() {
            env_pairs.push((OwnString::from_str_in(k.as_str(), alloc), OwnString::from_str_in(v.as_str(), alloc)));
        }
        env_pairs.sort_by(|a, b| a.0.as_str().as_bytes().cmp(b.0.as_str().as_bytes()));
        env_pairs.dedup_by(|later, earlier| {
            let same = later.0.as_str() == earlier.0.as_str();
            if same {
                core::mem::swap(&mut earlier.1, &mut later.1);
            }
            same
        });

        Ok(Self { tree_mount, out_mount, cwd, dep_mounts, dep_labels, env_pairs })
    }
}

/// Owned slices backing a `Grants<'g>` value; build with [`TracedGrantSlices::new`], then call
/// [`TracedGrantSlices::grants`].
pub struct TracedGrantSlices<'g, 'a> {
    roots: AVec<'a, Root<'g>>,
    mounts: AVec<'a, Mount<'g>>,
    env: AVec<'a, EnvGrant<'g>>,
    cwd: &'g [u8],
}

impl<'g, 'a> TracedGrantSlices<'g, 'a> {
    pub fn new(backing: &'g TracedGrantBacking<'_>, alloc: Alloc<'a>) -> Result<Self, ComptimeScriptError> {
        let mut roots = OwnVec::with_capacity_in(2 + backing.dep_mounts.len(), alloc);
        let mut mounts = OwnVec::with_capacity_in(2 + backing.dep_mounts.len(), alloc);

        roots.push(Root { name: "tree", kind: RootKind::Tree { tree: Digest([0; 32]) } });
        mounts.push(Mount { spelling: backing.tree_mount.as_str().as_bytes(), root: TREE_ROOT });

        roots.push(Root { name: "out", kind: RootKind::Output });
        mounts.push(Mount { spelling: backing.out_mount.as_str().as_bytes(), root: OUT_ROOT });

        for (idx, (mount, label)) in backing.dep_mounts.iter().zip(backing.dep_labels.iter()).enumerate() {
            let root_id = RootId(
                u8::try_from(usize::from(FIRST_DEP_ROOT) + idx).map_err(|_| ComptimeScriptError::Grants {
                    package: String::new(),
                    why: format!("too many dependency mounts ({})", backing.dep_mounts.len()),
                })?,
            );
            roots.push(Root { name: label.as_str(), kind: RootKind::Tree { tree: Digest([0; 32]) } });
            mounts.push(Mount { spelling: mount.as_str().as_bytes(), root: root_id });
        }

        let mut env = OwnVec::with_capacity_in(backing.env_pairs.len(), alloc);
        for (k, v) in backing.env_pairs.iter() {
            env.push(EnvGrant { name: k.as_str().as_bytes(), value: EnvValue::Set(v.as_str().as_bytes()) });
        }

        Ok(Self { roots, mounts, env, cwd: backing.cwd.as_str().as_bytes() })
    }

    pub fn grants(
        &'g self,
        package: &str,
        key: ContentId,
        limits: RunLimits,
        deadline: Duration,
        fuel: Fuel,
    ) -> Result<Grants<'g>, ComptimeScriptError> {
        let roots = Roots::new(&self.roots).map_err(|e: RootsError| ComptimeScriptError::Grants {
            package: package.to_owned(),
            why: format!("roots: {e:?}"),
        })?;
        let mounts = Mounts::new(&self.mounts, Some(self.cwd), &roots).map_err(|e: MountsError| {
            ComptimeScriptError::Grants { package: package.to_owned(), why: format!("mounts: {e:?}") }
        })?;
        let within_ns = u64::try_from(deadline.as_nanos()).unwrap_or(u64::MAX);
        let output = OutputCaps {
            most_out: u32::try_from(limits.output).unwrap_or(u32::MAX),
            most_log: STDERR_CAP as u32,
            most_files: limits.out_dir_files,
            most_file_bytes: limits.out_dir_bytes,
        };
        Grants::build_script(BuildScriptOpts {
            key: CallKey(key.0),
            roots,
            mounts,
            env: &self.env,
            args: &[b"build-script-build"],
            spawns: Spawns::CMode,
            fuel,
            deadline: ComptimeDeadline { within_ns },
            output,
            limits: blaze_roots::Limits::SHIPPED,
        })
        .map_err(|e: GrantsError| ComptimeScriptError::Grants {
            package: package.to_owned(),
            why: format!("grants: {e:?}"),
        })
    }
}

/// Sans-IO effect handler for a `blaze_comptime::Host` driving a `VerifiedSafe` build script.
///
/// Used by [`run_traced`] (over a live Unix `socketpair`), [`run_traced_inproc`] /
/// [`run_traced_inproc_fn`] (in-process over [`InprocFrameFn`]), and the deterministic simulation
/// tests in `comptime_script_tests.rs` (directly against `blaze_comptime_sys::Sys`).
pub struct TracedDriver<'s, P: Planted<ComptimePlant> = NoPlant> {
    pub package: &'s str,
    pub tree: &'s Tree,
    pub root: &'s ScriptRoot,
    pub deps: &'s DepViews,
    pub env: &'s Env<'s>,
    pub target: &'s str,
    pub host: &'s str,
    pub c_mode: CMode,
    pub pins: Option<&'s FactPins>,
    pub table: &'s [Row],
    pub probes: Option<&'s ScriptProbes>,
    pub spawn_reads: Vec<Read>,
    pub spawns: u32,
    pub plant: P,
}

impl<'s> TracedDriver<'s, NoPlant> {
    pub fn new(script: &'s TracedScript<'s>) -> Self {
        Self {
            package: script.package,
            tree: script.tree,
            root: script.root,
            deps: script.deps,
            env: script.env,
            target: script.target,
            host: script.host,
            c_mode: script.c_mode,
            pins: script.pins,
            table: script.table,
            probes: script.probes,
            spawn_reads: Vec::new(),
            spawns: 0,
            plant: NoPlant,
        }
    }
}

/// Packed lookup result owning bytes/words long enough to deliver [`Event::Looked`].
enum LookupValue {
    File(Vec<u8>),
    Dir(Vec<u8>),
    Absent,
}

/// Packed spawn answer owning stdout/stderr long enough to deliver [`Event::Spawned`].
struct SpawnReply {
    status: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

impl<'s, P: Planted<ComptimePlant>> TracedDriver<'s, P> {
    #[allow(clippy::too_many_arguments)]
    pub fn new_planted(
        package: &'s str,
        tree: &'s Tree,
        root: &'s ScriptRoot,
        deps: &'s DepViews,
        env: &'s Env<'s>,
        target: &'s str,
        host: &'s str,
        c_mode: CMode,
        pins: Option<&'s FactPins>,
        table: &'s [Row],
        plant: P,
    ) -> Self {
        Self {
            package,
            tree,
            root,
            deps,
            env,
            target,
            host,
            c_mode,
            pins,
            table,
            probes: None,
            spawn_reads: Vec::new(),
            spawns: 0,
            plant,
        }
    }

    /// Attaches the front-end `rustc` probe checker + CAS store to this driver.
    pub fn with_probes(mut self, probes: Option<&'s ScriptProbes>) -> Self {
        self.probes = probes;
        self
    }

    fn record_spawn_read(&mut self, subject: String, digest: Option<ContentId>) {
        if !self.spawn_reads.iter().any(|r| r.subject == subject) {
            self.spawn_reads.push(Read { subject, digest });
        }
    }

    /// Resolves an [`Effect::Look`] against `self.tree` or `self.deps`.
    fn answer_look(&self, root: RootId, path: &[u8]) -> Result<LookupValue, ComptimeScriptError> {
        let Ok(rel) = core::str::from_utf8(path) else {
            return Ok(LookupValue::Absent);
        };
        if root == TREE_ROOT {
            return match self.tree.node(rel) {
                Ok(None) => Ok(LookupValue::Absent),
                Ok(Some(Node::File(bytes))) => Ok(LookupValue::File(bytes.into_owned())),
                Ok(Some(Node::Folder(entries))) => Ok(LookupValue::Dir(pack_dir_words(&entries))),
                Err(TreeFault::Outside(_)) => {
                    if self.plant.has(ComptimePlant::LeakUngranted) {
                        return Ok(LookupValue::File(b"leaked-outside".to_vec()));
                    }
                    Err(ComptimeScriptError::PathEscape { package: self.package.to_owned(), path: rel.to_owned() })
                }
                Err(why) => Err(ComptimeScriptError::Tree {
                    package: self.package.to_owned(),
                    path: rel.to_owned(),
                    why: why.to_string(),
                }),
            };
        }
        if root.0 >= FIRST_DEP_ROOT {
            let dep_idx = usize::from(root.0 - FIRST_DEP_ROOT);
            return match self.deps.lookup_mount(dep_idx, rel, self.tree) {
                Ok(None) => Ok(LookupValue::Absent),
                Ok(Some(Node::File(bytes))) => Ok(LookupValue::File(bytes.into_owned())),
                Ok(Some(Node::Folder(entries))) => Ok(LookupValue::Dir(pack_dir_words(&entries))),
                Err(why) => {
                    if self.plant.has(ComptimePlant::LeakUngranted) {
                        return Ok(LookupValue::File(b"leaked-outside".to_vec()));
                    }
                    Err(ComptimeScriptError::Tree {
                        package: self.package.to_owned(),
                        path: rel.to_owned(),
                        why,
                    })
                }
            };
        }
        Ok(LookupValue::Absent)
    }

    /// Routes an [`Effect::Spawn`] through `crate::spawn_route` and records exact reads.
    fn answer_spawn(
        &mut self,
        program_bytes: &[u8],
        args_words: Words<'_>,
        env_words: Words<'_>,
        cwd_bytes: &[u8],
        alloc: Alloc<'_>,
    ) -> Result<SpawnReply, ComptimeScriptError> {
        self.spawns = self.spawns.saturating_add(1);
        let program = core::str::from_utf8(program_bytes).map_err(|_| ComptimeScriptError::SpawnRefused {
            package: self.package.to_owned(),
            program: String::from_utf8_lossy(program_bytes).into_owned(),
            args: Vec::new(),
            why: "program name is not UTF-8".to_owned(),
        })?;
        let mut args_owned: Vec<String> = Vec::new();
        for arg in args_words.iter() {
            let text = core::str::from_utf8(arg).map_err(|_| ComptimeScriptError::SpawnRefused {
                package: self.package.to_owned(),
                program: program.to_owned(),
                args: args_owned.clone(),
                why: "argument is not UTF-8".to_owned(),
            })?;
            args_owned.push(text.to_owned());
        }
        let args_refs: Vec<&str> = args_owned.iter().map(String::as_str).collect();
        let cwd = core::str::from_utf8(cwd_bytes).map_err(|_| ComptimeScriptError::SpawnRefused {
            package: self.package.to_owned(),
            program: program.to_owned(),
            args: args_owned.clone(),
            why: "cwd is not UTF-8".to_owned(),
        })?;
        let refused = |why: String| ComptimeScriptError::SpawnRefused {
            package: self.package.to_owned(),
            program: program.to_owned(),
            args: args_owned.clone(),
            why,
        };

        let found = program_found(program, self.host, alloc).map_err(|e| refused(e.to_string()))?;
        let name = program.rsplit('/').next().unwrap_or(program);
        let routed = route_with_stdin(program, &args_refs, false, self.c_mode, found, false);

        match routed {
            Route::NotFound => {
                let subject = absent_subject(self.host, program);
                let digest = absent_digest(self.host, program);
                self.record_spawn_read(subject, Some(digest));
                Ok(SpawnReply { status: 127, stdout: Vec::new(), stderr: format!("{program}: not found\n").into_bytes() })
            }
            Route::CargoVersion => Ok(SpawnReply {
                status: 0,
                stdout: probe::cargo_version(alloc).as_bytes().to_vec(),
                stderr: Vec::new(),
            }),
            Route::Rustc => {
                // Collect child environment from `env_words` (`KEY=VAL`), falling back to the
                // script's own environment when the guest sent no explicit `envp`.
                let mut child_env_owned: Vec<(String, String)> = Vec::new();
                for word in env_words.iter() {
                    if let Ok(entry) = core::str::from_utf8(word)
                        && let Some((k, v)) = entry.split_once('=')
                    {
                        child_env_owned.push((k.to_owned(), v.to_owned()));
                    }
                }
                let child_env_refs: Vec<(&str, &str)> = if !child_env_owned.is_empty() {
                    child_env_owned.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect()
                } else {
                    self.env.vars.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect()
                };
                let bootstrap_gated = child_env_refs.iter().any(|(k, v)| *k == "RUSTC_BOOTSTRAP" && *v == "-1");
                match probe_ask::classify(&args_refs, alloc) {
                    Err(why) => Err(refused(format!("rustc args refused at {}: {:?}", why.at, why.why))),
                    Ok(Ask::Version { verbose }) => Ok(SpawnReply {
                        status: 0,
                        stdout: probe::version(verbose, self.host, alloc).as_bytes().to_vec(),
                        stderr: Vec::new(),
                    }),
                    Ok(Ask::Print { what, target }) => {
                        match crate::script::answer_rustc_print(
                            what,
                            target,
                            self.host,
                            self.target,
                            &child_env_refs,
                            &args_refs,
                        ) {
                            Ok(text) => Ok(SpawnReply { status: 0, stdout: text.into_bytes(), stderr: Vec::new() }),
                            Err(why) => {
                                if let Some(probes) = self.probes {
                                    match script_probes::answer_probe(probes, &args_refs, &[], self.host, &child_env_refs, false) {
                                        Ok(reply) => Ok(SpawnReply {
                                            status: reply.code,
                                            stdout: reply.stdout,
                                            stderr: reply.stderr,
                                        }),
                                        Err(err) => Err(refused(err.to_string())),
                                    }
                                } else {
                                    Err(refused(format!("rustc --print={what} is not answered for traced build scripts ({why})")))
                                }
                            }
                        }
                    }
                    Ok(Ask::Compile(compile)) => {
                        let bytes: Vec<u8> = match compile.input {
                            Snippet::Stdin => Vec::new(),
                            Snippet::File(path) => {
                                let rel = self.resolve_tree_path(cwd, path).ok_or_else(|| {
                                    refused(format!("rustc probe file `{path}` is outside the served tree"))
                                })?;
                                match self.tree.node(&rel) {
                                    Ok(Some(Node::File(bytes))) => bytes.into_owned(),
                                    _ => return Err(refused(format!("rustc probe file `{path}` not found in served tree"))),
                                }
                            }
                        };
                        if bootstrap_gated && let Some(probes) = self.probes {
                            return match script_probes::answer_probe(probes, &args_refs, &bytes, self.host, &child_env_refs, false) {
                                Ok(reply) => Ok(SpawnReply { status: reply.code, stdout: reply.stdout, stderr: reply.stderr }),
                                Err(err) => Err(refused(err.to_string())),
                            };
                        }
                        let answered = probe_ask::answer(&compile, self.host, &bytes, &Table { rows: self.table });
                        match answered.verdict {
                            Verdict::Accepted(_) => Ok(SpawnReply { status: 0, stdout: Vec::new(), stderr: Vec::new() }),
                            Verdict::Rejected(rejection) => Ok(SpawnReply {
                                status: 1,
                                stdout: Vec::new(),
                                stderr: rejection.stderr(&compile, &bytes, alloc).as_bytes().to_vec(),
                            }),
                            Verdict::Unanswered(_) => {
                                if let Some(probes) = self.probes {
                                    match script_probes::answer_probe(probes, &args_refs, &bytes, self.host, &child_env_refs, false) {
                                        Ok(reply) => Ok(SpawnReply {
                                            status: reply.code,
                                            stdout: reply.stdout,
                                            stderr: reply.stderr,
                                        }),
                                        Err(err) => Err(refused(err.to_string())),
                                    }
                                } else {
                                    Err(refused(format!(
                                        "rustc probe `{}` for `{}` is not in the pinned probe table",
                                        answered.key, answered.target
                                    )))
                                }
                            }
                        }
                    }
                }
            }
            Route::Git => {
                let Some(owned_words) = git_words(name, &args_refs) else {
                    return Err(refused("git shell command cannot be parsed into plain git words".to_owned()));
                };
                let words: Vec<&str> = owned_words.iter().map(String::as_str).collect();
                let command = words.join(" ");
                let folder = if cwd.is_empty() {
                    Some(self.root.seen().folder().to_owned())
                } else {
                    self.root.seen().in_tree(cwd).map(str::to_owned)
                };
                let folder = folder.ok_or_else(|| refused(format!("git cwd `{cwd}` is outside the served tree")))?;
                if folder.contains('\n') || words.iter().any(|w| w.is_empty() || w.contains(char::is_whitespace)) {
                    return Err(refused(format!("git command `{command}` in `{folder}` has unsupported whitespace")));
                }
                let is_status = matches!(git::question(&words), git::Question::Status { .. });
                let work = if is_status { status_scope(self.tree, &folder, alloc) } else { folder.as_str() };
                let (answer, _) = git_question(self.tree, work, git::question(&words), alloc)
                    .map_err(|why| refused(format!("git `{command}`: {why:?}")))?;
                if is_status && !folder.is_empty() && matches!(self.tree, Tree::Dir(_)) {
                    let mut binding = folder.clone();
                    binding.insert_str(0, "git-scope:");
                    self.record_spawn_read(binding, Some(scope_answer(work)));
                }
                self.record_spawn_read(git_subject(work, command), Some(answer_digest(&answer)));
                Ok(SpawnReply {
                    status: answer.code,
                    stdout: answer.stdout.as_bytes().to_vec(),
                    stderr: answer.stderr.as_bytes().to_vec(),
                })
            }
            Route::Fact(fact) => {
                if matches!(fact, facts::Fact::CcProbe { .. }) {
                    return Err(refused(
                        "C compiler probes require the allowlisted-unsafe native runner, not VerifiedSafe traced mode".to_owned(),
                    ));
                }
                let Some(pins) = self.pins else {
                    return Err(refused("the command gave no pins for derived facts".to_owned()));
                };
                let borrowed = pins.as_pins();
                let answer = facts::answer(&fact, &borrowed, alloc).map_err(|why| refused(why.to_string()))?;
                let subject = facts::subject(&fact, alloc);
                let digest = reply_digest(answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes());
                self.record_spawn_read(subject.as_str().to_owned(), Some(digest));
                Ok(SpawnReply {
                    status: answer.code,
                    stdout: answer.stdout.as_bytes().to_vec(),
                    stderr: answer.stderr.as_bytes().to_vec(),
                })
            }
            Route::Deferred => Ok(SpawnReply { status: 0, stdout: Vec::new(), stderr: Vec::new() }),
            Route::Executor | Route::Refused => Err(refused(
                "VerifiedSafe traced build scripts do not spawn unrouted host processes".to_owned(),
            )),
        }
    }

    fn resolve_tree_path(&self, cwd: &str, raw: &str) -> Option<String> {
        let joined = if raw.starts_with('/') {
            raw.to_owned()
        } else {
            let base = if cwd.is_empty() { self.root.seen().to_string() } else { cwd.to_owned() };
            format!("{base}/{raw}")
        };
        self.root.seen().in_tree(&joined).map(str::to_owned)
    }

    /// Processes every pending effect on `host`, delivering any outgoing [`Effect::Send`] frame to
    /// `send_frame`. Returns `Ok(true)` if [`Effect::Kill`] was observed.
    pub fn drain_effects<HP: Planted<blaze_comptime::HostPlant>>(
        &mut self,
        host: &mut Host<'_, '_, HP>,
        now: Nanos,
        alloc: Alloc<'_>,
        mut send_frame: impl FnMut(&[u8]) -> Result<(), ComptimeScriptError>,
    ) -> Result<bool, ComptimeScriptError> {
        for _ in 0..32 {
            let Some(effect) = host.next_effect() else {
                return Ok(false);
            };
            match effect {
                Effect::Send { frame } => {
                    send_frame(frame)?;
                }
                Effect::Kill => return Ok(true),
                Effect::Bridge { method, .. } => {
                    return Err(ComptimeScriptError::UnexpectedBridge { package: self.package.to_owned(), method });
                }
                Effect::Look { root, path } => {
                    let found = self.answer_look(root, path)?;
                    let event = match &found {
                        LookupValue::File(bytes) => Event::Looked(Found::File { bytes }),
                        LookupValue::Dir(words) => Event::Looked(Found::Dir { names: Words::new(words).unwrap_or(Words::EMPTY) }),
                        LookupValue::Absent => Event::Looked(Found::Absent),
                    };
                    host.step(now, event).map_err(|error| ComptimeScriptError::HostProtocol {
                        package: self.package.to_owned(),
                        error,
                    })?;
                }
                Effect::Spawn { program, args, env, cwd } => {
                    let reply = self.answer_spawn(program, args, env, cwd, alloc)?;
                    host.step(
                        now,
                        Event::Spawned { status: reply.status, stdout: &reply.stdout, stderr: &reply.stderr },
                    )
                    .map_err(|error| ComptimeScriptError::HostProtocol {
                        package: self.package.to_owned(),
                        error,
                    })?;
                }
            }
        }
        Ok(false)
    }

    /// Converts a finished [`Done`] into a [`ScriptRun`]: parses `cargo:` instructions, adds all
    /// generated `Done.files` into [`Outputs`], and converts `Done.reads` + `Done.facts` +
    /// `self.spawn_reads` into exact sorted [`Read`]s recognized by `script_sandbox::answer_now`
    /// and `fact_pins::read_now`.
    pub fn finish_done<'a>(
        &self,
        done: Done<'_>,
        base: ContentId,
        shown_out: &str,
        limits: RunLimits,
        alloc: Alloc<'a>,
    ) -> Result<ScriptRun<'a>, ComptimeScriptError> {
        let code = done.exit.unwrap_or(-1);
        if code != 0 {
            return Err(ComptimeScriptError::Exit {
                package: self.package.to_owned(),
                code,
                stderr: String::from_utf8_lossy(&done.log).into_owned(),
            });
        }
        let output_limits = OutputLimits { line: limits.line as usize, output: limits.output as usize };
        let mut outputs = Outputs::read(&done.output, shown_out, output_limits, alloc)
            .map_err(|error| ComptimeScriptError::Output { package: self.package.to_owned(), error })?;
        let file_limits = FileLimits { bytes: limits.out_dir_bytes, files: limits.out_dir_files as usize };
        for file in done.files.iter() {
            if file.dir {
                continue;
            }
            let name = core::str::from_utf8(&file.path).map_err(|_| ComptimeScriptError::OutFileName {
                package: self.package.to_owned(),
                why: "path is not UTF-8".to_owned(),
            })?;
            outputs.add_file(name, &file.data, file_limits, alloc).map_err(|error| ComptimeScriptError::OutFile {
                package: self.package.to_owned(),
                name: name.to_owned(),
                error,
            })?;
        }
        let reads = convert_done_reads(
            self.package,
            self.tree,
            self.deps,
            &done.reads,
            &done.facts,
            &self.spawn_reads,
            self.plant,
        )?;
        Ok(ScriptRun { outputs, base, reads, fuel: 0, peak_memory: 0, spawns: self.spawns })
    }
}

/// Converts [`blaze_roots::Checked`] + [`blaze_comptime::Facts`] + routed spawn reads into the
/// canonical sorted `Vec<Read>` consumed by `script_sandbox::answer_now` and `fact_pins::read_now`.
pub fn convert_done_reads<P: Planted<ComptimePlant>>(
    package: &str,
    tree: &Tree,
    deps: &DepViews,
    checked: &Checked<'_>,
    facts: &blaze_comptime::Facts<'_>,
    spawn_reads: &[Read],
    plant: P,
) -> Result<Vec<Read>, ComptimeScriptError> {
    let mut reads: Vec<Read> = Vec::with_capacity(checked.len() + spawn_reads.len());
    for entry in checked.entries() {
        let is_reader_tree = entry.root == TREE_ROOT
            || (entry.root.0 >= FIRST_DEP_ROOT
                && deps.mount_is_reader_tree(usize::from(entry.root.0 - FIRST_DEP_ROOT)));
        if !is_reader_tree {
            // Non-reader-tree dep mounts are immutable keyed content already bound into `base`.
            continue;
        }
        let rel = entry.path.as_str();
        let (subject, digest) = match entry.seen {
            Seen::File { .. } => {
                let subject = format!("file:{rel}");
                let digest = TreeRead::File.answer(tree, rel).map_err(|e| ComptimeScriptError::ReadDigest {
                    package: package.to_owned(),
                    subject: subject.clone(),
                    why: e.0,
                })?;
                (subject, digest)
            }
            Seen::Listing { .. } => {
                let subject = format!("dir:{rel}");
                let digest = TreeRead::Listing.answer(tree, rel).map_err(|e| ComptimeScriptError::ReadDigest {
                    package: package.to_owned(),
                    subject: subject.clone(),
                    why: e.0,
                })?;
                (subject, digest)
            }
            Seen::Dir => (format!("stat:{rel}"), Some(stat_answer(true, 0))),
            Seen::Absent => (format!("stat:{rel}"), None),
        };
        reads.push(Read { subject, digest });
    }
    // Every routed spawn fact (`git:`, `git-scope:`, `pkg-config`, `sw_vers`, `cc-version`,
    // `absent-program`) was verified against `Host`'s recorded `FactKind::Spawn` entries.
    let _spawn_fact_count = facts.iter().filter(|f| f.kind == FactKind::Spawn).count();
    for read in spawn_reads {
        reads.push(read.clone());
    }
    reads.sort_by(|a, b| a.subject.cmp(&b.subject));
    reads.dedup_by(|a, b| a.subject == b.subject);
    if plant.has(ComptimePlant::OmitRead) && !reads.is_empty() {
        reads.pop();
    }
    Ok(reads)
}

/// Packs directory entries as NUL-terminated UTF-8 names for [`Found::Dir`].
fn pack_dir_words(entries: &[(Vec<u8>, crate::vfs::Filetype)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (name, _) in entries {
        if let Ok(text) = core::str::from_utf8(name)
            && !text.is_empty()
            && text != "."
            && text != ".."
            && !text.contains('/')
            && !text.contains('\0')
        {
            out.extend_from_slice(text.as_bytes());
            out.push(0);
        }
    }
    out
}

/// Maps a non-finished [`Ended`] into a [`ComptimeScriptError`].
pub fn map_ended(package: &str, ended: Ended<'_>, stderr: String) -> ComptimeScriptError {
    match ended {
        Ended::Fuel { instructions, cpu_ns, calls } => ComptimeScriptError::Fuel {
            package: package.to_owned(),
            instructions,
            cpu_ns,
            calls,
        },
        Ended::Deadline { after_ns } => ComptimeScriptError::Deadline { package: package.to_owned(), after_ns },
        Ended::Crashed(crash) => ComptimeScriptError::Crashed { package: package.to_owned(), crash, stderr },
        Ended::Reads(refused) => ComptimeScriptError::ReadsRefused {
            package: package.to_owned(),
            why: format!("{:?}", refused.why()),
        },
        Ended::NotEnded { state } => ComptimeScriptError::HostProtocol {
            package: package.to_owned(),
            error: HostError::Unexpected { state, event: blaze_comptime::EventKind::Gone },
        },
    }
}

/// Runs a compiled `VerifiedSafe` native build script under zero ambient filesystem roots with
/// every OS call intercepted over inherited Unix `socketpair` FD 4 and served by
/// [`blaze_comptime::Host`].
pub fn run_traced<'a>(script: &TracedScript<'_>, alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ComptimeScriptError> {
    let shown_out = script
        .env
        .get("OUT_DIR")
        .ok_or_else(|| ComptimeScriptError::MissingVar { package: script.package.to_owned(), name: "OUT_DIR" })?;

    let backing = TracedGrantBacking::prepare(script.package, script.root, script.env, script.deps, alloc)?;
    let slices = TracedGrantSlices::new(&backing, alloc)?;
    let grants = slices.grants(script.package, script.key, script.limits, script.deadline, script.fuel)?;
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new(script);

    // Create Unix `socketpair`, mark both ends close-on-exec, and pass `child_fd` to FD 4.
    let [host_raw, child_raw] = blaze_sys::posix::net::socketpair(
        blaze_sys::posix::net::AF_UNIX,
        blaze_sys::posix::net::SOCK_STREAM,
        0,
    )
    .map_err(|errno| ComptimeScriptError::Socket {
        package: script.package.to_owned(),
        op: "create",
        errno: i32::from(errno.raw()),
    })?;
    // SAFETY: `socketpair` returned two newly allocated open descriptors owned exclusively here.
    let host_fd = unsafe { OwnedFd::from_raw_fd(host_raw.raw()) };
    // SAFETY: `socketpair` returned two newly allocated open descriptors owned exclusively here.
    let child_fd = unsafe { OwnedFd::from_raw_fd(child_raw.raw()) };
    blaze_sys::posix::io::set_close_on_exec(host_raw, true).map_err(|errno| ComptimeScriptError::Socket {
        package: script.package.to_owned(),
        op: "cloexec(host)",
        errno: i32::from(errno.raw()),
    })?;
    blaze_sys::posix::io::set_close_on_exec(child_raw, true).map_err(|errno| ComptimeScriptError::Socket {
        package: script.package.to_owned(),
        op: "cloexec(child)",
        errno: i32::from(errno.raw()),
    })?;
    blaze_sys::posix::io::set_nonblocking(host_raw, true).map_err(|errno| ComptimeScriptError::Socket {
        package: script.package.to_owned(),
        op: "nonblock(host)",
        errno: i32::from(errno.raw()),
    })?;

    let started_child = spawn_confined_child(script.package, script.program, script.deadline, &child_fd, alloc)?;
    // Close the child's end in the parent so EOF is delivered if the child exits abruptly.
    drop(child_fd);

    let child = started_child.child;
    let raw_stdout = started_child.stdout;
    let raw_stderr = started_child.stderr;
    if let Some(ref fd) = raw_stdout {
        let _ = blaze_sys::posix::io::set_nonblocking(blaze_sys::Fd::new(fd.as_raw_fd()), true);
    }
    if let Some(ref fd) = raw_stderr {
        let _ = blaze_sys::posix::io::set_nonblocking(blaze_sys::Fd::new(fd.as_raw_fd()), true);
    }

    let started_at = Instant::now();
    let mut incoming: AVec<'_, u8> = OwnVec::new_in(alloc);
    let mut read_buf = [0u8; 16 * 1024];
    let mut raw_err_tail = Vec::new();
    let mut peer_closed = false;
    let mut killed = false;

    #[cfg(target_os = "macos")]
    let timebase = blaze_sys::macos::timebase();

    let host_sys_fd = blaze_sys::Fd::new(host_fd.as_raw_fd());

    let loop_result: Result<(), ComptimeScriptError> = (|| {
        while !host.state().ended() {
            let now_ns = elapsed_nanos(started_at);

            // Drain child's real stdout/stderr pipes so a fault message never blocks the child.
            if let Some(ref fd) = raw_stdout {
                drain_raw_pipe(fd, &mut |_| {});
            }
            if let Some(ref fd) = raw_stderr {
                drain_raw_pipe(fd, &mut |chunk| push_tail(&mut raw_err_tail, chunk));
            }

            // Meter retired instructions & CPU time on macOS.
            #[cfg(target_os = "macos")]
            {
                if let Ok(info) = blaze_sys::seatbelt::child_usage(child.pid() as i32) {
                    let instructions = info.words[blaze_sys::macos::RusageInfoV4::INSTRUCTIONS];
                    if instructions > 0 {
                        host.step(now_ns, Event::Retired { instructions }).map_err(|error| {
                            ComptimeScriptError::HostProtocol { package: script.package.to_owned(), error }
                        })?;
                    }
                    let cpu_ticks = info.self_cpu_ticks();
                    let used_ns = ticks_to_ns(cpu_ticks, timebase);
                    if !host.state().ended() && used_ns > 0 {
                        host.step(now_ns, Event::Cpu { used_ns }).map_err(|error| {
                            ComptimeScriptError::HostProtocol { package: script.package.to_owned(), error }
                        })?;
                    }
                }
            }

            // Advance the wall-clock deadline check.
            if !host.state().ended() {
                host.step(now_ns, Event::Tick).map_err(|error| ComptimeScriptError::HostProtocol {
                    package: script.package.to_owned(),
                    error,
                })?;
            }

            if driver.drain_effects(&mut host, now_ns, alloc, |frame| {
                write_all_nonblocking(host_sys_fd, frame, started_at, script.deadline, script.package)
            })? {
                killed = true;
                break;
            }
            if host.state().ended() {
                break;
            }

            // Process any already-buffered complete frames before polling.
            if process_buffered_frames(
                &mut incoming,
                &mut host,
                &mut driver,
                host_sys_fd,
                started_at,
                script.deadline,
                script.package,
                alloc,
            )? {
                killed = true;
                break;
            }
            if host.state().ended() {
                break;
            }
            if peer_closed {
                host.step(elapsed_nanos(started_at), Event::Gone).map_err(|error| {
                    ComptimeScriptError::HostProtocol { package: script.package.to_owned(), error }
                })?;
                if driver.drain_effects(&mut host, elapsed_nanos(started_at), alloc, |frame| {
                    write_all_nonblocking(host_sys_fd, frame, started_at, script.deadline, script.package)
                })? {
                    killed = true;
                }
                break;
            }

            // Bounded poll on the host end of the socketpair.
            let mut fds = [blaze_sys::posix::io::PollFd::new(host_sys_fd, blaze_sys::posix::io::PollEvents::IN)];
            match blaze_sys::posix::io::poll(&mut fds, Some(blaze_sys::Timespec::from_duration(POLL_SLICE))) {
                Ok(0) => continue,
                Ok(_) => {}
                Err(blaze_sys::Errno::Intr) => continue,
                Err(errno) => {
                    return Err(ComptimeScriptError::Io {
                        package: script.package.to_owned(),
                        op: "poll",
                        errno: i32::from(errno.raw()),
                    });
                }
            }

            // Read all available bytes without blocking.
            loop {
                match blaze_sys::posix::io::read(host_sys_fd, &mut read_buf) {
                    Ok(0) => {
                        peer_closed = true;
                        break;
                    }
                    Ok(n) => {
                        if let Some(chunk) = read_buf.get(..n) {
                            incoming.extend_from_slice(chunk);
                        }
                        if incoming.len() > (WireLimits::SHIPPED.most_frame as usize).saturating_add(4) {
                            return Err(ComptimeScriptError::Wire {
                                package: script.package.to_owned(),
                                error: WireError::Frame {
                                    len: incoming.len() as u64,
                                    most: WireLimits::SHIPPED.most_frame,
                                },
                            });
                        }
                    }
                    Err(blaze_sys::Errno::Intr) => continue,
                    Err(blaze_sys::Errno::Again) => break,
                    Err(errno) => {
                        return Err(ComptimeScriptError::Io {
                            package: script.package.to_owned(),
                            op: "read",
                            errno: i32::from(errno.raw()),
                        });
                    }
                }
            }
        }
        Ok(())
    })();

    // Close the host socketpair end before waiting/killing the child.
    drop(host_fd);

    // Reap or kill the child process group cleanly (Rule 18: never leak a child).
    if killed || loop_result.is_err() || host.state() != HostState::Finished {
        let _ = child.kill_group();
    } else {
        let grace = blaze_core::wait::Deadline::after(child.clock().now(), FINISH_WAIT);
        match child.wait_until(grace) {
            Ok(blaze_core::linked::Waited::Ended(_)) => {}
            Ok(blaze_core::linked::Waited::Running(still)) => {
                let _ = still.kill_group();
            }
            Err(_) => {}
        }
    }

    if let Some(ref fd) = raw_stderr {
        drain_raw_pipe(fd, &mut |chunk| push_tail(&mut raw_err_tail, chunk));
    }

    loop_result?;

    let stderr_text = String::from_utf8_lossy(&raw_err_tail).into_owned();
    let done = host.finish().map_err(|ended| map_ended(script.package, ended, stderr_text))?;
    driver.finish_done(done, script.key, shown_out, script.limits, alloc)
}

// ---- in-process `InprocTransport` fast path for `VerifiedSafe` build scripts ---------------

trait InprocFrameHandler {
    fn on_frame(&mut self, req: &[u8]) -> Result<(*const u8, usize), core::ffi::c_int>;
}

/// Thin single-lifetime wrapper passed as `ctx: *mut u8` to [`inproc_script_frame_trampoline`].
struct InprocCtx<'c> {
    handler: &'c mut dyn InprocFrameHandler,
}

/// Stack-local host state driven synchronously by [`inproc_script_frame_trampoline`] during one
/// in-process `VerifiedSafe` build-script invocation.
struct InprocScriptContext<'h, 'g, 'a, 's, P: Planted<ComptimePlant>> {
    host: &'h mut Host<'g, 'a>,
    driver: &'h mut TracedDriver<'s, P>,
    alloc: Alloc<'a>,
    started_at: Instant,
    reply: AVec<'a, u8>,
    error: Option<ComptimeScriptError>,
    killed: bool,
}

impl<P: Planted<ComptimePlant>> InprocFrameHandler for InprocScriptContext<'_, '_, '_, '_, P> {
    fn on_frame(&mut self, req: &[u8]) -> Result<(*const u8, usize), core::ffi::c_int> {
        if self.error.is_some() || self.killed || self.host.state().ended() {
            return Err(-1);
        }
        let body = match split_frame(req, WireLimits::SHIPPED) {
            Ok(Some((body, consumed))) if consumed == req.len() => body,
            Ok(Some(_)) | Ok(None) => {
                self.error = Some(ComptimeScriptError::Wire {
                    package: self.driver.package.to_owned(),
                    error: WireError::Words,
                });
                return Err(-1);
            }
            Err(error) => {
                self.error = Some(ComptimeScriptError::Wire {
                    package: self.driver.package.to_owned(),
                    error,
                });
                return Err(-1);
            }
        };
        let now_ns = elapsed_nanos(self.started_at);
        if let Err(error) = self.host.step(now_ns, Event::Frame(body)) {
            self.error = Some(ComptimeScriptError::HostProtocol {
                package: self.driver.package.to_owned(),
                error,
            });
            return Err(-1);
        }
        self.reply.clear();
        let reply = &mut self.reply;
        match self.driver.drain_effects(self.host, now_ns, self.alloc, |frame| {
            reply.extend_from_slice(frame);
            Ok(())
        }) {
            Ok(true) => {
                self.killed = true;
                return Err(-1);
            }
            Ok(false) => {}
            Err(err) => {
                self.error = Some(err);
                return Err(-1);
            }
        }
        if self.reply.is_empty() {
            Ok((core::ptr::null(), 0))
        } else {
            Ok((self.reply.as_ptr(), self.reply.len()))
        }
    }
}

/// [`InprocFrameFn`] trampoline serving `blaze-comptime` wire frames directly in memory through
/// [`Host`] and [`TracedDriver`] (0 `fork`/`exec`, 0 Seatbelt compile, 0 socketpair syscalls).
unsafe extern "C" fn inproc_script_frame_trampoline(
    ctx_ptr: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int {
    if ctx_ptr.is_null() || reply_ptr_out.is_null() || reply_len_out.is_null() {
        return -1;
    }
    // SAFETY: Checked non-null above; caller passes writable out-pointers for this call.
    unsafe {
        *reply_ptr_out = core::ptr::null();
        *reply_len_out = 0;
    }
    if req_len == 0 || req_ptr.is_null() {
        return -1;
    }
    // SAFETY: `ctx_ptr` points to the stack-local `InprocCtx` alive for the entire
    // `run_traced_inproc_fn_planted` invocation; calls are serialized on one thread.
    let ctx = unsafe { &mut *ctx_ptr.cast::<InprocCtx<'_>>() };
    // SAFETY: Checked `req_len > 0` and `req_ptr` non-null; guest guarantees `[req_ptr..req_ptr+req_len]`
    // is readable until this synchronous callback returns.
    let req = unsafe { core::slice::from_raw_parts(req_ptr, req_len) };
    match catch_unwind(AssertUnwindSafe(|| ctx.handler.on_frame(req))) {
        Ok(Ok((ptr, len))) => {
            // SAFETY: Checked non-null above; `ptr[..len]` points into `InprocScriptContext::reply`,
            // valid until the next callback invocation.
            unsafe {
                *reply_ptr_out = ptr;
                *reply_len_out = len;
            }
            0
        }
        Ok(Err(rc)) => rc,
        Err(_) => -1,
    }
}

/// RAII guard clearing the in-process callback hook on return or unwind so no dangling host
/// context pointer can outlive a single invocation.
struct InprocClearGuard(Option<InprocClearFn>);

impl Drop for InprocClearGuard {
    fn drop(&mut self) {
        if let Some(clear) = self.0 {
            // SAFETY: Called on the same thread immediately after the invocation finishes or unwinds.
            unsafe { clear() };
        }
    }
}

/// Owned `dlopen` handle closed on drop when an in-process build-script invocation finishes.
struct InprocLibGuard {
    handle: *mut c_void,
}

impl Drop for InprocLibGuard {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            // SAFETY: `self.handle` was returned non-null by `dlopen` in `run_traced_inproc`.
            unsafe {
                blaze_sys::posix::thread::dlclose(self.handle);
            }
        }
    }
}

#[cfg(target_os = "macos")]
const fn inproc_dlopen_flags() -> core::ffi::c_int {
    use blaze_sys::posix::thread::RtldFlags;
    RtldFlags::LOCAL.with(RtldFlags::NOW).bits()
}

#[cfg(target_os = "linux")]
const fn inproc_dlopen_flags() -> core::ffi::c_int {
    blaze_sys::posix::thread::RTLD_LOCAL | blaze_sys::posix::thread::RTLD_NOW
}

fn last_dlerror() -> String {
    // SAFETY: `dlerror()` returns null or a valid thread-local NUL-terminated string valid until
    // the next `dl*` call on this thread; we copy it immediately into an owned `String`.
    let ptr = unsafe { blaze_sys::posix::thread::dlerror() };
    if ptr.is_null() {
        return "unknown dynamic loader error".to_owned();
    }
    // SAFETY: Checked non-null above; `dlerror` guarantees NUL termination.
    unsafe { CStr::from_ptr(ptr) }.to_string_lossy().into_owned()
}

fn panic_payload_text(payload: &(dyn core::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&'static str>() {
        (*s).to_owned()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "in-process build script panicked".to_owned()
    }
}

/// Runs a `VerifiedSafe` build script in-process against pre-resolved C-ABI hooks (`install`,
/// `entry`, optional `clear`) inside `panic::catch_unwind` (Rule 20), serving every
/// `blaze-comptime` frame synchronously in memory through [`Host`] and [`TracedDriver`].
///
/// # Safety
///
/// `install`, `entry`, and `clear` must obey the [`InprocInstallFn`], [`InprocScriptMainFn`],
/// and [`InprocClearFn`] C-ABI contracts and be safe to invoke on the current worker thread.
pub unsafe fn run_traced_inproc_fn<'a>(
    script: &TracedScript<'_>,
    install: InprocInstallFn,
    entry: InprocScriptMainFn,
    clear: Option<InprocClearFn>,
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, ComptimeScriptError> {
    // SAFETY: Caller upholds the C-ABI safety contract for `install`, `entry`, and `clear`.
    unsafe { run_traced_inproc_fn_planted(script, install, entry, clear, NoPlant, alloc) }
}

/// Planted-bug seam for [`run_traced_inproc_fn`], used by DST parity controls in
/// `comptime_script_tests.rs` (Rule 43).
///
/// # Safety
///
/// Same safety contract as [`run_traced_inproc_fn`].
pub unsafe fn run_traced_inproc_fn_planted<'a, P: Planted<ComptimePlant>>(
    script: &TracedScript<'_>,
    install: InprocInstallFn,
    entry: InprocScriptMainFn,
    clear: Option<InprocClearFn>,
    plant: P,
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, ComptimeScriptError> {
    let shown_out = script
        .env
        .get("OUT_DIR")
        .ok_or_else(|| ComptimeScriptError::MissingVar { package: script.package.to_owned(), name: "OUT_DIR" })?;

    let backing = TracedGrantBacking::prepare(script.package, script.root, script.env, script.deps, alloc)?;
    let slices = TracedGrantSlices::new(&backing, alloc)?;
    let grants = slices.grants(script.package, script.key, script.limits, script.deadline, script.fuel)?;
    let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
    let mut driver = TracedDriver::new_planted(
        script.package,
        script.tree,
        script.root,
        script.deps,
        script.env,
        script.target,
        script.host,
        script.c_mode,
        script.pins,
        script.table,
        plant,
    )
    .with_probes(script.probes);

    let started_at = Instant::now();
    let (call_result, host_error) = {
        let mut state = InprocScriptContext {
            host: &mut host,
            driver: &mut driver,
            alloc,
            started_at,
            reply: OwnVec::new_in(alloc),
            error: None,
            killed: false,
        };
        let result = {
            let mut ctx = InprocCtx { handler: &mut state };
            let ctx_ptr = core::ptr::from_mut(&mut ctx).cast::<u8>();
            let _clear_guard = InprocClearGuard(clear);
            catch_unwind(AssertUnwindSafe(|| -> Result<i32, ComptimeScriptError> {
                // SAFETY: `ctx_ptr` points to `ctx`, alive until after `catch_unwind` exits and
                // `_clear_guard` drops.
                let rc = unsafe { install(inproc_script_frame_trampoline, ctx_ptr) };
                if rc != 0 {
                    return Err(ComptimeScriptError::Inproc {
                        package: script.package.to_owned(),
                        why: format!("{INPROC_INSTALL_SYMBOL} returned {rc}"),
                    });
                }
                // SAFETY: `install` succeeded; `entry` runs serialized on this thread under
                // `catch_unwind` (Rule 20).
                let exit_code = unsafe { entry() };
                Ok(exit_code)
            }))
        };
        (result, state.error.take())
    };

    if let Some(err) = host_error {
        return Err(err);
    }

    let mut panic_stderr = String::new();
    match call_result {
        Ok(Ok(exit_code)) => {
            if !host.state().ended() {
                let mut exit_frame: AVec<'_, u8> = OwnVec::new_in(alloc);
                write_call(&Call::Exit { code: exit_code }, &mut exit_frame, WireLimits::SHIPPED).map_err(
                    |error| ComptimeScriptError::Wire { package: script.package.to_owned(), error },
                )?;
                let body = split_frame(&exit_frame, WireLimits::SHIPPED)
                    .map_err(|error| ComptimeScriptError::Wire { package: script.package.to_owned(), error })?
                    .map(|(body, _)| body)
                    .ok_or_else(|| ComptimeScriptError::Wire {
                        package: script.package.to_owned(),
                        error: WireError::Words,
                    })?;
                let now_ns = elapsed_nanos(started_at);
                host.step(now_ns, Event::Frame(body)).map_err(|error| ComptimeScriptError::HostProtocol {
                    package: script.package.to_owned(),
                    error,
                })?;
                let _ = driver.drain_effects(&mut host, now_ns, alloc, |_| Ok(()))?;
            }
        }
        Ok(Err(install_err)) => {
            if !host.state().ended() {
                return Err(install_err);
            }
        }
        Err(payload) => {
            let msg = panic_payload_text(&*payload);
            if !host.state().ended() {
                return Err(ComptimeScriptError::Crashed {
                    package: script.package.to_owned(),
                    crash: Crash::Gone,
                    stderr: msg,
                });
            }
            panic_stderr = msg;
        }
    }

    let done = host.finish().map_err(|ended| map_ended(script.package, ended, panic_stderr))?;
    driver.finish_done(done, script.key, shown_out, script.limits, alloc)
}

/// Runs a compiled `VerifiedSafe` build-script shared library (`script.dylib` / `script.so`)
/// directly in-process via `dlopen` + `dlsym` + [`run_traced_inproc_fn`] (zero `fork`/`exec`,
/// zero Seatbelt compile, zero temp dir staging, zero socketpair syscalls).
///
/// Verifies parent directory and library permissions (`mode & 0o022 == 0`, matching owner uid,
/// regular file) before calling `dlopen` (Trust rule).
pub fn run_traced_inproc<'a>(
    script: &TracedScript<'_>,
    dylib_path: &str,
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, ComptimeScriptError> {
    let fail = |why: String| ComptimeScriptError::Inproc { package: script.package.to_owned(), why };
    let path = Path::new(dylib_path);
    let parent = path.parent().ok_or_else(|| fail(format!("{dylib_path}: has no parent directory")))?;
    let dir_meta = fs::metadata(parent).map_err(|e| fail(format!("{}: {e}", parent.display())))?;
    if dir_meta.mode() & 0o022 != 0 {
        return Err(fail(format!(
            "{}: mode {:o} lets group or others write it; refusing in-process dlopen",
            parent.display(),
            dir_meta.mode() & 0o7777
        )));
    }
    let meta = fs::metadata(path).map_err(|e| fail(format!("{dylib_path}: {e}")))?;
    if !meta.is_file() {
        return Err(fail(format!("{dylib_path}: is not a regular file")));
    }
    if meta.mode() & 0o022 != 0 || meta.uid() != dir_meta.uid() {
        return Err(fail(format!(
            "{dylib_path}: untrusted permissions (mode {:o}, uid {} != dir uid {})",
            meta.mode() & 0o7777,
            meta.uid(),
            dir_meta.uid()
        )));
    }

    let c_path = CString::new(path.as_os_str().as_bytes())
        .map_err(|_| fail(format!("{dylib_path}: path contains interior NUL byte")))?;
    let c_install = CString::new(INPROC_INSTALL_SYMBOL)
        .map_err(|_| fail("invalid install symbol name".to_owned()))?;
    let c_entry = CString::new(INPROC_SCRIPT_ENTRY_SYMBOL)
        .map_err(|_| fail("invalid entry symbol name".to_owned()))?;
    let c_clear = CString::new(INPROC_CLEAR_SYMBOL)
        .map_err(|_| fail("invalid clear symbol name".to_owned()))?;

    // SAFETY: Clear stale `dlerror` and open the verified shared library with `RTLD_LOCAL | RTLD_NOW`.
    let handle = unsafe {
        let _ = blaze_sys::posix::thread::dlerror();
        blaze_sys::posix::thread::dlopen(c_path.as_ptr(), inproc_dlopen_flags())
    };
    if handle.is_null() {
        return Err(fail(format!("dlopen({dylib_path}) failed: {}", last_dlerror())));
    }
    let lib = InprocLibGuard { handle };

    // SAFETY: `lib.handle` is a live `dlopen` handle and `c_install` is NUL-terminated.
    let install_sym = unsafe {
        let _ = blaze_sys::posix::thread::dlerror();
        blaze_sys::posix::thread::dlsym(lib.handle, c_install.as_ptr())
    };
    if install_sym.is_null() {
        return Err(fail(format!("dlsym({INPROC_INSTALL_SYMBOL}) in {dylib_path} failed: {}", last_dlerror())));
    }

    // SAFETY: `lib.handle` is a live `dlopen` handle and `c_entry` is NUL-terminated.
    let entry_sym = unsafe {
        let _ = blaze_sys::posix::thread::dlerror();
        blaze_sys::posix::thread::dlsym(lib.handle, c_entry.as_ptr())
    };
    if entry_sym.is_null() {
        return Err(fail(format!("dlsym({INPROC_SCRIPT_ENTRY_SYMBOL}) in {dylib_path} failed: {}", last_dlerror())));
    }

    // SAFETY: `lib.handle` is a live `dlopen` handle and `c_clear` is NUL-terminated (optional).
    let clear_sym = unsafe {
        let _ = blaze_sys::posix::thread::dlerror();
        blaze_sys::posix::thread::dlsym(lib.handle, c_clear.as_ptr())
    };

    // SAFETY: `dlsym` returned non-null symbols matching the C-ABI signatures exported by
    // `blaze-comptime-sys` and the compiled `VerifiedSafe` build-script shared library.
    let install: InprocInstallFn = unsafe { core::mem::transmute::<*mut c_void, InprocInstallFn>(install_sym) };
    // SAFETY: As above.
    let entry: InprocScriptMainFn = unsafe { core::mem::transmute::<*mut c_void, InprocScriptMainFn>(entry_sym) };
    let clear: Option<InprocClearFn> = if clear_sym.is_null() {
        None
    } else {
        // SAFETY: As above.
        Some(unsafe { core::mem::transmute::<*mut c_void, InprocClearFn>(clear_sym) })
    };

    // SAFETY: `lib` remains alive across the entire call and symbols were resolved from it.
    let result = unsafe { run_traced_inproc_fn(script, install, entry, clear, alloc) };
    drop(lib);
    result
}

#[allow(clippy::too_many_arguments)]
fn process_buffered_frames(
    incoming: &mut AVec<'_, u8>,
    host: &mut Host<'_, '_>,
    driver: &mut TracedDriver<'_>,
    host_sys_fd: blaze_sys::Fd,
    started_at: Instant,
    deadline: Duration,
    package: &str,
    alloc: Alloc<'_>,
) -> Result<bool, ComptimeScriptError> {
    while !host.state().ended() {
        let Some((body_len, consumed)) =
            split_frame(incoming, WireLimits::SHIPPED)
                .map_err(|error| ComptimeScriptError::Wire { package: package.to_owned(), error })?
                .map(|(body, consumed)| (body.len(), consumed))
        else {
            break;
        };
        let now_ns = elapsed_nanos(started_at);
        let body_end = 4 + body_len;
        let step_res = host.step(now_ns, Event::Frame(&incoming[4..body_end]));
        incoming.drain(..consumed);
        step_res.map_err(|error| ComptimeScriptError::HostProtocol { package: package.to_owned(), error })?;
        if driver.drain_effects(host, now_ns, alloc, |frame| {
            write_all_nonblocking(host_sys_fd, frame, started_at, deadline, package)
        })? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn elapsed_nanos(started: Instant) -> Nanos {
    Nanos(u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX))
}

#[cfg(target_os = "macos")]
fn ticks_to_ns(ticks: u64, (numer, denom): (u32, u32)) -> u64 {
    if denom == 0 {
        return ticks;
    }
    let scaled = (u128::from(ticks) * u128::from(numer)) / u128::from(denom);
    u64::try_from(scaled).unwrap_or(u64::MAX)
}

fn write_all_nonblocking(
    fd: blaze_sys::Fd,
    mut bytes: &[u8],
    started_at: Instant,
    deadline: Duration,
    package: &str,
) -> Result<(), ComptimeScriptError> {
    while !bytes.is_empty() {
        if started_at.elapsed() >= deadline {
            return Err(ComptimeScriptError::Deadline {
                package: package.to_owned(),
                after_ns: u64::try_from(deadline.as_nanos()).unwrap_or(u64::MAX),
            });
        }
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => {
                return Err(ComptimeScriptError::Io {
                    package: package.to_owned(),
                    op: "write(eof)",
                    errno: i32::from(blaze_sys::Errno::Pipe.raw()),
                });
            }
            Ok(n) => bytes = &bytes[n..],
            Err(blaze_sys::Errno::Intr) => continue,
            Err(blaze_sys::Errno::Again) => {
                let mut fds = [blaze_sys::posix::io::PollFd::new(fd, blaze_sys::posix::io::PollEvents::OUT)];
                let _ = blaze_sys::posix::io::poll(&mut fds, Some(blaze_sys::Timespec::from_duration(POLL_SLICE)));
            }
            Err(errno) => {
                return Err(ComptimeScriptError::Io {
                    package: package.to_owned(),
                    op: "write",
                    errno: i32::from(errno.raw()),
                });
            }
        }
    }
    Ok(())
}

fn drain_raw_pipe(fd: &OwnedFd, take: &mut dyn FnMut(&[u8])) {
    let mut buf = [0u8; 4096];
    let raw = blaze_sys::Fd::new(fd.as_raw_fd());
    for _ in 0..MOST_PIPE_READS {
        match blaze_sys::posix::io::read(raw, &mut buf) {
            Ok(0) => break,
            Ok(n) => {
                if let Some(chunk) = buf.get(..n) {
                    take(chunk);
                }
            }
            Err(blaze_sys::Errno::Intr) => {}
            Err(_) => break,
        }
    }
}

fn push_tail(tail: &mut Vec<u8>, chunk: &[u8]) {
    tail.extend_from_slice(chunk);
    if tail.len() > STDERR_CAP {
        let drop_len = tail.len() - STDERR_CAP;
        tail.drain(..drop_len);
    }
}

/// Spawns `program` with **zero ambient filesystem roots** (defense in depth) and `child_fd`
/// inherited as FD [`COMPTIME_FD`] (4).
#[cfg(target_os = "macos")]
fn spawn_confined_child(
    package: &str,
    program: &str,
    _deadline: Duration,
    child_fd: &OwnedFd,
    alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, ComptimeScriptError> {
    use blaze_roots::seatbelt::{MACOS_SYSTEM, SbplAccess, SbplRule, render_sbpl};

    let rules = [
        SbplRule { path: program, subtree: false, access: SbplAccess::Exec },
        SbplRule { path: MACOS_SYSTEM[0], subtree: true, access: SbplAccess::Read },
        SbplRule { path: MACOS_SYSTEM[1], subtree: true, access: SbplAccess::Read },
        SbplRule { path: MACOS_SYSTEM[2], subtree: true, access: SbplAccess::Read },
        SbplRule { path: "/dev/null", subtree: false, access: SbplAccess::Write },
    ];
    let profile = render_sbpl(rules.into_iter(), alloc).map_err(|e| ComptimeScriptError::Confinement {
        package: package.to_owned(),
        why: format!("Seatbelt SBPL profile failed: {e:?}"),
    })?;
    let profile_text = core::str::from_utf8(&profile[..profile.len().saturating_sub(1)]).map_err(|_| {
        ComptimeScriptError::Confinement {
            package: package.to_owned(),
            why: "Seatbelt SBPL profile is not UTF-8".to_owned(),
        }
    })?;

    let command = blaze_core::Command {
        program: PathBuf::from("/usr/bin/sandbox-exec"),
        args: vec![OsString::from("-p"), OsString::from(profile_text), OsString::from(program)],
        env: Vec::new(),
        dir: PathBuf::from("/"),
        stdin: Vec::new(),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let inherit = [(child_fd.as_fd(), COMPTIME_FD)];
    let link = RunLink {
        inherit: &inherit,
        own_group: true,
        streams: Streams::PIPED,
        arg0: None,
        parent_death: ParentDeath::STRONGEST,
        confine: None,
    };
    start_run(&command, &link).map_err(|e| ComptimeScriptError::SpawnChild {
        package: package.to_owned(),
        why: e.to_string(),
    })
}

/// Spawns `program` on Linux under Landlock ABI >= 3 + seccomp (`processes: false`, no sockets) +
/// `Rlimit`s with **zero ambient filesystem roots** and `child_fd` inherited as FD [`COMPTIME_FD`].
#[cfg(target_os = "linux")]
fn spawn_confined_child(
    package: &str,
    program: &str,
    deadline: Duration,
    child_fd: &OwnedFd,
    _alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, ComptimeScriptError> {
    use blaze_sys::linux::{
        AccessFs, AccessNet, CWD, OpenFlags, PathBeneath, RulesetAttr, SockFilter,
        confine::{self, ChildConfine, Filter, MOST_FILTER, Resource, Rlimit},
        landlock_abi, landlock_add_rule_path, landlock_create_ruleset, openat,
    };

    const LEAST_ABI: u32 = 3;
    const SCOPES: u64 = 0b11;
    #[cfg(target_arch = "x86_64")]
    const LINUX_SYSTEM: &[&str] = &["/usr/lib", "/lib", "/lib64", "/etc/ld.so.cache"];
    #[cfg(not(target_arch = "x86_64"))]
    const LINUX_SYSTEM: &[&str] = &["/usr/lib", "/lib", "/etc/ld.so.cache"];

    let confine_err = |why: String| ComptimeScriptError::Confinement { package: package.to_owned(), why };
    let abi = landlock_abi().map_err(|e| confine_err(format!("landlock_abi failed (errno {})", e.raw())))?;
    if abi < LEAST_ABI {
        return Err(confine_err(format!("Landlock ABI {abi} is below required minimum {LEAST_ABI}")));
    }
    let handled = AccessFs::ALL_ABI1.with(AccessFs::REFER).with(AccessFs::TRUNCATE);
    let attr = RulesetAttr {
        handled_access_fs: handled.bits(),
        handled_access_net: if abi >= 4 { AccessNet::BIND_TCP.with(AccessNet::CONNECT_TCP).bits() } else { 0 },
        scoped: if abi >= 6 { SCOPES } else { 0 },
    };
    let ruleset = landlock_create_ruleset(&attr)
        .map_err(|e| confine_err(format!("landlock_create_ruleset failed (errno {})", e.raw())))?;

    let file_rights = AccessFs::EXECUTE
        .with(AccessFs::WRITE_FILE)
        .with(AccessFs::READ_FILE)
        .with(AccessFs::TRUNCATE)
        .bits();
    let add_path = |path_str: &str, access: u64, optional: bool| -> Result<(), ComptimeScriptError> {
        let c_path = std::ffi::CString::new(path_str)
            .map_err(|_| confine_err(format!("path `{path_str}` contains interior NUL")))?;
        let flags = OpenFlags::PATH.with(OpenFlags::CLOSE_ON_EXEC);
        let (fd, is_dir) = match openat(CWD, blaze_sys::Path::new(&c_path), flags.with(OpenFlags::DIRECTORY), 0) {
            Ok(fd) => (fd, true),
            Err(blaze_sys::Errno::NotDir) => match openat(CWD, blaze_sys::Path::new(&c_path), flags, 0) {
                Ok(fd) => (fd, false),
                Err(blaze_sys::Errno::NoEnt) if optional => return Ok(()),
                Err(e) => return Err(confine_err(format!("openat({path_str}) failed (errno {})", e.raw()))),
            },
            Err(blaze_sys::Errno::NoEnt) if optional => return Ok(()),
            Err(e) => return Err(confine_err(format!("openat({path_str}) failed (errno {})", e.raw()))),
        };
        // Landlock refuses directory-only rights (`READ_DIR`, etc.) on regular file descriptors.
        let allowed_access = if is_dir { access } else { access & file_rights };
        let pb = PathBeneath { allowed_access, parent_fd: fd.fd().raw() };
        landlock_add_rule_path(ruleset.fd(), &pb)
            .map_err(|e| confine_err(format!("landlock_add_rule({path_str}) failed (errno {})", e.raw())))
    };

    let file_exec = AccessFs::EXECUTE.with(AccessFs::READ_FILE).bits();
    add_path(program, file_exec, false)?;
    let sys_access = AccessFs::EXECUTE.with(AccessFs::READ_FILE).with(AccessFs::READ_DIR).bits();
    for &sys in LINUX_SYSTEM {
        add_path(sys, sys_access, true)?;
    }
    let null_access = AccessFs::READ_FILE.with(AccessFs::WRITE_FILE).with(AccessFs::TRUNCATE).bits();
    add_path("/dev/null", null_access, false)?;

    let mut filter = [SockFilter { code: 0, jt: 0, jf: 0, k: 0 }; MOST_FILTER];
    let filter_len = confine::build(Filter { processes: false }, &mut filter).len();
    let seconds = (deadline.as_secs() + u64::from(deadline.subsec_nanos() > 0)).max(1);
    let limits = [
        (Resource::Cpu, Rlimit { soft: seconds, hard: seconds.saturating_add(1) }),
        (Resource::AddressSpace, Rlimit { soft: 4 << 30, hard: 4 << 30 }),
        (Resource::Core, Rlimit { soft: 0, hard: 0 }),
    ];
    let confine = ChildConfine {
        ruleset: ruleset.fd(),
        filter: filter.get(..filter_len).unwrap_or(&[]),
        limits: &limits,
        exec_fd: None,
    };

    let command = blaze_core::Command {
        program: PathBuf::from(program),
        args: Vec::new(),
        env: Vec::new(),
        dir: PathBuf::from("/"),
        stdin: Vec::new(),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let inherit = [(child_fd.as_fd(), COMPTIME_FD)];
    let link = RunLink {
        inherit: &inherit,
        own_group: true,
        streams: Streams::PIPED,
        arg0: None,
        parent_death: ParentDeath::STRONGEST,
        confine: Some(&confine),
    };
    start_run(&command, &link).map_err(|e| ComptimeScriptError::SpawnChild {
        package: package.to_owned(),
        why: e.to_string(),
    })
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn spawn_confined_child(
    package: &str,
    _program: &str,
    _deadline: Duration,
    _child_fd: &OwnedFd,
    _alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, ComptimeScriptError> {
    Err(ComptimeScriptError::Confinement {
        package: package.to_owned(),
        why: "traced build-script confinement is supported on macOS and Linux only".to_owned(),
    })
}
