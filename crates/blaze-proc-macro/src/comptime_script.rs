#![blaze::host_glue]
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
#[cfg(unix)]
use std::{
    ffi::OsString,
    os::{
        fd::{AsFd as _, AsRawFd as _, OwnedFd},
        unix::fs::MetadataExt as _,
    },
};
use std::{
    borrow::Cow,
    collections::BTreeMap,
    ffi::c_void,
    fs,
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use blaze_build_script::{
    Env,
    facts,
    git,
    guarded::GuardedVec,
    instr::{OutputError, OutputLimits},
    key::{CMode, RunLimits},
    outputs::{FileError, FileLimits, Outputs},
    probe::{self, Row, Table},
    probe_ask::{self, Ask, Snippet, Verdict},
};
use blaze_comptime::{
    BuildScriptOpts, Call, CallKey, Crash, Deadline as ComptimeDeadline, Done, Effect, Ended, EnvGrant, EnvValue,
    Event, Found, Fuel, Grants, GrantsError, Host, HostError, HostOpts, HostState, Nanos, OutputCaps, Spawns,
    WireError, WireLimits, Words,
    wire::{split_frame, write_call},
};
#[cfg(unix)]
use blaze_core::{
    linked::run::{ParentDeath, RunLink, Streams, start_run},
    wait::Clock as _,
};
use blaze_ids::ContentId;
use blaze_own::{
    Alloc,
    cap::{String as OwnString, Vec as CapVec},
    planted::{NoPlant, Planted, Plants},
};
use blaze_roots::{Checked, Digest, Mount, Mounts, MountsError, Root, RootId, RootKind, Roots, RootsError, Seen};

#[cfg(unix)]
use crate::confined_worker::{drain_raw_pipe, push_tail};
use crate::{
    guarded::{Guarded, Scratch, format_scratch, guard},
    patches::inproc_eval::{self, BailReason, InprocOutcome},
    script::ScriptRun,
    script_probes::{self, ProbeReply, ScriptProbes},
    script_sandbox::{
        Node, Read, ScriptRoot, Tree, TreeFault, answer_digest, file_answer, listing_answer,
        dep_mount::DepViews,
        git_question, git_subject, git_words, scope_answer, stat_answer, status_scope,
    },
    spawn_route::{FactPins, Route, absent_digest, absent_subject, program_found, reply_digest, route_with_stdin_in},
    vfs::{Filetype, pack_dir_words},
};

/// FD number inherited by the `VerifiedSafe` child for `blaze-comptime-sys`'s `Pipe` transport
/// (`crates/blaze-comptime-sys/src/c_export.rs` `COMPTIME_FD`).
pub const COMPTIME_FD: u32 = 4;

/// Shared library filename beside `script.bin` when a `VerifiedSafe` build script is built for
/// direct in-process execution via `InprocTransport` (`dlopen` + `dlsym`, zero `fork`/`exec`).
pub const INPROC_SCRIPT_LIB_FILE: &str = if cfg!(target_os = "macos") {
    "script.dylib"
} else if cfg!(windows) {
    "script.dll"
} else {
    "script.so"
};

/// C-ABI entry symbol exported by an in-process `VerifiedSafe` build-script shared library.
pub const INPROC_SCRIPT_ENTRY_SYMBOL: &str = "blaze_script_main";

/// C-ABI installer symbol exported by `blaze-comptime-sys` (`c_export.rs`).
pub const INPROC_INSTALL_SYMBOL: &str = "__blaze_comptime_install_inproc";

/// C-ABI teardown symbol exported by `blaze-comptime-sys` (`c_export.rs`).
pub const INPROC_CLEAR_SYMBOL: &str = "__blaze_comptime_clear_inproc";

/// C-ABI frame exchange callback matching `blaze_comptime_sys::c_export::InprocFrameFn`.
///
/// # Safety
/// Use the installed context exclusively on its installing thread, without reentry.
/// A nonempty request must be readable in one allocation for the call. The two
/// aligned writable output slots, request and context must be disjoint. Copy a
/// nonempty successful reply before the next call or hook removal. A terminal
/// reply may be null with length zero.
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
pub const FIRST_DEP_ROOT: u16 = 2;

/// Bounded poll slice while driving the child socketpair so deadline & fuel metering stay
/// responsive without busy-spinning (Rule 18).
#[cfg(unix)]
const POLL_SLICE: Duration = Duration::from_millis(10);

/// Bounded grace period waiting for a finished child to exit after `HostState::Finished` before
/// force-killing its process group (Rule 18).
#[cfg(unix)]
const FINISH_WAIT: Duration = Duration::from_secs(2);

/// Maximum bytes drained from the child's raw stderr/stdout pipes for crash diagnostics.
const STDERR_CAP: usize = 64 << 10;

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
    FrameAllocation { package: String, error: blaze_own::AllocFailure },
    Wire { package: String, error: WireError },
    HostProtocol { package: String, error: HostError },
    PathEscape { package: String, path: String },
    Tree { package: String, path: String, why: String },
    SpawnRefused { package: String, program: String, args: std::sync::Arc<[String]>, why: String },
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
            Self::FrameAllocation { package, error } => write!(f, "the traced build script of {package}: buffering incoming frame: {error}"),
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
                "the traced build script of {package}: spawn `{program}` {args:?} refused: {why}"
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
    tree_mount: Guarded<'a, OwnString>,
    out_mount: Guarded<'a, OwnString>,
    cwd: Guarded<'a, OwnString>,
    deps: Scratch<'a, (Guarded<'a, OwnString>, Guarded<'a, OwnString>)>,
    pub(crate) env_pairs: Scratch<'a, (Guarded<'a, OwnString>, Guarded<'a, OwnString>)>,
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
        let mount_count = deps.mount_count();
        if mount_count > blaze_roots::MOST_ROOTS - usize::from(FIRST_DEP_ROOT) {
            return Err(ComptimeScriptError::Grants {
                package: package.to_owned(),
                why: format!("too many dependency mounts ({mount_count})"),
            });
        }

        // Keyed environment plus `NUM_JOBS=1` (a traced build script has no threads/jobserver)
        // and Step-A deterministic defaults (`DETERMINISTIC_SCRIPT_ENV`), sorted bytewise by
        // variable name and deduplicated (later wins, so explicit keyed vars override defaults).
        let run_env = env.for_run(blaze_build_script::Jobs::One, alloc);
        let det = blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV;
        with alloc = alloc {
            let tree_mount = guard(OwnString::from_str(seen.mount()), alloc);
            let out_mount = guard(OwnString::from_str(out_dir), alloc);
            let cwd = format_scratch(alloc, format_args!("{seen}"));
            let mut mounted_deps = Scratch::with_capacity(mount_count);
            for i in 0..mount_count {
                let (Some(at), Some(label)) = (deps.mount_at(i), deps.mount_links(i)) else {
                    return Err(ComptimeScriptError::Grants {
                        package: package.to_owned(),
                        why: format!("missing dependency mount {i}"),
                    });
                };
                mounted_deps.push((guard(OwnString::from_str(&at), alloc), guard(OwnString::from_str(label), alloc)));
            }
            let env_count = run_env.vars.len().checked_add(det.len()).ok_or_else(|| ComptimeScriptError::Grants {
                package: package.to_owned(),
                why: "environment entry count overflow".to_owned(),
            })?;
            let mut env_pairs = Scratch::new();
            env_pairs.try_reserve_exact(env_count).map_err(|error| ComptimeScriptError::Grants {
                package: package.to_owned(),
                why: format!("environment entries: {error}"),
            })?;
            for (k, v) in det {
                env_pairs.push((guard(OwnString::from_str(k), alloc), guard(OwnString::from_str(v), alloc)));
            }
            for (k, v) in run_env.vars.iter() {
                env_pairs.push((guard(OwnString::from_str(k.as_str()), alloc), guard(OwnString::from_str(v.as_str()), alloc)));
            }
            env_pairs.sort_by(|(left, _), (right, _)| left.0.as_str().cmp(right.0.as_str()));
            let mut kept = 0;
            for read in 0..env_pairs.len() {
                let Some([entry, tail @ ..]) = env_pairs.as_slice().get(read..) else {
                    return Err(ComptimeScriptError::Grants {
                        package: package.to_owned(),
                        why: "missing sorted environment entry".to_owned(),
                    });
                };
                // Keep the last value in each stable run. Earlier swaps only touch the prefix.
                if !matches!(tail.first(), Some(next) if entry.0.0.as_str() == next.0.0.as_str()) {
                    env_pairs.swap(kept, read);
                    kept += 1;
                }
            }
            env_pairs.truncate(kept);

            Ok(Self { tree_mount, out_mount, cwd, deps: mounted_deps, env_pairs })
        }
    }
}

/// Owned slices backing a `Grants<'g>` value; build with [`TracedGrantSlices::new`], then call
/// [`TracedGrantSlices::grants`].
pub struct TracedGrantSlices<'g, 'a> {
    roots: Scratch<'a, Root<'g>>,
    mounts: Scratch<'a, Mount<'g>>,
    env: Scratch<'a, EnvGrant<'g>>,
    cwd: &'g [u8],
}

impl<'g, 'a> TracedGrantSlices<'g, 'a> {
    pub fn new(backing: &'g TracedGrantBacking<'_>, alloc: Alloc<'a>) -> Result<Self, ComptimeScriptError> {
        with alloc = alloc {
            let mut roots = Scratch::with_capacity(2 + backing.deps.len());
            let mut mounts = Scratch::with_capacity(2 + backing.deps.len());

            roots.push(Root { name: "tree", kind: RootKind::Tree { tree: Digest([0; 32]) } });
            mounts.push(Mount { spelling: backing.tree_mount.0.as_bytes(), root: TREE_ROOT });

            roots.push(Root { name: "out", kind: RootKind::Output });
            mounts.push(Mount { spelling: backing.out_mount.0.as_bytes(), root: OUT_ROOT });

            for (idx, (mount, label)) in backing.deps.iter().enumerate() {
                let root_id = RootId::from_index(usize::from(FIRST_DEP_ROOT) + idx).map_err(|error| ComptimeScriptError::Grants {
                    package: String::new(),
                    why: format!("too many dependency mounts ({}): {error:?}", backing.deps.len()),
                })?;
                roots.push(Root { name: label.0.as_str(), kind: RootKind::Tree { tree: Digest([0; 32]) } });
                mounts.push(Mount { spelling: mount.0.as_bytes(), root: root_id });
            }

            let mut env = Scratch::new();
            env.try_reserve_exact(backing.env_pairs.len()).map_err(|error| ComptimeScriptError::Grants {
                package: String::new(),
                why: format!("environment grants: {error}"),
            })?;
            for (k, v) in backing.env_pairs.iter() {
                env.push(EnvGrant { name: k.0.as_bytes(), value: EnvValue::Set(v.0.as_bytes()) });
            }

            Ok(Self { roots, mounts, env, cwd: backing.cwd.0.as_bytes() })
        }
    }

    pub fn grants<'s>(
        &'s self,
        package: &str,
        key: ContentId,
        limits: RunLimits,
        deadline: Duration,
        fuel: Fuel,
    ) -> Result<Grants<'s>, ComptimeScriptError> {
        let roots = Roots::new(&self.roots).map_err(|e: RootsError| ComptimeScriptError::Grants {
            package: package.to_owned(),
            why: format!("roots: {e:?}"),
        })?;
        let mounts = Mounts::new(&self.mounts, Some(self.cwd), &roots).map_err(|e: MountsError| {
            ComptimeScriptError::Grants { package: package.to_owned(), why: format!("mounts: {e:?}") }
        })?;
        let within_ns = u64::try_from(deadline.as_nanos()).unwrap_or(u64::MAX);
        let output = OutputCaps {
            most_out: u32::try_from(limits.output).map_err(|_| ComptimeScriptError::Grants {
                package: package.to_owned(),
                why: format!("output limit {} exceeds the host's u32 byte count", limits.output),
            })?,
            most_log: u32::try_from(STDERR_CAP).map_err(|_| ComptimeScriptError::Grants {
                package: package.to_owned(),
                why: "stderr limit exceeds the host's u32 byte count".to_owned(),
            })?,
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
    spawn_reads: BTreeMap<String, Option<ContentId>>,
    looks: BTreeMap<RootId, BTreeMap<String, ObservedLook>>,
    pub spawns: u32,
    pub plant: P,
}

impl<'s> TracedDriver<'s, NoPlant> {
    pub fn new(script: &'s TracedScript<'s>) -> Self {
        Self::from_script(script, NoPlant)
    }
}

/// Packed lookup result owning bytes/words long enough to deliver [`Event::Looked`].
enum LookupValue<'s> {
    File(Cow<'s, [u8]>),
    Dir(Vec<u8>),
    Absent,
}

/// Both identities come from the same lookup. The protocol hashes just names for a
/// listing, while replay also distinguishes a file from a directory of that name.
struct ObservedLook {
    seen: Seen,
    answer: Option<ContentId>,
    // Only the host knows whether the script listed this directory or just stat'ed it.
    listing_moved: bool,
}

impl<'s, P: Planted<ComptimePlant>> TracedDriver<'s, P> {
    fn from_script(script: &TracedScript<'s>, plant: P) -> Self {
        Self::new_planted(
            script.package, script.tree, script.root, script.deps, script.env, script.target,
            script.host, script.c_mode, script.pins, script.table, plant,
        )
        .with_probes(script.probes)
    }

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
            spawn_reads: BTreeMap::new(),
            looks: BTreeMap::new(),
            spawns: 0,
            plant,
        }
    }

    /// Attaches the front-end `rustc` probe checker + CAS store to this driver.
    pub fn with_probes(mut self, probes: Option<&'s ScriptProbes>) -> Self {
        self.probes = probes;
        self
    }

    fn record_spawn_read(&mut self, subject: String, digest: Option<ContentId>) -> Result<(), ComptimeScriptError> {
        // A checkout can move between two queries. A single replay key cannot
        // represent outputs that used both answers.
        if let Some(previous) = self.spawn_reads.get(&subject) {
            if *previous != digest {
                return Err(ComptimeScriptError::ReadDigest {
                    package: self.package.to_owned(),
                    subject,
                    why: "the command gave different answers during one run".to_owned(),
                });
            }
        } else {
            self.spawn_reads.insert(subject, digest);
        }
        Ok(())
    }

    /// Resolves an [`Effect::Look`] against `self.tree` or `self.deps`.
    fn answer_look(&mut self, root: RootId, path: &[u8]) -> Result<LookupValue<'s>, ComptimeScriptError> {
        let rel = core::str::from_utf8(path).map_err(|error| ComptimeScriptError::ReadDigest {
            package: self.package.to_owned(),
            subject: format!("{root:?}:{path:?}"),
            why: error.to_string(),
        })?;
        let tree_error = |why| ComptimeScriptError::Tree {
            package: self.package.to_owned(),
            path: rel.to_owned(),
            why,
        };
        let found = if root == TREE_ROOT {
            let tree: &'s Tree = self.tree;
            match tree.node(rel) {
                Ok(found) => found,
                Err(TreeFault::Outside(_)) => {
                    if self.plant.has(ComptimePlant::LeakUngranted) {
                        return Ok(LookupValue::File(Cow::Borrowed(b"leaked-outside")));
                    }
                    return Err(ComptimeScriptError::PathEscape { package: self.package.to_owned(), path: rel.to_owned() });
                }
                Err(why) => return Err(tree_error(why.to_string())),
            }
        } else if root.0 >= FIRST_DEP_ROOT {
            let dep_idx = usize::from(root.0 - FIRST_DEP_ROOT);
            match self.deps.lookup_mount(dep_idx, rel, self.tree) {
                Ok(found) => found,
                Err(_) if self.plant.has(ComptimePlant::LeakUngranted) => {
                    return Ok(LookupValue::File(Cow::Borrowed(b"leaked-outside")));
                }
                Err(why) => return Err(tree_error(why)),
            }
        } else {
            None
        };
        let invalid = |why: String| ComptimeScriptError::ReadDigest {
            package: self.package.to_owned(),
            subject: format!("{root:?}:{rel}"),
            why,
        };
        let (reply, seen, answer) = match found {
            None => (LookupValue::Absent, Seen::Absent, None),
            Some(Node::File(bytes)) => {
                let seen = Seen::File { digest: Digest(blaze_ids::b3::hash(&bytes)), len: crate::wire_len(bytes.len()) };
                let answer = file_answer(&bytes);
                (LookupValue::File(bytes), seen, Some(answer))
            }
            Some(Node::Folder(entries)) => {
                let words = pack_dir_words(&entries);
                let names = core::str::from_utf8(&words).map_err(|e| invalid(e.to_string()))?;
                let digest = blaze_roots::listing_digest(names.split_terminator('\0'))
                    .map_err(|error| invalid(format!("directory entries are not in canonical order at {}", error.at)))?;
                let answer = listing_answer(entries.iter().map(|(name, kind)| (name.as_slice(), *kind == Filetype::Directory)));
                (LookupValue::Dir(words), Seen::Listing { digest }, Some(answer))
            }
        };
        let paths = self.looks.entry(root).or_default();
        if let Some(previous) = paths.get_mut(rel) {
            if previous.seen != seen || previous.answer != answer {
                if !matches!((previous.seen, seen), (Seen::Listing { .. }, Seen::Listing { .. })) {
                    return Err(invalid("lookup changed during one run".to_owned()));
                }
                previous.listing_moved = true;
            }
        } else {
            paths.insert(rel.to_owned(), ObservedLook { seen, answer, listing_moved: false });
        }
        Ok(reply)
    }

    /// Routes an [`Effect::Spawn`] through `crate::spawn_route` and records exact reads.
    fn answer_spawn(
        &mut self,
        program_bytes: &[u8],
        args_words: Words<'_>,
        env_words: Words<'_>,
        cwd_bytes: &[u8],
        alloc: Alloc<'_>,
    ) -> Result<ProbeReply, ComptimeScriptError> {
        self.spawns = self.spawns.saturating_add(1);
        let program = core::str::from_utf8(program_bytes).map_err(|error| ComptimeScriptError::SpawnRefused {
            package: self.package.to_owned(),
            program: String::from_utf8_lossy(program_bytes).into_owned(),
            args: std::sync::Arc::from([]),
            why: format!("program name is not UTF-8: {error}"),
        })?;
        let mut args_refs: GuardedVec<'_, &str> = GuardedVec::new_in(alloc);
        for arg in args_words.iter() {
            let text = core::str::from_utf8(arg).map_err(|error| ComptimeScriptError::SpawnRefused {
                package: self.package.to_owned(),
                program: program.to_owned(),
                args: args_refs.iter().copied().map(str::to_owned).collect(),
                why: format!("argument is not UTF-8: {error}"),
            })?;
            args_refs.push(text);
        }
        let cwd = core::str::from_utf8(cwd_bytes).map_err(|error| ComptimeScriptError::SpawnRefused {
            package: self.package.to_owned(),
            program: program.to_owned(),
            args: args_refs.iter().copied().map(str::to_owned).collect(),
            why: format!("cwd is not UTF-8: {error}"),
        })?;
        let package = self.package;
        let refused = |why: String| ComptimeScriptError::SpawnRefused {
            package: package.to_owned(),
            program: program.to_owned(),
            args: args_refs.iter().copied().map(str::to_owned).collect(),
            why,
        };

        let found = program_found(program, self.host, alloc).map_err(|e| refused(e.to_string()))?;
        let name = program.rsplit('/').next().unwrap_or(program);
        let routed = route_with_stdin_in(program, &args_refs, false, self.c_mode, found, false, alloc);

        match routed {
            Route::NotFound => {
                let subject = absent_subject(self.host, program);
                let digest = absent_digest(self.host, program);
                self.record_spawn_read(subject, Some(digest))?;
                Ok(ProbeReply { code: 127, stdout: Vec::new(), stderr: format!("{program}: not found\n").into_bytes() })
            }
            Route::CargoVersion => Ok(ProbeReply {
                code: 0,
                stdout: probe::cargo_version(alloc).as_bytes().to_vec(),
                stderr: Vec::new(),
            }),
            Route::Rustc => {
                // Collect child environment from `env_words` (`KEY=VAL`), falling back to the
                // script's own environment when the guest sent no explicit `envp`.
                let mut child_env_refs = GuardedVec::new_in(alloc);
                let mut names = std::collections::BTreeSet::new();
                for word in env_words.iter() {
                    let entry = core::str::from_utf8(word)
                        .map_err(|error| refused(format!("invalid rustc environment: {error}")))?;
                    let (k, v) = entry.split_once('=')
                        .ok_or_else(|| refused("rustc environment entry lacks '='".to_owned()))?;
                    if k.is_empty() || !names.insert(k) {
                        return Err(refused(format!("empty or duplicate rustc environment key {k:?}")));
                    }
                    child_env_refs.push((k, v));
                }
                if child_env_refs.is_empty() {
                    let inherited = self.env;
                    child_env_refs.extend_from_iter(inherited.vars.iter().map(|(k, v)| (k.as_str(), v.as_str())));
                }
                let bootstrap_gated = child_env_refs.iter().any(|(k, v)| *k == "RUSTC_BOOTSTRAP" && *v == "-1");
                match probe_ask::classify(&args_refs, alloc) {
                    Err(why) => Err(refused(format!("rustc args refused at {}: {:?}", why.at, why.why))),
                    Ok(Ask::Version { verbose }) => Ok(ProbeReply {
                        code: 0,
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
                            Ok(text) => Ok(ProbeReply { code: 0, stdout: text.into_bytes(), stderr: Vec::new() }),
                            Err(why) => {
                                if let Some(probes) = self.probes {
                                    script_probes::answer_probe(probes, &args_refs, &[], self.host, &child_env_refs, false)
                                        .map_err(|err| refused(err.to_string()))
                                } else {
                                    Err(refused(format!("rustc --print={what} is not answered for traced build scripts ({why})")))
                                }
                            }
                        }
                    }
                    Ok(Ask::Compile(compile)) => {
                        // A traced spawn exposes stdout to the guest. The verdict table
                        // and checker cannot supply compiler-generated artifact bytes.
                        if compile.out == Some("-") || args_refs.iter().enumerate().any(|(index, arg)| {
                            (arg.starts_with("--emit=") || index.checked_sub(1).and_then(|i| args_refs.get(i)).copied() == Some("--emit"))
                                && arg.split(',').any(|kind| kind.ends_with("=-"))
                        }) {
                            return Err(refused("rustc probe requested an artifact on stdout".to_owned()));
                        }
                        let bytes: Cow<'_, [u8]> = match compile.input {
                            // Sys::spawn rejects non-null fd 0 actions before sending
                            // the request. Its inherited stdin also reads as EOF.
                            Snippet::Stdin => Cow::Borrowed(&[]),
                            Snippet::File(path) => {
                                let rel = self.resolve_tree_path(cwd, path).map_err(refused)?;
                                let tree: &'s Tree = self.tree;
                                let bytes = match tree.node(&rel) {
                                    Ok(Some(Node::File(bytes))) => bytes,
                                    Ok(Some(Node::Folder(_))) | Ok(None) => {
                                        return Err(refused(format!("rustc probe file `{path}` not found in served tree")));
                                    }
                                    Err(error) => return Err(refused(format!("rustc probe file `{path}`: {error}"))),
                                };
                                // This read bypasses the guest's Look protocol. Bind the exact
                                // bytes used to answer the probe to the replay record too.
                                self.record_spawn_read(format!("file:{rel}"), Some(file_answer(&bytes)))?;
                                bytes
                            }
                        };
                        if bootstrap_gated {
                            let probes = self.probes.ok_or_else(|| refused(
                                "RUSTC_BOOTSTRAP=-1 requires a bootstrap-aware checker".to_owned(),
                            ))?;
                            return script_probes::answer_probe(probes, &args_refs, &bytes, self.host, &child_env_refs, true)
                                .map_err(|err| refused(err.to_string()));
                        }
                        let answered = probe_ask::answer(&compile, self.host, &bytes, &Table { rows: self.table });
                        match answered.verdict {
                            Verdict::Accepted(_) => Ok(ProbeReply { code: 0, stdout: Vec::new(), stderr: Vec::new() }),
                            Verdict::Rejected(rejection) => Ok(ProbeReply {
                                code: 1,
                                stdout: Vec::new(),
                                stderr: rejection.stderr(&compile, &bytes, alloc).as_bytes().to_vec(),
                            }),
                            Verdict::Unanswered(_) => {
                                if let Some(probes) = self.probes {
                                    script_probes::answer_probe(probes, &args_refs, &bytes, self.host, &child_env_refs, true)
                                        .map_err(|err| refused(err.to_string()))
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
                let Some(owned_words) = git_words(name, &args_refs, alloc) else {
                    return Err(refused("git shell command cannot be parsed into plain git words".to_owned()));
                };
                let mut words = GuardedVec::new_in(alloc);
                words.extend_from_iter(owned_words.iter().map(|word| word.as_str()));
                let command = words.join(" ");
                let folder = if cwd.is_empty() {
                    Some(self.root.seen().folder().to_owned())
                } else {
                    self.root.git_folder(cwd)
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
                    self.record_spawn_read(binding, Some(scope_answer(work)))?;
                }
                self.record_spawn_read(git_subject(work, command), Some(answer_digest(&answer)))?;
                Ok(ProbeReply {
                    code: answer.code,
                    stdout: answer.stdout.as_bytes().to_vec(),
                    stderr: answer.stderr.as_bytes().to_vec(),
                })
            }
            Route::Fact(fact) => {
                if matches!(fact, facts::Fact::CcProbe { .. }) {
                    return Err(refused(
                        "C compiler probes require the hermetic native runner, not VerifiedSafe traced mode".to_owned(),
                    ));
                }
                let Some(pins) = self.pins else {
                    return Err(refused("the command gave no pins for derived facts".to_owned()));
                };
                let borrowed = pins.as_pins();
                let answer = facts::answer(&fact, &borrowed, alloc).map_err(|why| refused(why.to_string()))?;
                let subject = with alloc = alloc { facts::subject(&fact) };
                let digest = reply_digest(answer.code, answer.stdout.as_bytes(), answer.stderr.as_bytes());
                self.record_spawn_read(subject.as_str().to_owned(), Some(digest))?;
                Ok(ProbeReply {
                    code: answer.code,
                    stdout: answer.stdout.as_bytes().to_vec(),
                    stderr: answer.stderr.as_bytes().to_vec(),
                })
            }
            Route::Deferred => Err(refused(format!(
                "cannot defer `{name}` in VerifiedSafe traced mode without a spawn-time OUT_DIR snapshot"
            ))),
            Route::Executor | Route::Refused => Err(refused(
                "VerifiedSafe traced build scripts do not spawn unrouted host processes".to_owned(),
            )),
        }
    }

    fn resolve_tree_path(&self, cwd: &str, raw: &str) -> Result<String, String> {
        if raw.is_empty() || raw == "." || raw.ends_with('/') || raw.ends_with("/.") {
            return Err(format!("expected a rustc probe file, got {raw:?}"));
        }
        let joined = if raw.starts_with('/') {
            raw.to_owned()
        } else {
            let base = if cwd.is_empty() { self.root.seen().to_string() } else { cwd.to_owned() };
            format!("{base}/{raw}")
        };
        let rel = self.root.seen().in_tree(&joined)
            .and_then(crate::script_sandbox::normalized_path)
            .ok_or_else(|| format!("rustc probe file `{raw}` is outside the served tree"))?;
        crate::include_reads::validate(&rel).map_err(|error| format!("rustc probe file {raw:?}: {error}"))?;
        Ok(rel)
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
                        LookupValue::Dir(words) => Event::Looked(Found::Dir {
                            names: Words::new(words).ok_or_else(|| ComptimeScriptError::Wire {
                                package: self.package.to_owned(),
                                error: WireError::Words,
                            })?,
                        }),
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
                        Event::Spawned { status: reply.code, stdout: &reply.stdout, stderr: &reply.stderr },
                    )
                    .map_err(|error| ComptimeScriptError::HostProtocol {
                        package: self.package.to_owned(),
                        error,
                    })?;
                }
            }
        }
        Err(ComptimeScriptError::HostProtocol {
            package: self.package.to_owned(),
            error: HostError::EffectPending,
        })
    }

    /// Converts a finished [`Done`] into a [`ScriptRun`]: parses `cargo:` instructions, adds all
    /// generated `Done.files` into [`Outputs`], and converts checked lookups and routed
    /// spawn reads into exact sorted [`Read`]s recognized by `script_sandbox::answer_now`
    /// and `fact_pins::read_now`.
    pub fn finish_done<'a>(
        &self,
        done: Done<'_>,
        base: ContentId,
        shown_out: &str,
        limits: RunLimits,
        alloc: Alloc<'a>,
    ) -> Result<ScriptRun<'a>, ComptimeScriptError> {
        self.checked_run(&done, base, shown_out, limits, alloc)
    }

    fn checked_run<'a>(
        &self,
        done: &Done<'_>,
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
        let addressable = |bytes: u64| usize::try_from(bytes).map_err(|_| ComptimeScriptError::Grants {
            package: self.package.to_owned(),
            why: format!("output byte limit {bytes} exceeds the host's address space"),
        });
        let output_limits = OutputLimits { line: addressable(limits.line)?, output: addressable(limits.output)? };
        let mut outputs = Outputs::read(&done.output, shown_out, output_limits, alloc)
            .map_err(|error| ComptimeScriptError::Output { package: self.package.to_owned(), error })?;
        let file_limits = FileLimits { bytes: limits.out_dir_bytes, files: crate::wide(limits.out_dir_files) };
        for file in done.files.iter() {
            if file.dir {
                continue;
            }
            let name = core::str::from_utf8(&file.path).map_err(|error| ComptimeScriptError::OutFileName {
                package: self.package.to_owned(),
                why: format!("path is not UTF-8: {error}"),
            })?;
            outputs.add_file(name, &file.data, file_limits, alloc).map_err(|error| ComptimeScriptError::OutFile {
                package: self.package.to_owned(),
                name: name.to_owned(),
                error,
            })?;
        }
        let reads = convert_done_reads(
            self.package,
            &self.looks,
            self.deps,
            &done.reads,
            &self.spawn_reads,
            self.plant,
        )?;
        Ok(ScriptRun { outputs, base, reads, fuel: 0, peak_memory: 0, spawns: self.spawns })
    }
}

/// Join the host's checked reads to the original replies. No checkout is available here.
fn convert_done_reads<P: Planted<ComptimePlant>>(
    package: &str,
    looks: &BTreeMap<RootId, BTreeMap<String, ObservedLook>>,
    deps: &DepViews,
    checked: &Checked<'_>,
    spawn_reads: &BTreeMap<String, Option<ContentId>>,
    plant: P,
) -> Result<Vec<Read>, ComptimeScriptError> {
    let count = checked.len().checked_add(spawn_reads.len()).ok_or_else(|| ComptimeScriptError::ReadsRefused {
        package: package.to_owned(),
        why: "replay read count overflow".to_owned(),
    })?;
    let mut reads: Vec<Read> = Vec::new();
    reads.try_reserve_exact(count).map_err(|error| ComptimeScriptError::ReadsRefused {
        package: package.to_owned(),
        why: format!("reserving replay reads: {error}"),
    })?;
    for entry in checked.entries() {
        let rel = entry.path.as_str();
        let invalid = |why: &str| ComptimeScriptError::ReadDigest {
            package: package.to_owned(),
            subject: format!("{:?}:{rel}", entry.root),
            why: why.to_owned(),
        };
        let observed = looks.get(&entry.root).and_then(|paths| paths.get(rel))
            .ok_or_else(|| invalid("no lookup for checked read"))?;
        let (kind, digest) = match entry.seen {
            // The host's globs can hide either kind of node from the script.
            Seen::Absent => ("stat", None),
            Seen::Dir => {
                if !matches!(observed.seen, Seen::Listing { .. }) {
                    return Err(invalid("directory stat disagrees with lookup"));
                }
                ("stat", Some(stat_answer(true, 0)))
            }
            Seen::File { .. } => {
                if observed.seen != entry.seen {
                    return Err(invalid("checked file disagrees with lookup"));
                }
                ("file", observed.answer)
            }
            Seen::Listing { .. } => {
                if observed.listing_moved || observed.seen != entry.seen {
                    return Err(invalid("directory listing changed or disagrees with lookup"));
                }
                ("dir", observed.answer)
            }
        };
        let is_reader_tree = entry.root == TREE_ROOT
            || (entry.root.0 >= FIRST_DEP_ROOT
                && deps.mount_is_reader_tree(usize::from(entry.root.0 - FIRST_DEP_ROOT)));
        if !is_reader_tree {
            // Non-reader-tree dep mounts are immutable keyed content already bound into `base`.
            continue;
        }
        reads.push(Read { subject: format!("{kind}:{rel}"), digest });
    }
    for (subject, &digest) in spawn_reads {
        reads.push(Read { subject: subject.clone(), digest });
    }
    reads.sort_by(|a, b| a.subject.cmp(&b.subject));
    for (left, right) in reads.iter().zip(reads.iter().skip(1)) {
        if left.subject == right.subject && left.digest != right.digest {
            return Err(ComptimeScriptError::ReadDigest {
                package: package.to_owned(),
                subject: left.subject.clone(),
                why: "different answers for the same replay subject".to_owned(),
            });
        }
    }
    reads.dedup_by(|a, b| a.subject == b.subject);
    if plant.has(ComptimePlant::OmitRead) && !reads.is_empty() {
        reads.pop();
    }
    Ok(reads)
}

#[cfg(test)]
#[test]
fn commit_uses_the_lookup_even_if_the_checkout_moves() {
    use crate::TestValue as _;
    use blaze_roots::{Limits, ReadList, ReadListOpts, RelPath};
    use crate::script_sandbox::RealRoot;

    let dir = blaze_core::temp::TempDir::for_test("blaze-traced-lookup-");
    fs::write(dir.join("input"), b"old").required("write original input");
    let alloc = blaze_own::testing::heap().alloc();
    let env = Env { vars: GuardedVec::with_capacity_in(0, alloc) };
    let tree = Tree::Dir(RealRoot::resolve(&dir).required("resolve tree"));
    let root = ScriptRoot::member("").required("member root");
    let deps = DepViews::none();
    let mut driver = TracedDriver::new_planted(
        "test", &tree, &root, &deps, &env, "target", "host", CMode::Built, None, &[], NoPlant,
    );
    let LookupValue::File(bytes) = driver.answer_look(TREE_ROOT, b"input").required("look up input") else {
        panic!("missing input")
    };
    assert_eq!(bytes.as_ref(), b"old");
    let LookupValue::Dir(words) = driver.answer_look(TREE_ROOT, b"").required("look up root") else {
        panic!("missing root")
    };
    assert_eq!(words.as_slice(), b"input\0");
    let roots = [Root { name: "tree", kind: RootKind::Tree { tree: Digest([0; 32]) } }];
    let roots = Roots::new(&roots).required("declare roots");
    let checked = |input, directory| {
        let mut list = ReadList::new(ReadListOpts { limits: Limits::SHIPPED, alloc });
        list.push(TREE_ROOT, RelPath::new("input", u32::MAX).required("input path"), input).required("record input");
        list.push(TREE_ROOT, RelPath::new("", u32::MAX).required("root path"), directory).required("record directory");
        list.under(&roots).required("validate roots")
    };
    let file = |len| Seen::File { digest: Digest(blaze_ids::b3::hash(&bytes)), len };
    let listing = Seen::Listing { digest: blaze_roots::listing_digest(["input"]).required("original listing") };
    let reads = checked(file(3), listing);
    fs::write(dir.join("input"), b"new").required("replace input");
    fs::write(dir.join("other"), b"").required("add other");
    let committed = convert_done_reads("test", &driver.looks, &deps, &reads, &driver.spawn_reads, NoPlant).required("commit reads");
    assert_eq!(committed.len(), 2);
    assert_eq!(committed[0].subject, "dir:");
    assert_eq!(committed[0].digest, Some(listing_answer([(b"input".as_slice(), false)])));
    assert_eq!(committed[1].subject, "file:input");
    assert_eq!(committed[1].digest, Some(file_answer(b"old")));
    assert!(matches!(
        convert_done_reads("test", &driver.looks, &deps, &checked(file(4), listing), &driver.spawn_reads, NoPlant),
        Err(ComptimeScriptError::ReadDigest { .. })
    ));
    let changed = Seen::Listing { digest: blaze_roots::listing_digest(["input", "other"]).required("changed listing") };
    assert!(matches!(
        convert_done_reads("test", &driver.looks, &deps, &checked(file(3), changed), &driver.spawn_reads, NoPlant),
        Err(ComptimeScriptError::ReadDigest { .. })
    ));
    assert!(matches!(
        convert_done_reads("test", &BTreeMap::new(), &deps, &reads, &driver.spawn_reads, NoPlant),
        Err(ComptimeScriptError::ReadDigest { .. })
    ));
    assert!(matches!(driver.answer_look(TREE_ROOT, b"input"), Err(ComptimeScriptError::ReadDigest { .. })));
    // A second lookup sees a new entry. Restoring the first answer cannot undo that.
    assert!(matches!(driver.answer_look(TREE_ROOT, b""), Ok(LookupValue::Dir(_))));
    fs::remove_file(dir.join("other")).required("remove other");
    assert!(matches!(driver.answer_look(TREE_ROOT, b""), Ok(LookupValue::Dir(_))));
    let commit = |input, directory| {
        convert_done_reads("test", &driver.looks, &deps, &checked(input, directory), &driver.spawn_reads, NoPlant)
    };
    assert!(matches!(commit(file(3), listing), Err(ComptimeScriptError::ReadDigest { .. })));
    assert!(matches!(commit(Seen::Dir, Seen::Dir), Err(ComptimeScriptError::ReadDigest { .. })));
    let stats = commit(Seen::Absent, Seen::Dir).required("commit stats");
    assert_eq!(stats[0].subject, "stat:");
    assert_eq!(stats[0].digest, Some(stat_answer(true, 0)));
    assert_eq!(stats[1].subject, "stat:input");
    assert_eq!(stats[1].digest, None);
    let hidden = commit(Seen::Absent, Seen::Absent).required("commit absences");
    assert_eq!(hidden[0].subject, "stat:");
    assert_eq!(hidden[0].digest, None);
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
#[cfg(unix)]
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
    let [host_fd, child_fd] = crate::confined_worker::ipc_pair().map_err(|(op, errno)| ComptimeScriptError::Socket {
        package: script.package.to_owned(),
        op,
        errno: i32::from(errno.raw()),
    })?;

    let started_child = spawn_confined_child(script.package, script.program, script.deadline, &child_fd, alloc)?;
    // Close the child's end in the parent so EOF is delivered if the child exits abruptly.
    drop(child_fd);

    let child = started_child.child;
    let raw_stdout = started_child.stdout;
    let raw_stderr = started_child.stderr;
    for fd in raw_stdout.iter().chain(raw_stderr.iter()) {
        blaze_sys::posix::io::set_nonblocking(blaze_sys::Fd::new(fd.as_raw_fd()), true)
            .map_err(|errno| ComptimeScriptError::Io {
                package: script.package.to_owned(),
                op: "nonblock(child output)",
                errno: i32::from(errno.raw()),
            })?;
    }

    let started_at = Instant::now();
    let mut incoming = guard(CapVec::new(), alloc);
    let mut read_buf = [0u8; 16 * 1024];
    let mut raw_err_tail = GuardedVec::new_in(alloc);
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
                drain_raw_pipe(fd, &mut |chunk| push_tail(&mut raw_err_tail, chunk, STDERR_CAP));
            }

            // Meter retired instructions & CPU time on macOS.
            #[cfg(target_os = "macos")]
            {
                let pid = i32::try_from(child.pid()).map_err(|_| ComptimeScriptError::Io {
                    package: script.package.to_owned(),
                    op: "child_usage(pid)",
                    errno: i32::from(blaze_sys::Errno::Overflow.raw()),
                })?;
                if let Ok(info) = blaze_sys::seatbelt::child_usage(pid) {
                    let &instructions = info.words.get(blaze_sys::macos::RusageInfoV4::INSTRUCTIONS)
                        .ok_or_else(|| ComptimeScriptError::Io {
                            package: script.package.to_owned(),
                            op: "child_usage(instructions)",
                            errno: i32::from(blaze_sys::Errno::Overflow.raw()),
                        })?;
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
                &mut incoming.0,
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

            // Decode and meter between reads, including after an interrupted read.
            match blaze_sys::posix::io::read(host_sys_fd, &mut read_buf) {
                Ok(0) => {
                    peer_closed = true;
                }
                Ok(n) => {
                    let chunk = read_buf.get(..n).ok_or_else(|| ComptimeScriptError::Io {
                        package: script.package.to_owned(),
                        op: "read(byte count)",
                        errno: i32::from(blaze_sys::Errno::Overflow.raw()),
                    })?;
                    with alloc = alloc {
                        incoming.0.try_extend_from_slice(chunk).map_err(|error| ComptimeScriptError::FrameAllocation {
                            package: script.package.to_owned(),
                            error,
                        })?;
                    }
                }
                Err(blaze_sys::Errno::Intr | blaze_sys::Errno::Again) => continue,
                Err(errno) => {
                    return Err(ComptimeScriptError::Io {
                        package: script.package.to_owned(),
                        op: "read",
                        errno: i32::from(errno.raw()),
                    });
                }
            }
        }
        Ok(())
    })();

    // Close the host socketpair end before waiting/killing the child.
    drop(host_fd);

    // Reap or kill the child process group cleanly (Rule 18: never leak a child).
    let child_error = |why: String| ComptimeScriptError::SpawnChild {
        package: script.package.to_owned(), why,
    };
    let child_exit = if killed || loop_result.is_err() || host.state() != HostState::Finished {
        child.kill_group().map_err(|error| child_error(format!("kill/reap: {error}")))?;
        None
    } else {
        let grace = blaze_core::wait::Deadline::after(child.clock().now(), FINISH_WAIT);
        match child.wait_until(grace) {
            Ok(blaze_core::linked::Waited::Ended(exit)) => Some(exit),
            Ok(blaze_core::linked::Waited::Running(still)) => {
                still.kill_group().map_err(|error| child_error(format!("kill/reap: {error}")))?;
                return Err(child_error("child still running after reporting exit".to_owned()));
            }
            Err(error) => return Err(child_error(format!("wait: {error}"))),
        }
    };

    if let Some(ref fd) = raw_stderr {
        drain_raw_pipe(fd, &mut |chunk| push_tail(&mut raw_err_tail, chunk, STDERR_CAP));
    }

    loop_result?;

    let stderr_text = String::from_utf8_lossy(&raw_err_tail).into_owned();
    let done = host.finish().map_err(|ended| map_ended(script.package, ended, stderr_text))?;
    if done.exit == Some(0) && child_exit != Some(blaze_core::linked::Exit::Exited(0)) {
        return Err(child_error(format!("child reported success but ended with {child_exit:?}")));
    }
    driver.finish_done(done, script.key, shown_out, script.limits, alloc)
}

/// Refuses child-process traced build-script execution loudly on non-Unix OSes lacking Seatbelt or
/// Landlock+seccomp confinement (Rule 3: never silently fall back to unconfined execution).
#[cfg(not(unix))]
pub fn run_traced<'a>(script: &TracedScript<'_>, _alloc: Alloc<'a>) -> Result<ScriptRun<'a>, ComptimeScriptError> {
    Err(ComptimeScriptError::Confinement {
        package: script.package.to_owned(),
        why: "traced build-script confinement is supported on macOS and Linux only; refusing unconfined execution".to_owned(),
    })
}

// ---- in-process `InprocTransport` fast path for `VerifiedSafe` build scripts ---------------

trait InprocFrameHandler {
    fn on_frame(&mut self, req: &[u8]) -> Result<(*const u8, usize), core::ffi::c_int>;
}

/// Thin single-lifetime wrapper passed as `ctx: *mut u8` to [`inproc_script_frame_trampoline`].
struct InprocCtx<'c> {
    // Only a successful exchange restores the handler. A guest cannot ignore
    // a rejected frame or a caught host panic and still publish outputs.
    handler: Option<&'c mut dyn InprocFrameHandler>,
}

/// Stack-local host state driven synchronously by [`inproc_script_frame_trampoline`] during one
/// in-process `VerifiedSafe` build-script invocation.
struct InprocScriptContext<'h, 'g, 'a, 's, P: Planted<ComptimePlant>> {
    host: &'h mut Host<'g, 'a>,
    driver: &'h mut TracedDriver<'s, P>,
    alloc: Alloc<'a>,
    started_at: Instant,
    reply: Guarded<'a, CapVec<u8>>,
    error: Option<ComptimeScriptError>,
    killed: bool,
}

/// Use the same frames as the confined guest, including its initial cwd and inherited
/// environment. This keeps reads, spawn subjects, fuel and output limits in one host.
struct SourceHost<'h, 'g, 'a, 's> {
    context: InprocScriptContext<'h, 'g, 'a, 's, NoPlant>,
    cwd: String,
    vars: GuardedVec<'a, (String, Option<String>)>,
    environ: Option<GuardedVec<'a, u8>>,
}

impl InprocScriptContext<'_, '_, '_, '_, NoPlant> {
    fn exchange(&mut self, call: Call<'_>) -> Result<Option<blaze_comptime::Answer<'_>>, BailReason> {
        let limits = WireLimits::SHIPPED;
        let request = with alloc = self.alloc {
            let mut request = Scratch::new();
            write_call(&call, &mut request, limits).map_err(BailReason::Wire)?;
            request
        };
        self.on_frame(&request).map_err(|status| {
            let why = match &self.error {
                Some(error) => error.to_string(),
                None => format!("in-process script frame refused with status {status}"),
            };
            BailReason::Traced(why)
        })?;
        let reply = self.reply.0.as_slice();
        if reply.is_empty() {
            return Ok(None);
        }
        let (body, used) = split_frame(reply, limits).map_err(BailReason::Wire)?.ok_or(BailReason::Host)?;
        if used != reply.len() {
            return Err(BailReason::Host);
        }
        blaze_comptime::wire::read_answer(body, limits).map(Some).map_err(BailReason::Wire)
    }
}

impl inproc_eval::Host for SourceHost<'_, '_, '_, '_> {
    fn var(&mut self, key: &str) -> Result<Option<String>, BailReason> {
        if key == "OUT_DIR" {
            return Err(BailReason::OutDir);
        }
        // Native runs overlay jobserver, toolchain, shim and staged paths after
        // Env::for_run. Even absence in the virtual environment can differ.
        let stable = matches!(key, "HOST" | "TARGET" | "OPT_LEVEL" | "DEBUG" | "PROFILE" | "RUSTDOC"
            | "CARGO_ENCODED_RUSTFLAGS" | "CARGO_MANIFEST_LINKS")
            || key.starts_with("CARGO_CFG_")
            || key.starts_with("CARGO_FEATURE_")
            || key.starts_with("CARGO_PKG_")
            || blaze_build_script::toolchain::DETERMINISTIC_SCRIPT_ENV.iter().any(|&(name, value)| {
                name == key && self.context.driver.env.get(key).map_or(true, |given| given == value)
            });
        if !stable || key.contains(['=', '\0']) {
            return Err(BailReason::Host);
        }
        if let Some((_, value)) = self.vars.iter().find(|(name, _)| name == key) {
            return Ok(value.clone());
        }
        if self.vars.len() >= 4096 {
            return Err(BailReason::Host);
        }
        let Some(blaze_comptime::Answer::Value { value }) = self.context.exchange(Call::Env { name: key.as_bytes() })? else {
            return Err(BailReason::Host);
        };
        let value = value.map(core::str::from_utf8).transpose().map_err(BailReason::Utf8)?.map(str::to_owned);
        self.vars.push((key.to_owned(), value.clone()));
        Ok(value)
    }

    fn cwd(&mut self) -> Result<String, BailReason> {
        Ok(self.cwd.clone())
    }

    fn output(&mut self, program: &str, args: &[String], cwd: Option<&str>) -> Result<(i32, std::rc::Rc<[u8]>), BailReason> {
        // Respect the guest layer's most_spawns, even if the interpreter still has fuel.
        if self.context.driver.spawns >= 256 {
            return Err(BailReason::Command);
        }
        let most_words = crate::wide(WireLimits::SHIPPED.most_words);
        let mut room = most_words;
        for arg in args {
            room = room.checked_sub(arg.len()).and_then(|n| n.checked_sub(1)).ok_or(BailReason::Command)?;
        }
        let alloc = self.context.alloc;
        let mut words = GuardedVec::new_in(alloc);
        words.extend_from_iter(args.iter().map(String::as_str));
        if program == "git" {
            if matches!(git::question(&words), git::Question::Other | git::Question::Dirty | git::Question::Log(Err(_))) {
                return Err(BailReason::Command);
            }
        } else if program != "rustc"
            || !matches!(words.as_slice(), ["--version"] | ["-vV"])
        {
            return Err(BailReason::Command);
        }
        let mut argv = GuardedVec::with_capacity_in(most_words - room, alloc);
        for word in words {
            if word.contains('\0') {
                return Err(BailReason::Command);
            }
            argv.extend_from_slice(word.as_bytes());
            argv.push(0);
        }
        // Match the guest's lexical chdir resolution, without touching a host directory.
        let mut folder = PathBuf::from(self.cwd.as_str());
        let most_path = crate::wide(WireLimits::SHIPPED.most_name);
        if let Some(raw) = cwd {
            if raw.is_empty() || raw.contains('\0') || raw.len() > most_path || !cfg!(unix) {
                return Err(BailReason::Command);
            }
            for part in raw.split('/').enumerate() {
                match part {
                    (0, "") => folder = PathBuf::from("/"),
                    (_, "" | ".") => {}
                    (_, "..") => { folder.pop(); }
                    (_, name) => folder.push(name),
                }
            }
        }
        let folder = folder.to_str().ok_or(BailReason::Command)?;
        if folder.len() > most_path {
            return Err(BailReason::Command);
        }
        if self.environ.is_none() {
            let Some(blaze_comptime::Answer::Words { words }) = self.context.exchange(Call::EnvAll)? else {
                return Err(BailReason::Host);
            };
            // Sys::environ puts previously read variables last in first-read order. The
            // spawn fact hashes the actual envp bytes, including this ordering.
            let mut envp = GuardedVec::with_capacity_in(words.as_bytes().len(), alloc);
            let mut keys = GuardedVec::new_in(alloc);
            keys.extend_from_iter(self.vars.iter().map(|(key, _)| key.as_bytes()));
            keys.sort_unstable();
            for word in words.iter() {
                let end = word.iter().position(|byte| *byte == b'=').ok_or(BailReason::Host)?;
                let key = word.get(..end).ok_or(BailReason::Host)?;
                if keys.binary_search(&key).is_err() {
                    envp.extend_from_slice(word);
                    envp.push(0);
                }
            }
            for (key, value) in &self.vars {
                if let Some(value) = value {
                    envp.extend_from_slice(key.as_bytes());
                    envp.push(b'=');
                    envp.extend_from_slice(value.as_bytes());
                    envp.push(0);
                }
            }
            self.environ = Some(envp);
        }
        let call = Call::Spawn {
            program: program.as_bytes(),
            args: Words::new(&argv).ok_or(BailReason::Command)?,
            env: Words::new(self.environ.as_deref().ok_or(BailReason::Host)?).ok_or(BailReason::Host)?,
            cwd: folder.as_bytes(),
        };
        let Some(blaze_comptime::Answer::Spawned { status, stdout, .. }) = self.context.exchange(call)? else {
            return Err(BailReason::Command);
        };
        Ok((status, stdout.into()))
    }
}

/// Try a dependency-free script against the same grants and fact recorder as a traced run.
/// A refusal discards the entire speculative transcript, including any partial stdout.
pub fn evaluate_source<'a>(
    source: &str,
    has_build_deps: bool,
    script: &TracedScript<'_>,
    alloc: Alloc<'a>,
) -> InprocOutcome<ScriptRun<'a>> {
    evaluate_source_observed(source, has_build_deps, script, alloc, |_| {})
}

/// Publish facts only after validating the directives and all replayable reads.
/// The caller's base already covers the environment and working directory.
pub(crate) fn evaluate_source_observed<'a>(
    source: &str,
    has_build_deps: bool,
    script: &TracedScript<'_>,
    alloc: Alloc<'a>,
    observe: impl FnOnce(&blaze_comptime::Facts<'_>),
) -> InprocOutcome<ScriptRun<'a>> {
    if has_build_deps || !script.deps.is_empty() {
        return InprocOutcome::Bail(BailReason::BuildDependencies);
    }
    let run = || -> Result<ScriptRun<'a>, BailReason> {
        use blaze_comptime::{Answer, PROTOCOL, Stream};

        let shown_out = script.env.get("OUT_DIR").ok_or(BailReason::Host)?;
        let backing = TracedGrantBacking::prepare(script.package, script.root, script.env, script.deps, alloc)
            .map_err(|error| BailReason::Traced(error.to_string()))?;
        let slices = TracedGrantSlices::new(&backing, alloc).map_err(|error| BailReason::Traced(error.to_string()))?;
        let grants = slices.grants(script.package, script.key, script.limits, script.deadline, script.fuel)
            .map_err(|error| BailReason::Traced(error.to_string()))?;
        let mut host = Host::new(HostOpts { grants, wire: WireLimits::SHIPPED, alloc });
        let mut driver = TracedDriver::new(script);
        {
            let mut context = InprocScriptContext {
                host: &mut host,
                driver: &mut driver,
                alloc,
                started_at: Instant::now(),
                reply: guard(CapVec::new(), alloc),
                error: None,
                killed: false,
            };
            let Some(Answer::Hello { protocol: PROTOCOL }) = context.exchange(Call::Hello { protocol: PROTOCOL })? else {
                return Err(BailReason::Host);
            };
            let Some(Answer::Value { value: Some(bytes) }) = context.exchange(Call::Cwd)? else {
                return Err(BailReason::Host);
            };
            let cwd = core::str::from_utf8(bytes).map_err(BailReason::Utf8)?.to_owned();
            let mut guest = SourceHost { context, cwd, vars: GuardedVec::new_in(alloc), environ: None };
            let stdout = inproc_eval::interpret(source, &mut guest, alloc)?;
            let write = Call::Write { stream: Stream::Out, bytes: stdout.as_bytes() };
            if guest.context.exchange(write)? != Some(Answer::Done) {
                return Err(BailReason::Output);
            }
            if guest.context.exchange(Call::Exit { code: 0 })?.is_some() {
                return Err(BailReason::Host);
            }
        }
        let done = host.finish().map_err(|ended| {
            BailReason::Traced(map_ended(script.package, ended, String::new()).to_string())
        })?;
        let result = driver.checked_run(&done, script.key, shown_out, script.limits, alloc)
            .map_err(|error| {
                if let ComptimeScriptError::Output { error, .. } = &error {
                    BailReason::InvalidOutput(*error)
                } else {
                    BailReason::Traced(error.to_string())
                }
            })?;
        observe(&done.facts);
        Ok(result)
    };
    match run() {
        Ok(result) => InprocOutcome::Done(result),
        Err(reason) => InprocOutcome::Bail(reason),
    }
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
        self.reply.0.clear();
        let reply = &mut self.reply.0;
        let alloc = self.alloc;
        let package = self.driver.package;
        match self.driver.drain_effects(self.host, now_ns, alloc, |frame| {
            with alloc = alloc {
                reply.try_extend_from_slice(frame).map_err(|error| ComptimeScriptError::Inproc {
                    package: package.to_owned(),
                    why: format!("buffer reply frame: {error}"),
                })?;
            }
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
        if self.reply.0.is_empty() {
            Ok((core::ptr::null(), 0))
        } else {
            Ok((self.reply.0.as_ptr(), self.reply.0.len()))
        }
    }
}

/// [`InprocFrameFn`] trampoline serving `blaze-comptime` wire frames directly in memory through
/// [`Host`] and [`TracedDriver`] (0 `fork`/`exec`, 0 Seatbelt compile, 0 socketpair syscalls).
///
/// # Safety
/// Follow [`InprocFrameFn`] with the live `InprocCtx` passed to the installer.
unsafe extern "C" fn inproc_script_frame_trampoline(
    ctx_ptr: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int {
    if ctx_ptr.is_null() {
        return -1;
    }
    // SAFETY: The installer passes back the live stack-local context on its
    // owning thread, with no simultaneous or reentrant callback.
    let ctx = unsafe { &mut *ctx_ptr.cast::<InprocCtx<'_>>() };
    let handler = ctx.handler.take();
    if reply_ptr_out.is_null() || reply_len_out.is_null() {
        return -1;
    }
    // SAFETY: Checked non-null above; caller passes writable out-pointers for this call.
    unsafe {
        *reply_ptr_out = core::ptr::null();
        *reply_len_out = 0;
    }
    if req_len == 0 || req_ptr.is_null() || req_len > crate::wide(WireLimits::SHIPPED.most_frame).saturating_add(4) {
        return -1;
    }
    let Some(handler) = handler else { return -1 };
    // SAFETY: Checked `req_len > 0` and `req_ptr` non-null; guest guarantees `[req_ptr..req_ptr+req_len]`
    // is readable until this synchronous callback returns.
    let req = unsafe { core::slice::from_raw_parts(req_ptr, req_len) };
    match catch_unwind(AssertUnwindSafe(|| handler.on_frame(req))) {
        Ok(Ok((ptr, len))) => {
            ctx.handler = Some(handler);
            // SAFETY: The disjoint out-slots remain writable. A nonempty reply
            // lives in the handler until its next call, an empty one may be null.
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
/// Calls must follow [`InprocFrameFn`]. On all paths including failure and unwind,
/// `clear` must discard the installed callback and context. Without a clear hook
/// the guest itself must discard both before control returns to the host.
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
    let mut driver = TracedDriver::from_script(script, plant);

    let started_at = Instant::now();
    let (call_result, host_error, rejected) = {
        let mut state = InprocScriptContext {
            host: &mut host,
            driver: &mut driver,
            alloc,
            started_at,
            reply: guard(CapVec::new(), alloc),
            error: None,
            killed: false,
        };
        let (result, rejected) = {
            let mut ctx = InprocCtx { handler: Some(&mut state) };
            let ctx_ptr = core::ptr::addr_of_mut!(ctx).cast::<u8>();
            let clear_guard = InprocClearGuard(clear);
            let result = catch_unwind(AssertUnwindSafe(|| -> Result<i32, ComptimeScriptError> {
                // SAFETY: `ctx_ptr` points to `ctx`, alive until after `catch_unwind` exits and
                // `clear_guard` drops.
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
            }));
            drop(clear_guard);
            (result, ctx.handler.is_none())
        };
        (result, state.error.take(), rejected)
    };

    if let Some(err) = host_error {
        return Err(err);
    }
    // Preserve the host's typed kill/crash cause. Otherwise do not synthesize
    // an exit or run further effects after a rejected exchange.
    if rejected && (!host.state().ended() || host.state() == HostState::Finished) {
        return Err(ComptimeScriptError::Inproc {
            package: script.package.to_owned(),
            why: "guest completed after a rejected frame or host callback panic".to_owned(),
        });
    }

    let mut panic_stderr = String::new();
    let returned = match call_result {
        Ok(Ok(exit_code)) => {
            if !host.state().ended() {
                let exit_frame = with alloc = alloc {
                    let mut exit_frame = Scratch::new();
                    write_call(&Call::Exit { code: exit_code }, &mut exit_frame, WireLimits::SHIPPED).map_err(
                        |error| ComptimeScriptError::Wire { package: script.package.to_owned(), error },
                    )?;
                    exit_frame
                };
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
            Some(exit_code)
        }
        Ok(Err(install_err)) => return Err(install_err),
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
            None
        }
    };

    // Explicit guest exit unwinds through the interceptor. A subsequent unrelated
    // panic or failing return cannot turn an earlier Exit(0) into a valid result.
    let succeeded = match returned {
        Some(code) => code == 0,
        None => panic_stderr == "blaze-comptime-sys: in-process compile-time child exited with status 0",
    };
    let done = host.finish().map_err(|ended| map_ended(script.package, ended, panic_stderr))?;
    if done.exit == Some(0) && !succeeded {
        return Err(ComptimeScriptError::Inproc {
            package: script.package.to_owned(),
            why: format!("guest reported success but entry panicked or returned {returned:?}"),
        });
    }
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
    // dlopen can return the very same image for concurrent invocations. The
    // interceptor has one global callback slot pointing into the caller's stack.
    // Serialize from open through clear and unload, including path aliases.
    static INVOCATION: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _invocation = INVOCATION.lock().map_err(|error| fail(format!("in-process script lock: {error}")))?;
    let path = Path::new(dylib_path);
    if !path.is_absolute() || dylib_path.chars().any(char::is_control)
        || path.components().any(|part| matches!(part, std::path::Component::ParentDir))
    {
        return Err(fail(format!("{dylib_path:?}: expected an absolute library path without parent components or controls")));
    }
    let parent = path.parent().ok_or_else(|| fail(format!("{dylib_path}: has no parent directory")))?;
    if path != parent.join(INPROC_SCRIPT_LIB_FILE) || Path::new(script.program) != parent.join("script.bin") {
        return Err(fail(format!("{dylib_path}: library does not belong to {}", script.program)));
    }
    let dir_meta = fs::symlink_metadata(parent).map_err(|e| fail(format!("{}: {e}", parent.display())))?;
    if !dir_meta.is_dir() {
        return Err(fail(format!("{}: expected a real directory", parent.display())));
    }
    #[cfg(unix)]
    if dir_meta.mode() & 0o022 != 0 || dir_meta.uid() != blaze_sys::posix::thread::geteuid() {
        return Err(fail(format!(
            "{}: untrusted library directory (uid {}, mode {:o})",
            parent.display(),
            dir_meta.uid(),
            dir_meta.mode() & 0o7777
        )));
    }
    let meta = fs::symlink_metadata(path).map_err(|e| fail(format!("{dylib_path}: {e}")))?;
    if !meta.is_file() {
        return Err(fail(format!("{dylib_path}: is not a regular file")));
    }
    #[cfg(unix)]
    if meta.mode() & 0o022 != 0 || meta.uid() != dir_meta.uid() {
        return Err(fail(format!(
            "{dylib_path}: untrusted permissions (mode {:o}, uid {} != dir uid {})",
            meta.mode() & 0o7777,
            meta.uid(),
            dir_meta.uid()
        )));
    }

    #[cfg(target_os = "macos")]
    for checked in [parent, path] {
        let name = std::ffi::CString::new(crate::sandbox::os_bytes(checked.as_os_str()))
            .map_err(|error| fail(format!("{}: {error}", checked.display())))?;
        if blaze_sys::macos::has_extended_acl(&name)
            .map_err(|error| fail(format!("{}: ACL check failed (errno {})", checked.display(), error.raw())))?
        {
            return Err(fail(format!("{}: extended ACL on in-process script path", checked.display())));
        }
    }
    // This entry point is public. Apply the same publication gate as native_unit
    // even when a caller supplies a library path directly.
    let module = parent.to_str().ok_or_else(|| fail("module path is not UTF-8".to_owned()))?;
    let tier = crate::native_unit::select_build_script_tier(module).map_err(|error| fail(error.to_string()))?;
    if !matches!(tier, crate::native_unit::BuildScriptExecTier::InProcVerifiedSafe) {
        return Err(fail(format!("{dylib_path}: no verified in-process publication")));
    }
    let fail_str = |why: &str| fail(why.to_owned());
    // SAFETY: Opening verified `VerifiedSafe` build-script shared library via the shared loader.
    let lib = unsafe { crate::host::NativeLib::open(path, fail_str) }?;
    let require = |symbol: &str, bytes: &[u8]| {
        let name = core::ffi::CStr::from_bytes_with_nul(bytes)
            .map_err(|error| fail(format!("{symbol}: {error}")))?;
        lib.require(path, symbol, name, fail_str)
    };
    let install_sym = require(INPROC_INSTALL_SYMBOL, b"__blaze_comptime_install_inproc\0")?;
    let entry_sym = require(INPROC_SCRIPT_ENTRY_SYMBOL, b"blaze_script_main\0")?;
    let clear_sym = require(INPROC_CLEAR_SYMBOL, b"__blaze_comptime_clear_inproc\0")?;

    // SAFETY: require returned the non-null interceptor install export of the
    // verified library, whose C ABI takes the frame callback and context.
    let install: InprocInstallFn = unsafe { core::mem::transmute::<*mut c_void, InprocInstallFn>(install_sym) };
    // SAFETY: The verified script exports this non-null entry as C-unwind fn() -> c_int.
    let entry: InprocScriptMainFn = unsafe { core::mem::transmute::<*mut c_void, InprocScriptMainFn>(entry_sym) };
    // SAFETY: The verified interceptor exports this non-null hook as C fn().
    let clear = Some(unsafe { core::mem::transmute::<*mut c_void, InprocClearFn>(clear_sym) });

    // SAFETY: `lib` remains alive across the entire call and symbols were resolved from it.
    let result = unsafe { run_traced_inproc_fn(script, install, entry, clear, alloc) };
    drop(lib);
    result
}

#[cfg(unix)]
fn process_buffered_frames(
    incoming: &mut CapVec<u8>,
    host: &mut Host<'_, '_>,
    driver: &mut TracedDriver<'_>,
    host_sys_fd: blaze_sys::Fd,
    started_at: Instant,
    deadline: Duration,
    package: &str,
    alloc: Alloc<'_>,
) -> Result<bool, ComptimeScriptError> {
    let mut remaining = incoming.as_slice();
    while !host.state().ended() {
        let Some((body, consumed)) =
            split_frame(remaining, WireLimits::SHIPPED)
                .map_err(|error| ComptimeScriptError::Wire { package: package.to_owned(), error })?
        else {
            break;
        };
        let now_ns = elapsed_nanos(started_at);
        host.step(now_ns, Event::Frame(body))
            .map_err(|error| ComptimeScriptError::HostProtocol { package: package.to_owned(), error })?;
        remaining = remaining.get(consumed..).ok_or_else(|| ComptimeScriptError::Io {
            package: package.to_owned(),
            op: "split frame(byte count)",
            errno: i32::from(blaze_sys::Errno::Overflow.raw()),
        })?;
        if driver.drain_effects(host, now_ns, alloc, |frame| {
            write_all_nonblocking(host_sys_fd, frame, started_at, deadline, package)
        })? {
            return Ok(true);
        }
    }
    let left = remaining.len();
    let offset = incoming.len() - left;
    if offset != 0 {
        incoming.copy_within(offset.., 0);
        incoming.truncate(left);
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

#[cfg(unix)]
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
            Ok(n) => {
                bytes = bytes.get(n..).ok_or_else(|| ComptimeScriptError::Io {
                    package: package.to_owned(),
                    op: "write(byte count)",
                    errno: i32::from(blaze_sys::Errno::Overflow.raw()),
                })?;
            }
            Err(blaze_sys::Errno::Intr) => continue,
            Err(blaze_sys::Errno::Again) => {
                let mut fds = [blaze_sys::posix::io::PollFd::new(fd, blaze_sys::posix::io::PollEvents::OUT)];
                match blaze_sys::posix::io::poll(&mut fds, Some(blaze_sys::Timespec::from_duration(POLL_SLICE))) {
                    Ok(_) | Err(blaze_sys::Errno::Intr) => {}
                    Err(errno) => return Err(ComptimeScriptError::Io {
                        package: package.to_owned(),
                        op: "poll(write)",
                        errno: i32::from(errno.raw()),
                    }),
                }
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

    let invalid = |why: String| ComptimeScriptError::Confinement { package: package.to_owned(), why };
    let relative = program.strip_prefix('/').ok_or_else(|| invalid("expected an absolute script path".to_owned()))?;
    crate::include_reads::validate(relative).map_err(|error| invalid(format!("script path {program:?}: {error}")))?;
    let _image = crate::include_reads::open_artifact(Path::new(program))
        .map_err(|error| invalid(format!("opening {program:?}: {error}")))?;
    let [usr_lib, system, cryptex] = MACOS_SYSTEM;
    let rules = [
        SbplRule { path: program, subtree: false, access: SbplAccess::Exec },
        SbplRule { path: usr_lib, subtree: true, access: SbplAccess::Read },
        SbplRule { path: system, subtree: true, access: SbplAccess::Read },
        SbplRule { path: cryptex, subtree: true, access: SbplAccess::Read },
        SbplRule { path: "/dev/null", subtree: false, access: SbplAccess::Write },
    ];
    let profile = render_sbpl(rules.into_iter(), alloc).map_err(|e| ComptimeScriptError::Confinement {
        package: package.to_owned(),
        why: format!("Seatbelt SBPL profile failed: {e:?}"),
    })?;
    let profile_bytes = profile.strip_suffix(&[0]).ok_or_else(|| ComptimeScriptError::Confinement {
        package: package.to_owned(),
        why: "Seatbelt SBPL profile lacks a NUL terminator".to_owned(),
    })?;
    let profile_text = core::str::from_utf8(profile_bytes).map_err(|error| {
        ComptimeScriptError::Confinement {
            package: package.to_owned(),
            why: format!("Seatbelt SBPL profile is not UTF-8: {error}"),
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
            .map_err(|error| confine_err(format!("path `{path_str}` contains interior NUL at {}", error.nul_position())))?;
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

    // Grant and execute the same regular file. Keep the descriptor above the
    // inherited IPC slot so the child's dup2 cannot replace it before execveat.
    let relative = program.strip_prefix('/').ok_or_else(|| confine_err("expected an absolute script path".to_owned()))?;
    let root = fs::File::open("/").map_err(|error| confine_err(format!("opening /: {error}")))?;
    let image = crate::include_reads::open_relative(&root, relative)
        .map_err(|error| confine_err(format!("opening {program:?}: {error}")))?
        .ok_or_else(|| confine_err(format!("missing script {program:?}")))?;
    let lowest = i32::try_from(COMPTIME_FD + 1).map_err(|error| confine_err(format!("IPC descriptor: {error}")))?;
    let executable = blaze_sys::linux::fdctl::dup_at_least(blaze_sys::Fd::new(image.as_raw_fd()), lowest, true)
        .map_err(|error| confine_err(format!("pinning {program:?} (errno {})", error.raw())))?;
    let rule = PathBeneath {
        allowed_access: AccessFs::EXECUTE.with(AccessFs::READ_FILE).bits(),
        parent_fd: executable.fd().raw(),
    };
    landlock_add_rule_path(ruleset.fd(), &rule)
        .map_err(|error| confine_err(format!("granting {program:?} (errno {})", error.raw())))?;
    let sys_access = AccessFs::EXECUTE.with(AccessFs::READ_FILE).with(AccessFs::READ_DIR).bits();
    for &sys in LINUX_SYSTEM {
        add_path(sys, sys_access, true)?;
    }
    let null_access = AccessFs::READ_FILE.with(AccessFs::WRITE_FILE).with(AccessFs::TRUNCATE).bits();
    add_path("/dev/null", null_access, false)?;

    let mut filter = [SockFilter { code: 0, jt: 0, jf: 0, k: 0 }; MOST_FILTER];
    let filter = confine::build(Filter { processes: false }, &mut filter);
    if filter.is_empty() {
        return Err(confine_err("empty seccomp filter".to_owned()));
    }
    let seconds = deadline.as_secs().saturating_add(u64::from(deadline.subsec_nanos() > 0)).max(1);
    let limits = [
        (Resource::Cpu, Rlimit { soft: seconds, hard: seconds.saturating_add(1) }),
        (Resource::AddressSpace, Rlimit { soft: 4 << 30, hard: 4 << 30 }),
        (Resource::Core, Rlimit { soft: 0, hard: 0 }),
    ];
    let confine = ChildConfine {
        ruleset: ruleset.fd(),
        filter,
        limits: &limits,
        exec_fd: Some(executable.fd()),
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

#[cfg(all(unix, not(any(target_os = "macos", target_os = "linux"))))]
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
