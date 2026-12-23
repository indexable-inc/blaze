//! The command's driver of one crate's C tasks (design A, c.md D174): the phases of
//! blaze-build-script `c_tasks::run_crate` (the reference driver, run in order) with the misses
//! compiled in parallel, each by a [`ShelfClang`] of its own worker under the Seatbelt grant,
//! with a deadline per compile ([`CTasksSetting::deadline`], rule 18).
//!
//! 1. Plan the demanded archives' objects ([`c_tasks::plan`]), and the script's ASSUMPTIONS:
//!    every compile request no archive request names (`ar` never takes its object). A deferred
//!    compile is answered "exit 0" at the script's run (spawn_route.rs `Route::Deferred`), so a
//!    script that branches on one (aws-lc-sys's `compiler_check`: `c11`, `stdalign_check`,
//!    `builtin_swap_check`, `neon_sha3_check`, `apple_core_services_check`) took "it compiles"
//!    as given. `run` and `test` discharge each (a check happens once and leaves a proof, rule
//!    74): compiled or found by key like any object, a failure a typed error naming the script
//!    and the check ([`TasksError::Assumed`]); `check` alone runs none of them.
//!
//!    An assumed FAILURE cannot be said today: a check EXPECTED to fail on this target is
//!    answered success, the script takes the wrong branch, and the discharge reports that as an
//!    error (correct, not helpful). The end state is a pinned answer per (clang, target, source
//!    digest) for compile-only checks, as tools/pins/answers/clang.json holds for flag checks; the
//!    harness can produce them. That comes after the object runner works on ring.
//! 2. Look each unit up by key ([`c_tasks::look`]) against today's facts: a path under the
//!    script's `OUT_DIR` is the `OUT_DIR` STATE the request saw at its spawn, from the record
//!    alone ([`c_tasks::StateToday`]; outputs.rs, THE C INPUTS), any other its laid root's. A
//!    request runs LATER what the script asked NOW: the script may have removed (aws-lc-sys's
//!    `remove_dir_all` of its check folder) or rewritten (cc-rs's one `flag_check.c`) what it
//!    read, and the state holds it as it was.
//! 3. Lay each state a miss saw, from the record (`<work>/states/<record digest>/<state>`), and
//!    compile the misses on `min(workers, misses)` threads, each against its state's folder as
//!    the guest `OUT_DIR`. Each thread has its own world, frame, facts and task folder
//!    (`<work>/task-<n>`); a unit crosses as its request's text and is read again there; a
//!    result crosses back as bytes in the shared heap. The first failure stops new compiles;
//!    the ones running finish.
//! 4. Record each compile in plan order ([`c_tasks::admit`]) on the calling thread (the store is
//!    the caller's, one writer).
//! 5. Make or find each archive ([`c_tasks::archive`]) in the home's file area.
//!
//! A failed compile is reported with its command line as recorded (guest paths: the script's
//! argv, `\0` shown as a space) and clang's first [`c_tasks::ERROR_LINES`] lines of standard
//! error, the laid host folders shown as their guest spellings ([`ShelfClang`]).
//!
//! 0. Before all of it, a crate's process-tree requests (tikv-jemalloc-sys's `sh configure`,
//!    `make`, `make install`) run as ONE task (c_tasks_tree.rs `run_tree`): found by key, or run
//!    once by [`ShelfTree`] in the Seatbelt grant against `OUT_DIR` laid from the state they saw,
//!    in a deterministic environment, under one deadline ([`TREE_DEADLINE`]) with capped output
//!    and the process group killed past either; its files are stored files of the built record.

#![blaze::host_glue]

use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use core::time::Duration;
#[cfg(unix)]
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::path::Path;

use blaze_build_script::c_tasks::{self, CCompiler, CStore, Compiled, FileRef, GuestRoot, GuestRoots, Looked, Made, PlanError, Refused, Request, TaskError, Today, Toolchain};
use blaze_build_script::c_tasks_built::Report;
use blaze_build_script::c_tasks_tree::{self, FIXED_ENV, TREE_LINES, TreeError, TreeExit, TreeJob, TreeRan, TreeRunner};
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_build_script::host_tools::{self, HostTool};
use blaze_build_script::key::HostToolKey;
use blaze_build_script::outputs::{FileLimits, Outputs, OutputsRef, StoredFile};
use blaze_build_script::toolchain::{
    LinuxClangLink, PinnedSysrootSource, Shelf, Sysroot, format_linux_clang_cfg,
    format_pinned_cross_clang_cfg, linux_clang_override_options, verify_pinned_sysroot,
};
use blaze_core::wait::Deadline;
use blaze_ids::ContentId;
use blaze_own::{Alloc, Heap};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_roots::{Digest, Mount, Root, RootId, RootKind, Roots};
use bstd::procs::Exit;
use bstd::procs::hermetic::{Capture, ClockSpec, Fault, Hermetic, HermeticCapOpts, HermeticOpts, HermeticSpec, HermeticStreams, Level, Program, ReportSpec, Stop};

use crate::guarded::{Guarded, Scratch, SharedGuarded, guard, join_parts as joined, shared_guard};
use crate::native_c::{DiskFacts, FileArea, GuestToday, Laid, ShelfClang, refused, replace_all};
use crate::native_script::{NATIVE_BUDGET, OutDir, list_files, slice_contains as holds, store_out_dir};
use crate::record::subdir_for_abs;

/// Each compile's deadline: the slowest of aws-lc's objects is far under it.
pub const COMPILE_DEADLINE: Duration = Duration::from_secs(300);

/// What every crate's C tasks of one command run with.
#[derive(Clone, Copy)]
pub struct CTasksSetting<'s> {
    /// `<shelf>/bin/clang-23`, canonical.
    pub clang: &'s str,
    /// The shelf and the SDK, laid (their digests are the toolchain's identity).
    pub shelf: Laid<'s>,
    pub sdk: Laid<'s>,
    /// Optional extra read-only root for split Linux kernel headers (NixOS `linux-headers`).
    pub sdk_extra: Option<Laid<'s>>,
    /// Optional split Linux libc runtime library directory (NixOS `<glibc-runtime>/lib`) mounted
    /// read-only and passed via `LDFLAGS` for process-tree linking under Landlock.
    pub sdk_lib: Option<Laid<'s>>,
    /// Optional host-architecture GCC runtime directory on FHS Linux (`<sdk>/lib/gcc/<triple>/<ver>`)
    /// mounted read-only and passed via `--gcc-install-dir`/`-B`/`-L` so `clang++` links `libstdc++`.
    pub sdk_gcc_lib: Option<Laid<'s>>,
    /// Optional resolved ELF dynamic linker path (e.g. `<glibc-runtime>/lib/ld-linux-aarch64.so.1`)
    /// passed as `-Wl,--dynamic-linker=<path>` when process-tree steps link executables on NixOS.
    pub sdk_dynamic_linker: Option<&'s str>,
    /// Optional extra runtime library search roots (`-rpath`) preserved from Nix wrapper
    /// `libc-ldflags` / `NIX_LDFLAGS`, mounted read-only in Landlock and passed via `-Wl,-rpath`.
    pub sdk_rpaths: &'s [Laid<'s>],
    /// Exact hashed Linux sysroot extra read paths from `resolve_linux_sysroot` (NixOS `sdk_lib`
    /// store directory, external symlink targets, or on FHS ONLY the individual hashed
    /// `FHS_LIBC_FILES` and loader files — never the unhashed `/usr/lib/<arch>-linux-gnu` dir).
    pub sdk_extra_reads: &'s [&'s str],
    /// Which sysroot model clang uses (`MacosSdk`, `LinuxHost`, or `Pinned`).
    pub sysroot: Sysroot,
    /// Target triple for C/C++/asm compilation (`aarch64-apple-darwin`,
    /// `aarch64-unknown-linux-gnu`, `x86_64-unknown-linux-gnu`, ...).
    pub target: &'s str,
    /// A folder of the home's, canonical and existing: each worker's task folder is under it.
    pub work: &'s str,
    /// The home's file area (scripts.rs `file_area`), canonical, on `work`'s volume.
    pub area: &'s str,
    /// The most compiles at once (the command's workers).
    pub workers: u32,
    /// Each compile's deadline.
    pub deadline: Duration,
    /// The heap worker results cross threads in.
    pub heap: &'static Heap,
    /// Reusable filesystem-root capability opened once per command (`record::open_fs_root`),
    /// shared across all compile workers and process-tree steps (Rule 75).
    pub fs_root: &'s bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// One crate's tasks done: its archives (by name, in plan order) and what it came to.
#[derive(Debug)]
pub struct TasksRun<'a, 'b> {
    pub made: GuardedVec<'a, Made<'b>>,
    /// The files the crate's process tree made or changed under `OUT_DIR`, sorted by name
    /// (c_tasks_tree.rs `run_tree`): stored files of the built record.
    pub tree: GuardedVec<'a, StoredFile<'a>>,
    pub report: Report,
}

/// Why one crate's C tasks gave no archives; each names the crate (rule 19).
#[derive(Debug)]
pub enum TasksError<'a, 'b> {
    /// From the sans-IO core: the plan, a missing source, a fact, the store.
    Task(TaskError<'a, 'b>),
    /// clang refused a demanded object.
    Compile { package: &'b str, source: &'b str, command: GuardedString<'a>, status: i32, first_lines: GuardedString<'a>, failed: u32 },
    /// clang refused a compile the script assumed succeeds.
    Assumed { package: &'b str, source: &'b str, command: GuardedString<'a>, status: i32, first_lines: GuardedString<'a> },
    /// An `OUT_DIR` state could not be laid for its compiles (the record, a name, the disk).
    Lay { package: &'b str, state: u32, words: GuardedString<'a> },
    /// The compile could not be run (the sandbox, the deadline, the file area).
    Refused { package: &'b str, source: &'b str, command: GuardedString<'a>, words: GuardedString<'a> },
    /// A worker could not start (its world, frame or task folder).
    Worker { package: &'b str, words: GuardedString<'a> },
    /// The process tree (`sh configure`, `make`) gave no files (c_tasks_tree.rs).
    Tree(TreeError<'a, 'b>),
}

impl fmt::Display for TasksError<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TasksError::Task(error) => describe(error, f),
            TasksError::Compile { package, source, command, status, first_lines, failed } => {
                write!(f, "the C of {package}: `{source}` does not compile (exit {status}; {failed} compiles failed): {}\n{}", command.as_str(), first_lines.as_str())
            }
            TasksError::Assumed { package, source, command, status, first_lines } => write!(
                f,
                "the build script of {package} assumed `{source}` compiles; it does not (exit {status}): {}\n{}",
                command.as_str(),
                first_lines.as_str()
            ),
            TasksError::Lay { package, state, words } => write!(f, "the C of {package}: OUT_DIR as its requests saw it (state {state}) could not be laid: {}", words.as_str()),
            TasksError::Refused { package, source, command, words } => write!(f, "the C of {package}: `{source}` could not be compiled: {}: {}", words.as_str(), command.as_str()),
            TasksError::Worker { package, words } => write!(f, "the C of {package}: a compile worker could not start: {}", words.as_str()),
            TasksError::Tree(error) => write!(f, "{error}"),
        }
    }
}

/// The core's error in words, naming the crate.
fn describe(error: &TaskError<'_, '_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match error {
        TaskError::Plan { package, why } => match why {
            PlanError::TooMany { requests } => write!(f, "the C of {package}: {requests} requests, more than {}", c_tasks::MOST_REQUESTS),
            PlanError::Request { error, text } => write!(f, "the C of {package}: {}", c_tasks::RefusedRequest { error: *error, text: *text }),
            PlanError::MemberNotCompiled { archive, member } => write!(f, "the C of {package}: `{archive}` takes `{member}`, which no compile writes"),
            PlanError::TwoWriters { member } => write!(f, "the C of {package}: two compiles write `{member}`"),
        },
        TaskError::NoSource { package, source } => write!(f, "the C of {package}: `{source}` is not there"),
        TaskError::Compile { package, source, status, first_lines } => write!(f, "the C of {package}: `{source}` does not compile (exit {status})\n{}", first_lines.as_str()),
        TaskError::Assumed { package, source, status, first_lines } => {
            write!(f, "the build script of {package} assumed `{source}` compiles; it does not (exit {status})\n{}", first_lines.as_str())
        }
        TaskError::Refused { package, source, words } => write!(f, "the C of {package}: `{source}` could not be compiled: {}", words.as_str()),
        TaskError::ReadOutside { package, source, path } => write!(f, "the C of {package}: compiling `{source}` read `{}`, under no root it was given", path.as_str()),
        TaskError::PathSets { package, source } => write!(f, "the C of {package}: `{source}` has read {} different sets of headers (c_tasks::PATH_SETS)", c_tasks::PATH_SETS),
        TaskError::Fact { package, path, error } => write!(f, "the C of {package}: today's fact of `{path}` could not be had (error {})", error.code),
        TaskError::Store { package, what } => write!(f, "the C of {package}: the store refused {what}"),
        TaskError::Damaged { package, key } => write!(f, "the C of {package}: the record at {key:?} is not of its form"),
    }
}

/// A worker's answer, as bytes in the shared heap.
type Bytes = SharedGuarded<'static, CapVec<u8>>;

const MADE: u8 = 0;
const FAILED: u8 = 1;
const REFUSED: u8 = 2;

/// One compile to run (a miss, in plan order): its request's index, the `OUT_DIR` state it
/// saw, and its text.
#[derive(Clone, Copy)]
struct Job<'b> {
    unit: usize,
    request: u32,
    state: u32,
    text: &'b str,
}

/// Bind the exact depfile to all mutable inputs used by admission. OUT_DIR
/// comes from the recorded state and the SDK from the toolchain identity.
/// Reuse the phase's DiskFacts so admission cannot reopen a changed header.
fn compile_inputs(
    roots: &GuestRoots<'_>,
    searched: &[&str],
    reads: &[u8],
    today: &dyn Today,
) -> Result<ContentId, std::string::String> {
    let mut hash = blaze_ids::Hasher::new("native_c compile inputs");
    hash.part(reads);
    let paths = core::str::from_utf8(reads).map_err(|e| format!("invalid C input path: {e}"))?.split_terminator('\0');
    for (path, file) in paths.map(|path| (path, true)).chain(searched.iter().map(|&path| (path, false))) {
        let folder = match roots.root_of(path) {
            Some(GuestRoot::Package) => roots.package,
            Some(GuestRoot::Dep(root)) => root,
            Some(GuestRoot::Out | GuestRoot::Sysroot) => continue,
            None => return Err(format!("compiler input outside guest roots: {path}")),
        };
        if file {
            let digest = today.file(path).map_err(|e| format!("reading compiler input {path}: error {}", e.code))?
                .ok_or_else(|| format!("compiler input disappeared: {path}"))?;
            hash.part(path.as_bytes()).part(&digest);
        }
        let names = today.listing(folder).map_err(|e| format!("listing compiler search root {folder}: error {}", e.code))?;
        hash.part(folder.as_bytes());
        match names {
            Some(digest) => hash.part(&digest),
            None => hash.part(&[]),
        };
    }
    Ok(hash.finish())
}

/// One crate's tasks: `sources` are the laid package, the script's `OUT_DIR` as it ended and
/// each dependency's `OUT_DIR` a request names; `demand` the archives asked for. The script's
/// own `OUT_DIR` entry is replaced, per compile, by its state's laid folder.
#[expect(clippy::too_many_arguments, reason = "each is one input of the crate's tasks, named at the call")]
pub fn run_tasks<'a, 'b>(
    setting: &CTasksSetting<'_>,
    package: &'b str,
    outputs: &OutputsRef<'b>,
    sources: &[Laid<'_>],
    roots: GuestRoots<'_>,
    demand: &[&str],
    toolchain: &Toolchain<'_>,
    trees: &TreeTools<'_>,
    store: &mut dyn CStore,
    alloc: Alloc<'a>,
) -> Result<TasksRun<'a, 'b>, TasksError<'a, 'b>> {
    let no_worker = |words: &str| TasksError::Worker { package, words: GuardedString::from_str_in(words, alloc) };
    if toolchain.kind != c_tasks::CompilerKind::ShelfClang || toolchain.compiler != setting.shelf.digest || toolchain.target != setting.target {
        return Err(no_worker("C task cache identity disagrees with the selected compiler or target"));
    }
    let mut selected = *setting;
    let mut keyed_toolchain = *toolchain;
    let tree_digest;
    if let Sysroot::Pinned { sha256 } = setting.sysroot {
        // native_runner_c::PinnedDarwin passes the SDK version/build key and
        // its SHA-256. Check both against disk before keying tasks by the tree.
        let apple = setting.target.ends_with("-apple-darwin")
            && toolchain.sdk.len() == blaze_apple_sdk::SdkId::KEY_LEN;
        if apple {
            let key = crate::native_setting::apple_sdk_key(setting.sdk.host, alloc)
                .map_err(|e| no_worker(&format!("reading Darwin SDK identity: {e}")))?;
            if toolchain.sdk != key.as_slice() || blaze_sha256::digest(&key) != sha256 {
                return Err(no_worker("the pinned Darwin SDK identity changed before C task lookup"));
            }
        } else if toolchain.sdk != sha256.as_slice() {
            return Err(no_worker("C task cache identity disagrees with the pinned sysroot"));
        }
        let pin = blaze_build_script::toolchain::cross_sysroot_pin(blaze_pins::CLANG_JSON, setting.target)
            .map_err(|e| no_worker(&format!("invalid cross sysroot pin: {e:?}")))?;
        tree_digest = crate::native_setting::pinned_digest(setting.sdk.host, pin.marker, alloc)
            .map_err(|e| no_worker(&format!("hashing pinned sysroot: {e}")))?;
        if !apple && tree_digest != sha256 {
            return Err(no_worker("the pinned sysroot is missing or changed before C task lookup"));
        }
        keyed_toolchain.sdk = &tree_digest;
        selected.sysroot = Sysroot::Pinned { sha256: tree_digest };
        selected.sdk.digest = tree_digest;
    }
    let toolchain = &keyed_toolchain;
    let setting = &selected;
    let world = setting.fs_root.world();
    let clock = world.need_clock().map_err(|missing| no_worker(missing.capability))?;
    let started = clock.now().since_start();

    let plan = c_tasks::plan(outputs, &roots, demand, alloc).map_err(|why| TasksError::Task(TaskError::Plan { package, why }))?;
    let c_tasks::Plan { units, planned, archives, counts, trees: tree_requests } = plan;
    let index = |n: u32| usize::try_from(n).map_err(|_| no_worker("C request index exceeds the host range"));
    let states = index(outputs.c_state_count())?;
    if states > c_tasks::MOST_REQUESTS + 1 {
        return Err(no_worker("too many recorded C request states"));
    }
    if sources.len() > blaze_roots::MOST_ROOTS {
        return Err(no_worker("too many C source roots"));
    }

    // Worker numbers, state numbers and tree keys can coincide across live runs.
    // Give each invocation exclusive ownership before any directory is cleared.
    let work_root = subdir_for_abs(setting.fs_root, setting.work)
        .map_err(|e| no_worker(crate::record::home_why_str(&e.why)))?;
    let mut cleanup = crate::native_unit::RunWorkGuard::with_world(setting.fs_root, work_root, alloc);
    static NEXT_RUN: AtomicUsize = AtomicUsize::new(0);
    let mut attempts = 0..64;
    let work = loop {
        attempts.next().ok_or_else(|| no_worker("all 64 C task work directories already exist"))?;
        let sequence = NEXT_RUN.fetch_add(1, Ordering::Relaxed);
        let name = format!("run-{}-{sequence}", std::process::id());
        let path = format!("{}/{name}", setting.work);
        match std::fs::create_dir(&path) {
            Ok(()) => {
                cleanup.push_dir(&name);
                break path;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(no_worker(&format!("{path}: {e}"))),
        }
    };
    let isolated = CTasksSetting { work: work.as_str(), ..*setting };
    let setting = &isolated;

    // The process tree first (c_tasks_tree.rs): what it makes is under `OUT_DIR`, found by its
    // key or run once, sandboxed, by [`ShelfTree`].
    let tree = match tree_requests.is_empty() {
        true => GuardedVec::new_in(alloc),
        false => {
            let keyed = with alloc = alloc {
                let mut keyed = Scratch::with_capacity(sources.len());
                keyed.extend_from_iter(sources.iter().filter(|laid| laid.guest != roots.out).map(|laid| (laid.guest, laid.digest)));
                keyed
            };
            let inputs = c_tasks_tree::TreeInputs { toolchain, tools: trees.keys, os_build: trees.os_build, sources: &keyed, runner: TREE_RUNNER };
            let mut runner = ShelfTree { setting, sources, roots, tools: trees, demand };
            let area = FileArea { folder: setting.area };
            let done = c_tasks_tree::run_tree(package, outputs, &roots, &tree_requests, &inputs, &mut runner, &area, store, alloc).map_err(TasksError::Tree)?;
            done.files
        }
    };
    let planned_count = planned;
    let planned = index(planned)?;
    let texts = with alloc = alloc {
        let mut texts = Scratch::new();
        texts.extend_from_iter(outputs.c_requests());
        texts
    };

    // Look each unit up against today's facts: its state's for `OUT_DIR`, the laid roots' else.
    let facts = DiskFacts::new(setting.fs_root, alloc);
    let today = GuestToday { laid: sources, facts: &facts };
    let state_today = |state: u32| c_tasks::StateToday { outputs, state, rest: &today };
    let area_ro = FileArea { folder: setting.area };
    let (looked, jobs) = with alloc = alloc {
        let mut looked = Scratch::with_capacity(units.len());
        let mut jobs = Scratch::new();
        for (at, unit) in units.iter().enumerate() {
            let one = c_tasks::look(package, unit, toolchain, &state_today(unit.state), &area_ro, store, alloc)
                .map_err(TasksError::Task)?;
            if matches!(one, Looked::Miss { .. }) {
                let (request, state) = (unit.request, unit.state);
                let text = texts.get(index(request)?).ok_or_else(|| no_worker("a planned compile has no recorded request"))?;
                jobs.push(Job { unit: at, request, state, text: *text });
            }
            looked.push(one);
        }
        (looked, jobs)
    };

    // Lay each state a miss saw; each state's roots are `sources` with the script's `OUT_DIR`
    // at its state's folder.
    let (wanted, folders) = with alloc = alloc {
        let mut wanted = Scratch::with_capacity(states);
        wanted.resize(states, false);
        for job in jobs.iter() {
            *wanted.get_mut(index(job.state)?).ok_or_else(|| no_worker("a planned compile has no recorded OUT_DIR state"))? = true;
        }
        let record = blaze_hex::encode_in(&outputs.crate_digest().0, alloc);
        let mut folders = Scratch::with_capacity(states);
        for (state, &wanted) in (0..outputs.c_state_count()).zip(wanted.iter()) {
            let mut folder = guard(CapString::new(), alloc);
            if wanted {
                folder.0.push_str(setting.work);
                folder.0.push_str("/states/");
                folder.0.push_str(record.as_str());
                folder.0.push('/');
                folder.0.push_str(blaze_core::decimal::decimal(u64::from(state), &mut [0; 20]));
                lay_state(outputs, state, folder.0.as_str())
                    .map_err(|words| TasksError::Lay {
                        package,
                        state,
                        words: GuardedString::from_str_in(words.0.as_str(), alloc),
                    })?;
            }
            folders.push(folder);
        }
        (wanted, folders)
    };
    let state_roots = with alloc = alloc {
        let mut state_roots = Scratch::with_capacity(states);
        for (state, (folder, &wanted)) in (0..outputs.c_state_count()).zip(folders.iter().zip(wanted.iter())) {
            let mut laid = Scratch::new();
            if wanted {
                laid.try_reserve_exact(sources.len() + 1)
                    .map_err(|cause| no_worker(&format!("cannot allocate C request state roots: {cause:?}")))?;
                let mut digest = blaze_ids::Hasher::new("c_tasks laid state");
                digest.update(&outputs.crate_digest().0).update(&state.to_le_bytes());
                let seen = Laid { guest: roots.out, host: folder.0.as_str(), digest: digest.finish().0, name: "OUT_DIR as the request saw it" };
                // In place, so each root keeps its index.
                laid.extend_from_iter(sources.iter().map(|root| if root.guest == roots.out { seen } else { *root }));
                if !sources.iter().any(|root| root.guest == roots.out) {
                    laid.push(seen);
                }
            }
            state_roots.push(laid);
        }
        state_roots
    };
    let by_state = with alloc = alloc {
        let mut by_state = Scratch::with_capacity(states);
        by_state.extend_from_iter(state_roots.iter().map(|laid| laid.as_slice()));
        by_state
    };

    // Replay every successful discovery between snapshots. Even a source-only
    // depfile can depend on a negative __has_include probe in a mutable root.
    let mut answers = compile_all(setting, &by_state, roots, &jobs).map_err(|words| no_worker(&words))?;
    let mut replay = with alloc = alloc { Scratch::new() };
    let mut snapshots = with alloc = alloc { Scratch::new() };
    {
        let discovery = DiskFacts::new(setting.fs_root, alloc);
        let before = GuestToday { laid: sources, facts: &discovery };
        for (index, job) in jobs.iter().enumerate() {
            let Some(answer) = answers.0.get(index).ok_or_else(|| no_worker("missing discovery slot"))?.as_ref() else { continue };
            let Answer::Made { reads, .. } = decode(&answer.0) else { continue };
            let unit = units.get(job.unit).ok_or_else(|| no_worker("missing discovery unit"))?;
            let snapshot = compile_inputs(&roots, &unit.searched, reads.as_bytes(), &before).map_err(|words| no_worker(&words))?;
            with alloc = alloc {
                replay.push(*job);
                snapshots.push((index, snapshot));
            }
        }
    }
    let mut rebuilt = compile_all(setting, &by_state, roots, &replay).map_err(|words| no_worker(&words))?;

    // admit rechecks the source against the lookup key. A pre-compile memo would
    // return the old digest even if a worker compiled newly edited source.
    let admission = DiskFacts::new(setting.fs_root, alloc);
    let now = GuestToday { laid: sources, facts: &admission };
    for (at, &(index, snapshot)) in snapshots.iter().enumerate() {
        // Even failure or cancellation must replace the discovery answer.
        let slot = answers.0.get_mut(index).ok_or_else(|| no_worker("missing discovery slot"))?;
        *slot = rebuilt.0.get_mut(at).ok_or_else(|| no_worker("missing replay slot"))?.take();
        let Some(answer) = slot.as_ref() else { continue };
        if let Answer::Made { reads, .. } = decode(&answer.0) {
            let unit = jobs.get(index).and_then(|job| units.get(job.unit)).ok_or_else(|| no_worker("missing replay unit"))?;
            let after = compile_inputs(&roots, &unit.searched, reads.as_bytes(), &now).map_err(|words| no_worker(&words))?;
            if after != snapshot {
                return Err(no_worker(&format!("compiler dependencies changed while compiling {}", unit.source)));
            }
        }
    }
    // Record them in plan order; the first failure, in plan order, is the error.
    let archive_count = u32::try_from(archives.len()).map_err(|_| no_worker("too many C archives"))?;
    let mut report = Report { requests: counts.requests, planned: planned_count, assumed: counts.assumed, archives: archive_count, ..Report::default() };
    let mut objects = with alloc = alloc { Scratch::with_capacity(units.len()) };
    let mut first: Option<TasksError<'a, 'b>> = None;
    let mut answer_at = 0usize;
    for (at, unit) in units.iter().enumerate() {
        let (pre, free_slot) = match *looked.get(at).ok_or_else(|| no_worker("missing C lookup result"))? {
            Looked::Hit(file) => {
                report.found += 1;
                with alloc = alloc { objects.push(file.file()); }
                continue;
            }
            Looked::Miss { pre, free_slot } => (pre, free_slot),
        };
        let answer = answers.0.get(answer_at).and_then(|it| it.as_ref());
        answer_at += 1;
        let text = *texts.get(index(unit.request)?).ok_or_else(|| no_worker("a planned compile has no recorded request"))?;
        let command = || with alloc = alloc { c_tasks_tree::command(text) };
        let Some(answer) = answer else {
            // Not run: a failure stopped new compiles first.
            with alloc = alloc { objects.push(FileRef { sha256: [0; 32], len: 0 }); }
            continue;
        };
        match decode(&answer.0) {
            Answer::Made { object, reads } => {
                let paths = reads.split_terminator('\0');
                let current = c_tasks::StateToday { outputs, state: unit.state, rest: &now };
                c_tasks::admit(package, unit, pre, free_slot, object, paths, &roots, &current, store, alloc).map_err(TasksError::Task)?;
                report.compiled += 1;
                with alloc = alloc { objects.push(object); }
            }
            Answer::Failed { status, first_lines } => {
                report.failed += 1;
                with alloc = alloc { objects.push(FileRef { sha256: [0; 32], len: 0 }); }
                if first.is_none() {
                    let first_lines = GuardedString::from_str_in(first_lines, alloc);
                    first = Some(match at >= planned {
                        true => TasksError::Assumed { package, source: unit.source, command: command(), status, first_lines },
                        false => TasksError::Compile { package, source: unit.source, command: command(), status, first_lines, failed: 0 },
                    });
                }
            }
            Answer::Refused { words } => {
                report.failed += 1;
                with alloc = alloc { objects.push(FileRef { sha256: [0; 32], len: 0 }); }
                if first.is_none() {
                    first = Some(TasksError::Refused {
                        package,
                        source: unit.source,
                        command: command(),
                        words: GuardedString::from_str_in(words, alloc),
                    });
                }
            }
        }
    }
    if let Some(mut error) = first {
        if let TasksError::Compile { failed, .. } = &mut error {
            *failed = report.failed;
        }
        return Err(error);
    }

    // The archives, from the demanded objects alone.
    if index(report.compiled)? != jobs.len() {
        return Err(no_worker("the compile plan has missing object answers"));
    }
    let units = units.get(..planned).ok_or_else(|| no_worker("missing archive units"))?;
    let objects = objects.get(..planned).ok_or_else(|| no_worker("missing archive objects"))?;
    let mut area = FileArea { folder: setting.area };
    let mut made = GuardedVec::with_capacity_in(archives.len(), alloc);
    for plan in archives.iter() {
        let (one, ran) = c_tasks::archive(package, plan, units, objects, &mut area, store, alloc).map_err(TasksError::Task)?;
        report.archives_made += u32::from(ran);
        report.archive_bytes = report.archive_bytes.checked_add(one.file.len).ok_or_else(|| no_worker("archive byte count overflow"))?;
        made.push(one);
    }
    report.ms = u64::try_from(clock.now().since_start().saturating_sub(started).as_millis()).map_err(|_| no_worker("C task duration overflow"))?;
    Ok(TasksRun { made, tree, report })
}

/// Lays the `OUT_DIR` state `state` of `outputs` at `folder` (made anew: a folder left by an
/// earlier command is removed first, so nothing but the state is there). A name that is not a
/// plain relative path (`..`, a leading `/`, an empty part) is refused: it would escape the
/// folder.
fn lay_state<'a>(
    outputs: &OutputsRef<'_>,
    state: u32,
    folder: &str,
) -> Result<(), Guarded<'a, CapString>> using alloc: Alloc<'a> {
    let entries = c_tasks::laid_state(outputs, state, alloc)
        .map_err(|why| crate::guarded::format_scratch(alloc, format_args!("{why}")))?;
    match std::fs::remove_dir_all(folder) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(crate::guarded::format_scratch(alloc, format_args!("{folder}: {error}"))),
    }
    std::fs::create_dir_all(folder).map_err(|e| crate::guarded::format_scratch(alloc, format_args!("{folder}: {e}")))?;
    for (name, bytes) in entries.iter() {
        if name.contains('\\') || name.split('/').any(|part| part.is_empty() || part == "." || part == "..") {
            return Err(crate::guarded::format_scratch(alloc, format_args!("the state names `{name}`, which is not a path under OUT_DIR")));
        }
        let path = joined(&[folder, "/", name]);
        let path = path.0.as_str();
        let done = match bytes {
            None => std::fs::create_dir_all(path),
            Some(bytes) => {
                if let Some((parent, _)) = path.rsplit_once('/') {
                    std::fs::create_dir_all(parent).map_err(|e| crate::guarded::format_scratch(alloc, format_args!("{parent}: {e}")))?;
                }
                write_tree_file(path, bytes, |err| crate::guarded::format_scratch(alloc, format_args!("{path}: {err}")))?;
                Ok(())
            }
        };
        done.map_err(|e| crate::guarded::format_scratch(alloc, format_args!("{path}: {e}")))?;
    }
    Ok(())
}

/// A worker's answer, read back.
enum Answer<'a> {
    Made { object: FileRef, reads: &'a str },
    Failed { status: i32, first_lines: &'a str },
    Refused { words: &'a str },
}

fn encode_made<'r>(object: FileRef, reads: impl Iterator<Item = &'r str>, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    out.push(MADE);
    out.extend_from_slice(&object.sha256);
    out.extend_from_slice(&object.len.to_le_bytes());
    for read in reads {
        out.extend_from_slice(read.as_bytes());
        out.push(0);
    }
}

fn encode_text(tag: u8, status: i32, text: &str, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    out.push(tag);
    out.extend_from_slice(&status.to_le_bytes());
    out.extend_from_slice(text.as_bytes());
}

/// `bytes` as [`encode_made`] or [`encode_text`] wrote them; a malformed answer (no worker
/// writes one) is a refusal, which the caller names by the unit's source.
fn decode(bytes: &[u8]) -> Answer<'_> {
    let malformed = Answer::Refused { words: "a compile worker's answer is malformed" };
    match bytes.split_first() {
        Some((&MADE, rest)) => {
            let (Some(sha256), Some(len), Some(reads)) = (rest.get(..32), rest.get(32..40), rest.get(40..)) else {
                return malformed;
            };
            let Ok(sha256) = sha256.try_into() else { return malformed };
            let (Ok(len), Ok(reads)) = (len.try_into(), core::str::from_utf8(reads)) else { return malformed };
            if !reads.ends_with('\0') || reads.split_terminator('\0').any(str::is_empty) {
                return malformed;
            }
            Answer::Made { object: FileRef { sha256, len: u64::from_le_bytes(len) }, reads }
        }
        Some((&tag, rest)) if tag == FAILED || tag == REFUSED => {
            let (Some(status), Some(text)) = (rest.get(..4), rest.get(4..)) else { return malformed };
            let Ok(text) = core::str::from_utf8(text) else { return malformed };
            if tag == FAILED {
                let Ok(status) = status.try_into() else { return malformed };
                Answer::Failed { status: i32::from_le_bytes(status), first_lines: text }
            } else {
                Answer::Refused { words: text }
            }
        }
        Some(_) | None => malformed,
    }
}

/// Each job's answer, in job order (`None`: not run, a failure stopped new compiles first);
/// `Err` when a worker could not start.
fn empty_worker_answers(count: usize, shared: blaze_own::SharedAlloc<'static>) -> SharedGuarded<'static, CapVec<Option<Bytes>>> {
    let alloc = shared.local();
    with alloc = alloc {
        let mut answers = shared_guard(CapVec::with_capacity(count.min(c_tasks::MOST_REQUESTS)), shared);
        for _ in 0..count {
            answers.0.push(None);
        }
        answers
    }
}

fn compile_all<'b>(
    setting: &CTasksSetting<'_>,
    sources: &[&[Laid<'_>]],
    roots: GuestRoots<'_>,
    jobs: &[Job<'b>],
) -> Result<SharedGuarded<'static, CapVec<Option<Bytes>>>, std::string::String> {
    let heap: &'static Heap = setting.heap;
    let shared = heap.shared();
    let mut answers = empty_worker_answers(jobs.len(), shared);
    if jobs.is_empty() {
        return Ok(answers);
    }
    let workers = usize::try_from(setting.workers.max(1)).map_err(|_| "worker count exceeds the host range".to_owned())?.min(jobs.len());
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let done = std::thread::scope(|scope| {
        let mut handles = GuardedVec::with_capacity_in(workers, shared.local());
        for n in 0..workers {
            let (next, stop) = (&next, &stop);
            let handle = std::thread::Builder::new().spawn_scoped(scope, move || worker(setting, sources, roots, jobs, n, next, stop));
            let failed = handle.is_err();
            handles.push(handle);
            if failed {
                stop.store(true, Ordering::Release);
                break;
            }
        }
        let mut all = GuardedVec::with_capacity_in(workers, shared.local());
        for handle in handles {
            all.push(handle.map_err(|e| format!("starting a compile worker: {e}"))
                .and_then(|handle| handle.join().map_err(|cause| {
                    let reason = cause.downcast_ref::<&str>().copied()
                        .or_else(|| cause.downcast_ref::<std::string::String>().map(|s| s.as_str()))
                        .unwrap_or("non-string panic payload");
                    format!("a compile worker panicked: {reason}")
                })).and_then(|it| it));
        }
        all
    });
    for one in done {
        let mut one = one?;
        while let Some((job, answer)) = one.0.pop() {
            *answers.0.get_mut(job).ok_or_else(|| format!("invalid compile worker job {job}"))? = Some(answer);
        }
    }
    Ok(answers)
}

/// One worker: its own world, frame, facts and task folder; jobs taken in turn until none is
/// left or `stop`. A job compiles against `sources[job.state]`, its state's roots.
fn worker<'b>(
    setting: &CTasksSetting<'_>,
    sources: &[&[Laid<'_>]],
    roots: GuestRoots<'_>,
    jobs: &[Job<'b>],
    n: usize,
    next: &AtomicUsize,
    stop: &AtomicBool,
) -> Result<SharedGuarded<'static, CapVec<(usize, Bytes)>>, std::string::String> {
    let heap: &'static Heap = setting.heap;
    let shared = heap.shared();
    let shared_alloc = shared.local();
    let mut answers = shared_guard(CapVec::new(), shared);
    let task_out = format!("{}/task-{n}", setting.work);
    std::fs::create_dir_all(&task_out).map_err(|e| format!("{task_out}: {e}"))?;
    let world = setting.fs_root.world();
    let spawner = world.need_host().and_then(|host| host.spawner()).map_err(|missing| missing.capability.to_owned())?;
    let clock = world.need_clock().map_err(|missing| missing.capability.to_owned())?;
    let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock: world.need_clock().map_err(|missing| missing.capability.to_owned())? });
    let cx = world.cx(Duration::MAX, bstd::mem::TASK_FRAME).map_err(|e| format!("the worker's world stopped: {e}"))?;
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other).map_err(|e| format!("no frame for a compile worker: {e:?}"))?;
    let erased = blaze_own::Erased::new(&frame);
    let frame_alloc = erased.handle();
    let facts = DiskFacts::new(setting.fs_root, frame_alloc);
    loop {
        if stop.load(Ordering::Acquire) {
            break;
        }
        let at = next.fetch_add(1, Ordering::AcqRel);
        let Some(job) = jobs.get(at) else { break };
        let Some(&laid) = usize::try_from(job.state).ok().and_then(|state| sources.get(state)) else {
            stop.store(true, Ordering::Release);
            return Err(format!("C request {} has no laid OUT_DIR state {}", job.request, job.state));
        };
        let mut clang = ShelfClang {
            hermetic: &hermetic,
            cx: &cx,
            clock: &clock,
            clang: setting.clang,
            shelf: setting.shelf,
            sdk: setting.sdk,
            sdk_extra: setting.sdk_extra,
            sysroot: setting.sysroot,
            target: setting.target,
            sources: laid,
            roots,
            task_out: &task_out,
            area: setting.area,
            facts: &facts,
            fs_root: setting.fs_root,
            deadline: setting.deadline,
        };
        let mut bytes = shared_guard(CapVec::new(), shared);
        with alloc = shared_alloc {
            match c_tasks::read(job.request, job.state, job.text, &roots, frame_alloc) {
                Ok(Request::Object(unit)) => match clang.compile(&unit, frame_alloc) {
                    Ok(Compiled::Made { object, reads }) => encode_made(object, reads.iter().map(|read| read.as_str()), &mut bytes.0),
                    Ok(Compiled::Failed { status, first_lines }) => {
                        stop.store(true, Ordering::Release);
                        encode_text(FAILED, status, first_lines.as_str(), &mut bytes.0);
                    }
                    Err(refused) => {
                        stop.store(true, Ordering::Release);
                        encode_text(REFUSED, 0, refused.words.as_str(), &mut bytes.0);
                    }
                },
                Ok(Request::Archive(_)) | Ok(Request::Tree { .. }) | Ok(Request::Probe { .. }) => {
                    stop.store(true, Ordering::Release);
                    encode_text(REFUSED, 0, "the request is no object compile when read again (native_c_tasks.rs `worker`)", &mut bytes.0);
                }
                Err(error) => {
                    stop.store(true, Ordering::Release);
                    encode_text(REFUSED, 0, &format!("rereading C request: {error:?}"), &mut bytes.0);
                }
            }
            answers.0.push((at, bytes));
        }
    }
    Ok(answers)
}

// ---------------------------------------------------------------------------------------------
// The process tree

/// A tree's deadline, all its steps together (rule 18): jemalloc's `configure` and `make` on
/// one job are a few minutes.
pub const TREE_DEADLINE: Duration = Duration::from_secs(20 * 60);

/// Standard output and error kept of one step; past it the step is stopped (rule 18).
const TREE_STREAM: u32 = 4 << 20;

/// Every laid file's modification time (2000-01-01): `make` compares times, and a laid tree's
/// must be the same on every machine and older than anything a step writes.
const LAID_MTIME: u64 = 946_684_800;

/// The runner's form, in the tree's key (c_tasks_tree.rs `TreeInputs::runner`): what
/// [`ShelfTree`] adds to the environment and how it lays the state. A change to either is a
/// new form.
pub const TREE_RUNNER: &str = "native_c_tasks ShelfTree 3";

/// The host tools one crate's tree may start (tools/pins/clang.json `host_tools`, `granted` to its
/// package), each by its SHA-256 (native_runner_c.rs), and the OS build their libraries and
/// shells are of.
#[derive(Clone, Copy)]
pub struct TreeTools<'t> {
    pub tools: &'t [HostTool<'t>],
    pub keys: &'t [HostToolKey<'t>],
    pub os_build: &'t str,
}

/// `package`'s [`TreeTools`] on this machine: the tools the table grants it (tools/pins/clang.json
/// `host_tools` for `host`), each program at its real path keyed by its SHA-256 (a tool under
/// its name, each program it starts under `<tool>+<path>`, as native_unit.rs keys a native
/// script's), and the OS build (`/System/Library/CoreServices/SystemVersion.plist`, fact_pins.rs
/// `read_apple_userland`, the one place it is read). Held in `alloc` for the command. A program
/// whose path is not its real path is refused: the grant names real paths (Seatbelt matches
/// them), and a link's target could change under an equal key.
pub fn tree_tools<'a>(package: &str, host: &'static str, shelf: &str, bump: blaze_own::Bump<'a>) -> Result<TreeTools<'a>, GuardedString<'a>> {
    let alloc = bump.alloc();
    let words = |text: std::string::String| GuardedString::from_str_in(&text, alloc);
    let table = host_tools::host_tools(blaze_pins::CLANG_JSON, host, alloc).map_err(|e| words(format!("the host tools' table: {e}")))?;
    let tools = host_tools::granted(&table, package, alloc);
    let mut keys = with alloc = alloc { Scratch::new() };
    for tool in tools.iter() {
        for (at, program) in tool.programs_in(shelf, alloc).into_iter().enumerate() {
            let program = program.as_str();
            let real = std::fs::canonicalize(program).map_err(|e| words(format!("{program}: {e}")))?;
            if real.as_os_str() != program {
                return Err(words(format!("the host tool `{}` is granted at {program}, whose real path is {}: the table names real paths", tool.name, real.display())));
            }
            let bytes = crate::include_reads::read_artifact(Path::new(program)).map_err(|e| words(format!("{program}: {e}")))?;
            let name = match at {
                0 => bump.alloc_str(tool.name),
                _ => bump.alloc_str(&format!("{}+{program}", tool.name)),
            };
            with alloc = alloc {
                keys.push(HostToolKey::of(tool, name, blaze_sha256::digest(&bytes)));
            }
        }
    }
    let text = crate::fact_pins::read_apple_userland(alloc).map_err(|e| words(format!("the OS build: {e}")))?;
    let userland = blaze_build_script::fact_pins::apple_userland(text.plist.0.as_str(), text.darwin_release.0.as_str()).map_err(|e| words(format!("the OS build: {e}")))?;
    let os_build = bump.alloc_str(userland.build_version);
    let tools_slice = bump.alloc_slice_copy(&tools);
    Ok(TreeTools { tools: tools_slice, keys: bump.alloc_slice_copy(keys.as_slice()), os_build })
}

/// The digest of what a crate's tree is run with beyond its record (its tools, the OS build,
/// the runner's form): the built record's key holds it (c_tasks_built.rs `built_key`), so a
/// changed tool or OS build is another built record, never the old one found (rule 21).
pub fn tree_tools_digest(trees: &TreeTools<'_>) -> [u8; 32] {
    let mut hasher = blaze_ids::Hasher::new("native_c_tasks tree tools 1");
    hasher.part(TREE_RUNNER.as_bytes()).part(trees.os_build.as_bytes());
    hasher.update(&crate::wire_len(trees.keys.len()).to_le_bytes());
    for key in trees.keys {
        hasher.part(key.name.as_bytes()).part(&key.digest).update(&[u8::from(key.runs_out_dir)]);
    }
    hasher.finish().0
}

/// The tree strategy of the command (c_tasks_tree.rs [`TreeRunner`]): each step a hermetic
/// run at `Level::Inputs` under the Seatbelt grant (rule 9), against `OUT_DIR` laid from the
/// state the steps saw at `<work>/trees/<key>/out`; its environment the recorded one with each
/// guest folder made its host folder, the C toolchain the shelf's, and [`FIXED_ENV`].
struct ShelfTree<'s> {
    setting: &'s CTasksSetting<'s>,
    /// The laid roots (the script's own `OUT_DIR` among them is replaced by the tree's).
    sources: &'s [Laid<'s>],
    roots: GuestRoots<'s>,
    tools: &'s TreeTools<'s>,
    /// What the crate's link lines ask for, relative to `OUT_DIR`: a demanded file the tree
    /// left with a host folder in it is refused (rule 25), never left out.
    demand: &'s [&'s str],
}

/// A byte that ends a word of a command line or a variable's value: a guest folder begins
/// only after one (or after a flag's letters: `-I/out/include`).
fn ends_word(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'=' | b':' | b'"' | b'\'' | b',')
}

/// A byte of a file or folder name: a guest spelling followed by one is another name
/// (`/out` is not `/outer`).
fn names_on(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-' | b'.')
}

/// `text` with each guest folder of `pairs` (guest, host; longest guest first) made its host
/// folder where a word begins with it, or a flag's letters do (`-I/out/x`, `--prefix=/out`).
/// A guest spelling inside a word (`a/out`) or followed by a name's byte is left as it is.
fn to_host<'a>(text: &str, pairs: &[(&str, &str)]) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::with_capacity(text.len()), alloc);
    let mut rest = text;
    let mut at_start = true;
    let mut flag = false;
    let mut slashed = false;
    while let Some(&byte) = rest.as_bytes().first() {
        if byte == b'/' && !slashed {
            slashed = true;
            if at_start || flag {
                let found = pairs.iter().find_map(|(guest, host)| {
                    let tail = rest.strip_prefix(*guest)?;
                    if tail.as_bytes().first().map_or(false, |next| names_on(*next)) {
                        return None;
                    }
                    Some((*host, tail))
                });
                if let Some((host, tail)) = found {
                    out.0.push_str(host);
                    rest = tail;
                    at_start = false;
                    continue;
                }
            }
        }
        if at_start {
            flag = byte == b'-';
        }
        at_start = ends_word(byte);
        if at_start {
            slashed = false;
        }
        let mut chars = rest.chars();
        if let Some(ch) = chars.next() {
            out.0.push(ch);
        }
        rest = chars.as_str();
    }
    out
}

/// `text` with each host folder of `pairs` (guest, host) shown as its guest spelling, the
/// longest host first: what an error shows (rule 19) and a file is checked against.
fn to_guest<'a>(text: &str, pairs: &[(&str, &str)]) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut by_host = guard(CapVec::from_slice(pairs), alloc);
    by_host.0.sort_by(|a, b| b.1.len().cmp(&a.1.len()));
    let mut shown = scratch_text(text);
    for (guest, host) in by_host.0.iter() {
        shown = replace_all(shown.0.as_str(), host, guest);
    }
    shown
}

/// The shelf program a C toolchain variable's first word names, by its file name: the tree's
/// compiler and archiver are always the pinned ones (`cc`, `gcc` and `clang` are the shelf's
/// `clang`; `c++`, `g++`, `clang++` its `clang++`; `ar` its `llvm-ar`); `None` leaves the word.
fn shelf_program(word: &str) -> Option<&'static str> {
    let name = word.rsplit('/').next().unwrap_or(word);
    match name {
        "cc" | "gcc" | "clang" | "clang-23" => Some("bin/clang"),
        "c++" | "g++" | "clang++" => Some("bin/clang++"),
        "ar" | "llvm-ar" => Some("bin/llvm-ar"),
        _ => None,
    }
}

fn scratch_text<'a>(text: &str) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    guard(CapString::from_str(text), alloc)
}

type StepVars<'a> = CapVec<(Guarded<'a, CapString>, Guarded<'a, CapString>)>;

/// Writes `bytes` to `path` inside a process tree's staging directory.
fn write_tree_file<E>(path: &str, bytes: &[u8], on_err: impl FnOnce(&dyn fmt::Display) -> E) -> Result<std::fs::File, E> {
    use std::io::Write as _;
    std::fs::File::create_new(path).and_then(|mut file| {
        file.write_all(bytes)?;
        Ok(file)
    }).map_err(|e| on_err(&e))
}

/// Lays `entries` (an `OUT_DIR` state: c_tasks.rs `laid_state`) at `folder`, made anew: each
/// file at [`LAID_MTIME`], one that begins `#!` executable (`make` starts a tree's own
/// `install-sh` by its path).
fn lay_tree<'a>(
    entries: &[(&str, Option<&[u8]>)],
    folder: &str,
) -> Result<(), Guarded<'a, CapString>> using alloc: Alloc<'a> {
    let laid_at = std::time::SystemTime::UNIX_EPOCH + Duration::from_secs(LAID_MTIME);
    for (name, bytes) in entries {
        if name.contains('\\') || name.split('/').any(|part| part.is_empty() || part == "." || part == "..") {
            return Err(crate::guarded::format_scratch(alloc, format_args!("the state names `{name}`, which is not a path under OUT_DIR")));
        }
        let path = joined(&[folder, "/", name]);
        let path = path.0.as_str();
        let failed = |e: &dyn fmt::Display| crate::guarded::format_scratch(alloc, format_args!("{path}: {e}"));
        match bytes {
            None => std::fs::create_dir_all(path).map_err(|e| failed(&e))?,
            Some(bytes) => {
                if let Some((parent, _)) = path.rsplit_once('/') {
                    std::fs::create_dir_all(parent).map_err(|e| failed(&e))?;
                }
                let file = write_tree_file(path, bytes, failed)?;
                file.set_modified(laid_at).map_err(|e| failed(&e))?;
                #[cfg(unix)]
                {
                    let mode = if bytes.starts_with(b"#!") { 0o755 } else { 0o644 };
                    file.set_permissions(std::fs::Permissions::from_mode(mode)).map_err(|e| failed(&e))?;
                }
            }
        }
    }
    Ok(())
}

fn push_unique<'a>(
    out: &mut CapVec<(Guarded<'a, CapString>, [u8; 32])>,
    host: &str,
    digest: [u8; 32],
    alloc: Alloc<'a>,
) {
    if !host.is_empty() && !out.iter().any(|(seen, _)| seen.0.as_str() == host) {
        with alloc = alloc {
            out.push((guard(CapString::from_str(host), alloc), digest));
        }
    }
}

impl ShelfTree<'_> {
    /// The folders/files a step reads, each a tree root by what names it: the laid roots, the SDK,
    /// the shelf, each granted tool's runtime folders (by the tool's digest). Every host spelling
    /// is deduplicated before returning so `blaze_roots::Mounts::new` never sees a duplicate mount.
    fn read_roots<'a>(&self) -> Scratch<'a, (Guarded<'a, CapString>, [u8; 32])> using alloc: Alloc<'a> {
        let mut out = Scratch::new();
        for laid in self.sources.iter().filter(|laid| laid.guest != self.roots.out) {
            push_unique(&mut out, laid.host, laid.digest, alloc);
        }
        match self.setting.sysroot {
            Sysroot::LinuxHost => {
                // Match `resolve_linux_sysroot` 1:1 (Rule 21): grant `<sdk>/include`,
                // `<sdk_extra>/include`, `sdk_gcc_lib`, `sdk_rpaths`, and the exact hashed
                // `sdk_extra_reads` (NixOS whole `sdk_lib` dir, or on FHS ONLY individual
                // `FHS_LIBC_FILES` + loader files — never the whole FHS multiarch directory or
                // `sdk_dynamic_linker`'s parent directory).
                let sdk_inc = joined(&[self.setting.sdk.host, "/include"]);
                push_unique(&mut out, sdk_inc.0.as_str(), self.setting.sdk.digest, alloc);
                if let Some(extra) = self.setting.sdk_extra {
                    let extra_inc = joined(&[extra.host, "/include"]);
                    push_unique(&mut out, extra_inc.0.as_str(), extra.digest, alloc);
                }
                if let Some(gcc_lib) = self.setting.sdk_gcc_lib {
                    push_unique(&mut out, gcc_lib.host, gcc_lib.digest, alloc);
                }
                for rpath in self.setting.sdk_rpaths {
                    push_unique(&mut out, rpath.host, rpath.digest, alloc);
                }
                for path in self.setting.sdk_extra_reads {
                    push_unique(&mut out, path, self.setting.sdk.digest, alloc);
                }
                if let Some(dyn_linker) = self.setting.sdk_dynamic_linker {
                    let covered = out.iter().any(|(seen, _)| {
                        seen.0.as_str() == dyn_linker
                            || dyn_linker.strip_prefix(seen.0.as_str()).map_or(false, |rest| rest.starts_with('/'))
                    });
                    if !covered {
                        push_unique(&mut out, dyn_linker, self.setting.sdk.digest, alloc);
                    }
                }
            }
            Sysroot::MacosSdk | Sysroot::Pinned { .. } => {
                push_unique(&mut out, self.setting.sdk.host, self.setting.sdk.digest, alloc);
                if let Some(extra) = self.setting.sdk_extra {
                    push_unique(&mut out, extra.host, extra.digest, alloc);
                }
                if let Some(lib) = self.setting.sdk_lib {
                    push_unique(&mut out, lib.host, lib.digest, alloc);
                }
                if let Some(gcc_lib) = self.setting.sdk_gcc_lib {
                    push_unique(&mut out, gcc_lib.host, gcc_lib.digest, alloc);
                }
                for rpath in self.setting.sdk_rpaths {
                    push_unique(&mut out, rpath.host, rpath.digest, alloc);
                }
            }
        }
        push_unique(&mut out, self.setting.shelf.host, self.setting.shelf.digest, alloc);
        for tool in self.tools.tools {
            let digest = self.tools.keys.iter().find(|key| key.name == tool.name).map_or([0; 32], |key| key.digest);
            for folder in tool.read_folders() {
                push_unique(&mut out, folder, digest, alloc);
            }
        }
        out
    }
}

/// Builds the hermetic `Roots` and `Mounts` vectors for a process-tree step: every deduplicated
/// read root, any external whitespace-free `clang.cfg` directory (Codex #4730283384), and the
/// writable process-tree output directory.
fn build_tree_mounts<'a, 'b>(
    read_roots: &'b [(Guarded<'a, CapString>, [u8; 32])],
    external_cfg_dir: Option<&'b str>,
    output_folder: &'b str,
    key: ContentId,
) -> Result<(Scratch<'a, Root<'static>>, Scratch<'a, Mount<'b>>, RootId), Refused<'a>> using alloc: Alloc<'a> {
    let fail = |parts: &[&str]| refused(alloc, parts);
    let count = read_roots.len() + usize::from(external_cfg_dir.is_some()) + 1;
    if count > blaze_roots::MOST_ROOTS {
        return Err(fail(&["too many folders read by a process tree"]));
    }
    let mut root_list = Scratch::with_capacity(count);
    let mut mounts = Scratch::with_capacity(count);
    for (at, (folder, digest)) in read_roots.iter().enumerate() {
        let id = RootId::from_index(at).map_err(|e| fail(&["too many folders read by a process tree: ", &format!("{e:?}")]))?;
        root_list.push(Root { name: "a folder a process tree reads", kind: RootKind::Tree { tree: Digest(*digest) } });
        mounts.push(Mount { spelling: folder.0.as_bytes(), root: id });
    }
    if let Some(ext_dir) = external_cfg_dir {
        let id = RootId::from_index(root_list.len()).map_err(|e| fail(&["too many folders read by a process tree: ", &format!("{e:?}")]))?;
        root_list.push(Root { name: "a process tree's staged clang config dir", kind: RootKind::Tree { tree: Digest(key.0) } });
        mounts.push(Mount { spelling: ext_dir.as_bytes(), root: id });
    }
    let output = RootId::from_index(root_list.len()).map_err(|e| fail(&["too many folders read by a process tree: ", &format!("{e:?}")]))?;
    root_list.push(Root { name: "a process tree's folder", kind: RootKind::Output });
    mounts.push(Mount { spelling: output_folder.as_bytes(), root: output });
    Ok((root_list, mounts, output))
}

impl TreeRunner for ShelfTree<'_> {
    fn run<'a>(&mut self, job: &TreeJob<'_, '_>, outputs: &OutputsRef<'_>, key: ContentId, alloc: Alloc<'a>) -> Result<TreeRan<'a>, Refused<'a>> {
        let setting = self.setting;
        let (shelf, sdk) = (setting.shelf.host, setting.sdk.host);
        let fail = |parts: &[&str]| refused(alloc, parts);

        // 1. The tree's folder made anew, the state laid as its `out`, its own `tmp`.
        let named = blaze_hex::encode_in(&key.0, alloc);
        let folder = with alloc = alloc { joined(&[setting.work, "/trees/", named.as_str()]) };
        let folder = folder.0.as_str();
        let out = with alloc = alloc { joined(&[folder, "/out"]) };
        let out = out.0.as_str();
        let tmp = with alloc = alloc { joined(&[folder, "/tmp"]) };
        let tmp = tmp.0.as_str();
        match std::fs::remove_dir_all(folder) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(fail(&[folder, ": ", &error.to_string()])),
        }
        for made in [out, tmp] {
            std::fs::create_dir_all(made).map_err(|e| fail(&[made, ": ", &e.to_string()]))?;
        }
        let mut laid = c_tasks::laid_state(outputs, job.state, alloc).map_err(|why| fail(&["its OUT_DIR state: ", &why.to_string()]))?;
        laid.sort_unstable_by(|a, b| a.0.cmp(b.0));
        with alloc = alloc {
            lay_tree(&laid, out).map_err(|words| Refused { words: GuardedString::from_str_in(words.0.as_str(), alloc) })?;
        }

        // Stage a Linux Clang config file (`clang.cfg`, plus optional `ld.lld` symlink) at a
        // whitespace-free directory — `<folder>` normally, or an atomically created private
        // mode-`0700` directory under `$XDG_RUNTIME_DIR` / `$HOME/.blaze/cfg-tmp` (never
        // shared `/tmp`) cleaned up on drop via `RunWorkGuard` when `<folder>` contains
        // whitespace (`CCC_OVERRIDE_OPTIONS` splits on ASCII whitespace).
        let work_root = subdir_for_abs(setting.fs_root, setting.work)
            .map_err(|e| fail(&["the tree's work folder: ", crate::record::home_why_str(&e.why)]))?;
        let mut external_cfg_guard = crate::native_unit::RunWorkGuard::with_world(setting.fs_root, work_root, alloc);
        let needs_clang_cfg = matches!(setting.sysroot, Sysroot::LinuxHost | Sysroot::Pinned { .. });
        let external_cfg_storage = if needs_clang_cfg
            && folder.bytes().any(|b| b.is_ascii_whitespace())
        {
            let work_digest = blaze_sha256::digest(setting.work.as_bytes());
            let work_hex = blaze_hex::encode_in(&work_digest, alloc);
            let work_tag = work_hex.as_str().get(..12).unwrap_or(work_hex.as_str());
            let short = named.as_str().get(..16).unwrap_or(named.as_str());
            let tag = with alloc = alloc { joined(&["blaze-tree-cfg-", work_tag, "-", short]) };
            let (base, rel) = crate::native_unit::create_private_cfg_dir(tag.0.as_str(), alloc)
                .map_err(|why| fail(&[tag.0.as_str(), ": ", why.0.as_str()]))?;
            let dir = with alloc = alloc { joined(&[base.0.as_str(), "/", rel.0.as_str()]) };
            external_cfg_guard.push_external_dir(base.0.as_str(), rel.0.as_str());
            Some(dir)
        } else {
            None
        };
        let external_cfg_dir = match &external_cfg_storage {
            Some(dir) => Some(dir.0.as_str()),
            None => None,
        };
        let linux_cfg_stage_dir = external_cfg_dir.unwrap_or(folder);

        // 2. Each guest folder and its host folder, the longest guest first.
        let (pairs, mut shown) = with alloc = alloc {
            let mut pairs = Scratch::new();
            pairs.push((self.roots.out, out));
            for laid in self.sources.iter().filter(|laid| laid.guest != self.roots.out) {
                pairs.push((laid.guest, laid.host));
            }
            pairs.push((setting.sdk.guest, sdk));
            if let Some(extra) = setting.sdk_extra {
                pairs.push((extra.guest, extra.host));
            }
            if let Some(lib) = setting.sdk_lib {
                pairs.push((lib.guest, lib.host));
            }
            if let Some(gcc_lib) = setting.sdk_gcc_lib {
                pairs.push((gcc_lib.guest, gcc_lib.host));
            }
            for rpath in setting.sdk_rpaths {
                pairs.push((rpath.guest, rpath.host));
            }
            pairs.push((setting.shelf.guest, shelf));
            pairs.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
            // What a file is checked against and an error shows: every host folder, `tmp` and any
            // split dynamic linker path too.
            let mut shown = Scratch::with_capacity(pairs.len() + 3);
            shown.extend_from_slice(&pairs);
            if let Some(dyn_linker) = setting.sdk_dynamic_linker {
                shown.push(("/sdk-dynamic-linker", dyn_linker));
            }
            shown.push(("/tmp", tmp));
            (pairs, shown)
        };

        // 3. The grant: the shelf's compilers and archiver, the linker when a tool runs what
        // the tree built (D112) or links against a split Linux libc root, each granted tool and
        // what it starts; read the roots; write the tree's folder alone.
        let runs_out_dir = host_tools::runs_out_dir(self.tools.tools);
        let needs_linker = runs_out_dir || setting.sysroot == Sysroot::LinuxHost;
        let linker: &[&str] = if needs_linker { &["bin/ld64.lld", "bin/ld.lld", "bin/lld"] } else { &[] };
        let mut held = with alloc = alloc { Scratch::new() };
        for name in ["bin/clang-23", "bin/clang", "bin/clang++", "bin/llvm-ar"].iter().chain(linker) {
            let path = with alloc = alloc { joined(&[shelf, "/", name]) };
            if Path::new(path.0.as_str()).exists() {
                with alloc = alloc { held.push(path); }
            }
        }
        let ld_lld_path = if setting.sysroot == Sysroot::LinuxHost {
            let shelf_ld = with alloc = alloc { joined(&[shelf, "/bin/ld.lld"]) };
            if Path::new(shelf_ld.0.as_str()).exists() {
                Some(shelf_ld)
            } else {
                let shelf_lld = with alloc = alloc { joined(&[shelf, "/bin/lld"]) };
                let staged_ld = with alloc = alloc { joined(&[linux_cfg_stage_dir, "/ld.lld"]) };
                #[cfg(unix)]
                symlink(shelf_lld.0.as_str(), staged_ld.0.as_str())
                    .map_err(|e| fail(&[staged_ld.0.as_str(), ": could not link ld.lld to shelf lld: ", &e.to_string()]))?;
                #[cfg(not(unix))]
                std::fs::hard_link(shelf_lld.0.as_str(), staged_ld.0.as_str())
                    .map_err(|e| fail(&[staged_ld.0.as_str(), ": could not link ld.lld to shelf lld: ", &e.to_string()]))?;
                with alloc = alloc { held.push(scratch_text(staged_ld.0.as_str())); }
                Some(staged_ld)
            }
        } else {
            None
        };
        let linux_clang_cfg = match setting.sysroot {
            Sysroot::LinuxHost => {
                let rpath_hosts = with alloc = alloc {
                    let mut hosts = Scratch::with_capacity(setting.sdk_rpaths.len());
                    hosts.extend_from_iter(setting.sdk_rpaths.iter().map(|rpath| rpath.host));
                    hosts
                };
                let link = LinuxClangLink {
                    lib_dir: setting.sdk_lib.map(|l| l.host),
                    gcc_lib_dir: setting.sdk_gcc_lib.map(|g| g.host),
                    dynamic_linker: setting.sdk_dynamic_linker,
                    rpaths: rpath_hosts.as_slice(),
                    ld_lld: ld_lld_path.as_ref().map(|path| path.0.as_str()),
                    embed_runtime_paths: runs_out_dir,
                };
                let cfg_path = with alloc = alloc { joined(&[linux_cfg_stage_dir, "/clang.cfg"]) };
                let clang_major = blaze_build_script::toolchain::clang_major(blaze_pins::CLANG_JSON)
                    .map_err(|e| fail(&["invalid clang pin: ", &format!("{e:?}")]))?;
                let cfg_text = format_linux_clang_cfg(sdk, link, &shown, Shelf { dir: shelf, clang_major }, alloc);
                write_tree_file(cfg_path.0.as_str(), cfg_text.as_bytes(), |_| {
                    fail(&[cfg_path.0.as_str(), ": could not write process-tree clang config"])
                })?;
                Some(cfg_path)
            }
            Sysroot::Pinned { sha256 } => {
                let cfg_path = with alloc = alloc { joined(&[linux_cfg_stage_dir, "/clang.cfg"]) };
                let clang_major = blaze_build_script::toolchain::clang_major(blaze_pins::CLANG_JSON)
                    .map_err(|e| fail(&["invalid clang pin: ", &format!("{e:?}")]))?;
                let pin = blaze_build_script::toolchain::cross_sysroot_pin(blaze_pins::CLANG_JSON, setting.target)
                    .map_err(|e| fail(&["invalid cross sysroot pin: ", &format!("{e:?}")]))?;
                let verified = verify_pinned_sysroot(
                    setting.target,
                    sdk,
                    PinnedSysrootSource::EnvVar,
                    sha256,
                    |path| crate::native_setting::probe_pinned_sysroot_sha256(path, pin.marker, alloc),
                )
                .map_err(|err| with alloc = alloc { refused(alloc, &[err.format_message().as_str()]) })?;
                let cfg_text = format_pinned_cross_clang_cfg(&verified, &shown, Shelf { dir: shelf, clang_major }, alloc);
                write_tree_file(cfg_path.0.as_str(), cfg_text.as_bytes(), |_| {
                    fail(&[cfg_path.0.as_str(), ": could not write process-tree pinned cross clang config"])
                })?;
                Some(cfg_path)
            }
            Sysroot::MacosSdk => None,
        };
        if let Some(ext_dir) = external_cfg_dir {
            with alloc = alloc { shown.push(("/cfg", ext_dir)); }
        }
        for tool in self.tools.tools {
            for program in tool.programs_in(shelf, alloc) {
                if Path::new(program.as_str()).exists() {
                    with alloc = alloc { held.push(guard(CapString::from_str(program.as_str()), alloc)); }
                }
            }
        }
        let exec = with alloc = alloc {
            let mut exec = Scratch::with_capacity(held.len());
            exec.extend_from_iter(held.iter().map(|program| program.0.as_str()));
            exec
        };
        let read_roots = with alloc = alloc { self.read_roots() };
        let out_only = [out];
        let exec_under: &[&str] = if runs_out_dir { &out_only } else { &[] };

        // 4. The roots: each read folder a tree root by its digest, any external whitespace-free
        // `clang.cfg` directory read-only, and the tree's folder the output root (`out` and `tmp`).
        let (root_list, mounts, output) = with alloc = alloc {
            build_tree_mounts(read_roots.as_slice(), external_cfg_dir, folder, key)?
        };
        let folder_dir = subdir_for_abs(setting.fs_root, folder)
            .map_err(|e| fail(&["the tree's folder: ", crate::record::home_why_str(&e.why)]))?;
        let files = OutDir { alloc, root: output, folder, dir: folder_dir, package_root: None };

        // 5. The world, its clock and the hermetic capability: one deadline for every step.
        let world = setting.fs_root.world();
        let spawner = world.need_host().and_then(|host| host.spawner()).map_err(|missing| fail(&["the tree's world has no ", missing.capability]))?;
        let clock = world.need_clock().map_err(|missing| fail(&["the tree's world has no ", missing.capability]))?;
        let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock: world.need_clock().map_err(|missing| fail(&["the tree's world has no ", missing.capability]))? });
        let cx = world.cx(TREE_DEADLINE.saturating_add(Duration::from_secs(60)), bstd::mem::TASK_FRAME).map_err(|e| fail(&["the tree's world stopped: ", &e.to_string()]))?;
        let ends = clock.now().since_start().saturating_add(TREE_DEADLINE);
        let path = host_tools::path_folders(self.tools.tools, alloc);
        let path_value = with alloc = alloc {
            let mut path_value = guard(CapString::new(), alloc);
            for folder in path.iter() {
                if !path_value.0.is_empty() {
                    path_value.0.push(':');
                }
                path_value.0.push_str(folder);
            }
            path_value
        };
        let tool_env = host_tools::tool_env(self.tools.tools, shelf, alloc);

        for step in job.steps.iter() {
            let request = step.request;
            let mut argv = step.argv();
            let Some(first) = argv.next() else { return Err(fail(&["a process-tree request with no program"])) };
            // The program: a granted tool by its name, or (a tool that runs what the tree
            // built) a program under OUT_DIR by its guest path.
            let (program, digest) = match first.contains('/') {
                true => {
                    let relative = first.strip_prefix(self.roots.out).and_then(|rest| rest.strip_prefix('/'));
                    let Some(relative) = relative.filter(|path| runs_out_dir && !path.contains('\\')
                        && path.split('/').all(|part| !part.is_empty() && part != "." && part != "..")) else {
                        return Err(fail(&["`", first, "` is under no folder a process tree may start a program from"]));
                    };
                    let host = with alloc = alloc { joined(&[out, "/", relative]) };
                    let real = std::fs::canonicalize(host.0.as_str()).map_err(|e| fail(&[first, ": ", &e.to_string()]))?;
                    if !real.starts_with(Path::new(out)) || !real.is_file() {
                        return Err(fail(&["the tree program is not a file under OUT_DIR: ", first]));
                    }
                    (host, key.0)
                }
                false => {
                    let Some(tool) = self.tools.tools.iter().find(|tool| tool.name == first) else {
                        return Err(fail(&["`", first, "` is not a host tool the table grants this package (tools/pins/clang.json `host_tools`)"]));
                    };
                    let Some(keyed) = self.tools.keys.iter().find(|keyed| keyed.name == tool.name) else {
                        return Err(fail(&["the host tool `", first, "` has no digest"]));
                    };
                    let path = tool.program_in(shelf, alloc);
                    (with alloc = alloc { scratch_text(path.as_str()) }, keyed.digest)
                }
            };
            let held_args = with alloc = alloc {
                let mut held_args = Scratch::new();
                for arg in argv {
                    held_args.push(to_host(arg, &pairs));
                }
                held_args
            };
            let args = with alloc = alloc {
                let mut args = Scratch::with_capacity(held_args.len());
                args.extend_from_iter(held_args.iter().map(|arg| arg.0.as_str()));
                args
            };
            let cwd = with alloc = alloc { to_host(step.tree.cwd, &pairs) };

            // The environment: the recorded one at host folders, then the run's own.
            let vars = with alloc = alloc {
                let mut vars = guard(StepVars::new(), alloc);
                for (name, value) in step.tree.env() {
                    if matches!(name, "MAKEFLAGS" | "MFLAGS" | "CARGO_MAKEFLAGS") && value.contains("jobserver") {
                        return Err(fail(&["the process tree's `", name, "` names a jobserver, which a tree run alone cannot be given"]));
                    }
                    let mut value = to_host(value, &pairs);
                    if matches!(name, "CC" | "CXX" | "AR") {
                        let (word, rest) = value.0.as_str().split_once(' ').unwrap_or((value.0.as_str(), ""));
                        if let Some(member) = shelf_program(word) {
                            let space = if rest.is_empty() { "" } else { " " };
                            value = joined(&[shelf, "/", member, space, rest]);
                        }
                    }
                    vars.0.push((scratch_text(name), value));
                }
                let set = |vars: &StepVars<'a>, name: &str| vars.iter().any(|(set, _)| set.0.as_str() == name);
                if !set(&vars.0, "AR") {
                    vars.0.push((scratch_text("AR"), joined(&[shelf, "/bin/llvm-ar"])));
                }
                if !set(&vars.0, "RANLIB") {
                    vars.0.push((scratch_text("RANLIB"), joined(&[shelf, "/bin/llvm-ar s"])));
                }
                // Linux keeps compiler and linker flags in the staged config. macOS injects
                // prefix-map flags directly into the compiler environment.
                if let Some(cfg_path) = &linux_clang_cfg {
                    inject_linux_clang_override(&mut vars.0, cfg_path.0.as_str());
                } else {
                    inject_prefix_map_flags(&mut vars.0, &shown);
                }
                for (name, value) in tool_env.iter() {
                    vars.0.push((scratch_text(name.as_str()), scratch_text(value.as_str())));
                }
                if setting.sysroot == Sysroot::MacosSdk {
                    vars.0.push((scratch_text("MACOSX_DEPLOYMENT_TARGET"), scratch_text(blaze_build_script::toolchain::MACOS_MIN)));
                    vars.0.push((scratch_text("SDKROOT"), scratch_text(sdk)));
                }
                vars.0.push((scratch_text("PATH"), scratch_text(path_value.0.as_str())));
                vars.0.push((scratch_text("TMPDIR"), scratch_text(tmp)));
                for (name, value) in FIXED_ENV {
                    vars.0.push((scratch_text(name), scratch_text(value)));
                }
                // Sorted by name, a later value of one name the one kept.
                vars.0.sort_by(|(left, _), (right, _)| left.0.as_str().cmp(right.0.as_str()));
                vars
            };
            let env = with alloc = alloc {
                let mut env: Scratch<'_, (&str, &str)> = Scratch::with_capacity(vars.0.len());
                for (name, value) in vars.0.iter() {
                    let (name, value) = (name.0.as_str(), value.0.as_str());
                    match env.last_mut() {
                        Some(last) if last.0 == name => *last = (name, value),
                        Some(_) | None => env.push((name, value)),
                    }
                }
                env
            };

            let roots = Roots::new(&root_list).map_err(|e| fail(&["the roots of a process tree were refused: ", &format!("{e:?}")]))?;
            let now = clock.now().since_start();
            let left = ends.saturating_sub(now);
            if left.is_zero() {
                return Ok(TreeRan::Failed { request, exit: TreeExit::Deadline, last_lines: GuardedString::new_in(alloc) });
            }
            let program = program.0.as_str();
            let name = program.rsplit('/').next().unwrap_or(program);
            let spec = HermeticSpec::new(HermeticOpts {
                program: Program::Stored { name, digest: Digest(digest), path: program },
                args: &args,
                env: &env,
                roots,
                mounts: &mounts,
                cwd: cwd.0.as_str(),
                helpers: &exec,
                helper_folders: exec_under,
                channels: &[],
                clock: ClockSpec::Fixed { unix_secs: 0 },
                seed: 0,
                budget: NATIVE_BUDGET.of(left),
                deadline: Deadline::after(now, left),
                streams: HermeticStreams { stdout: Capture::Keep { most: TREE_STREAM }, stderr: Capture::Keep { most: TREE_STREAM } },
                level: Level::Inputs,
                report: ReportSpec::WholeRoots,
            })
            .map_err(|error| refused(alloc, &["the process tree's spec was refused: ", &format!("{:?} ({:?})", error.fault, error.rule)]))?;
            let ran = match hermetic.run(&cx, &spec, &files, alloc) {
                Ok(ran) => guard(ran, alloc),
                Err(error) => {
                    return match error.fault {
                        Fault::Stopped(Stop::Deadline) => Ok(TreeRan::Failed { request, exit: TreeExit::Deadline, last_lines: GuardedString::new_in(alloc) }),
                        Fault::Stopped(Stop::Budget(_) | Stop::Stream { .. }) => Ok(TreeRan::Failed { request, exit: TreeExit::Over, last_lines: GuardedString::new_in(alloc) }),
                        fault => Err(refused(alloc, &["the process tree was refused: ", &format!("{fault:?} ({:?})", error.rule)])),
                    };
                }
            };
            let exit = match ran.0.exit {
                Exit::Exited(0) => continue,
                Exit::Exited(code) => TreeExit::Code(code),
                Exit::Signaled(signal) => TreeExit::Signal(signal),
            };
            let lines = with alloc = alloc { c_tasks_tree::last_lines(&ran.0.stderr, TREE_LINES) };
            let last_lines = with alloc = alloc { to_guest(lines.as_str(), &shown) };
            return Ok(TreeRan::Failed { request, exit, last_lines: GuardedString::from_str_in(last_lines.0.as_str(), alloc) });
        }

        // 6. What the tree made or changed under `out`: a file equal to its laid bytes is the
        // state's, not the tree's; one holding a host folder is left out when it is a log or a
        // depfile (rule 25, c_tasks_tree.rs `left_out_holding_a_host_folder`), and any other,
        // or one the link asks for, is refused naming the file and the folder it holds.
        let out_dir_cap = subdir_for_abs(setting.fs_root, out)
            .map_err(|e| fail(&["the tree's OUT_DIR: ", crate::record::home_why_str(&e.why)]))?;
        let listed = list_files(&out_dir_cap, out, false, alloc, |_| true)
            .map_err(|e| fail(&["the tree's OUT_DIR could not be listed: ", &e.to_string()]))?;
        let demand = self.demand;
        let demanded = |name: &str| demand.iter().any(|asked| *asked == name);
        let mut kept = GuardedVec::with_capacity_in(listed.len().min(c_tasks_tree::MOST_TREE_FILES), alloc);
        let mut left_out = 0u32;
        for entry in listed {
            let name = entry.name.as_str();
            if entry.kind != bstd::fs::EntryKind::File {
                if demanded(name) {
                    return Err(fail(&["the process tree left `", name, "`, which the link asks for, as no plain file"]));
                }
                left_out += 1;
                continue;
            }
            let (file, meta) = crate::include_reads::open_artifact(&Path::new(out).join(name))
                .map_err(|e| fail(&[name, ": ", &e.to_string()]))?;
            if meta.len() > FileLimits::DEFAULT.bytes {
                return Err(fail(&["process-tree file exceeds in-memory inspection limit: ", name]));
            }
            let bytes = crate::include_reads::read_bytes(file, &meta)
                .map_err(|e| fail(&[name, ": ", &e.to_string()]))?;
            let same = laid.binary_search_by(|(laid_name, _)| (*laid_name).cmp(name)).ok()
                .and_then(|at| laid.get(at)).and_then(|entry| entry.1) == Some(bytes.as_slice());
            if same {
                continue;
            }
            let host = shown.iter().map(|(_, host)| *host).find(|host| holds(&bytes, host.as_bytes())).or_else(|| holds(&bytes, folder.as_bytes()).then_some(folder));
            if let Some(host) = host {
                if demanded(name) {
                    return Err(fail(&["the process tree's `", name, "`, which the link asks for, holds a folder of this machine (rule 25: equal inputs, equal bytes)"]));
                }
                // Only a log or a depfile is let go; any other is said, by name (rule 3).
                if !c_tasks_tree::left_out_holding_a_host_folder(name) {
                    return Ok(TreeRan::HostPath { file: GuardedString::from_str_in(name, alloc), host: GuardedString::from_str_in(host, alloc) });
                }
                left_out += 1;
                continue;
            }
            if kept.len() == c_tasks_tree::MOST_TREE_FILES {
                return Err(fail(&["too many process-tree output files at ", name]));
            }
            kept.push(entry);
        }
        let mut holder = Outputs::new_in(self.roots.out, alloc);
        store_out_dir(setting.fs_root, out, setting.area, &kept, &mut holder, FileLimits { bytes: u64::MAX, files: c_tasks_tree::MOST_TREE_FILES }, alloc)
            .map_err(|e| fail(&["the tree's files could not be stored: ", &e.to_string()]))?;
        std::fs::remove_dir_all(folder).map_err(|e| fail(&[folder, ": ", &e.to_string()]))?;
        Ok(TreeRan::Made { files: holder.stored, left_out })
    }
}

/// Compiler flag environment variables that a process tree (`configure`, `make`, `cmake`) may
/// pass to `clang`/`clang++` when compiling C, C++, preprocessed, or assembly translation units.
/// Every variable receives `-ffile-prefix-map=<host>=<guest>` whether or not the script already
/// set it so no host work directory leaks into debug information (rule 25, rule 54).
const PREFIX_MAP_FLAG_VARS: [&str; 4] = ["CFLAGS", "CXXFLAGS", "CPPFLAGS", "ASFLAGS"];

/// Injects `-ffile-prefix-map=<host>=<guest>` (for every `(guest, host)` pair in `shown`) and
/// `-Wno-unused-command-line-argument` into every variable in [`PREFIX_MAP_FLAG_VARS`], appending
/// to an existing entry or inserting a new one when unset.
fn inject_prefix_map_flags<'a>(
    vars: &mut StepVars<'a>,
    shown: &[(&str, &str)],
) using alloc: Alloc<'a> {
    let mut maps = guard(CapString::new(), alloc);
    for (guest, host) in shown.iter() {
        maps.0.push_str(" -ffile-prefix-map=");
        maps.0.push_str(host);
        maps.0.push('=');
        maps.0.push_str(guest);
    }
    maps.0.push_str(" -Wno-unused-command-line-argument");
    let trimmed = maps.0.as_str().trim_start();
    for flags in PREFIX_MAP_FLAG_VARS {
        match vars.iter_mut().rev().find(|(name, _)| name.0.as_str() == flags) {
            Some((_, value)) => {
                if value.0.is_empty() {
                    value.0.push_str(trimmed);
                } else {
                    value.0.push_str(maps.0.as_str());
                }
            }
            None => vars.push((scratch_text(flags), scratch_text(trimmed))),
        }
    }
}

/// Injects `CCC_OVERRIDE_OPTIONS` for a Linux process-tree step so every `clang`/`clang++`
/// invocation loads `cfg_path` before its own command-line flags and rewrites any per-invocation
/// `-isysroot` option to `--sysroot` (Rule 30: delegates to [`linux_clang_override_options`]).
fn inject_linux_clang_override<'a>(
    vars: &mut StepVars<'a>,
    cfg_path: &str,
) using alloc: Alloc<'a> {
    let options = linux_clang_override_options(cfg_path, alloc);
    let mut override_val = scratch_text(options.as_str());
    match vars.iter().rposition(|(name, _)| name.0.as_str() == "CCC_OVERRIDE_OPTIONS") {
        Some(at) => {
            if let Some((_, existing)) = vars.get_mut(at) {
                let rest = existing.0.as_str().strip_prefix('#').unwrap_or(existing.0.as_str()).trim();
                if !rest.is_empty() {
                    override_val.0.push(' ');
                    override_val.0.push_str(rest);
                }
                *existing = override_val;
            }
        }
        None => vars.push((scratch_text("CCC_OVERRIDE_OPTIONS"), override_val)),
    }
}

#[cfg(test)]
mod tree_spelling_tests {
    use crate::TestValue as _;
    use super::{
        CTasksSetting, ContentId, Digest, Duration, GuestRoots, Laid, LinuxClangLink, Mount,
        PREFIX_MAP_FLAG_VARS, Root, RootId, RootKind, Roots, Shelf, ShelfTree, Sysroot, TREE_RUNNER, TreeTools,
        Scratch, StepVars, build_tree_mounts, format_linux_clang_cfg, guard, holds, inject_linux_clang_override, inject_prefix_map_flags,
        scratch_text, shelf_program, to_guest, to_host,
    };

    fn lookup<'a>(vars: &'a StepVars<'_>, name: &str) -> Option<&'a str> {
        vars.iter().rev().find(|(k, _)| k.0.as_str() == name).map(|(_, v)| v.0.as_str())
    }

    #[test]
    fn newly_discovered_headers_and_negative_searches_bind_the_recompile() {
        use blaze_build_script::c_tasks::{FactError, Today};

        struct Phase { header: u8, names: u8 }
        impl Today for Phase {
            fn file(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
                Ok(Some([if path == "/pkg/new.h" { self.header } else { 0 }; 32]))
            }
            fn listing(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
                Ok(Some([if path == "/deps/lib" { self.names } else { 0 }; 32]))
            }
        }
        let roots = GuestRoots { package: "/pkg", out: "/out", builds: "/builds", deps: "/deps", sysroot: "/sdk" };
        let snapshot = |header, names, paths: &[u8]| {
            super::compile_inputs(&roots, &["/deps/lib/include"], paths, &Phase { header, names }).required("compile inputs")
        };
        let reads = b"/pkg/src.c\0/pkg/new.h\0";
        let before = snapshot(1, 1, reads);
        assert_eq!(before, snapshot(1, 1, reads));
        assert_ne!(before, snapshot(2, 1, reads));
        assert_ne!(before, snapshot(1, 2, reads));
        let source_only = b"/pkg/src.c\0";
        assert_ne!(before, snapshot(1, 1, source_only));
        assert_ne!(snapshot(1, 1, source_only), snapshot(1, 2, source_only));
    }

    /// A guest folder is made its host folder where a word or a flag's letters begin with it,
    /// never inside a word or a longer name; shown again, the host folders are their guests.
    #[test]
    fn guest_folders_are_made_host_folders_at_word_starts_only() {
        let alloc = blaze_own::testing::heap().alloc();
        let pairs = [("/package", "/h/pkg"), ("/out", "/h/t/out")];
        with alloc = alloc {
            let host = to_host("--prefix=/out -I/package/include /outer a/out /out/lib:/package CC=/out/x", &pairs);
            assert_eq!(host.0.as_str(), "--prefix=/h/t/out -I/h/pkg/include /outer a/out /h/t/out/lib:/h/pkg CC=/h/t/out/x");
            assert_eq!(to_host("/out", &pairs).0.as_str(), "/h/t/out", "a whole word");
            assert_eq!(to_host("x-/out", &pairs).0.as_str(), "x-/out", "CONTROL: a flag starts with '-'");
        }
        let shown = with alloc = alloc { to_guest("error: /h/t/out/src/a.c:1: no /h/pkg/b.h", &pairs) };
        assert_eq!(shown.0.as_str(), "error: /out/src/a.c:1: no /package/b.h");
    }

    #[test]
    fn a_toolchain_word_is_the_shelf_member_of_its_name() {
        assert_eq!(shelf_program("/usr/bin/cc"), Some("bin/clang"));
        assert_eq!(shelf_program("g++"), Some("bin/clang++"));
        assert_eq!(shelf_program("ar"), Some("bin/llvm-ar"));
        assert_eq!(shelf_program("ccache"), None);
    }

    #[test]
    fn tree_runner_version_covers_unfiltered_output_walks() {
        assert_eq!(TREE_RUNNER, "native_c_tasks ShelfTree 3");
    }

    #[test]
    fn prefix_map_flags_are_injected_into_cxxflags_and_siblings_when_unset_and_set() {
        let alloc = blaze_own::testing::heap().alloc();
        let shown = [("/out", "/h/work/abc-123-0/out"), ("/package", "/h/pkg")];
        let expected_maps = "-ffile-prefix-map=/h/work/abc-123-0/out=/out -ffile-prefix-map=/h/pkg=/package -Wno-unused-command-line-argument";

        // 1. All flag vars initially unset: CFLAGS, CXXFLAGS, CPPFLAGS, ASFLAGS all get the prefix maps.
        let unset = with alloc = alloc {
            let mut vars = guard(StepVars::new(), alloc);
            inject_prefix_map_flags(&mut vars.0, &shown);
            vars
        };
        for var in PREFIX_MAP_FLAG_VARS {
            let found = unset.0.iter().find(|(k, _)| k.0.as_str() == var).map(|(_, v)| v.0.as_str());
            assert_eq!(found, Some(expected_maps), "{var} must receive prefix-map flags when initially unset");
        }

        // 2. CXXFLAGS already set (plus empty CPPFLAGS): preserves existing flags, appends maps,
        //    and still inserts unset siblings cleanly.
        let preset = with alloc = alloc {
            let mut vars = guard(StepVars::new(), alloc);
            vars.0.push((scratch_text("CXXFLAGS"), scratch_text("-O2 -std=c++17")));
            vars.0.push((scratch_text("CPPFLAGS"), scratch_text("")));
            inject_prefix_map_flags(&mut vars.0, &shown);
            vars
        };
        let lookup = |name: &str| preset.0.iter().rev().find(|(k, _)| k.0.as_str() == name).map(|(_, v)| v.0.as_str());
        assert_eq!(
            lookup("CXXFLAGS"),
            Some("-O2 -std=c++17 -ffile-prefix-map=/h/work/abc-123-0/out=/out -ffile-prefix-map=/h/pkg=/package -Wno-unused-command-line-argument"),
            "existing CXXFLAGS must be preserved with prefix-map appended"
        );
        assert_eq!(lookup("CPPFLAGS"), Some(expected_maps), "empty CPPFLAGS gets prefix-map without leading space");
        assert_eq!(lookup("CFLAGS"), Some(expected_maps), "unset CFLAGS receives prefix-map");
        assert_eq!(lookup("ASFLAGS"), Some(expected_maps), "unset ASFLAGS receives prefix-map");
    }

    #[test]
    fn linux_process_tree_uses_clang_cfg_and_keeps_configure_outputs_free_of_host_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let shelf = "/h/shelf";
        let folder = "/h/work/trees/abc";
        let shown = [
            ("/out", "/h/work/trees/abc/out"),
            ("/sdk", "/nix/store/abc-glibc-dev"),
            ("/sdk-lib", "/nix/store/def-glibc/lib"),
            ("/sdk-rpath", "/nix/store/extra-lib/lib"),
            ("/toolchain/clang", shelf),
            ("/tmp", "/h/work/trees/abc/tmp"),
        ];
        let extra_rpaths = ["/nix/store/extra-lib/lib"];
        let nix_link = LinuxClangLink {
            lib_dir: Some("/nix/store/def-glibc/lib"),
            gcc_lib_dir: None,
            dynamic_linker: Some("/nix/store/def-glibc/lib/ld-linux-aarch64.so.1"),
            rpaths: &extra_rpaths,
            ld_lld: Some("/h/work/trees/abc/ld.lld"),
            embed_runtime_paths: true,
        };

        // 1. NixOS clang.cfg includes resource-dir, --sysroot, prefix maps, and Nix link flags.
        let cfg_text = format_linux_clang_cfg("/nix/store/abc-glibc-dev", nix_link, &shown, Shelf { dir: shelf, clang_major: "23" }, alloc);
        assert_eq!(
            cfg_text.as_str(),
            concat!(
                "-resource-dir\n",
                "\"/h/shelf/lib/clang/23\"\n",
                "\"--sysroot=/nix/store/abc-glibc-dev\"\n",
                "\"-ffile-prefix-map=/h/work/trees/abc/out=/out\"\n",
                "\"-ffile-prefix-map=/nix/store/abc-glibc-dev=/sdk\"\n",
                "\"-ffile-prefix-map=/nix/store/def-glibc/lib=/sdk-lib\"\n",
                "\"-ffile-prefix-map=/nix/store/extra-lib/lib=/sdk-rpath\"\n",
                "\"-ffile-prefix-map=/h/shelf=/toolchain/clang\"\n",
                "\"-ffile-prefix-map=/h/work/trees/abc/tmp=/tmp\"\n",
                "\"-B/nix/store/def-glibc/lib\"\n",
                "\"-L/nix/store/def-glibc/lib\"\n",
                "\"-Wl,-rpath,/nix/store/def-glibc/lib\"\n",
                "\"-Wl,-rpath,/nix/store/extra-lib/lib\"\n",
                "\"-Wl,--dynamic-linker=/nix/store/def-glibc/lib/ld-linux-aarch64.so.1\"\n",
                "-rtlib=compiler-rt\n",
                "--unwindlib=none\n",
                "\"-fuse-ld=/h/work/trees/abc/ld.lld\"\n",
                "-Wno-unused-command-line-argument\n",
            )
        );

        // 2. Standard FHS `/usr` without split `sdk_lib` emits `--sysroot=/` and no Nix link flags.
        let cfg_fhs = format_linux_clang_cfg("/usr", LinuxClangLink::default(), &[("/out", "/h/out")], Shelf { dir: shelf, clang_major: "23" }, alloc);
        assert!(cfg_fhs.as_str().contains("\"--sysroot=/\"\n"));
        assert!(!cfg_fhs.as_str().contains("-Wl,--dynamic-linker="));
        assert!(!cfg_fhs.as_str().contains("-fuse-ld="));

        // 3. Mixed C (`CFLAGS` without custom sysroot) + C++ (`CXXFLAGS="--sysroot=/custom"`) +
        //    `-isysroot`: `inject_linux_clang_override` keeps the default `clang.cfg` (so C
        //    invocations still receive the Nix sysroot) and adds per-invocation `-isysroot`
        //    rewrites so C++ custom sysroot overrides apply strictly per invocation, while
        //    leaving `CFLAGS`/`CXXFLAGS`/`CPPFLAGS`/`LDFLAGS` completely free of host paths.
        let cfg_path = "/h/work/trees/abc/clang.cfg";

        let mixed_vars = with alloc = alloc {
            let mut vars = guard(StepVars::new(), alloc);
            vars.0.push((scratch_text("CFLAGS"), scratch_text("-O2 -Wl,--sysroot=/linker-only")));
            vars.0.push((scratch_text("CXXFLAGS"), scratch_text("--sysroot=/custom")));
            vars.0.push((scratch_text("LDFLAGS"), scratch_text("-Wl,--as-needed")));
            inject_linux_clang_override(&mut vars.0, cfg_path);
            vars
        };
        assert_eq!(
            lookup(&mixed_vars.0, "CCC_OVERRIDE_OPTIONS"),
            Some("#^--config=/h/work/trees/abc/clang.cfg s/^-isysroot$/--sysroot/ s/^-isysroot(.+)/--sysroot=\\1/")
        );
        assert_eq!(lookup(&mixed_vars.0, "CFLAGS"), Some("-O2 -Wl,--sysroot=/linker-only"));
        assert_eq!(lookup(&mixed_vars.0, "CXXFLAGS"), Some("--sysroot=/custom"));
        assert_eq!(lookup(&mixed_vars.0, "LDFLAGS"), Some("-Wl,--as-needed"));

        // Simulated `configure` output (`Makefile` / `config.status`) recording effective `CFLAGS`
        // and `LDFLAGS` must pass step 6's host-path check with zero `TreeRan::HostPath` matches.
        let generated_makefile = crate::guarded::format_scratch(
            alloc,
            format_args!(
                "CFLAGS = {}\nCXXFLAGS = {}\nCPPFLAGS = {}\nASFLAGS = {}\nLDFLAGS = {}\n",
                lookup(&mixed_vars.0, "CFLAGS").unwrap_or(""),
                lookup(&mixed_vars.0, "CXXFLAGS").unwrap_or(""),
                lookup(&mixed_vars.0, "CPPFLAGS").unwrap_or(""),
                lookup(&mixed_vars.0, "ASFLAGS").unwrap_or(""),
                lookup(&mixed_vars.0, "LDFLAGS").unwrap_or(""),
            ),
        );
        let leaked_host = shown
            .iter()
            .map(|(_, host)| *host)
            .find(|host| holds(generated_makefile.0.as_bytes(), host.as_bytes()))
            .or_else(|| holds(generated_makefile.0.as_bytes(), folder.as_bytes()).then_some(folder));
        assert_eq!(leaked_host, None, "generated Makefile must not contain any host folder: {}", generated_makefile.0.as_str());

        // Existing `CCC_OVERRIDE_OPTIONS` is preserved after our per-invocation config/rewrites.
        let preset_override = with alloc = alloc {
            let mut vars = guard(StepVars::new(), alloc);
            vars.0.push((scratch_text("CCC_OVERRIDE_OPTIONS"), scratch_text("#+-O1")));
            inject_linux_clang_override(&mut vars.0, cfg_path);
            vars
        };
        assert_eq!(
            lookup(&preset_override.0, "CCC_OVERRIDE_OPTIONS"),
            Some("#^--config=/h/work/trees/abc/clang.cfg s/^-isysroot$/--sysroot/ s/^-isysroot(.+)/--sysroot=\\1/ +-O1")
        );
    }

    #[test]
    fn read_roots_deduplicates_duplicate_sdk_rpaths_for_mounts() {
        let alloc = blaze_own::testing::heap().alloc();
        let sdk = Laid { name: "sdk", guest: "/sdk", host: "/nix/store/a-glibc-dev", digest: [1; 32] };
        let sdk_extra = Laid { name: "sdk-headers", guest: "/sdk-headers", host: "/nix/store/b-linux-headers", digest: [2; 32] };
        let sdk_lib = Laid { name: "sdk-lib", guest: "/sdk-lib", host: "/nix/store/c-glibc/lib", digest: [3; 32] };
        let sdk_gcc_lib = Laid { name: "sdk-gcc", guest: "/sdk-gcc", host: "/usr/lib/gcc/aarch64-linux-gnu/13", digest: [10; 32] };
        let extra_unique = Laid { name: "sdk-rpath", guest: "/sdk-rpath", host: "/nix/store/d-extra/lib", digest: [4; 32] };
        let shelf = Laid { name: "shelf", guest: "/toolchain/clang", host: "/h/shelf", digest: [5; 32] };
        let pkg = Laid { name: "pkg", guest: "/package", host: "/h/pkg", digest: [6; 32] };
        // `sdk_rpaths` deliberately duplicates `sdk`, `sdk_extra`, `sdk_lib`, and `extra_unique`.
        let rpaths = [
            Laid { name: "sdk-rpath", guest: "/sdk-rpath", host: sdk.host, digest: [7; 32] },
            Laid { name: "sdk-rpath", guest: "/sdk-rpath", host: sdk_extra.host, digest: [8; 32] },
            Laid { name: "sdk-rpath", guest: "/sdk-rpath", host: sdk_lib.host, digest: [9; 32] },
            extra_unique,
            extra_unique,
        ];
        let nix_extra_reads = [
            "/nix/store/b-linux-headers/include",
            "/nix/store/c-glibc/lib",
            "/nix/store/d-extra/lib",
        ];
        let sim_io = bstd::io::Io::sim(1);
        let sim_root = sim_io.need_fs().required("sim fs").root();
        let setting = CTasksSetting {
            clang: "/h/shelf/bin/clang-23",
            shelf,
            sdk,
            sdk_extra: Some(sdk_extra),
            sdk_lib: Some(sdk_lib),
            sdk_gcc_lib: Some(sdk_gcc_lib),
            sdk_dynamic_linker: Some("/nix/store/c-glibc/lib/ld-linux-aarch64.so.1"),
            sdk_rpaths: &rpaths,
            sdk_extra_reads: &nix_extra_reads,
            sysroot: Sysroot::LinuxHost,
            target: "aarch64-unknown-linux-gnu",
            work: "/h/work",
            area: "/h/area",
            deadline: Duration::from_secs(60),
            workers: 1,
            heap: blaze_own::testing::heap(),
            fs_root: &sim_root,
        };
        let sources = [pkg];
        let tools = TreeTools { tools: &[], keys: &[], os_build: "linux" };
        let tree = ShelfTree {
            setting: &setting,
            sources: &sources,
            roots: GuestRoots { package: "/package", out: "/out", deps: "/deps", builds: "/builds", sysroot: "/sdk" },
            tools: &tools,
            demand: &[],
        };
        let read_roots = with alloc = alloc { tree.read_roots() };
        let hosts: std::vec::Vec<&str> = read_roots.iter().map(|(h, _)| h.0.as_str()).collect();
        assert_eq!(
            hosts,
            std::vec![
                pkg.host,
                "/nix/store/a-glibc-dev/include",
                "/nix/store/b-linux-headers/include",
                sdk_gcc_lib.host,
                sdk.host,
                sdk_extra.host,
                sdk_lib.host,
                extra_unique.host,
                shelf.host,
            ],
            "duplicate SDK/rpath roots must be deduplicated cleanly while preserving sdk_gcc_lib and Nix sdk_lib via sdk_extra_reads"
        );

        // Verify `blaze_roots::Mounts::new` accepts the exact roots/mounts built from `read_roots`,
        // including an external whitespace-free `clang.cfg` directory (Codex #4730283384).
        let (root_list, mounts, _output) = with alloc = alloc {
            build_tree_mounts(
                read_roots.as_slice(),
                Some("/run/user/1000/blaze-tree-cfg-123"),
                "/h/work with spaces/trees/k",
                ContentId([0xaa; 32]),
            )
            .required("build_tree_mounts")
        };
        assert!(
            mounts.iter().any(|m| m.spelling == b"/run/user/1000/blaze-tree-cfg-123"),
            "external_cfg_dir must be mounted as a read-only root"
        );
        let roots = Roots::new(&root_list).required("valid roots");
        assert!(
            blaze_roots::Mounts::new(&mounts, Some(b"/h/work with spaces/trees/k"), &roots).is_ok(),
            "deduplicated read_roots + external_cfg_dir must pass Mounts::new"
        );
    }

    #[test]
    fn read_roots_on_fhs_linux_grants_only_hashed_library_files_not_whole_multiarch_dir() {
        let alloc = blaze_own::testing::heap().alloc();
        let sdk = Laid { name: "sdk", guest: "/sdk", host: "/usr", digest: [1; 32] };
        let sdk_lib = Laid { name: "sdk-lib", guest: "/sdk-lib", host: "/usr/lib/aarch64-linux-gnu", digest: [2; 32] };
        let sdk_gcc_lib = Laid { name: "sdk-gcc", guest: "/sdk-gcc", host: "/usr/lib/gcc/aarch64-linux-gnu/14", digest: [3; 32] };
        let shelf = Laid { name: "shelf", guest: "/toolchain/clang", host: "/h/shelf", digest: [4; 32] };
        let pkg = Laid { name: "pkg", guest: "/package", host: "/h/pkg", digest: [5; 32] };
        let fhs_hashed_files = [
            "/usr/lib/aarch64-linux-gnu/crt1.o",
            "/usr/lib/aarch64-linux-gnu/libc.so.6",
            "/usr/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1",
            "/usr/lib/gcc/aarch64-linux-gnu/14",
        ];
        let sim_io = bstd::io::Io::sim(2);
        let sim_root = sim_io.need_fs().required("sim fs").root();
        let setting = CTasksSetting {
            clang: "/h/shelf/bin/clang-23",
            shelf,
            sdk,
            sdk_extra: None,
            sdk_lib: Some(sdk_lib),
            sdk_gcc_lib: Some(sdk_gcc_lib),
            sdk_dynamic_linker: Some("/usr/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1"),
            sdk_rpaths: &[],
            sdk_extra_reads: &fhs_hashed_files,
            sysroot: Sysroot::LinuxHost,
            target: "aarch64-unknown-linux-gnu",
            work: "/h/work",
            area: "/h/area",
            deadline: Duration::from_secs(60),
            workers: 1,
            heap: blaze_own::testing::heap(),
            fs_root: &sim_root,
        };
        let sources = [pkg];
        let tools = TreeTools { tools: &[], keys: &[], os_build: "linux" };
        let tree = ShelfTree {
            setting: &setting,
            sources: &sources,
            roots: GuestRoots { package: "/package", out: "/out", deps: "/deps", builds: "/builds", sysroot: "/sdk" },
            tools: &tools,
            demand: &[],
        };
        let read_roots = with alloc = alloc { tree.read_roots() };
        let hosts: std::vec::Vec<&str> = read_roots.iter().map(|(h, _)| h.0.as_str()).collect();
        assert!(hosts.contains(&"/usr/include"), "FHS must grant /usr/include: {hosts:?}");
        assert!(hosts.contains(&"/usr/lib/aarch64-linux-gnu/crt1.o"), "FHS must grant hashed crt1.o: {hosts:?}");
        assert!(hosts.contains(&"/usr/lib/aarch64-linux-gnu/libc.so.6"), "FHS must grant hashed libc.so.6: {hosts:?}");
        assert!(hosts.contains(&"/usr/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1"), "FHS must grant hashed loader: {hosts:?}");
        assert!(hosts.contains(&"/usr/lib/gcc/aarch64-linux-gnu/14"), "FHS must grant hashed GCC runtime dir: {hosts:?}");
        assert!(!hosts.contains(&"/usr"), "FHS must NEVER grant whole /usr: {hosts:?}");
        assert!(
            !hosts.contains(&"/usr/lib/aarch64-linux-gnu"),
            "FHS must NEVER grant whole /usr/lib/aarch64-linux-gnu directory: {hosts:?}"
        );
        // Unlisted sibling library `/usr/lib/aarch64-linux-gnu/libz.so` is NOT covered by any root.
        let libz = "/usr/lib/aarch64-linux-gnu/libz.so";
        assert!(
            !hosts.iter().any(|h| *h == libz || libz.strip_prefix(h).is_some_and(|rest| rest.starts_with('/'))),
            "unlisted sibling {libz} must NOT be granted by any read_root: {hosts:?}"
        );

        let (root_list, mounts, _output) = with alloc = alloc {
            build_tree_mounts(read_roots.as_slice(), None, "/h/work/trees/k", ContentId([0; 32]))
                .required("build_tree_mounts")
        };
        let roots = Roots::new(&root_list).required("valid roots");
        assert!(blaze_roots::Mounts::new(&mounts, Some(b"/h/work/trees/k"), &roots).is_ok(), "FHS file-level read_roots must pass Mounts::new");
    }

    #[test]
    fn build_tree_mounts_handles_more_than_255_folders_and_enforces_cap() {
        let alloc = blaze_own::testing::heap().alloc();
        let read_roots = with alloc = alloc {
            let mut read_roots = Scratch::with_capacity(300);
            for i in 0..300usize {
                let folder = crate::guarded::format_scratch(alloc, format_args!("/sysroot/dir-{i:04}"));
                read_roots.push((folder, [u8::try_from(i & 0xff).unwrap_or(0); 32]));
            }
            read_roots
        };
        let (root_list, mounts, output) = with alloc = alloc {
            build_tree_mounts(
                read_roots.as_slice(),
                Some("/run/user/1000/blaze-cfg"),
                "/h/work/trees/many",
                ContentId([0x5a; 32]),
            )
            .required("300 folders + external cfg + output must succeed")
        };
        assert!(root_list.len() == 302);
        assert!(mounts.len() == 302);
        assert!(output.index() == 301);
        let roots = Roots::new(&root_list).required("Roots::new must accept >255 roots");
        let mounted = blaze_roots::Mounts::new(&mounts, Some(b"/h/work/trees/many"), &roots)
            .required("Mounts::new must accept >255 mounts");
        // Mounts::resolve requires an allocator-bearing output vector.
        let mut rel = blaze_own::Vec::new_in(alloc);
        let resolved = mounted.resolve(b"/sysroot/dir-0299/header.h", 4096, &mut rel)
            .required("resolve 300th folder");
        assert!(resolved.index() == 299);
        assert!(rel.as_slice() == b"header.h");

        // Negative control: MOST_ROOTS read roots + output (= MOST_ROOTS + 1) must be refused.
        with alloc = alloc {
            let mut over = Scratch::with_capacity(blaze_roots::MOST_ROOTS);
            for i in 0..blaze_roots::MOST_ROOTS {
                let folder = crate::guarded::format_scratch(alloc, format_args!("/r/d{i:05}"));
                over.push((folder, [0; 32]));
            }
            assert!(
                build_tree_mounts(over.as_slice(), None, "/h/work/trees/over", ContentId([0; 32])).is_err(),
                "MOST_ROOTS read roots + output must exceed cap"
            );
        }
    }
}
