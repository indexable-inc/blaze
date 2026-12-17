#![blaze::host_glue]
//! D65/D69: one native build script run end to end, confined: its environment (cargo's, with
//! the real folders in place of the key's, and the pinned C toolchain's from
//! [`blaze_build_script::toolchain::c_env`]), the run a hermetic one (bstd `procs::hermetic`,
//! D177: the one way blaze runs a program confined), and what it
//! left made into the same outputs record a wasm script's run gives ([`Outputs`]):
//!
//! - its standard output with the real `OUT_DIR` and package folder written as the key's
//!   (`/target/debug/build/<name>-<config>/out`, `/package` or `/workspace/<dir>`), so every run of one key gives
//!   the same bytes (rule 25);
//! - every file it left under `OUT_DIR`, but clang's `-MD` dependency files, as a stored file
//!   of the record (name, length, mode, SHA-256), its bytes streamed into private staging
//!   and hashed in the same pass, never held ([`store_out_dir`]: librocksdb-sys leaves an
//!   810 MB archive);
//! - the `-MD` dependency files read into the headers read (each sysroot file's path under the
//!   sysroot and the SHA-256 of its bytes, [`headers_digest`]) and removed: they hold real
//!   paths.
//!
//! Output publication pins native folders and files by handle. A non-zero exit is
//! a typed failure with the end of its standard error; it is never tried again as wasm (rule 3).

use core::time::Duration;
use std::{path::Path, time::Instant};

use blaze_build_script::{
    Env,
    fact_shim,
    instr::OutputLimits,
    key::RunLimits,
    host_tools::{self, HostTool},
    outputs::{FileLimits, FileMode, Outputs},
    toolchain::{CInputs, Sysroot, c_env, depfile_reads, headers_digest, map_paths},
};
use blaze_core::wait::Deadline;
use blaze_ids::ContentId;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_own::Alloc;

use crate::guarded::{Guarded, Scratch, guard};
use blaze_roots::{Digest, Mount, RelPath, Root, RootId, RootKind, Roots, Seen};
use bstd::{
    fs::Durable,
    mem::{Bytes, TASK_FRAME},
    procs::{
        Exit,
        hermetic::{
            Budget, Capture, ClockSpec, Fault, FilesError, FilesOp, Hermetic, HermeticCapOpts, HermeticOpts, HermeticSpec, HermeticStreams,
            Level, Program, ReportSpec, RootFiles,
        },
    },
};

use crate::record::subdir_for_abs;

/// A confined workspace file list for certifying a native build script's reads: instead of
/// granting the whole package or workspace subtree, `workspace` is mounted as a
/// [`RootKind::Package`] whose only admitted paths are `files` (relative to `workspace`),
/// enforced file-by-file by the OS confinement (macOS Seatbelt literal rules / Linux Landlock).
#[derive(Clone, Copy, Debug)]
pub struct ConfinedFiles<'s> {
    pub workspace: &'s str,
    pub files: &'s [&'s str],
}

/// One script to run.
#[derive(Clone, Copy, Debug)]
pub struct NativeScript<'s> {
    /// The run's key (`native_unit`'s base key: the script, its package, its producers' views,
    /// the pins). While it is the same, nothing beneath a folder the run reads changes, so it
    /// names each read folder as a tree root and the program (D177: `RootKind::Tree`).
    pub key: ContentId,
    /// The script's host binary, canonical.
    pub program: &'s str,
    /// The C toolchain and folders: `c.package` is the copied package folder, `c.out_dir` an
    /// empty `OUT_DIR`, both canonical.
    pub c: CInputs<'s>,
    /// cargo's environment as the key holds it ([`blaze_build_script::env`]).
    pub env: &'s Env<'s>,
    /// More folders it reads, read-only: its `links` dependencies' trees as laid for this run
    /// ([`crate::script_sandbox::dep_mount::native::lay`], brief N8).
    pub reads: &'s [&'s str],
    /// More real folders its output may name, each with the text its record keeps instead (the
    /// laid trees, written as the wasm sight names them, brief N8): no path of this run is kept.
    pub shown: &'s [(&'s str, &'s str)],
    /// The host tools it is granted (D71, [`blaze_build_script::host_tools::granted`]), each
    /// `path` the resolved real path: started by a `PATH` of exactly their folders, read and
    /// executed, their `reads` read-only. Empty for nearly every script.
    pub host_tools: &'s [HostTool<'s>],
    /// D112 interim (brief N7): the run's fact shim folder ([`crate::native_facts::prepare`]):
    /// its `bin/` first on `PATH` (so `sw_vers` and `pkg-config` are answered from the pins and
    /// never reach the machine's tools), the shim granted execute, the folder read, its `log/`
    /// the one part written. `None` only in an example whose script asks no fact; a spawned
    /// probe then finds no program, as before.
    pub facts: Option<&'s crate::native_facts::ShimRun>,
    /// The command's jobserver ([`crate::jobserver`]): the run is told `NUM_JOBS` the workers
    /// and `CARGO_MAKEFLAGS` naming its fifo, granted read and write, and lent it for the run.
    /// `None` only in an example or test of something else: `NUM_JOBS` `1`, no jobserver. A
    /// command always gives one (`NativeSetting::jobs`).
    pub jobs: Option<&'s crate::jobserver::Jobserver>,
    /// When `Some`, omits `c.package` from tree-root grants and instead mounts `workspace` as a
    /// [`RootKind::Package`] admitting only `files` (used to certify exact workspace reads).
    pub confined: Option<ConfinedFiles<'s>>,
    pub limits: RunLimits,
    pub deadline: Duration,
    /// The home's file area (`<store>/build-script/files`, canonical, made): where each file
    /// the script leaves in `OUT_DIR` goes, by digest ([`store_out_dir`]).
    pub files: &'s str,
    /// Reusable filesystem-root capability opened once per command (`record::open_fs_root`),
    /// shared across all build scripts so no nested `Io::native` / `io_uring` ring is created.
    pub fs_root: &'s bstd::fs::Dir<bstd::fs::ReadWrite>,
}

/// What one run made.
#[derive(Debug)]
pub struct NativeScriptRun<'a> {
    pub outputs: Outputs<'a>,
    /// The raw `cargo:rerun-if-changed=` / `cargo::rerun-if-changed=` paths printed by the
    /// script (before path remapping), used only as candidate hints for confined certification.
    pub rerun_if_changed: GuardedVec<'a, GuardedString<'a>>,
    /// The digest of the sysroot headers its compiles read, and how many.
    pub headers: ContentId,
    pub headers_read: usize,
    /// Files its compiles read outside the sysroot and the package (the toolchain's own
    /// headers are not listed by `-MD`): none expected.
    pub other_reads: usize,
    pub stderr: GuardedVec<'a, u8>,
    pub wall: Duration,
}

/// Why a native run gave no record; each names the script.
#[derive(Debug)]
pub enum NativeScriptError {
    /// The hermetic run (bstd `procs::hermetic`, D177) refused it or failed: the fault names the
    /// rule ([`Fault::rule`]).
    Refused { program: std::string::String, fault: Fault },
    /// The world the run is started from offers no `capability` (a host, its spawner, a clock).
    NoHost { program: std::string::String, capability: &'static str },
    /// The script ran to an end that was not exit 0. `exit` is how it ended (a status, or the
    /// signal that killed it); `stderr` and `stdout` the ends of its streams (on macOS
    /// `sandbox-exec`'s own refusals are on that standard error: an empty one means it said
    /// nothing); `confinement` the BLAKE3 of what confined it ([`bstd::procs::hermetic::confinement`],
    /// the SBPL profile on macOS) and `profile` that text, printed when the script gave no
    /// reason of its own (killed by a signal, or nothing on either stream).
    Failed {
        program: std::string::String,
        exit: Exit,
        stderr: std::string::String,
        stdout: std::string::String,
        confinement: Digest,
        profile: Option<std::string::String>,
    },
    Output { program: std::string::String, why: std::string::String },
    Files { folder: std::string::String, why: std::string::String },
    /// The script's environment lacks a variable cargo always sets for a build script (D96 P5:
    /// never shown as a default root).
    MissingVar { program: std::string::String, name: &'static str },
    /// The command's jobserver could not lend the run or take its tokens back.
    Jobs { program: std::string::String, error: crate::jobserver::JobserverError },
    /// The script left something in `OUT_DIR` that is not a plain file or a folder (a link, a
    /// socket): the record holds files only, and a link's target is not the script's output.
    NotAFile { folder: std::string::String, name: std::string::String, kind: bstd::fs::EntryKind },
    /// A kept file in `OUT_DIR` embeds a host sysroot or linker path (e.g. a Nix store `RPATH` or
    /// `PT_INTERP`), which would violate key/output path-independence (Rule 25).
    HostPath { file: std::string::String, host: std::string::String },
}

impl core::fmt::Display for NativeScriptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NativeScriptError::Refused { program, fault: Fault::Stopped(stop) } => write!(
                f,
                "{program}: the native build script was stopped by its hermetic run ({stop:?}; rule 18); nothing it wrote is kept"
            ),
            NativeScriptError::Refused { program, fault } => {
                write!(f, "{program}: the native build script's hermetic run was refused by {:?}: {fault:?}", fault.rule())
            }
            NativeScriptError::NoHost { program, capability } => {
                write!(f, "{program}: the world a native build script is started from offers no `{capability}` (rule 9: nothing runs then)")
            }
            NativeScriptError::Failed { program, exit, stderr, stdout, confinement, profile } => {
                write!(f, "{program}: the native build script ")?;
                match *exit {
                    Exit::Exited(code) => write!(f, "exited with status {code}")?,
                    Exit::Signaled(signal) => write!(f, "was killed by signal {signal} ({})", signal_name(signal))?,
                }
                write!(f, " (not retried as wasm, rule 3); it ran confined by ")?;
                write!(f, "{}", blaze_hex::Hex(confinement.0.get(..8).ok_or(core::fmt::Error)?))?;
                if stderr.is_empty() {
                    write!(f, "; its standard error is empty")?;
                } else {
                    write!(f, "; its standard error ends:\n{stderr}")?;
                }
                if !stdout.is_empty() {
                    write!(f, "\nits standard output ends:\n{stdout}")?;
                }
                if let Some(profile) = profile {
                    write!(f, "\nit gave no reason of its own; what confined it:\n{profile}")?;
                }
                Ok(())
            }
            NativeScriptError::Output { program, why } => write!(f, "{program}: its outputs: {why}"),
            NativeScriptError::Files { folder, why } => write!(f, "{folder}: {why}"),
            NativeScriptError::MissingVar { program, name } => {
                write!(f, "{program}: the build script's environment has no `{name}`, which cargo always sets for a build script (decision D96: no default root is shown)")
            }
            NativeScriptError::Jobs { program, error } => write!(f, "{program}: {error}"),
            NativeScriptError::NotAFile { folder, name, kind } => write!(
                f,
                "{folder}/{name}: the build script left a {kind:?} in OUT_DIR, not a file or a folder; its outputs record holds files only (a link's target is not its output), so it is refused (rule 3)"
            ),
            NativeScriptError::HostPath { file, host } => {
                f.write_str("kept output `")?;
                f.write_str(file)?;
                f.write_str("` in OUT_DIR embeds host path `")?;
                f.write_str(host)?;
                f.write_str("` (rule 25: equal inputs, equal bytes)")
            }
        }
    }
}

impl core::error::Error for NativeScriptError {}

/// The name of `signal` on this host, for a killed script's message.
#[cfg(unix)]
fn signal_name(signal: i32) -> &'static str {
    use blaze_sys::posix::signal::{SIGABRT, SIGBUS, SIGILL, SIGKILL, SIGPIPE, SIGSEGV, SIGSYS, SIGTERM, SIGTRAP, SIGXCPU};
    match signal {
        SIGABRT => "SIGABRT: it aborted, or the loader did",
        SIGKILL => "SIGKILL: the kernel or a sandbox killed it, or its group's kill",
        SIGSEGV => "SIGSEGV",
        SIGBUS => "SIGBUS",
        SIGILL => "SIGILL",
        SIGTRAP => "SIGTRAP",
        SIGSYS => "SIGSYS: a system call the confinement refuses",
        SIGXCPU => "SIGXCPU: its CPU limit",
        SIGTERM => "SIGTERM",
        SIGPIPE => "SIGPIPE",
        _ => "another signal",
    }
}

/// The name of `signal` on non-Unix hosts.
#[cfg(not(unix))]
fn signal_name(_signal: i32) -> &'static str {
    "signal"
}

/// The primary sysroot directory granted read-only to the sandbox: on `Sysroot::LinuxHost` this
/// is narrowed to `<sysroot>/include` (never blanket `/usr` or unhashed sibling directories) so
/// Landlock read grants match `resolve_linux_sysroot`'s `sdk_digest` 1:1 (Rule 21).
fn sysroot_primary_read<'a>(c: &CInputs<'_>) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::from_str(c.sysroot), alloc);
    if c.sysroot_kind == Sysroot::LinuxHost {
        out.0.push_str("/include");
    }
    out
}

/// The `OUT_DIR` and `CARGO_MANIFEST_DIR` the script is shown (what its outputs' real folders
/// are mapped back to), each from its environment; a missing one is refused by name (rule 3).
fn shown_folders<'e>(env: &'e Env<'_>, program: &str) -> Result<(&'e str, &'e str), NativeScriptError> {
    let missing = |name: &'static str| NativeScriptError::MissingVar { program: program.to_owned(), name };
    let out = env.get("OUT_DIR").ok_or_else(|| missing("OUT_DIR"))?;
    let package = env.get("CARGO_MANIFEST_DIR").ok_or_else(|| missing("CARGO_MANIFEST_DIR"))?;
    Ok((out, package))
}

#[cfg(test)]
mod d96_tests {
    use blaze_build_script::Env;
    use blaze_build_script::toolchain::{CInputs, Shelf, Sysroot};
    use blaze_build_script::guarded::GuardedString;

    use super::{NativeScriptError, shown_folders};

    fn env(pairs: &[(&str, &str)]) -> Env<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut vars = super::GuardedVec::new_in(alloc);
        for (n, v) in pairs {
            vars.push((GuardedString::from_str_in(n, alloc), GuardedString::from_str_in(v, alloc)));
        }
        vars.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        Env { vars }
    }

    /// D96 P5: cargo always sets `OUT_DIR` and `CARGO_MANIFEST_DIR` for a build script (the
    /// cargo book, "Environment variables Cargo sets for build scripts"); an environment
    /// without one is refused naming it and the script, never shown `/out` or `/workspace`.
    /// Prints nothing; passes.
    #[test]
    fn a_missing_manifest_dir_or_out_dir_is_refused_by_name() {
        let full = env(&[("CARGO_MANIFEST_DIR", "/package"), ("OUT_DIR", "/target/debug/build/x-0/out")]);
        assert_eq!(shown_folders(&full, "build-script-build").map_err(|e| e.to_string()), Ok(("/target/debug/build/x-0/out", "/package")));
        let no_dir = env(&[("OUT_DIR", "/o")]);
        assert!(matches!(shown_folders(&no_dir, "s"), Err(NativeScriptError::MissingVar { name: "CARGO_MANIFEST_DIR", .. })));
        let no_out = env(&[("CARGO_MANIFEST_DIR", "/package")]);
        assert!(matches!(shown_folders(&no_out, "s"), Err(NativeScriptError::MissingVar { name: "OUT_DIR", .. })));
    }

    #[test]
    fn linux_sysroot_primary_read_narrows_fhs_and_nixos_to_include() {
        let alloc = blaze_own::testing::heap().alloc();
        let make = |sysroot_kind, sysroot| CInputs {
            shelf: Shelf { dir: "/h/shelf", clang_major: "23" },
            sysroot_kind,
            sysroot,
            sysroot_extra_reads: &[],
            linux_clang_cfg: None,
            out_dir: "/h/out",
            package: "/h/pkg",
            seen: blaze_expand::seen::SeenRoot::Package,
            macos_min: "11.0",
        };
        let primary = |kind, sdk| {
            with alloc = alloc { super::sysroot_primary_read(&make(kind, sdk)) }
        };
        assert_eq!(primary(Sysroot::LinuxHost, "/usr").0.as_str(), "/usr/include");
        assert_eq!(
            primary(Sysroot::LinuxHost, "/nix/store/abc-glibc-dev").0.as_str(),
            "/nix/store/abc-glibc-dev/include"
        );
        assert_eq!(
            primary(Sysroot::MacosSdk, "/Applications/Xcode.app/SDKs/MacOSX.sdk").0.as_str(),
            "/Applications/Xcode.app/SDKs/MacOSX.sdk"
        );
    }
}

/// One entry under a folder as its walk listed it (name, kind, length, execute bit): nothing
/// of it read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    /// Relative to the folder, `/`-separated.
    pub name: std::string::String,
    pub kind: bstd::fs::EntryKind,
    pub len: u64,
    pub executable: bool,
}

/// Per-script scratch directory created inside `OUT_DIR` and exported as `TMPDIR` (and
/// `TMPPREFIX=<OUT_DIR>/.blaze-tmp/zsh` for zsh heredocs, Issue #723). Skipped by output walks
/// and removed after the script exits so temp files never pollute stored build-script outputs.
pub(crate) const BLAZE_TMP_DIR: &str = ".blaze-tmp";
const TREE_ENTRY_BITS: u32 = 18;
const MAX_TREE_ENTRIES: usize = 1 << TREE_ENTRY_BITS;
const TREE_LIMITS: bstd::fs::WalkLimits = bstd::fs::WalkLimits {
    folders: 32768, entries: 1 << TREE_ENTRY_BITS, depth: 64,
};

/// Workspace walk. Skip generated trees and VCS metadata at every level.
pub fn listed_under<'a>(root: &bstd::fs::Dir<bstd::fs::ReadWrite>, folder: &str, alloc: Alloc<'a>) -> Result<GuardedVec<'a, Listed>, NativeScriptError> {
    list_files(root, folder, false, alloc, |path| !matches!(path.rsplit('/').next(), Some("target" | ".blaze" | ".git" | BLAZE_TMP_DIR)))
}

/// Include empty directories and every subtree in the checkout's served root listing.
/// Only the root hides .blaze and a cargo-tagged target. Nested names are ordinary inputs.
pub(crate) fn listed_workspace_with_dirs<'a>(
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    folder: &str,
    tree: &crate::script_sandbox::Tree,
    alloc: Alloc<'a>,
) -> Result<GuardedVec<'a, Listed>, NativeScriptError> {
    let failed = |why| NativeScriptError::Files { folder: folder.to_owned(), why };
    let Some(crate::script_sandbox::Node::Folder(names)) = tree.node("").map_err(|e| failed(e.to_string()))? else {
        return Err(failed("missing workspace directory".to_owned()));
    };
    let entries = list_files(root, folder, true, alloc, |path| {
        path.contains('/') || names.binary_search_by(|(name, _)| name.as_slice().cmp(path.as_bytes())).is_ok()
    })?;
    // A native process can read a link's spelling or descend through a directory
    // link. Neither observation is represented by a file digest at the link name.
    for entry in &entries {
        if !matches!(entry.kind, bstd::fs::EntryKind::Dir | bstd::fs::EntryKind::File) {
            return Err(failed(format!("cannot certify workspace entry {} ({:?})", entry.name, entry.kind)));
        }
    }
    Ok(entries)
}

/// Only the run's own scratch directory is reserved. A script owns every other subtree.
fn listed_under_out_dir<'a>(root: &bstd::fs::Dir<bstd::fs::ReadWrite>, folder: &str, alloc: Alloc<'a>) -> Result<GuardedVec<'a, Listed>, NativeScriptError> {
    list_files(root, folder, false, alloc, |path| path != BLAZE_TMP_DIR)
}

pub(crate) fn list_files<'a>(
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    folder: &str,
    include_dirs: bool,
    alloc: Alloc<'a>,
    descend: impl Fn(&str) -> bool,
) -> Result<GuardedVec<'a, Listed>, NativeScriptError> {
    let io = root.world();
    let failed = |why: std::string::String| NativeScriptError::Files { folder: folder.to_owned(), why };
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|e| failed(e.to_string()))?;
    // `folder` is one build script's `OUT_DIR` (or a folder of the command's own work): the
    // walk enters every folder of it. The limits fit the largest outputs met (a C library's
    // objects and generated headers: a few thousand files in a few dozen folders) with room,
    // and refuse, naming the folder, a script that left a tree no record should hold: 32,768
    // folders, 262,144 entries in all, 64 levels deep.
    let mut out = GuardedVec::new_in(alloc);
    root.walk(&cx, None, TREE_LIMITS, cx.frame(), |entries, enter| {
        for i in 0..entries.len() {
            let kind = entries.kind(i);
            let path = entries.path(i).map_err(|e| format!("{}: not a path: {e:?}", entries.name(i)))?;
            if kind == bstd::fs::EntryKind::Dir {
                if descend(path.as_str()) {
                    if include_dirs {
                        out.push(Listed { name: path.as_str().to_owned(), kind, len: 0, executable: false });
                    }
                    enter.enter(i);
                }
            } else if !include_dirs || descend(path.as_str()) {
                out.push(Listed { name: path.as_str().to_owned(), kind, len: entries.len_of(i), executable: entries.executable(i) });
            }
        }
        Ok::<(), std::string::String>(())
    })
    .map_err(|e| failed(e.to_string()))?;
    // Sorted by the paths' bytes, as the outputs record has them (the walk's own order
    // compares part by part).
    out.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    Ok(out)
}

#[derive(Debug)]
pub(crate) enum TreeWalkError {
    Start(bstd::Stopped),
    Walk(bstd::fs::WalkError<bstd::path::PathError>),
}

impl core::fmt::Display for TreeWalkError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Start(cause) => write!(f, "starting a directory walk: {cause}"),
            Self::Walk(cause) => write!(f, "{cause}"),
        }
    }
}

/// Lists every entry under `root` for cleanup or certification of a whole directory grant.
/// A workspace ignore rule cannot exclude files that a granted directory lets a script read.
pub(crate) fn walk_tree<'a>(
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    alloc: Alloc<'a>,
) -> Result<(Scratch<'a, Guarded<'a, CapString>>, Scratch<'a, Guarded<'a, CapString>>), TreeWalkError> {
    let io = root.world();
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(TreeWalkError::Start)?;
    let (mut dirs, mut files) = with alloc = alloc { (Scratch::new(), Scratch::new()) };
    root.walk(&cx, None, TREE_LIMITS, cx.frame(), |entries, enter| {
        with alloc = alloc {
            for i in 0..entries.len() {
                let kind = entries.kind(i);
                let path = entries.path(i)?;
                if kind == bstd::fs::EntryKind::Dir {
                    dirs.push(guard(CapString::from_str(path.as_str()), alloc));
                    enter.enter(i);
                } else {
                    files.push(guard(CapString::from_str(path.as_str()), alloc));
                }
            }
            Ok::<(), bstd::path::PathError>(())
        }
    })
    .map_err(TreeWalkError::Walk)?;
    dirs.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    files.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    Ok((dirs, files))
}

/// The bytes one read of a stored file's digest takes: one buffer, reused for every chunk of
/// every file.
const CHUNK: usize = 256 << 10;

/// The limit of the arena the digests are streamed through: one chunk with room. A read that
/// needed more stops, naming the arena; nothing grows it.
const DIGEST_ARENA: usize = 1 << 20;

/// The arena's name, as a stop names it.
const DIGEST_ARENA_NAME: &str = "a native build script's output file, streamed to its digest";

/// What [`store_out_dir`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoredOutputs {
    /// The digest arena's high-water mark, in bytes: the most of the command's memory any
    /// file's bytes took (never more than [`DIGEST_ARENA`]).
    pub peak: usize,
    pub files: usize,
    pub bytes: u64,
    /// Files whose digest the area held already (left where they were).
    pub present: usize,
}

/// Detect a nonempty host path in generated output.
pub(super) fn slice_contains(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty() && haystack.windows(needle.len()).any(|window| window == needle)
}

/// Scans a streamed chunk (plus the overlap tail from previous chunks) for any forbidden host path
/// needle without buffering the whole file in memory.
fn scan_stream_chunk<'n>(
    data: &[u8],
    forbidden_hosts: &[&'n str],
    max_needle: usize,
    tail: &mut CapVec<u8>,
    bridge: &mut CapVec<u8>,
) -> Option<&'n str> using alloc: Alloc<'_> {
    if max_needle == 0 || data.is_empty() {
        return None;
    }
    for &host in forbidden_hosts {
        if slice_contains(data, host.as_bytes()) {
            return Some(host);
        }
    }
    let keep = max_needle.saturating_sub(1);
    if keep > 0 && !tail.is_empty() {
        bridge.clear();
        bridge.extend_from_slice(tail.as_slice());
        let take = data.len().min(keep);
        if let Some(prefix) = data.get(..take) {
            bridge.extend_from_slice(prefix);
        }
        for &host in forbidden_hosts {
            if slice_contains(bridge.as_slice(), host.as_bytes()) {
                return Some(host);
            }
        }
    }
    if keep > 0 {
        if data.len() >= keep {
            tail.clear();
            if let Some(suffix) = data.get(data.len() - keep..) {
                tail.extend_from_slice(suffix);
            }
        } else {
            tail.extend_from_slice(data);
            if tail.len() > keep {
                let drop = tail.len() - keep;
                tail.as_mut_slice().copy_within(drop.., 0);
                tail.truncate(keep);
            }
        }
    }
    None
}

/// Ephemeral per-run fact-shim paths handed to the build script in `RUSTC` / `CARGO` / `PATH`,
/// normalized back to their canonical keyed spellings (`"rustc"`, `"cargo"`, `"/blaze/facts"`)
/// in stdout directives so scripts echoing `RUSTC` (like `blaze-std/build.rs`) produce
/// path-independent deterministic outputs across runs and confined certification (Rule 25).
#[derive(Clone, Copy, Default)]
struct FactStdoutPaths<'a> {
    rustc: Option<&'a str>,
    cargo: Option<&'a str>,
    facts_folder: Option<&'a str>,
}

/// Builds the `(host, shown)` path-rewrite pairs applied to native build-script stdout (Rule 25).
/// Laid dependency trees come first, then `OUT_DIR`, package, and ephemeral fact-shim paths
/// (`RUSTC`/`CARGO`/fact folder), then on `Sysroot::LinuxHost` any host-specific C toolchain /
/// sysroot / staged `clang.cfg` directories (longest first) so scripts echoing `RUSTC`, `CARGO`,
/// `CC`, `CXX`, `AR`, `LIBCLANG_PATH`, `CCC_OVERRIDE_OPTIONS`, or `BINDGEN_EXTRA_CLANG_ARGS` into
/// `cargo:` directives emit stable host-independent paths.
fn build_stdout_pairs<'a, 's>(
    shown: &[(&'s str, &'s str)],
    c: &CInputs<'s>,
    linux_cfg_dir: Option<&'s str>,
    fact_paths: FactStdoutPaths<'s>,
    shown_out: &'s str,
    shown_package: &'s str,
) -> Scratch<'a, (&'s str, &'s str)> using alloc: Alloc<'a> {
    let mut pairs = Scratch::new();
    pairs.extend_from_slice(shown);
    pairs.push((c.out_dir, shown_out));
    pairs.push((c.package, shown_package));
    // Rewrite specific shim executables (`<facts>/bin/rustc`, `<facts>/bin/cargo`, or staged
    // pinned-rustc) BEFORE the shorter `facts_folder` prefix so `RUSTC`/`CARGO` echo back to
    // their canonical keyed spellings (`blaze_build_script::env`: `"rustc"` / `"cargo"`).
    if let Some(rustc) = fact_paths.rustc.filter(|path| !path.is_empty()) {
        pairs.push((rustc, "rustc"));
    }
    if let Some(cargo) = fact_paths.cargo.filter(|path| !path.is_empty()) {
        pairs.push((cargo, "cargo"));
    }
    if let Some(folder) = fact_paths.facts_folder.filter(|path| !path.is_empty()) {
        pairs.push((folder, "/blaze/facts"));
    }
    if matches!(c.sysroot_kind, Sysroot::LinuxHost | Sysroot::Pinned { .. }) {
        let mut host_pairs: Scratch<'_, (&str, &str)> = Scratch::new();
        if let Some(cfg_dir) = linux_cfg_dir.filter(|path| !path.is_empty()) {
            host_pairs.push((cfg_dir, "/cfg"));
        }
        if !c.shelf.dir.is_empty() {
            host_pairs.push((c.shelf.dir, "/toolchain/clang"));
        }
        if c.sysroot != "/usr" && !c.sysroot.is_empty() {
            host_pairs.push((c.sysroot, "/sdk"));
        }
        for extra in c.sysroot_extra_reads {
            if *extra != "/usr" && !extra.is_empty() && !host_pairs.iter().any(|(h, _)| h == extra) {
                host_pairs.push((*extra, "/sdk-extra"));
            }
        }
        pairs.extend_from_slice(host_pairs.as_slice());
    }
    // map_paths takes the first match. A workspace can contain the run's work
    // directory, including the fact shim, compiler configuration and OUT_DIR.
    pairs.as_mut_slice().sort_by(|a, b| b.0.len().cmp(&a.0.len()));
    pairs
}

/// Host-specific path prefixes forbidden in kept `OUT_DIR` files on `Sysroot::LinuxHost` so
/// path-independent keys can never cache machine-specific C toolchain, `clang.cfg`, or Nix/host
/// sysroot paths (Rule 25).
fn build_forbidden_hosts<'a, 's>(c: &CInputs<'s>, linux_cfg_dir: Option<&'s str>) -> Scratch<'a, &'s str> using alloc: Alloc<'a> {
    let mut forbidden_hosts = Scratch::new();
    if matches!(c.sysroot_kind, Sysroot::LinuxHost | Sysroot::Pinned { .. }) {
        if !c.shelf.dir.is_empty() {
            forbidden_hosts.push(c.shelf.dir);
        }
        if let Some(cfg_dir) = linux_cfg_dir.filter(|dir| !dir.is_empty() && !forbidden_hosts.contains(dir)) {
            forbidden_hosts.push(cfg_dir);
        }
        if c.sysroot != "/usr" && !c.sysroot.is_empty() && !forbidden_hosts.contains(&c.sysroot) {
            forbidden_hosts.push(c.sysroot);
        }
        for extra in c.sysroot_extra_reads {
            if *extra != "/usr" && !extra.is_empty() && !forbidden_hosts.contains(extra) {
                forbidden_hosts.push(*extra);
            }
        }
    }
    forbidden_hosts
}

/// Each file of `listed` (as [`listed_under_out_dir`] gave them for `out_dir`) taken into `outputs`
/// as a stored file (name, length, mode, SHA-256), its bytes put in the home's file area
/// `area` at `<area>/<sha256 hex>` (`blaze_build_script::outputs::FILE_AREA` under the
/// store).
///
/// Native publication streams one [`CHUNK`] at a time from one confined handle into
/// exclusive staging in the area. Only the staged inode can become the digest name.
/// The original stays in the run folder for normal cleanup. A link, or
/// anything else that is not a plain file, is refused by name: its target is not an output
/// the record can hold. No length is limited; the count of files is (`limits.files`).
///
/// `out_dir` and `area` are canonical and `area` exists.
pub fn store_out_dir<'a>(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    out_dir: &str,
    area: &str,
    listed: &[Listed],
    outputs: &mut Outputs<'a>,
    limits: FileLimits,
    alloc: Alloc<'a>,
) -> Result<StoredOutputs, NativeScriptError> {
    store_out_dir_checked(fs_root, out_dir, area, listed, outputs, limits, &[], alloc)
}

fn store_out_dir_checked<'a>(
    fs_root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    out_dir: &str,
    area: &str,
    listed: &[Listed],
    outputs: &mut Outputs<'a>,
    limits: FileLimits,
    forbidden_hosts: &[&str],
    alloc: Alloc<'a>,
) -> Result<StoredOutputs, NativeScriptError> {
    if listed.is_empty() {
        return Ok(StoredOutputs { peak: 0, files: 0, bytes: 0, present: 0 });
    }
    let failed = |why: std::string::String| NativeScriptError::Files { folder: out_dir.to_owned(), why };
    if listed.len() > limits.files.saturating_sub(outputs.files.len()).saturating_sub(outputs.stored.len()) {
        return Err(failed(format!("OUT_DIR exceeds the limit of {} files", limits.files)));
    }
    use crate::include_reads::{open_native, open_relative, open_root, stage_file, verify_unchanged};
    use std::io::{Read, Write};
    let io = fs_root.world();
    // Sim owns an in-memory filesystem. Never interpret its names as native paths.
    let native = if io.with_sim(|_| ()).is_some() {
        None
    } else {
        let pin = |dir: &str| open_root(Path::new(dir)).map_err(|e| failed(format!("{dir}: {e}")));
        Some((pin(out_dir)?, pin(area)?))
    };
    let mem = io.mem().ok_or_else(|| failed("the world over it offers no memory to stream a digest through".to_owned()))?;
    let arena = mem.arena(DIGEST_ARENA_NAME, DIGEST_ARENA).map_err(|e| failed(format!("{e:?}")))?;
    let mut chunk = arena.bytes();
    if native.is_some() {
        chunk.grow_zeroed(CHUNK).map_err(|e| failed(format!("{e:?}")))?;
    }
    let max_needle = forbidden_hosts.iter().map(|h| h.len()).max().unwrap_or(0);
    if max_needle > CHUNK {
        return Err(failed(format!("host path exceeds the {CHUNK}-byte scan buffer")));
    }
    let keep = max_needle.saturating_sub(1);
    let (mut tail, mut bridge) = with alloc = alloc {
        (Scratch::with_capacity(keep), Scratch::with_capacity(keep * 2))
    };
    let mut stored = StoredOutputs { peak: 0, files: 0, bytes: 0, present: 0 };
    for file in listed {
        if file.kind != bstd::fs::EntryKind::File {
            return Err(NativeScriptError::NotAFile { folder: out_dir.to_owned(), name: file.name.clone(), kind: file.kind });
        }
        let named = |why: std::string::String| failed(format!("{}: {why}", file.name));
        let from = bstd::path::Path::new(&file.name).map_err(|e| named(e.to_string()))?;
        stored.bytes = stored.bytes.checked_add(file.len).ok_or_else(|| named("output byte count overflow".to_owned()))?;
        let cx = io.cx(Duration::from_secs(3600), TASK_FRAME).map_err(|e| named(e.to_string()))?;
        tail.clear();
        let mut scan = |data: &[u8]| -> Result<(), NativeScriptError> {
            let host = with alloc = alloc {
                scan_stream_chunk(data, forbidden_hosts, max_needle, &mut tail, &mut bridge)
            };
            if let Some(host) = host {
                return Err(NativeScriptError::HostPath { file: file.name.as_str().into(), host: host.into() });
            }
            Ok(())
        };
        let corrupt = |leaf: &str| named(format!("{area}/{leaf}: stored bytes disagree with their digest"));
        let (sha256, present) = if let Some((source, dest)) = &native {
            let read_error = |e: std::io::Error| named(e.to_string());
            let write_error = |e: std::io::Error| named(format!("{area}: {e}"));
            let input = open_native(source, Path::new(&file.name)).map_err(read_error)?
                .ok_or_else(|| named("output disappeared".to_owned()))?;
            let buffer = chunk.as_mut_slice();
            let mut stream = |input: std::fs::File, mut stage: Option<&mut std::fs::File>| {
                let before = input.metadata().map_err(read_error)?;
                if before.len() != file.len {
                    return Err(named(format!("expected {} bytes, found {}", file.len, before.len())));
                }
                let limit = file.len.checked_add(1).ok_or_else(|| named("output length overflow".to_owned()))?;
                let mut input = input.take(limit);
                let mut sha = blaze_sha256::Sha256::new();
                loop {
                    cx.check().map_err(|e| named(format!("{e:?}")))?;
                    let n = input.read(buffer).map_err(read_error)?;
                    if n == 0 {
                        break;
                    }
                    let data = buffer.get(..n).ok_or_else(|| named("invalid output read length".to_owned()))?;
                    if let Some(output) = stage.as_mut() {
                        scan(data)?;
                        output.write_all(data).map_err(write_error)?;
                    }
                    sha.update(data);
                }
                verify_unchanged(&input, &before).map_err(read_error)?;
                Ok(sha.finish())
            };
            stage_file(dest, write_error, |stage| {
                let digest = stream(input, Some(stage))?;
                let leaf = blaze_hex::Hex(&digest).to_string();
                if let Some(existing) = open_relative(dest, &leaf).map_err(write_error)? {
                    if stream(existing, None)? != digest {
                        return Err(corrupt(&leaf));
                    }
                    return Ok((None, (digest, true)));
                }
                Ok((Some(leaf), (digest, false)))
            })?
        } else {
            // The simulator can snapshot a whole virtual file in one effect.
            let dir = |path| subdir_for_abs(fs_root, path).map_err(|e| named(crate::record::home_why_str(&e.why).to_owned()));
            let source = dir(out_dir)?;
            let dest = dir(area)?;
            let mut snapshot = cx.bytes();
            let n = source.read_all_confined(&cx, &from, &mut snapshot).map_err(|e| named(e.to_string()))?;
            if u64::try_from(n) != Ok(file.len) {
                return Err(named(format!("expected {} bytes, found {n}", file.len)));
            }
            scan(snapshot.as_slice())?;
            let digest = blaze_sha256::digest(snapshot.as_slice());
            let leaf = blaze_hex::Hex(&digest).to_string();
            let to = bstd::path::Path::new(&leaf).map_err(|e| named(e.to_string()))?;
            let present = dest.stat(&cx, &to).map_err(|e| named(e.to_string()))?.is_some();
            if present {
                let mut existing = cx.bytes();
                dest.read_all_confined(&cx, &to, &mut existing).map_err(|e| named(e.to_string()))?;
                if existing.as_slice() != snapshot.as_slice() {
                    return Err(corrupt(&leaf));
                }
            } else {
                dest.publish(&cx, &to, bstd::fs::Content::bytes(snapshot.as_slice()), Durable::No)
                    .map_err(|e| named(e.to_string()))?;
            }
            (digest, present)
        };
        if present {
            stored.present += 1;
        }
        let mode = if file.executable { FileMode::Executable } else { FileMode::Plain };
        outputs.add_stored(&file.name, file.len, mode, sha256, limits, alloc).map_err(|e| named(format!("{e:?}")))?;
        stored.files += 1;
    }
    stored.peak = arena.used();
    Ok(stored)
}

#[cfg(test)]
mod stored_tests {
    use crate::TestValue as _;
    use std::io::Write as _;
    use std::time::{Duration, Instant};

    use blaze_build_script::outputs::{FileLimits, FileMode, Outputs};
    #[cfg(unix)]
    use blaze_build_script::outputs::OutputsRef;
    use blaze_build_script::toolchain::{CInputs, Shelf, Sysroot, c_env, map_paths};
    use blaze_ids::ContentId;
    use blaze_own::cap::String as CapString;

    use crate::guarded::{Scratch, guard};

    use super::{DIGEST_ARENA, NativeScriptError, StoredOutputs, listed_under, store_out_dir};
    #[cfg(target_os = "macos")]
    use super::{BLAZE_TMP_DIR, OutDir};
    #[cfg(target_os = "macos")]
    use crate::record::native_world;
    #[cfg(target_os = "macos")]
    use blaze_core::wait::Deadline;
    #[cfg(target_os = "macos")]
    use blaze_roots::{Digest, Mount, Root, RootId, RootKind, Roots};
    #[cfg(target_os = "macos")]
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

    /// A fresh `<temp>/blaze-scr-<test>-<pid>` with `out` and `files` folders, canonical (the
    /// Mac's temp folder is behind a link), removed by the caller.
    fn folders(test: &str) -> (std::path::PathBuf, std::string::String, std::string::String) {
        let root = std::env::temp_dir().join(format!("blaze-scr-{test}-{}", std::process::id()));
        _ = std::fs::remove_dir_all(&root);
        for dir in ["out", "files"] {
            std::fs::create_dir_all(root.join(dir)).required("a test folder");
        }
        let root = root.canonicalize().required("the folder's real path");
        let text = |dir: &str| root.join(dir).to_str().required("a UTF-8 temp path").to_owned();
        let (out, files) = (text("out"), text("files"));
        (root, out, files)
    }

    fn store(out: &str, files: &str, outputs: &mut Outputs<'static>) -> Result<StoredOutputs, NativeScriptError> {
        let alloc = blaze_own::testing::heap().alloc();
        let (_io, fs_root) = crate::record::native_fs_root_for_test(super::Path::new(out))
            .map_err(|e| NativeScriptError::Files { folder: out.to_owned(), why: e.to_string() })?;
        let out_dir = crate::record::subdir_for_abs(&fs_root, out)
            .map_err(|e| NativeScriptError::Files { folder: out.to_owned(), why: crate::record::home_why_str(&e.why).to_owned() })?;
        let listed = super::listed_under_out_dir(&out_dir, out, alloc)?;
        store_out_dir(&fs_root, out, files, &listed, outputs, FileLimits::DEFAULT, alloc)
    }

    #[test]
    fn script_outputs_keep_workspace_names_and_nested_scratch_names() {
        let (root, out, _) = folders("output-walk");
        let expected = [".blaze/gen", ".git/metadata", "sub/.blaze-tmp/file", "sub/target/out.h", "target/gen.rs"];
        for name in expected.into_iter().chain([".blaze-tmp/scratch.txt"]) {
            let path = root.join("out").join(name);
            std::fs::create_dir_all(path.parent().required("parent")).required("mkdir");
            std::fs::write(path, b"bytes").required("output");
        }
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("fs root");
        let dir = crate::record::subdir_for_abs(&fs_root, &out).required("out dir");
        let alloc = blaze_own::testing::heap().alloc();
        let entries = super::listed_under_out_dir(&dir, &out, alloc).required("outputs");
        assert!(entries.iter().map(|file| file.name.as_str()).eq(expected));
        assert!(listed_under(&dir, &out, alloc).required("workspace").is_empty());
        std::fs::remove_dir_all(root).required("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn coarse_workspace_reads_refuse_directory_links() {
        use crate::script_sandbox::{RealRoot, Tree};
        let (root, out, _) = folders("workspace-link");
        let checkout = root.join("out");
        std::fs::create_dir(checkout.join("nested")).required("directory");
        let tree = Tree::Dir(RealRoot::resolve(&checkout).required("workspace"));
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("fs root");
        let dir = crate::record::subdir_for_abs(&fs_root, &out).required("workspace dir");
        let alloc = blaze_own::testing::heap().alloc();
        let entries = super::listed_workspace_with_dirs(&dir, &out, &tree, alloc).required("direct subtree");
        assert_eq!(entries[0].name, "nested");
        std::os::unix::fs::symlink("nested", checkout.join("alias")).required("link");
        assert!(super::listed_workspace_with_dirs(&dir, &out, &tree, alloc).is_err());
        std::fs::remove_dir_all(root).required("cleanup");
    }

    #[test]
    fn dependency_names_stay_portable_after_normalization() {
        let name = |path: &str| super::dependency_under(std::path::Path::new(path), "/sdk");
        assert_eq!(name("/sdk/lib/../include/a.h").as_deref(), Some("include/a.h"));
        for path in ["/sdk/../a.h", "/sdk/c:foo", "/sdk/a\0.h", "/sdk/a\n.h", "/sdk/a\u{85}.h"] {
            assert_eq!(name(path), None, "{path:?}");
        }
    }

    #[test]
    fn only_injected_clang_depfiles_are_consumed() {
        let (root, out, _) = folders("clang-deps");
        let alloc = blaze_own::testing::heap().alloc();
        let script = crate::script_sandbox::ScriptRoot::package();
        let c = CInputs {
            shelf: Shelf { dir: "/tools", clang_major: "23" },
            sysroot_kind: Sysroot::LinuxHost,
            sysroot: "/sysroot",
            sysroot_extra_reads: &[],
            linux_clang_cfg: None,
            out_dir: &out,
            package: "/pkg",
            seen: script.seen(),
            macos_min: "14.0",
        };
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("fs root");
        let dir = crate::record::subdir_for_abs(&fs_root, &out).required("out dir");
        let user: [(&str, &[u8]); 8] = [
            ("binary.d", b"binary.o: /pkg/\xff"),
            ("custom.d", b"other.o: /pkg/foo.c"),
            ("data.d", b"data.o: /pkg-other/foo.c"),
            ("escape.d", b"escape.o: /pkg/../elsewhere/a.c"),
            ("extra.d", b"extra.o: /pkg/foo.c /pkg/a.h\n/pkg/b.h:\n"),
            ("malformed.d", b"malformed.o: /pkg/foo.c /pkg/a.h\n/pkg/a.h::\n"),
            ("second.d", b"second.o: /pkg/foo.c /pkg/a.h\n/pkg/a.h: /pkg/b.h\n"),
            ("user.d", b"module user;"),
        ];
        let path = |name: &str| root.join("out").join(name);
        for (name, bytes) in user {
            std::fs::write(path(name), bytes).required("user file");
        }
        assert!(super::clang_reads(&c, "foo.d", b"./foo.o: /pkg/foo.c\n", alloc).is_some());
        let mp = b"foo.o: /pkg/foo.c \\\n /pkg/a.h /pkg/b\\ b.h\n\n/pkg/a.h:\n/pkg/b\\ b.h:\n";
        let reads = super::clang_reads(&c, "foo.d", mp, alloc).required("clang -MP rule");
        assert!(reads.iter().map(|word| word.as_str()).eq(["/pkg/foo.c", "/pkg/a.h", "/pkg/b b.h"]));
        std::fs::write(path("foo.d"), b"foo.o: /pkg/foo.c \\\n  /sysroot/lib/../include/stdio.h /sysroot/../elsewhere/x.h\n").required("clang rule");
        let off = super::collect_outputs(&dir, &c, false, alloc).required("no -MD");
        assert_eq!(off.kept.len(), user.len() + 1);
        assert!(off.headers.is_empty());
        assert!(path("foo.d").exists());
        let on = super::collect_outputs(&dir, &c, true, alloc).required("-MD");
        assert_eq!(on.headers.as_slice(), &[("include/stdio.h".to_owned(), [0; 32])]);
        assert_eq!(on.other_reads, 1);
        assert!(!path("foo.d").exists());
        assert!(on.kept.iter().map(|file| file.name.as_str()).eq(user.map(|(name, _)| name)));
        for (name, bytes) in user {
            assert_eq!(std::fs::read(path(name)).required("preserved"), bytes);
        }
        // A valid-looking rule over the inspection limit must survive too.
        {
            let mut large = std::fs::File::create(path("large.d")).required("large output");
            let rule = b"large.o: /pkg/foo.c";
            large.write_all(rule).required("rule");
            let padding = [b' '; 65536];
            for _ in 0..255 {
                large.write_all(&padding).required("padding");
            }
            large.write_all(&padding[rule.len() - 1..]).required("one byte over");
        }
        let large = super::collect_outputs(&dir, &c, true, alloc).required("oversized output");
        assert!(large.kept.iter().any(|file| file.name == "large.d" && file.len == 16 * 1024 * 1024 + 1));
        assert!(path("large.d").exists());
        std::fs::remove_dir_all(root).required("cleanup");
    }

    /// The librocksdb.a stop (an 810 MB archive read whole into a 1 GiB arena): a 64 MiB file,
    /// written here in 1 MiB chunks, is recorded with its length and streamed digest while the
    /// digest arena's HIGH-WATER MARK (`StoredOutputs::peak`, the arena's `used()` after the
    /// last file: the most it ever held) stays under 1 MiB, within 240 s; only the private copy
    /// enters the area. Expected line:
    /// `test native_script::stored_tests::a_64_mib_file_is_stored_through_under_1_mib ... ok`.
    #[test]
    fn a_64_mib_file_is_stored_through_under_1_mib() {
        const MIB: usize = 1 << 20;
        let started = Instant::now();
        let (root, out, files) = folders("big");
        let mut expected = blaze_sha256::Sha256::new();
        {
            let mut file = std::fs::File::create(format!("{out}/librocksdb.a")).required("the big file");
            let mut chunk = vec![0u8; MIB];
            for i in 0..64u32 {
                let salt = i.wrapping_mul(2_654_435_761).to_le_bytes()[0];
                for (at, byte) in chunk.iter_mut().enumerate() {
                    *byte = at.to_le_bytes()[0] ^ salt;
                }
                expected.update(&chunk);
                file.write_all(&chunk).required("a chunk");
            }
        }
        let expected = expected.finish();
        let alloc = blaze_own::testing::heap().alloc();
        let mut outputs = Outputs::new_in("/target/debug/build/librocksdb-sys-0/out", alloc);
        let stored = store(&out, &files, &mut outputs);
        let in_area = std::fs::metadata(format!("{files}/{}", blaze_hex::Hex(&expected))).map(|m| m.len());
        let left = std::path::Path::new(&format!("{out}/librocksdb.a")).exists();
        _ = std::fs::remove_dir_all(&root);
        let stored = stored.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(stored.files, 1);
        let expected_len = 64 * u64::try_from(MIB).required("MiB fits a file length");
        assert_eq!(stored.bytes, expected_len);
        assert!(stored.peak > 0, "the digest went through the arena (the check ran)");
        assert!(stored.peak < MIB, "the digest arena's high-water mark is {} bytes", stored.peak);
        assert!(stored.peak <= DIGEST_ARENA);
        let file = outputs.stored_file("librocksdb.a").required("the archive is a stored file");
        assert_eq!((file.len, file.mode, file.sha256), (expected_len, FileMode::Plain, expected));
        assert!(outputs.files.is_empty(), "nothing of it is held inline");
        assert_eq!(in_area.ok(), Some(expected_len), "its bytes are in the area under its digest");
        assert!(left, "the run retains its own inode until cleanup");
        assert!(started.elapsed() < Duration::from_secs(240), "took {:?}", started.elapsed());
    }

    /// Rule 26 and rule 25: a small file and one in a folder are recorded, the record encodes,
    /// opens and lists them back equal, the area holds their bytes equal under their digests,
    /// and a second run from another folder writes the same record bytes (the area already
    /// holding both digests, it leaves them in place). An executable file keeps its bit.
    #[cfg(unix)]
    #[test]
    fn small_files_round_trip_through_the_area() {
        let (root, out, files) = folders("small");
        std::fs::create_dir_all(format!("{out}/sub")).required("a sub folder");
        std::fs::write(format!("{out}/bindings.rs"), b"pub const X: u32 = 1;\n").required("a file");
        std::fs::write(format!("{out}/sub/tool"), b"#!/bin/sh\n").required("a file");
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(format!("{out}/sub/tool"), std::fs::Permissions::from_mode(0o755)).required("its mode");
        }
        let alloc = blaze_own::testing::heap().alloc();
        let record = |out: &str| {
            let mut outputs = Outputs::new_in("/target/debug/build/x-0/out", alloc);
            let stored = store(out, &files, &mut outputs).unwrap_or_else(|e| panic!("{e}"));
            let mut bytes = super::GuardedVec::new_in(alloc);
            outputs.encode_into(&mut bytes);
            (stored, bytes)
        };
        let (first, bytes) = record(&out);
        let opened = OutputsRef::open(&bytes).required("the record opens");
        let listed: std::vec::Vec<(std::string::String, u64, FileMode, [u8; 32])> = opened.stored().map(|f| (f.name.to_owned(), f.len, f.mode, *f.sha256)).collect();
        let area = |sha: &[u8; 32]| std::fs::read(format!("{files}/{}", blaze_hex::Hex(sha))).required("the stored file in the area");
        let read_back: std::vec::Vec<std::vec::Vec<u8>> = listed.iter().map(|f| area(&f.3)).collect();

        // The same files from a second folder: the same record.
        let again = root.join("out2");
        std::fs::create_dir_all(again.join("sub")).required("a second folder");
        std::fs::write(again.join("bindings.rs"), b"pub const X: u32 = 1;\n").required("a file");
        std::fs::write(again.join("sub/tool"), b"#!/bin/sh\n").required("a file");
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(again.join("sub/tool"), std::fs::Permissions::from_mode(0o755)).required("its mode");
        }
        let (second, bytes_again) = record(again.to_str().required("a UTF-8 path"));
        _ = std::fs::remove_dir_all(&root);

        assert_eq!((first.files, first.present), (2, 0));
        assert_eq!((second.files, second.present), (2, 2), "the area held both digests already");
        assert_eq!(bytes, bytes_again, "two runs from two folders write equal record bytes");
        assert_eq!(listed.iter().map(|f| (f.0.as_str(), f.1, f.2)).collect::<std::vec::Vec<_>>(), [("bindings.rs", 22, FileMode::Plain), ("sub/tool", 10, FileMode::Executable)]);
        assert_eq!(read_back, [b"pub const X: u32 = 1;\n".to_vec(), b"#!/bin/sh\n".to_vec()]);
        let mut sha = blaze_sha256::Sha256::new();
        sha.update(b"pub const X: u32 = 1;\n");
        assert_eq!(listed[0].3, sha.finish());
    }

    #[cfg(unix)]
    #[test]
    fn area_refuses_equal_length_corruption_and_links_to_the_right_bytes() {
        let (root, out, files) = folders("corrupt-area");
        let source = root.join("out/input");
        std::fs::write(&source, b"abc").required("input");
        let target = std::path::Path::new(&files).join(format!("{}", blaze_hex::Hex(&blaze_sha256::digest(b"abc"))));
        let alloc = blaze_own::testing::heap().alloc();
        let try_store = || store(&out, &files, &mut Outputs::new_in("/out", alloc));
        std::fs::write(&target, b"xyz").required("corruption");
        assert!(try_store().is_err());
        std::fs::remove_file(&target).required("remove");
        std::os::unix::fs::symlink(&source, &target).required("link");
        assert!(try_store().is_err());
        std::fs::remove_dir_all(root).required("cleanup");
    }

    /// A link left in `OUT_DIR` is refused naming it (its target is not the script's output);
    /// a folder is walked (the round-trip test stores `sub/tool`).
    #[cfg(unix)]
    #[test]
    fn a_link_in_out_dir_is_refused_by_name() {
        let (root, out, files) = folders("link");
        std::fs::write(format!("{out}/real.h"), b"int x;\n").required("a file");
        std::os::unix::fs::symlink(format!("{out}/real.h"), format!("{out}/alias.h")).required("a link");
        let alloc = blaze_own::testing::heap().alloc();
        let mut outputs = Outputs::new_in("/target/debug/build/x-0/out", alloc);
        let refused = store(&out, &files, &mut outputs);
        _ = std::fs::remove_dir_all(&root);
        let error = refused.expect_err("a link is refused");
        assert!(error.to_string().contains("alias.h"), "the refusal names the link: {error}");
        assert!(matches!(&error, NativeScriptError::NotAFile { name, .. } if name == "alias.h"), "{error:?}");
    }

    #[test]
    fn an_open_writer_cannot_change_published_bytes() {
        let (root, out, files) = folders("open-writer");
        let mut writer = std::fs::File::create(root.join("out/input")).required("create");
        writer.write_all(b"abc").required("write");
        let alloc = blaze_own::testing::heap().alloc();
        store(&out, &files, &mut Outputs::new_in("/out", alloc)).required("store");
        writer.write_all(b"def").required("append after publication");
        drop(writer);
        let leaf = blaze_hex::Hex(&blaze_sha256::digest(b"abc")).to_string();
        assert_eq!(std::fs::read(root.join("files").join(leaf)).required("stored bytes"), b"abc");
        std::fs::remove_dir_all(root).required("cleanup");
    }

    /// Streaming host-path scan rejects any kept `OUT_DIR` file embedding a forbidden host
    /// sysroot/linker path — including a path split across `CHUNK` boundaries — without buffering
    /// the whole file, while clean files pass through unchanged.
    #[test]
    fn store_out_dir_checked_rejects_host_path_across_chunk_boundary() {
        let (root, out, files) = folders("hostpath");
        let needle = "/nix/store/0123456789abcdef-glibc-2.44/lib";
        let split_at = super::CHUNK - 10;
        let mut payload = vec![b'A'; super::CHUNK + 128];
        payload[split_at..split_at + needle.len()].copy_from_slice(needle.as_bytes());
        std::fs::write(format!("{out}/leaked.so"), &payload).required("write leaked.so");

        let alloc = blaze_own::testing::heap().alloc();
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("fs root");
        let out_dir = crate::record::subdir_for_abs(&fs_root, &out).required("out dir");
        let listed = listed_under(&out_dir, &out, alloc).required("listed");
        let mut outputs = Outputs::new_in("/target/debug/build/x-0/out", alloc);
        let err = super::store_out_dir_checked(
            &fs_root,
            &out,
            &files,
            &listed,
            &mut outputs,
            FileLimits::DEFAULT,
            &[needle],
            alloc,
        )
        .expect_err("leaked host path across chunk boundary must be rejected");
        assert!(
            matches!(&err, NativeScriptError::HostPath { file, host } if file == "leaked.so" && host == needle),
            "expected HostPath(leaked.so, {needle}), got {err:?}"
        );

        assert_eq!(std::fs::read_dir(&files).required("area").count(), 0, "failed staging cleaned up");

        // Control: removing the leaked file and writing a clean file passes.
        std::fs::remove_file(format!("{out}/leaked.so")).required("rm leaked.so");
        std::fs::write(format!("{out}/clean.a"), b"!<arch>\nclean bytes\n").required("write clean.a");
        let listed_clean = listed_under(&out_dir, &out, alloc).required("listed clean");
        let mut clean_out = Outputs::new_in("/target/debug/build/x-0/out", alloc);
        let stored = super::store_out_dir_checked(
            &fs_root,
            &out,
            &files,
            &listed_clean,
            &mut clean_out,
            FileLimits::DEFAULT,
            &[needle],
            alloc,
        )
        .unwrap_or_else(|e| panic!("clean file must pass: {e}"));
        _ = std::fs::remove_dir_all(&root);
        assert_eq!(stored.files, 1);
    }

    #[test]
    fn linux_c_env_host_paths_are_normalized_in_stdout_and_rejected_in_kept_out_dir_files() {
        let alloc = blaze_own::testing::heap().alloc();

        let script_root = crate::script_sandbox::ScriptRoot::package();
        let render_stdout = |shelf_dir: &str, sysroot: &str, cfg_dir: &str, out_dir: &str, pkg_dir: &str| {
            let cfg_file = format!("{cfg_dir}/clang.cfg");
            let c = CInputs {
                shelf: Shelf { dir: shelf_dir, clang_major: "23" },
                sysroot_kind: Sysroot::LinuxHost,
                sysroot,
                sysroot_extra_reads: &[],
                linux_clang_cfg: Some(cfg_file.as_str()),
                out_dir,
                package: pkg_dir,
                seen: script_root.seen(),
                macos_min: "14.0",
            };
            let env = c_env(&c, alloc);
            let mut raw = std::string::String::new();
            for (k, v) in env.iter() {
                if matches!(k.as_str(), "CC" | "CXX" | "AR" | "LIBCLANG_PATH" | "CCC_OVERRIDE_OPTIONS" | "BINDGEN_EXTRA_CLANG_ARGS") {
                    raw.push_str(&format!("cargo:rustc-env={}={}\n", k.as_str(), v.as_str()));
                }
            }
            let pairs = with alloc = alloc { super::build_stdout_pairs(&[], &c, Some(cfg_dir), super::FactStdoutPaths::default(), "/out", "/package") };
            let mapped = map_paths(raw.as_bytes(), &pairs, alloc);
            std::string::String::from_utf8(mapped.as_slice().to_vec()).required("utf8")
        };

        let shelf_a = format!("/home/alice/{}/clang/abc", blaze_paths::home::TOOLCHAIN);
        let shelf_b = format!("/srv/ci-runner/{}/clang/abc", blaze_paths::home::TOOLCHAIN);
        let host_a = render_stdout(
            &shelf_a,
            "/nix/store/aaaa-glibc-dev",
            "/run/user/1000/blaze-clang-cfg-1",
            "/home/alice/.blaze/work/out",
            "/home/alice/repo/pkg",
        );
        let host_b = render_stdout(
            &shelf_b,
            "/nix/store/bbbb-glibc-dev",
            "/srv/ci-runner/.blaze/cfg-tmp/blaze-clang-cfg-9",
            "/srv/ci-runner/.blaze/work/out",
            "/srv/ci-runner/checkout/pkg",
        );
        assert_eq!(host_a, host_b, "Linux C env directives must normalize identically across hosts");
        assert!(!host_a.contains("/home/alice"), "stdout must not leak host home: {host_a}");
        assert!(!host_a.contains("/nix/store/"), "stdout must not leak Nix store path: {host_a}");
        assert!(!host_a.contains("/run/user/"), "stdout must not leak runtime cfg dir: {host_a}");
        assert!(host_a.contains("cargo:rustc-env=CC=/toolchain/clang/bin/clang\n"), "{host_a}");
        assert!(host_a.contains("cargo:rustc-env=CCC_OVERRIDE_OPTIONS=#^--config=/cfg/clang.cfg"), "{host_a}");
        assert!(host_a.contains("cargo:rustc-env=BINDGEN_EXTRA_CLANG_ARGS=--sysroot=/sdk -resource-dir /toolchain/clang/lib/clang/23\n"), "{host_a}");

        // Kept OUT_DIR files embedding CC, CCC_OVERRIDE_OPTIONS, or BINDGEN_EXTRA_CLANG_ARGS
        // must be refused by `store_out_dir_checked` with `NativeScriptError::HostPath`.
        let (root, out, files) = folders("linux-c-env-leak");
        let cfg_dir = "/run/user/1000/blaze-clang-cfg-42";
        let cfg_file = format!("{cfg_dir}/clang.cfg");
        let c = CInputs {
            shelf: Shelf { dir: &shelf_a, clang_major: "23" },
            sysroot_kind: Sysroot::LinuxHost,
            sysroot: "/nix/store/aaaa-glibc-dev",
            sysroot_extra_reads: &[],
            linux_clang_cfg: Some(cfg_file.as_str()),
            out_dir: &out,
            package: "/home/alice/repo/pkg",
            seen: script_root.seen(),
            macos_min: "14.0",
        };
        let env = c_env(&c, alloc);
        let forbidden = with alloc = alloc { super::build_forbidden_hosts(&c, Some(cfg_dir)) };
        let (_io, fs_root) = crate::record::native_fs_root_for_test(&root).required("fs root");
        let out_dir = crate::record::subdir_for_abs(&fs_root, &out).required("out dir");
        for var in ["CC", "CCC_OVERRIDE_OPTIONS", "BINDGEN_EXTRA_CLANG_ARGS"] {
            let val = env.iter().find(|(k, _)| k.as_str() == var).required("env var").1.as_str();
            let leaked_path = format!("{out}/leaked_{var}.rs");
            std::fs::write(&leaked_path, format!("pub const {var}: &str = {val:?};\n")).required("write leaked file");
            let listed = listed_under(&out_dir, &out, alloc).required("listed");
            let mut outputs = Outputs::new_in("/out", alloc);
            let err = super::store_out_dir_checked(&fs_root, &out, &files, &listed, &mut outputs, FileLimits::DEFAULT, forbidden.as_slice(), alloc)
                .unwrap_err();
            assert!(
                matches!(&err, NativeScriptError::HostPath { file, .. } if file == &format!("leaked_{var}.rs")),
                "{var} in kept OUT_DIR file must be refused with HostPath, got {err:?}"
            );
            std::fs::remove_file(&leaked_path).required("cleanup leaked file");
        }
        _ = std::fs::remove_dir_all(&root);
    }

    /// Causal regression test (Rule 23 + Rule 25): scripts like `blaze-std/build.rs` that echo
    /// `RUSTC` or `CARGO` into `cargo::rustc-env=` must produce identical, path-independent
    /// directives across runs with different per-run ephemeral fact-shim keys (including confined
    /// `certify_member_reads` runs) so certification succeeds with narrow `rerun-if-changed` reads
    /// instead of falling back to hashing the whole workspace.
    #[test]
    fn build_stdout_pairs_normalizes_ephemeral_fact_shim_rustc_and_cargo_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        let script_root = crate::script_sandbox::ScriptRoot::member("crates/blaze-std").required("member root");
        let c = CInputs {
            shelf: Shelf { dir: "/home/u/shelf/clang/abc", clang_major: "23" },
            sysroot_kind: Sysroot::LinuxHost,
            sysroot: "/usr",
            sysroot_extra_reads: &[],
            linux_clang_cfg: None,
            out_dir: "/home/u/work/check/out/run-1",
            package: "/repo/crates/blaze-std",
            seen: script_root.seen(),
            macos_min: "14.0",
        };
        let render = |run_key: &str| {
            let folder = format!("/home/u/work/check/facts/{run_key}");
            let rustc = format!("{folder}/bin/rustc");
            let cargo = format!("{folder}/bin/cargo");
            let raw = format!(
                "cargo::rustc-env=BSTD_RUSTC={rustc}\ncargo::rustc-env=TOOL_CARGO={cargo}\ncargo::rustc-env=FACTS_DIR={folder}/log\ncargo::rerun-if-changed=build.rs\n"
            );
            let pairs = with alloc = alloc {
                super::build_stdout_pairs(
                    &[],
                    &c,
                    None,
                    super::FactStdoutPaths {
                        rustc: Some(rustc.as_str()),
                        cargo: Some(cargo.as_str()),
                        facts_folder: Some(folder.as_str()),
                    },
                    "/out",
                    "/workspace/crates/blaze-std",
                )
            };
            map_paths(raw.as_bytes(), &pairs, alloc)
        };

        let first_run = render("deadbeef-1001-1");
        let cert_run = render("deadbeef-cert-1001-2");
        let first_str = core::str::from_utf8(first_run.as_slice()).required("utf8");
        let cert_str = core::str::from_utf8(cert_run.as_slice()).required("utf8");
        assert_eq!(first_str, cert_str, "first run and confined certification run must emit byte-identical stdout");
        assert_eq!(
            first_str,
            "cargo::rustc-env=BSTD_RUSTC=rustc\ncargo::rustc-env=TOOL_CARGO=cargo\ncargo::rustc-env=FACTS_DIR=/blaze/facts/log\ncargo::rerun-if-changed=build.rs\n"
        );
    }

    /// Issue #723: macOS Seatbelt allows `/bin/bash`, `/bin/sh`, and `/bin/zsh` heredocs (`<<EOF`)
    /// from a read-only `cwd` with `TMPDIR=<OUT_DIR>/.blaze-tmp` and
    /// `TMPPREFIX=<OUT_DIR>/.blaze-tmp/zsh`, while STILL denying arbitrary writes to
    /// `/private/var/tmp/evil.txt` and `/private/tmp/evil.txt`, and excluding `.blaze-tmp` from
    /// stored `OUT_DIR` outputs.
    #[cfg(target_os = "macos")]
    blaze_sim::kind_test! {
        process fn macos_seatbelt_allows_shell_heredocs_and_denies_arbitrary_var_tmp_writes() {
            let (root, out, _files) = folders("heredoc-723");
            let ro_pkg = root.join("pkg");
            std::fs::create_dir_all(&ro_pkg).required("read-only package cwd");
            let ro_pkg_str = ro_pkg.to_str().required("utf8 pkg path").to_owned();
            let tmp_dir = format!("{out}/{BLAZE_TMP_DIR}");
            std::fs::create_dir_all(&tmp_dir).required("create .blaze-tmp");
            let zsh_prefix = format!("{tmp_dir}/zsh");

            let alloc = blaze_own::testing::heap().alloc();
            let mut sh_helpers = super::GuardedVec::new_in(alloc);
            let mut sh_reads = super::GuardedVec::new_in(alloc);
            crate::script::append_posix_sh_confinement(&mut sh_helpers, &mut sh_reads);
            if !sh_helpers.iter().any(|p| p == "/bin/cat") {
                sh_helpers.push("/bin/cat".to_owned());
            }
            let helper_refs: std::vec::Vec<&str> = sh_helpers.iter().map(std::string::String::as_str).collect();

            let (world, out_root) = native_world(std::path::Path::new(&out)).required("native world");
            let run_shell = |shell: &str, script_body: &str| -> (Exit, std::string::String, std::string::String) {
                let spawner = world.need_host().and_then(|h| h.spawner()).required("spawner");
                let clock = world.need_clock().required("clock");
                let cx = world.cx(Duration::from_secs(60), TASK_FRAME).required("cx");

                let tree = RootKind::Tree { tree: Digest([7; 32]) };
                let (root_list, spellings, out_id) = with alloc = alloc {
                    let mut root_list = Scratch::new();
                    let mut spellings = Scratch::<'_, &str>::new();
                    root_list.push(Root { name: "pkg", kind: tree });
                    spellings.push(&ro_pkg_str);
                    for dir in &sh_reads {
                        if !spellings.contains(&dir.as_str()) {
                            root_list.push(Root { name: "sh_read", kind: tree });
                            spellings.push(dir.as_str());
                        }
                    }
                    let out_id = RootId::from_index(root_list.len()).required("output root id");
                    root_list.push(Root { name: "OUT_DIR", kind: RootKind::Output });
                    spellings.push(&out);
                    (root_list, spellings, out_id)
                };
                let mounts: std::vec::Vec<Mount<'_>> = spellings
                    .iter()
                    .enumerate()
                    .map(|(i, s)| Mount { spelling: s.as_bytes(), root: RootId::from_index(i).required("mount root id") })
                    .collect();
                let roots = Roots::new(&root_list).required("roots");

                let env = [
                    ("PATH", "/bin"),
                    ("TMPDIR", tmp_dir.as_str()),
                    ("TMPPREFIX", zsh_prefix.as_str()),
                ];
                let args = ["-c", script_body];
                let spec = HermeticSpec::new(HermeticOpts {
                    program: Program::Stored { name: shell, digest: Digest([8; 32]), path: shell },
                    args: &args,
                    env: &env,
                    roots,
                    mounts: &mounts,
                    cwd: &ro_pkg_str,
                    helpers: &helper_refs,
                    helper_folders: &[],
                    channels: &[],
                    clock: ClockSpec::NeverAsks,
                    seed: 0,
                    budget: Budget { cpu: Duration::from_secs(10), memory: 1 << 32, steps: None },
                    deadline: Deadline::after(clock.now().since_start(), Duration::from_secs(30)),
                    streams: HermeticStreams { stdout: Capture::Keep { most: 1 << 16 }, stderr: Capture::Keep { most: 1 << 16 } },
                    level: Level::Inputs,
                    report: ReportSpec::WholeRoots,
                })
                .required("hermetic spec");
                let out_dir = OutDir { alloc, root: out_id, folder: &out, dir: blaze_own::Share::share(&out_root), package_root: None };
                let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock });
                let held = guard(hermetic.run(&cx, &spec, &out_dir, alloc).required("hermetic run"), alloc);
                let ran = &held.0;
                (
                    ran.exit,
                    std::string::String::from_utf8_lossy(&ran.stdout).into_owned(),
                    std::string::String::from_utf8_lossy(&ran.stderr).into_owned(),
                )
            };

            // 1. /bin/bash heredoc succeeds from read-only cwd.
            let (exit, stdout, stderr) = run_shell("/bin/bash", "cat <<EOF\nhello\nEOF");
            assert_eq!(exit, Exit::Exited(0), "bash heredoc failed: stderr={stderr:?}");
            assert_eq!(stdout, "hello\n");

            // 2. /bin/sh heredoc succeeds from read-only cwd.
            let (exit, stdout, stderr) = run_shell("/bin/sh", "cat <<EOF\nhello-sh\nEOF");
            assert_eq!(exit, Exit::Exited(0), "sh heredoc failed: stderr={stderr:?}");
            assert_eq!(stdout, "hello-sh\n");

            // 3. /bin/zsh heredoc succeeds via TMPPREFIX inside <OUT_DIR>/.blaze-tmp.
            let (exit, stdout, stderr) = run_shell("/bin/zsh", "cat <<EOF\nhello-zsh\nEOF");
            assert_eq!(exit, Exit::Exited(0), "zsh heredoc failed: stderr={stderr:?}");
            assert_eq!(stdout, "hello-zsh\n");

            // 4. Writing to $TMPDIR inside <OUT_DIR>/.blaze-tmp succeeds AND is excluded from `listed_under`.
            let (exit, _, stderr) = run_shell("/bin/bash", "echo scratch > \"$TMPDIR/scratch.txt\"");
            assert_eq!(exit, Exit::Exited(0), "write to $TMPDIR failed: stderr={stderr:?}");
            assert!(std::path::Path::new(&format!("{tmp_dir}/scratch.txt")).is_file());
            let listed = listed_under(&out_root, &out, alloc).required("listed_under");
            assert!(listed.is_empty(), ".blaze-tmp files must be excluded from OUT_DIR listing: {listed:?}");

            // 5. Security invariant: arbitrary writes to /private/var/tmp/evil.txt MUST STILL BE DENIED.
            let evil = format!("/private/var/tmp/blaze-evil-723-{}.txt", std::process::id());
            let _ = std::fs::remove_file(&evil);
            let (exit, _, stderr) = run_shell("/bin/bash", &format!("echo bad > {evil}"));
            assert_ne!(exit, Exit::Exited(0), "evil write to /private/var/tmp must be denied");
            assert!(stderr.contains("Operation not permitted"), "expected Seatbelt EPERM, got stderr={stderr:?}");
            assert!(!std::path::Path::new(&evil).exists(), "evil file must not exist");

            // 6. Security invariant: writes to /private/tmp/evil.txt MUST STILL BE DENIED.
            let evil_tmp = format!("/private/tmp/blaze-evil-723-{}.txt", std::process::id());
            let _ = std::fs::remove_file(&evil_tmp);
            let (exit, _, stderr) = run_shell("/bin/bash", &format!("echo bad > {evil_tmp}"));
            assert_ne!(exit, Exit::Exited(0), "evil write to /private/tmp must be denied");
            assert!(stderr.contains("Operation not permitted"), "expected Seatbelt EPERM, got stderr={stderr:?}");
            assert!(!std::path::Path::new(&evil_tmp).exists(), "evil tmp file must not exist");

            let _ = std::fs::remove_dir_all(&root);
        }
    }

    #[test]
    fn script_roots_and_mounts_handle_more_than_255_folders_and_enforce_cap() {
        let alloc = blaze_own::testing::heap().alloc();
        let all_glob = [blaze_roots::Glob::new("**").required("glob")];
        let mut owned_reads = with alloc = alloc { Scratch::with_capacity(300) };
        with alloc = alloc {
            for i in 0..300usize {
                let mut s = guard(CapString::from_str("/usr/include/sysroot-"), alloc);
                let digits = [
                    b'0' + u8::try_from((i / 100) % 10).unwrap_or(0),
                    b'0' + u8::try_from((i / 10) % 10).unwrap_or(0),
                    b'0' + u8::try_from(i % 10).unwrap_or(0),
                ];
                if let Ok(tail) = core::str::from_utf8(&digits) {
                    s.0.push_str(tail);
                }
                owned_reads.push(s);
            }
        }
        let mut read_refs = with alloc = alloc { Scratch::with_capacity(300) };
        with alloc = alloc {
            for s in owned_reads.iter() {
                read_refs.push(s.0.as_str());
            }
        }

        // Unconfined mode with 300 distinct folders + OUT_DIR (301 total roots).
        let built = (with alloc = alloc {
            super::build_script_roots_and_mounts(
                read_refs.as_slice(),
                None,
                None,
                &all_glob,
                "/tmp/out",
                ContentId([0x11; 32]),
            )
        })
        .ok()
        .required("300 read folders + OUT_DIR must succeed");
        assert!(built.roots.len() == 301);
        assert!(built.mounts.len() == 301);
        assert!(built.output == blaze_roots::RootId(300));
        let roots = blaze_roots::Roots::new(&built.roots).required("Roots::new must accept 301 roots");
        let mounts = blaze_roots::Mounts::new(&built.mounts, Some(b"/tmp/out"), &roots)
            .required("Mounts::new must accept 301 mounts");
        // Mounts::resolve requires an allocator-bearing output vector.
        let mut rel = blaze_own::Vec::new_in(alloc);
        assert!(
            mounts.resolve(b"/usr/include/sysroot-299/bits.h", 4096, &mut rel)
                == Ok(blaze_roots::RootId(299))
        );
        assert!(rel.as_slice() == b"bits.h");

        // Confined mode with 300 distinct folders + confined workspace + OUT_DIR (302 total roots).
        let confined_files = ["src/lib.rs"];
        let confined = super::ConfinedFiles { workspace: "/work/pkg", files: &confined_files };
        let built_confined = (with alloc = alloc {
            super::build_script_roots_and_mounts(
                read_refs.as_slice(),
                None,
                Some(confined),
                &all_glob,
                "/tmp/out",
                ContentId([0x22; 32]),
            )
        })
        .ok()
        .required("confined mode with 300 read folders must succeed");
        assert!(built_confined.roots.len() == 302);
        assert!(built_confined.package_root.map(|(id, _)| id) == Some(blaze_roots::RootId(300)));
        assert!(built_confined.output == blaze_roots::RootId(301));
        let roots_c = blaze_roots::Roots::new(&built_confined.roots).required("Roots::new confined");
        assert!(blaze_roots::Mounts::new(&built_confined.mounts, Some(b"/work/pkg"), &roots_c).is_ok());

        // Negative control: MOST_ROOTS read folders + OUT_DIR (= MOST_ROOTS + 1) must fail cleanly.
        let mut over_owned = with alloc = alloc { Scratch::with_capacity(blaze_roots::MOST_ROOTS) };
        with alloc = alloc {
            for i in 0..blaze_roots::MOST_ROOTS {
                    let mut s = guard(CapString::from_str("/r/d"), alloc);
                    let digits = [
                        b'0' + u8::try_from((i / 10000) % 10).unwrap_or(0),
                        b'0' + u8::try_from((i / 1000) % 10).unwrap_or(0),
                        b'0' + u8::try_from((i / 100) % 10).unwrap_or(0),
                        b'0' + u8::try_from((i / 10) % 10).unwrap_or(0),
                        b'0' + u8::try_from(i % 10).unwrap_or(0),
                    ];
                    if let Ok(tail) = core::str::from_utf8(&digits) {
                        s.0.push_str(tail);
                    }
                    over_owned.push(s);
                }
        }
        let mut over_refs = with alloc = alloc { Scratch::with_capacity(blaze_roots::MOST_ROOTS) };
        with alloc = alloc {
            for s in over_owned.iter() {
                over_refs.push(s.0.as_str());
            }
        }

        let err = (with alloc = alloc {
            super::build_script_roots_and_mounts(
                over_refs.as_slice(),
                None,
                None,
                &all_glob,
                "/tmp/out",
                ContentId([0x33; 32]),
            )
        })
        .err()
        .required("MOST_ROOTS read folders + OUT_DIR must exceed cap");
        assert!(
            err == super::ScriptRootsError::Roots(blaze_roots::RootsError::TooMany { most: blaze_roots::MOST_ROOTS })
        );
    }
}

pub(crate) fn remove(root: &bstd::fs::Dir<bstd::fs::ReadWrite>, folder: &str, name: &str) -> Result<(), NativeScriptError> {
    let io = root.world();
    let failed = |why: std::string::String| NativeScriptError::Files { folder: folder.to_owned(), why };
    let cx = io.cx(Duration::from_secs(60), TASK_FRAME).map_err(|e| failed(e.to_string()))?;
    let path = bstd::path::Path::new(name).map_err(|e| failed(e.to_string()))?;
    root.remove(&cx, &path, Durable::No).map_err(|e| failed(format!("{name}: {e}")))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScriptRootsError {
    ConfinedOverlap,
    Roots(blaze_roots::RootsError),
}

struct ScriptRootsMounts<'a, 's> {
    roots: Scratch<'a, Root<'s>>,
    mounts: Scratch<'a, Mount<'s>>,
    output: RootId,
    package_root: Option<(RootId, &'s [&'s str])>,
}

fn build_script_roots_and_mounts<'a, 's>(
    reads: &[&'s str],
    facts_folder: Option<&str>,
    confined: Option<ConfinedFiles<'s>>,
    all_glob: &'s [blaze_roots::Glob<'s>],
    out_dir: &'s str,
    key: ContentId,
) -> Result<ScriptRootsMounts<'a, 's>, ScriptRootsError> using alloc: Alloc<'a> {
    let tree = RootKind::Tree { tree: Digest(key.0) };
    let mut roots = Scratch::new();
    let mut spellings = Scratch::new();
    let mut mounted = std::collections::BTreeSet::new();
    for &folder in reads {
        // One mount a spelling: a folder named twice (a tool's and the shelf's) is one root.
        // The fact shim's folder is a channel, not a root (below).
        if Some(folder) != facts_folder && mounted.insert(folder) {
            RootId::from_index(roots.len()).map_err(ScriptRootsError::Roots)?;
            roots.push(Root { name: "a folder a native build script reads", kind: tree });
            spellings.push(folder);
        }
    }
    let mut package_root: Option<(RootId, &'s [&'s str])> = None;
    if let Some(confined) = confined {
        // Directory grants include their descendants. An ancestor grant
        // would invalidate the file-by-file proof for this workspace.
        let workspace = Path::new(confined.workspace);
        if mounted.iter().copied().chain(facts_folder).chain(core::iter::once(out_dir))
            .any(|folder| workspace.starts_with(folder))
        {
            return Err(ScriptRootsError::ConfinedOverlap);
        }
        let id = RootId::from_index(roots.len()).map_err(ScriptRootsError::Roots)?;
        roots.push(Root { name: "confined workspace files", kind: RootKind::Package { globs: all_glob } });
        spellings.push(confined.workspace);
        package_root = Some((id, confined.files));
    }
    let output = RootId::from_index(roots.len()).map_err(ScriptRootsError::Roots)?;
    roots.push(Root { name: "OUT_DIR", kind: RootKind::Output });
    spellings.push(out_dir);
    let mut mounts = Scratch::with_capacity(spellings.len());
    for (at, &spelling) in spellings.iter().enumerate() {
        let id = RootId::from_index(at).map_err(ScriptRootsError::Roots)?;
        mounts.push(Mount { spelling: spelling.as_bytes(), root: id });
    }
    Ok(ScriptRootsMounts { roots, mounts, output, package_root })
}

/// A native build script's budget (D177 requires one; native_sandbox held none but the
/// deadline). CPU: the deadline times [`NativeBudget::cpus`], since a script's group (make,
/// clang) runs that many at once; on Linux `RLIMIT_CPU` holds each process of the group alone,
/// on macOS the meter reads the script's own process. Memory: address space on Linux (each
/// process alone), the script's footprint on macOS; 16 GiB is past every C compile met
/// (librocksdb-sys's largest clang stays under 2 GiB) and under every supported machine.
pub(crate) struct NativeBudget {
    cpus: u32,
    memory: u64,
}

pub(crate) const NATIVE_BUDGET: NativeBudget =NativeBudget { cpus: 16, memory: 16 << 30 };

impl NativeBudget {
    pub(crate) fn of(&self, deadline: Duration) -> Budget {
        Budget { cpu: deadline.saturating_mul(self.cpus), memory: self.memory, steps: None }
    }
}

/// `OUT_DIR` as the hermetic run's output root: listed with digests after the run, emptied
/// after a stopped one. When a certification run mounts the workspace as a [`RootKind::Package`],
/// `package_root` holds that root's id and its admitted relative file paths.
pub(crate) struct OutDir<'d> {
    pub(crate) alloc: Alloc<'d>,
    pub(crate) root: RootId,
    pub(crate) folder: &'d str,
    pub(crate) dir: bstd::fs::Dir<bstd::fs::ReadWrite>,
    pub(crate) package_root: Option<(RootId, &'d [&'d str])>,
}

impl OutDir<'_> {
    fn refused(&self, op: FilesOp, error: Option<&std::io::Error>) -> Fault {
        let code = error.and_then(std::io::Error::raw_os_error).and_then(|code| u16::try_from(code).ok()).unwrap_or(0);
        Fault::Files(FilesError { op, root: self.root, code })
    }
}

impl RootFiles for OutDir<'_> {
    fn package_files(&self, root: RootId, each: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        let Some((expected, files)) = self.package_root else {
            return Err(Fault::Files(FilesError { op: FilesOp::PackageFiles, root, code: 0 }));
        };
        if root != expected {
            return Err(Fault::Files(FilesError { op: FilesOp::PackageFiles, root, code: 0 }));
        }
        for &rel in files {
            let path = RelPath::new(rel, blaze_roots::Limits::SHIPPED.most_path)
                .map_err(|_| Fault::Files(FilesError { op: FilesOp::PackageFiles, root, code: 0 }))?;
            each(path, Digest([0; 32]), 0)?;
        }
        Ok(())
    }

    fn seen(&self, root: RootId, _: RelPath<'_>) -> Result<Seen, Fault> {
        Err(Fault::Files(FilesError { op: FilesOp::Seen, root, code: 0 }))
    }

    fn read_output(&self, _: RelPath<'_>, _: u32, _: &mut CapVec<u8>) -> Result<(), Fault> using alloc: Alloc<'_> {
        Err(self.refused(FilesOp::ReadOutput, None))
    }

    /// Every plain file, its BLAKE3 streamed through one buffer. A link or another kind is not
    /// listed here: [`store_out_dir`] refuses it by name next ([`NativeScriptError::NotAFile`]).
    fn list_output(&self, each: &mut dyn FnMut(RelPath<'_>, Digest, u64) -> Result<(), Fault>) -> Result<(), Fault> {
        use std::io::Read as _;
        let listed = listed_under_out_dir(&self.dir, self.folder, self.alloc).map_err(|_| self.refused(FilesOp::ListOutput, None))?;
        let mut buf = GuardedVec::new_in(self.alloc);
        buf.resize(CHUNK, 0u8);
        for file in listed.iter().filter(|file| file.kind == bstd::fs::EntryKind::File) {
            let path = RelPath::new(&file.name, blaze_roots::Limits::SHIPPED.most_path).map_err(|_| self.refused(FilesOp::ListOutput, None))?;
            let failed = |e| self.refused(FilesOp::ListOutput, Some(&e));
            let (opened, meta) = crate::include_reads::open_artifact(&Path::new(self.folder).join(&file.name)).map_err(failed)?;
            let limit = meta.len().checked_add(1).ok_or_else(|| self.refused(FilesOp::ListOutput, None))?;
            let mut opened = opened.take(limit);
            let mut hasher = bstd::digest::Blake3::new();
            loop {
                let n = opened.read(&mut buf).map_err(|e| self.refused(FilesOp::ListOutput, Some(&e)))?;
                if n == 0 {
                    break;
                }
                hasher.update(buf.get(..n).ok_or_else(|| self.refused(FilesOp::ListOutput, None))?);
            }
            crate::include_reads::verify_unchanged(&opened, &meta).map_err(failed)?;
            each(path, Digest(hasher.finalize()), meta.len())?;
        }
        Ok(())
    }

    fn clear_output(&self) -> Result<(), Fault> {
        std::fs::remove_dir_all(self.folder).map_err(|e| self.refused(FilesOp::ClearOutput, Some(&e)))?;
        std::fs::create_dir(self.folder).map_err(|e| self.refused(FilesOp::ClearOutput, Some(&e)))
    }
}

/// Resolves and caches the real macOS `dsymutil` binary (never the `/usr/bin/dsymutil` xcrun shim)
/// so `configure` scripts that compile+link `conftest.c` with `-g` succeed under hermetic confinement.
fn pinned_dsymutil_paths() -> Option<&'static (std::string::String, std::string::String)> {
    static CACHE: std::sync::OnceLock<Option<(std::string::String, std::string::String)>> = std::sync::OnceLock::new();
    CACHE
        .get_or_init(|| {
            let candidate = std::path::Path::new("/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin/dsymutil");
            let path = if candidate.is_file() {
                Some(candidate.to_path_buf())
            } else {
                std::process::Command::new("/usr/bin/xcrun")
                    .args(["--find", "dsymutil"])
                    .output()
                    .ok()
                    .filter(|o| o.status.success())
                    .map(|o| std::path::PathBuf::from(std::string::String::from_utf8_lossy(&o.stdout).trim()))
            }?;
            let real = std::fs::canonicalize(&path).ok()?;
            let dir = real.parent()?;
            Some((dir.to_str()?.to_owned(), real.to_str()?.to_owned()))
        })
        .as_ref()
}

struct CollectedOutputs<'a> {
    kept: GuardedVec<'a, Listed>,
    headers: GuardedVec<'a, (std::string::String, [u8; 32])>,
    other_reads: usize,
}

/// A dependency may step back inside its mount, but never through its root.
fn dependency_under(path: &Path, root: &str) -> Option<std::string::String> {
    use std::path::Component;
    if root.is_empty() {
        return None;
    }
    let Ok(relative) = path.strip_prefix(root) else { return None };
    let mut name = std::string::String::new();
    for part in relative.components() {
        match part {
            Component::Normal(part) => {
                if !name.is_empty() {
                    name.push('/');
                }
                let segment = part.to_str()?;
                if segment.contains([':', '\\']) || segment.chars().any(char::is_control) {
                    return None;
                }
                name.push_str(segment);
            }
            Component::ParentDir => {
                if name.is_empty() {
                    return None;
                }
                name.truncate(name.rfind('/').unwrap_or(0));
            }
            Component::CurDir => {}
            Component::Prefix(_) | Component::RootDir => return None,
        }
    }
    (!name.is_empty()).then_some(name)
}

/// Split off the object's Make rule. Other formats (including binary files,
/// D source and unrelated Make rules) belong to the script.
fn clang_rule<'s>(c: &CInputs<'_>, name: &str, bytes: &'s [u8]) -> Option<(&'s str, &'s str)> {
    let Ok(text) = core::str::from_utf8(bytes) else { return None };
    let mut lines = text.split_inclusive('\n');
    let mut end = 0;
    loop {
        let line = lines.next()?;
        end += line.len();
        if !line.trim_end_matches(['\r', '\n']).ends_with('\\') {
            break;
        }
    }
    let primary = text.get(..end)?;
    let (target, deps) = primary.split_once(": ")?;
    if text.contains('\0') || target.contains(['\n', '\r']) || deps.contains(':') {
        return None;
    }
    let target = target.replace("\\ ", " ");
    let target = Path::new(&target);
    let target = target.strip_prefix(".").unwrap_or(target);
    let relative = Path::new(name);
    let parent = target.parent()?;
    if !matches!(target.extension()?.to_str()?, "o" | "obj" | "bc" | "s" | "pch")
        || target.file_stem() != relative.file_stem()
        || !(parent.as_os_str().is_empty() || parent == relative.parent()? || parent == Path::new(c.out_dir).join(relative.parent()?))
    {
        return None;
    }
    Some((primary, text.get(end..)?))
}

fn clang_reads<'a>(
    c: &CInputs<'_>,
    name: &str,
    bytes: &[u8],
    alloc: Alloc<'a>,
) -> Option<GuardedVec<'a, GuardedString<'a>>> {
    let (primary, extra) = clang_rule(c, name, bytes)?;
    let mut read = GuardedVec::new_in(alloc);
    depfile_reads(primary, &mut read, alloc);
    if !extra.trim().is_empty() {
        // -MP emits empty rules only for prerequisites after the source.
        let headers: std::collections::HashSet<&str> = read.iter().skip(1).map(|word| word.as_str()).collect();
        for line in extra.lines().map(str::trim_end).filter(|line| !line.is_empty()) {
            let header = line.strip_suffix(':')?.replace("\\ ", " ");
            if !headers.contains(header.as_str()) {
                return None;
            }
        }
    }
    let recognized = read.iter().any(|word| {
        let path = Path::new(word.as_str());
        [c.package, c.out_dir, c.sysroot, c.shelf.dir].into_iter().chain(c.sysroot_extra_reads.iter().copied())
            .any(|root| dependency_under(path, root).is_some())
    });
    recognized.then_some(read)
}

fn collect_outputs<'a>(
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    c: &CInputs<'_>,
    injected_md: bool,
    alloc: Alloc<'a>,
) -> Result<CollectedOutputs<'a>, NativeScriptError> {
    let listed = listed_under_out_dir(root, c.out_dir, alloc)?;
    let world = root.world();
    let mut kept = GuardedVec::with_capacity_in(listed.len(), alloc);
    let mut headers = std::collections::BTreeSet::new();
    let mut header_bytes_left = TASK_FRAME;
    let mut other_reads = 0usize;
    for file in listed {
        // Larger .d outputs take the ordinary streamed storage path.
        if injected_md && file.kind == bstd::fs::EntryKind::File && file.name.ends_with(".d") && file.len <= 16 * 1024 * 1024 {
            let name = file.name.as_str();
            let failed = |why: std::string::String| NativeScriptError::Files { folder: c.out_dir.to_owned(), why: format!("{name}: {why}") };
            let cx = world.cx(Duration::from_secs(60), TASK_FRAME).map_err(|e| failed(e.to_string()))?;
            let path = bstd::path::Path::new(name).map_err(|e| failed(e.to_string()))?;
            let mut bytes = Bytes::new_in(cx.frame(), "a native build script's dependency file");
            // Probe one byte past the listed length so a growing file cannot
            // bypass the inspection limit or be parsed as a truncated rule.
            let len = usize::try_from(file.len).map_err(|_| failed("dependency file length overflow".to_owned()))?;
            let read_len = root.read_range_confined(&cx, &path, 0, len + 1, &mut bytes).map_err(|e| failed(e.to_string()))?;
            if read_len != len {
                return Err(failed("dependency file changed size during collection".to_owned()));
            }
            // Bound owned strings before parsing. Count prerequisites only:
            // escaped spaces stay in a word and continuations separate words.
            if len > MAX_TREE_ENTRIES * 2 {
                if let Some((_, deps)) = clang_rule(c, name, bytes.as_slice()).and_then(|(rule, _)| rule.split_once(": ")) {
                    let mut remaining = MAX_TREE_ENTRIES;
                    let mut in_word = false;
                    let mut chars = deps.chars().peekable();
                    while let Some(ch) = chars.next() {
                        if ch == '\\' && matches!(chars.peek().copied(), Some('\r' | '\n')) {
                            in_word = false;
                        } else if matches!(ch, ' ' | '\t' | '\r' | '\n') {
                            in_word = false;
                        } else {
                            if ch == '\\' && matches!(chars.peek().copied(), Some(' ' | '\t')) {
                                chars.next();
                            }
                            if !in_word {
                                remaining = remaining.checked_sub(1)
                                    .ok_or_else(|| failed("dependency file exceeds the word limit".to_owned()))?;
                                in_word = true;
                            }
                        }
                    }
                }
            }
            if let Some(read) = clang_reads(c, name, bytes.as_slice(), alloc) {
                for word in read.iter() {
                    let input = Path::new(word.as_str());
                    // Match sysroot_primary_read. A script can supply its own .d
                    // file, so it cannot nominate arbitrary files below /usr.
                    let header = dependency_under(input, c.sysroot)
                        .filter(|path| c.sysroot_kind != Sysroot::LinuxHost || path.starts_with("include/"));
                    if let Some(under) = header {
                        if !headers.contains(&under) {
                            if headers.len() >= MAX_TREE_ENTRIES {
                                return Err(failed("too many distinct sysroot headers".to_owned()));
                            }
                            header_bytes_left = header_bytes_left.checked_sub(under.len())
                                .ok_or_else(|| failed("sysroot header paths exceed the task frame".to_owned()))?;
                            headers.insert(under);
                        }
                    } else if input.is_absolute()
                        && ![c.package, c.out_dir, c.shelf.dir].into_iter().chain(c.sysroot_extra_reads.iter().copied())
                            .any(|root| dependency_under(input, root).is_some())
                    {
                        other_reads = other_reads.checked_add(1)
                            .ok_or_else(|| failed("dependency count overflow".to_owned()))?;
                    }
                }
                root.remove(&cx, &path, Durable::No).map_err(|e| failed(e.to_string()))?;
                continue;
            }
        }
        kept.push(file);
    }
    let mut ordered = GuardedVec::with_capacity_in(headers.len(), alloc);
    ordered.extend_from_iter(headers.into_iter().map(|name| (name, [0; 32])));
    Ok(CollectedOutputs { kept, headers: ordered, other_reads })
}

/// Runs `script` confined and makes its record's outputs.
pub fn run_script<'a>(script: &NativeScript<'_>, alloc: Alloc<'a>) -> Result<NativeScriptRun<'a>, NativeScriptError> {
    with alloc = alloc { run_script_in(script) }
}

fn push_exec<'s>(out: &mut CapVec<&'s str>, path: &'s str) using alloc: Alloc<'_> {
    if !out.iter().any(|existing| *existing == path) {
        out.push(path);
    }
}

fn run_script_in<'a>(script: &NativeScript<'_>) -> Result<NativeScriptRun<'a>, NativeScriptError> using alloc: Alloc<'a> {
    let c = &script.c;
    let program = || script.program.to_owned();
    let (shown_out, shown_package) = shown_folders(script.env, script.program)?;
    let mut manifest = guard(CapString::from_str(c.package), alloc);
    manifest.0.push_str("/Cargo.toml");

    // cargo's variables, the folders made real, and the job variables (`NUM_JOBS`, and
    // `CARGO_MAKEFLAGS` naming the command's jobserver: never keyed, `Env::for_run`); then the C
    // toolchain's; `PATH` empty (no program is found by searching), `TMPDIR` the `OUT_DIR` (the
    // only place it may write).
    let runs_out_dir = host_tools::runs_out_dir(script.host_tools);
    let xcode_dev_dir = if runs_out_dir && Path::new("/Applications/Xcode.app/Contents/Developer/usr/bin/gnumake").is_file() {
        Some("/Applications/Xcode.app/Contents/Developer/usr/bin")
    } else {
        None
    };
    // Apple's GNU Make 3.81 does not support GNU Make 4.4's `--jobserver-fds=fifo:...` syntax;
    // omit the fifo jobserver when Apple `make` (`gnumake`) is in play so `configure`/`make` succeed.
    let jobs = match (script.jobs, xcode_dev_dir) {
        (Some(server), None) => server.jobs(),
        (None, _) | (Some(_), Some(_)) => blaze_build_script::Jobs::One,
    };
    let run_env = script.env.for_run(jobs, alloc);
    let shim_rustc = script.facts.map(|facts| {
        with alloc = alloc {
            let mut path = guard(CapString::from_str(&facts.bin), alloc);
            path.0.push_str("/rustc");
            path
        }
    });
    let shim_cargo = script.facts.map(|facts| {
        with alloc = alloc {
            let mut path = guard(CapString::from_str(&facts.bin), alloc);
            path.0.push_str("/cargo");
            path
        }
    });
    // When `script.facts` is `Some` (all real runs), `RUSTC` and `CARGO` route directly through
    // `blaze-fact-shim` (`<facts.bin>/rustc`, `<facts.bin>/cargo`) without needing `/bin/sh` or a
    // shell wrapper (Rule 1 + Rule 9). Only when `script.facts` is `None` (standalone tests that
    // pass no fact shim) do we stage `pinned-rustc-<sha256>.sh`.
    let mut fallback_pinned_rustc = None;
    let mut sh_helpers = GuardedVec::new();
    let mut sh_reads = GuardedVec::new();
    if script.facts.is_none() {
        let shim_dir = Path::new(script.files).parent().ok_or_else(|| NativeScriptError::Files {
            folder: script.files.to_owned(),
            why: "the native file area has no parent directory to stage the pinned-rustc shim".to_owned(),
        })?;
        let host = run_env
            .vars
            .iter()
            .find(|(k, _)| k.as_str() == "HOST")
            .map_or("", |(_, v)| v.as_str());
        let target = run_env
            .vars
            .iter()
            .find(|(k, _)| k.as_str() == "TARGET")
            .map_or(host, |(_, v)| v.as_str());
        let pinned_rustc = crate::script::stage_pinned_rustc_shim_in(
            shim_dir,
            host,
            target,
            run_env.vars.iter().map(|(k, v)| (k.as_str(), v.as_str())),
        )
        .map_err(|err| match err {
            crate::script::PinnedRustcStageError::OpenStore { dir, mode } => NativeScriptError::Files {
                folder: dir.display().to_string(),
                why: format!("mode {mode:o} lets group or others write it, so no pinned-rustc shim is staged there"),
            },
            crate::script::PinnedRustcStageError::Io { path, why } => NativeScriptError::Files {
                folder: path.display().to_string(),
                why,
            },
        })?;
        let pinned_rustc_str = pinned_rustc
            .to_str()
            .ok_or_else(|| NativeScriptError::Files {
                folder: pinned_rustc.display().to_string(),
                why: "staged pinned-rustc shim path is not UTF-8".to_owned(),
            })?;
        crate::script::append_posix_sh_confinement(&mut sh_helpers, &mut sh_reads);
        fallback_pinned_rustc = Some(guard(CapString::from_str(pinned_rustc_str), alloc));
    }

    let toolchain = c_env(c, alloc);
    let mut cleaned_flags = Scratch::new();
    if runs_out_dir {
        for (name, value) in toolchain.iter() {
            if matches!(name.as_str(), "CFLAGS" | "CXXFLAGS") {
                // c_env appends the dependency flag after the path maps.
                // Preserve path components containing a similar substring.
                if let Some((before, after)) = value.as_str().rsplit_once(" -MD ") {
                    let mut s = guard(CapString::from_str(before), alloc);
                    s.0.push(' ');
                    s.0.push_str(after);
                    cleaned_flags.push((name.as_str(), s));
                }
            }
        }
    }
    // nm-row: each granted tool the table names by a variable, at its real path (tikv-jemalloc-
    // sys's configure: `NM=<shelf>/bin/llvm-nm`, never the machine's /usr/bin/nm shim).
    let tool_env = host_tools::tool_env(script.host_tools, c.shelf.dir, alloc);
    // `PATH`: empty, or exactly the folders of the granted host tools found by search (D71:
    // sha3-asm starts `Command::new("perl")` and reads no variable naming it, so the search must
    // find the granted path; any other program the search finds there is not granted and the
    // sandbox refuses its start). A tool named by a variable adds no folder.
    let mut path = guard(CapString::new(), alloc);
    let folders = host_tools::path_folders(script.host_tools, alloc);
    // D112 (N7): the fact shim's links come first: a probe is answered from the pins, never
    // by a granted folder's program of the same name.
    if let Some(facts) = script.facts {
        path.0.push_str(&facts.bin);
    }
    let dsymutil = if runs_out_dir && c.sysroot_kind == Sysroot::MacosSdk { pinned_dsymutil_paths() } else { None };
    if let Some((dsym_dir, _)) = dsymutil {
        if !path.0.is_empty() {
            path.0.push(':');
        }
        path.0.push_str(dsym_dir.as_str());
    }
    for folder in folders.iter() {
        if !path.0.is_empty() {
            path.0.push(':');
        }
        path.0.push_str(folder);
    }
    let mut tmp_dir = guard(CapString::from_str(c.out_dir), alloc);
    tmp_dir.0.push('/');
    tmp_dir.0.push_str(BLAZE_TMP_DIR);
    let mut zsh_tmp_prefix = guard(CapString::from_str(tmp_dir.0.as_str()), alloc);
    zsh_tmp_prefix.0.push_str("/zsh");

    let mut vars = Scratch::new();
    let mut saw_rustc = false;
    let mut saw_cargo = false;
    for (name, value) in run_env.vars.iter() {
        // `RUSTC` and `CARGO` route through the keyed fact shim (never ambient host rustc/cargo, rule 1).
        let value = match name.as_str() {
            "OUT_DIR" => c.out_dir,
            "CARGO_MANIFEST_DIR" => c.package,
            "CARGO_MANIFEST_PATH" => manifest.0.as_str(),
            "RUSTC" => {
                saw_rustc = true;
                shim_rustc.as_ref().map(|path| path.0.as_str())
                    .or(fallback_pinned_rustc.as_ref().map(|path| path.0.as_str()))
                    .unwrap_or(value.as_str())
            }
            "CARGO" => {
                saw_cargo = true;
                shim_cargo.as_ref().map(|path| path.0.as_str()).unwrap_or(value.as_str())
            }
            _ => value.as_str(),
        };
        vars.push((name.as_str(), value));
    }
    if !saw_rustc {
        if let Some(rustc_path) = shim_rustc.as_ref().or(fallback_pinned_rustc.as_ref()) {
            vars.push(("RUSTC", rustc_path.0.as_str()));
        }
    }
    if !saw_cargo {
        if let Some(cargo_path) = shim_cargo.as_ref() {
            vars.push(("CARGO", cargo_path.0.as_str()));
        }
    }
    let mut injected_md = false;
    for (name, value) in toolchain.iter() {
        let val = cleaned_flags.iter().find(|(key, _)| *key == name.as_str())
            .map_or(value.as_str(), |(_, flags)| flags.0.as_str());
        injected_md |= !runs_out_dir && !c.shelf.dir.is_empty() && matches!(name.as_str(), "CFLAGS" | "CXXFLAGS")
            && val.split_ascii_whitespace().any(|flag| flag == "-MD");
        vars.push((name.as_str(), val));
    }
    for (name, value) in tool_env.iter() {
        vars.push((name.as_str(), value.as_str()));
    }
    vars.push(("PATH", path.0.as_str()));
    vars.push(("TMPDIR", tmp_dir.0.as_str()));
    vars.push(("TMPPREFIX", zsh_tmp_prefix.0.as_str()));
    // Hermetic deterministic output for `vergen` / `smolgen` build scripts (zero ambient `git`).
    vars.push(("VERGEN_IDEMPOTENT", "true"));
    if xcode_dev_dir.is_some() {
        vars.push(("DEVELOPER_DIR", "/Applications/Xcode.app/Contents/Developer"));
    }
    if let Some(facts) = script.facts {
        vars.push((fact_shim::FOLDER_VAR, facts.folder.as_str()));
    }

    // D112: a script granted a tool that runs what the script built under OUT_DIR (sh running
    // configure's test programs) or linking against a split Linux libc root needs the pinned
    // linker (`lld`/`ld.lld`/`ld64.lld`); only `runs_out_dir` may start what is under OUT_DIR.
    let linux_cfg_dir: Option<&str> = c.linux_clang_cfg.and_then(|cfg| cfg.rsplit_once('/').map(|(dir, _)| dir)).filter(|dir| !dir.is_empty());
    let staged_ld_lld = linux_cfg_dir
        .map(|dir| {
            with alloc = alloc {
                let mut path = guard(CapString::from_str(dir), alloc);
                path.0.push_str("/ld.lld");
                path
            }
        })
        .filter(|path| Path::new(path.0.as_str()).exists());
    let needs_linker = runs_out_dir || c.sysroot_kind == Sysroot::LinuxHost;
    let linker: &[&str] = if needs_linker { &["bin/ld64.lld", "bin/ld.lld", "bin/lld"] } else { &[] };
    let mut exec = Scratch::new();
    if !c.shelf.dir.is_empty() {
        for name in ["bin/clang-23", "bin/clang", "bin/clang++", "bin/llvm-ar"].iter().chain(linker) {
            let mut path = guard(CapString::from_str(c.shelf.dir), alloc);
            path.0.push('/');
            path.0.push_str(name);
            // Linux Landlock opens every plan path (`O_PATH`) when building the ruleset; skip shelf
            // binaries absent on disk (e.g. empty test shelves or platform-specific linkers) without
            // weakening confinement.
            if Path::new(path.0.as_str()).exists() {
                exec.push(path);
            }
        }
    }
    // Each tool and the programs it starts itself (perl's piped `open`: /bin/sh, /bin/bash), at
    // their real paths: a shelf row's (nm-row: nm, the shelf's llvm-nm) under the shelf.
    for tool in script.host_tools {
        for program in tool.programs_in(c.shelf.dir, alloc) {
            if Path::new(program.as_str()).exists() {
                exec.push(guard(CapString::from_str(program.as_str()), alloc));
            }
        }
    }
    let exec = {
        let mut out = Scratch::new();
        for path in exec.iter() {
            push_exec(&mut out, path.0.as_str());
        }
        if let Some(ld_lld) = staged_ld_lld.as_ref().map(|path| path.0.as_str()) {
            push_exec(&mut out, ld_lld);
        }
        if let Some((_, dsym_bin)) = dsymutil {
            push_exec(&mut out, dsym_bin.as_str());
        }
        if xcode_dev_dir.is_some() {
            push_exec(&mut out, "/Applications/Xcode.app/Contents/Developer/usr/bin/gnumake");
        }
        if runs_out_dir && Path::new("/usr/bin/cmp").is_file() {
            push_exec(&mut out, "/usr/bin/cmp");
        }
        // The fact shim (N7), started through its links (`rustc`, `cargo`, `pkg-config`, `sw_vers`).
        if let Some(facts) = script.facts {
            push_exec(&mut out, facts.shim.as_str());
            for link in facts.links.iter() {
                push_exec(&mut out, link.as_str());
            }
        }
        // Standalone tests passing `facts: None` still get the staged pinned-rustc shell shim.
        if let Some(pinned_rustc_str) = fallback_pinned_rustc.as_ref().map(|path| path.0.as_str()) {
            push_exec(&mut out, pinned_rustc_str);
            for helper in sh_helpers.iter() {
                push_exec(&mut out, helper.as_str());
            }
        }
        out
    };
    let primary_sysroot_read = sysroot_primary_read(c);
    let mut reads = Scratch::new();
    if script.confined.is_none() {
        reads.push(c.package);
    }
    if !c.shelf.dir.is_empty() {
        reads.push(c.shelf.dir);
    }
    reads.push(primary_sysroot_read.0.as_str());
    // Linux Landlock split sysroot roots (`<sdk_extra>/include`, `sdk_lib`, `sdk_rpaths`,
    // external `sdk_dynamic_linker`, keyed FHS/GCC files) and staged `clang.cfg` folder
    // (deduplicated in `spellings`).
    reads.extend_from_slice(c.sysroot_extra_reads);
    if let Some(cfg_dir) = linux_cfg_dir {
        reads.push(cfg_dir);
    }
    if let Some((dsym_dir, _)) = dsymutil {
        reads.push(dsym_dir.as_str());
    }
    if let Some(dev_bin) = xcode_dev_dir {
        reads.push(dev_bin);
    }
    reads.extend_from_slice(script.reads);
    for tool in script.host_tools {
        for folder in tool.read_folders() {
            reads.push(folder);
        }
    }
    for folder in sh_reads.iter() {
        reads.push(folder.as_str());
    }
    let out_only = [c.out_dir];
    let exec_under: &[&str] = if runs_out_dir { &out_only } else { &[] };

    // D177: the run is a hermetic spec at `Level::Inputs`. Each read folder is a tree root
    // named by the key; `OUT_DIR` the output root; the jobserver's fifo and the fact shim's
    // folder channels (neither an input nor an output: tokens, and questions the record keeps
    // by `native_facts::reads`); the granted programs helpers; `OUT_DIR` a helper folder when a
    // tool runs what the script built there (D112).
    let out_err = |why: &str| NativeScriptError::Output { program: program(), why: why.to_owned() };
    let roots_err = |e: blaze_roots::RootsError| NativeScriptError::Output { program: program(), why: format!("its roots: {e:?}") };
    let all_glob = [blaze_roots::Glob::new("**").map_err(|_| out_err("invalid confined glob"))?];
    let facts_folder = script.facts.map(|facts| facts.folder.as_str());
    let built = (with alloc = alloc {
        build_script_roots_and_mounts(
            reads.as_slice(),
            facts_folder,
            script.confined,
            &all_glob,
            c.out_dir,
            script.key,
        )
    })
    .map_err(|err| match err {
        ScriptRootsError::ConfinedOverlap => out_err("confined workspace overlaps another mount"),
        ScriptRootsError::Roots(e) => roots_err(e),
    })?;
    let package_root = built.package_root;
    let output = built.output;
    let mounts = built.mounts;
    let roots = Roots::new(&built.roots).map_err(roots_err)?;
    let mut channels = Scratch::new();
    if let Some(facts) = script.facts {
        channels.push(facts.folder.as_str());
    }
    if let Some(server) = script.jobs {
        channels.push(server.fifo());
    }
    // The environment in one spelling: sorted by name, a later pair of one name replacing an
    // earlier (the toolchain's and the run's own variables are pushed after cargo's, and were
    // the ones a started process saw: std's `Command::env` in native_sandbox.rs kept the last
    // too). Variable for variable what native_sandbox.rs's start was given (the same `vars`,
    // built above unchanged by the D177 move):
    // - every pair of `script.env` (cargo's: `TARGET`, `HOST`, `PROFILE`, `OPT_LEVEL`, `DEBUG`,
    //   `RUSTC`, `CARGO_PKG_*`, `CARGO_CFG_*`, `CARGO_FEATURE_*`, `DEP_*`, ...), with `OUT_DIR`,
    //   `CARGO_MANIFEST_DIR` and `CARGO_MANIFEST_PATH` made the real folders;
    // - the job variables (`Env::for_run`): `NUM_JOBS`, and `CARGO_MAKEFLAGS` with a jobserver;
    // - the C toolchain's (`c_env`: `CC`, `CXX`, `AR`, `CFLAGS`, `CXXFLAGS`, `SDKROOT`,
    //   `MACOSX_DEPLOYMENT_TARGET`, `LIBCLANG_PATH`, `BINDGEN_EXTRA_CLANG_ARGS`,
    //   `LANG=C`, `LC_ALL=C`, `SOURCE_DATE_EPOCH=0`, `TZ=UTC0`, `ZERO_AR_DATE=1`);
    // - each granted tool's variable (`host_tools::tool_env`, `NM`, ...);
    // - `PATH` (the fact shim's links, then the granted tools' folders), `TMPDIR` (`OUT_DIR`),
    //   and the fact shim's folder variable when it is used.
    // The fact-shim test (tests/native_fact_shim.rs) asserts what the confined script saw.
    vars.as_mut_slice().sort_by(|a: &(&str, &str), b| a.0.cmp(b.0));
    let mut env: Scratch<'_, (&str, &str)> = Scratch::new();
    for &pair in vars.iter() {
        match env.last_mut() {
            Some(last) if last.0 == pair.0 => *last = pair,
            Some(_) | None => env.push(pair),
        }
    }
    let clock = match env.iter().find(|(name, _)| *name == "SOURCE_DATE_EPOCH") {
        // A value that is no decimal leaves the spec's own check to refuse it by name.
        Some((_, value)) => value.parse::<u64>().map_or(ClockSpec::NeverAsks, |unix_secs| ClockSpec::Fixed { unix_secs }),
        None => ClockSpec::NeverAsks,
    };
    let world = script.fs_root.world();
    let out_root = subdir_for_abs(script.fs_root, c.out_dir)
        .map_err(|e| NativeScriptError::Files { folder: c.out_dir.to_owned(), why: crate::record::home_why_str(&e.why).to_owned() })?;
    let no_host = |missing: bstd::io::Missing| NativeScriptError::NoHost { program: program(), capability: missing.capability };
    let spawner = world.need_host().and_then(|host| host.spawner()).map_err(no_host)?;
    let driver_clock = world.need_clock().map_err(no_host)?;
    let deadline = Deadline::after(driver_clock.now().since_start(), script.deadline);
    let cx = world
        .cx(script.deadline.saturating_add(Duration::from_secs(60)), TASK_FRAME)
        .map_err(|e| NativeScriptError::Files { folder: c.out_dir.to_owned(), why: e.to_string() })?;
    let hermetic = Hermetic::new(HermeticCapOpts { spawner, clock: driver_clock });
    let most_stream = u32::try_from(script.limits.output)
        .map_err(|_| NativeScriptError::Output { program: program(), why: format!("an output limit of {} bytes is past what a stream keeps (4 GiB)", script.limits.output) })?;
    let output_limits = OutputLimits {
        line: usize::try_from(script.limits.line).map_err(|_| out_err("line limit exceeds address space"))?,
        output: usize::try_from(most_stream).map_err(|_| out_err("output limit exceeds address space"))?,
    };
    let file_limits = FileLimits {
        bytes: script.limits.out_dir_bytes,
        files: usize::try_from(script.limits.out_dir_files).map_err(|_| out_err("file count exceeds address space"))?,
    };
    let spec = HermeticSpec::new(HermeticOpts {
        program: Program::Stored { name: script.program, digest: Digest(script.key.0), path: script.program },
        args: &[],
        env: &env,
        roots,
        mounts: &mounts,
        cwd: c.package,
        helpers: &exec,
        helper_folders: exec_under,
        channels: &channels,
        clock,
        seed: 0,
        budget: NATIVE_BUDGET.of(script.deadline),
        deadline,
        streams: HermeticStreams { stdout: Capture::Keep { most: most_stream }, stderr: Capture::Keep { most: most_stream } },
        level: Level::Inputs,
        report: ReportSpec::WholeRoots,
    })
    .map_err(|error| NativeScriptError::Refused { program: program(), fault: error.fault })?;
    let files = OutDir { alloc, root: output, folder: c.out_dir, dir: blaze_own::Share::share(&out_root), package_root };
    // Lent before the child starts, ended after it and its process group are gone (the run
    // kills the group): a token it kept comes back by count (jobserver.rs).
    let lent = match script.jobs {
        Some(server) => Some(server.lend().map_err(|error| NativeScriptError::Jobs { program: program(), error })?),
        None => None,
    };
    // Create scratch only once setup has succeeded. A failed mkdir drops the jobserver lease.
    std::fs::create_dir_all(tmp_dir.0.as_str()).map_err(|e| NativeScriptError::Files {
        folder: tmp_dir.0.as_str().to_owned(),
        why: format!("creating per-script temp dir: {e}"),
    })?;
    let started = Instant::now();
    let ran = hermetic.run(&cx, &spec, &files, alloc).map(|run| guard(run, alloc));
    // Attempt both teardown operations before returning any failure.
    let cleanup = std::fs::remove_dir_all(tmp_dir.0.as_str());
    let returned = lent.map(|loan| loan.end()).transpose();
    if let Err(error) = cleanup {
        if error.kind() != std::io::ErrorKind::NotFound {
            let mut why = format!("removing script scratch directory: {error}");
            if let Err(run) = &ran {
                why.push_str(&format!("; run failed: {run}"));
            }
            if let Err(jobs) = &returned {
                why.push_str(&format!("; returning jobserver tokens: {jobs:?}"));
            }
            return Err(NativeScriptError::Files { folder: tmp_dir.0.as_str().to_owned(), why });
        }
    }
    returned.map_err(|error| NativeScriptError::Jobs { program: program(), error })?;
    let held = ran.map_err(|error| NativeScriptError::Refused { program: program(), fault: error.fault })?;
    let ran = &held.0;
    let wall = started.elapsed();
    if ran.exit != Exit::Exited(0) {
        // `cc` passes the compiler's own messages on as `cargo:warning=` lines on standard
        // output: they come first, then standard error's end.
        let out = std::string::String::from_utf8_lossy(&ran.stdout);
        let err = std::string::String::from_utf8_lossy(&ran.stderr);
        let warned = out.lines().filter(|l| l.contains("warning=") && (l.contains("error") || l.contains("fatal")));
        let mut warnings = GuardedVec::with_capacity(10);
        warnings.extend_from_iter(warned.take(10));
        let mut tail = GuardedVec::with_capacity(30);
        tail.extend_from_iter(err.lines().rev().chain(warnings.iter().rev().copied()).take(30));
        tail.reverse();
        let mut out_tail = GuardedVec::with_capacity(10);
        out_tail.extend_from_iter(out.lines().rev().take(10));
        out_tail.reverse();
        // What confined it, rendered again from the same spec (one plan, one rendering).
        let confinement = bstd::procs::hermetic::confinement(&spec, &files, alloc)
            .map_err(|fault| NativeScriptError::Refused { program: program(), fault })?;
        let confinement = guard(confinement, alloc);
        let gave_no_reason = matches!(ran.exit, Exit::Signaled(_)) || (ran.stdout.is_empty() && ran.stderr.is_empty());
        return Err(NativeScriptError::Failed {
            program: program(),
            exit: ran.exit,
            stderr: tail.join("\n"),
            stdout: out_tail.join("\n"),
            confinement: bstd::procs::hermetic::confinement_digest(&confinement.0),
            profile: gave_no_reason.then(|| std::string::String::from_utf8_lossy(&confinement.0).into_owned()),
        });
    }

    let mut rerun_if_changed = GuardedVec::new();
    // Real host paths may shrink during remapping. Outputs::read applies
    // the configured line limit to the resulting record below.
    let raw_limits = OutputLimits { line: output_limits.output, ..output_limits };
    let lines = blaze_build_script::instr::lines(&ran.stdout, raw_limits)
        .map_err(|e| NativeScriptError::Output { program: program(), why: format!("{e:?}") })?;
    for (_, line) in lines {
        if let blaze_build_script::instr::Line::Instr(_, blaze_build_script::instr::Instr::RerunIfChanged(path)) = line {
            rerun_if_changed.push(GuardedString::from_str(path));
        }
    }

    // The laid trees first (brief N8): they are the most specific folders; then `OUT_DIR`, then
    // the package, then ephemeral fact-shim paths (`RUSTC`/`CARGO`/facts folder), then on Linux
    // any host-specific C toolchain / sysroot / `clang.cfg` roots.
    let fact_paths = FactStdoutPaths {
        rustc: shim_rustc.as_ref().map(|path| path.0.as_str()).or(fallback_pinned_rustc.as_ref().map(|path| path.0.as_str())),
        cargo: shim_cargo.as_ref().map(|path| path.0.as_str()),
        facts_folder,
    };
    let pairs = with alloc = alloc { build_stdout_pairs(script.shown, c, linux_cfg_dir, fact_paths, shown_out, shown_package) };
    // The capture bound covers the input. If a spelling can expand, account
    // for map_paths' first match at each byte before allocating its result.
    if pairs.iter().any(|(real, shown)| !real.is_empty() && shown.len() > real.len()) {
        let mut remaining = ran.stdout.as_slice();
        let mut room = output_limits.output;
        while let Some((_, tail)) = remaining.split_first() {
            let (rest, len) = pairs.iter().find_map(|(real, shown)| {
                if real.is_empty() {
                    return None;
                }
                remaining.strip_prefix(real.as_bytes()).map(|rest| (rest, shown.len()))
            }).unwrap_or((tail, 1));
            room = room.checked_sub(len).ok_or_else(|| out_err("remapped stdout exceeds the output limit"))?;
            remaining = rest;
        }
    }
    let stdout = map_paths(&ran.stdout, &pairs, alloc);
    let mut outputs = Outputs::read(&stdout, shown_out, output_limits, alloc).map_err(|e| NativeScriptError::Output { program: program(), why: format!("{e:?}") })?;

    let CollectedOutputs { kept, mut headers, other_reads } = collect_outputs(&out_root, c, injected_md, alloc)?;
    // On `Sysroot::LinuxHost`, reject any kept output file in `OUT_DIR` that embeds a host
    // toolchain, `clang.cfg`, or sysroot/linker path (e.g. `CC`, `CCC_OVERRIDE_OPTIONS`,
    // `BINDGEN_EXTRA_CLANG_ARGS`, or Nix store `RPATH`/`PT_INTERP`), so path-independent keys
    // can never cache machine-specific output bytes (Rule 25).
    let forbidden_hosts = with alloc = alloc { build_forbidden_hosts(c, linux_cfg_dir) };
    store_out_dir_checked(script.fs_root, c.out_dir, script.files, &kept, &mut outputs, file_limits, forbidden_hosts.as_slice(), alloc)?;
    if !headers.is_empty() {
        let sys_root = subdir_for_abs(script.fs_root, c.sysroot)
            .map_err(|e| NativeScriptError::Files { folder: c.sysroot.to_owned(), why: crate::record::home_why_str(&e.why).to_owned() })?;
        for (under, digest) in headers.iter_mut() {
            let sys_cx = world.cx(Duration::from_secs(60), TASK_FRAME).map_err(|e| NativeScriptError::Files { folder: c.sysroot.to_owned(), why: e.to_string() })?;
            let path = bstd::path::Path::new(under).map_err(|e| NativeScriptError::Files { folder: c.sysroot.to_owned(), why: e.to_string() })?;
            let mut bytes = Bytes::new_in(sys_cx.frame(), "a sysroot header a native script's compile read");
            sys_root.read_all(&sys_cx, &path, &mut bytes).map_err(|e| NativeScriptError::Files { folder: c.sysroot.to_owned(), why: format!("{under}: {e}") })?;
            *digest = blaze_sha256::digest(bytes.as_slice());
        }
    }
    let mut keyed = GuardedVec::with_capacity(headers.len());
    keyed.extend_from_iter(headers.iter().map(|(p, d)| (p.as_str(), *d)));
    let digest = headers_digest(&mut keyed);
    Ok(NativeScriptRun { outputs, rerun_if_changed, headers: digest, headers_read: headers.len(), other_reads, stderr: GuardedVec::from_slice(&ran.stderr), wall })
}
