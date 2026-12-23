//! A build script's deferred C requests run as tasks (design A, c.md D174 "Existing crates"):
//! one object a task, one archive a task, each a record written once, never the script again.
//!
//! `check` runs a C script as wasm with [`crate::CMode::Deferred`]: every native tool spawn is
//! answered without running and kept, in spawn order, as its argv joined by NUL
//! ([`OutputsRef::c_requests`]). `run` and `test` need the archives those requests would have
//! made. This module is the part of that which does no IO:
//!
//! - [`Request`]: one recorded spawn read into a typed request: an object compile, an archive
//!   append, a process tree (`sh configure`, `make`: one task for the whole tree), or a probe
//!   that `run` never repeats (`-E`, `-?`, a flag check whose object nothing archives);
//! - [`plan`]: the tasks a set of demanded archives needs: each archive's members, each member
//!   the one compile that wrote it; and the script's assumptions, the compiles no `ar` request
//!   names, each discharged once ([`Plan`]). Compiles of an archive not asked for are not
//!   tasks (rule 77). Each compile reads `OUT_DIR` as the state it saw at its spawn
//!   (outputs.rs, THE C INPUTS), through [`Todays`];
//! - the keys: [`pre_key`] (the object's inputs known before the work),
//!   [`object_key`] (the next branch selected by today's dependencies), [`archive_key`];
//! - [`write_archive`]: blaze's own `ar`, deterministic (rule 25);
//! - [`run_crate`]: the reference driver of one crate's tasks over the seams the caller hands
//!   in: the [`CCompiler`] strategy (rule 78: `ShelfClang` now, `Cfront` later), the store, the
//!   file area and today's file facts. The command's driver runs the same phases
//!   ([`look`], [`admit`], [`archive`]) with its misses compiled in parallel.
//!
//! WHY THE MODE IS IN NO KEY HERE. The script's record (scripts.rs, `MODE = Check`) is the same
//! record for `check`, `run` and `test`: it holds the requests, never their outputs. The objects
//! and archives are records of their own, asked only by `run` and `test`; `check` never asks
//! for them, so a `check` after a `run` re-runs nothing and leaves the script's record as it was.
//!
//! THE OBJECT'S KEY. Its inputs known before the work ([`pre_key`]): the compiler's identity
//! (the pinned clang's digest and the strategy), the SDK's identity (its version and build, never
//! its folder), the target, the language, the cooked argv (every path a fixed guest spelling:
//! `/package`, the guest `OUT_DIR`, a dependency's guest `OUT_DIR`, the guest sysroot), and the
//! source's digest. The headers it reads are known only after: they are its read list. A record
//! is written once (the store refuses other bytes at a key), so the read list is kept as a
//! PATH SET at the pre key. Hashing that node's key, paths and today's facts selects a child
//! directly. The child is an object, or another path set when the new inputs changed what was
//! read. Distinct edits branch independently, with no scan of sibling histories. Each leaf
//! depends on every input of the compile which published it, including folder listings for
//! possible shadowing. Evicting a blob leaves its exact rebuild obligation at that leaf.
//!
//! Nothing here reads a clock, a path of the host or the environment (rule 75).

#![blaze::sans_io]

use blaze_ids::{ContentId, Hasher};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::Alloc;

use crate::guarded::{GuardedString, GuardedVec, Scratch, dedup_sorted};
use crate::instr::SearchKind;
use crate::outputs::OutputsRef;

/// The domain of every key here; a change to what a key covers takes the next number.
pub const FORM: &str = "blaze-build-script c tasks 3";

/// Maximum depth of one dependency walk. Sibling branches consume no depth.
pub const PATH_SETS: u32 = 4096;

/// The most requests one script's record may hold that a plan reads (rule 18).
pub const MOST_REQUESTS: usize = 1 << 16;

/// How many of the first lines of a failed compile's standard error an error keeps.
pub const ERROR_LINES: usize = 12;

// ---------------------------------------------------------------------------------------------
// Requests

/// A C language a compile is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lang {
    C = 1,
    Cxx = 2,
    /// `.S`: assembly through the C preprocessor.
    AsmCpp = 3,
    /// `.s`: assembly as written.
    Asm = 4,
}

/// The driver a compile was spawned as: the pinned `clang` or `clang++` (c_request.rs
/// `pinned_name`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Driver {
    Clang = 1,
    ClangXx = 2,
}

/// One object compile, borrowed from the request's text: `args` is every argument but the
/// program, `-c`, `-o <output>` and the source, in order.
#[derive(Debug)]
pub struct Compile<'a, 'b> {
    /// Its index among the record's requests.
    pub request: u32,
    /// The `OUT_DIR` state it saw ([`OutputsRef::c_state`]): its paths under the guest
    /// `OUT_DIR` are that state's files, never the script's last.
    pub state: u32,
    pub driver: Driver,
    pub lang: Lang,
    /// The source's guest path.
    pub source: &'b str,
    /// The object's guest path, under the guest `OUT_DIR`.
    pub output: &'b str,
    pub args: GuardedVec<'a, &'b str>,
    /// Guest header search directories and explicit sysroots, in compiler argument order.
    pub searched: GuardedVec<'a, &'b str>,
}

/// One `ar` append: the archive's guest path and the members' guest paths, in order.
#[derive(Debug)]
pub struct Append<'a, 'b> {
    pub request: u32,
    pub archive: &'b str,
    /// `r` replaces a member with the same basename. `q` always appends.
    pub replace: bool,
    pub members: GuardedVec<'a, &'b str>,
}

/// A recorded spawn, typed.
#[derive(Debug)]
pub enum Request<'a, 'b> {
    /// `cc -c`: one object, one task.
    Object(Compile<'a, 'b>),
    /// `ar q`/`ar r`: members put in an archive; the archive is one task.
    Archive(Append<'a, 'b>),
    /// A process tree (`sh configure`, `make`, `cmake`, `perl`): its grain is the whole tree,
    /// one task for all of a script's tree requests in order (tikv-jemalloc-sys).
    Tree { request: u32 },
    /// A probe answered at the script's run (`-E`, `-?`, `--version`, `ar s`, `xcrun`): never
    /// repeated by `run`. A flag check is an [`Request::Object`] nothing archives.
    Probe { request: u32 },
}

/// Why a recorded request is refused by name (rule 3: never guessed past).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RequestWhy {
    /// The text holds no program.
    Empty,
    /// An MSVC (`cl.exe`) form (`-Fo`, `-nologo`, `/Gy`): the script took the compiler for
    /// MSVC because a probe was answered wrongly (`cc -?` must fail: facts.rs). Its record must
    /// be made again with the probes answered as clang answers them.
    ClStyle,
    /// A flag no compile of this module's table takes (`ADMITTED`), or one it refuses
    /// (`REFUSED`: a plugin, a profile read, a temp file kept, a second config).
    UnknownFlag,
    /// A flag whose value is empty (`-mmacosx-version-min=`: the script's environment lacked
    /// `MACOSX_DEPLOYMENT_TARGET`).
    EmptyValue,
    /// A flag that takes a value is the last argument.
    NoValue,
    /// An absolute path outside every guest root (`/package`, `OUT_DIR`, a dependency's
    /// `OUT_DIR`, the guest sysroot), or one that climbs with `..`, or a relative path.
    HostPath,
    /// The object is not under the guest `OUT_DIR`.
    OutputOutside,
    /// Two sources in one compile.
    TwoSources,
    /// An object compile with no source.
    NoSource,
    /// A source whose extension names no language this module compiles.
    UnknownSource,
    /// `ar` with an operation other than `q`, `r` or `s` (`t`, `x`, `d`, ...).
    ArOperation,
}

impl core::fmt::Display for RequestWhy {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            RequestWhy::Empty => "it names no program",
            RequestWhy::ClStyle => "it is an MSVC (`cl.exe`) form: a probe was answered as MSVC answers it, and the script's record must be made again",
            RequestWhy::UnknownFlag => "the C tasks take no such flag (c_tasks.rs `ADMITTED`, `REFUSED`)",
            RequestWhy::EmptyValue => "its value is empty, and only a define (`-DNAME=`) may be",
            RequestWhy::NoValue => "it takes a value and is the last argument",
            RequestWhy::HostPath => {
                "it is a path under no root the compile is given (the package, OUT_DIR, a dependency's OUT_DIR, the sysroot), a relative path, or one that climbs with `..`"
            }
            RequestWhy::OutputOutside => "the object is not under the guest OUT_DIR",
            RequestWhy::TwoSources => "it is a second source of one compile",
            RequestWhy::NoSource => "it requests an object without a source",
            RequestWhy::UnknownSource => "no language this module compiles has its extension",
            RequestWhy::ArOperation => "it is an `ar` operation other than `q`, `r` or `s`",
        })
    }
}

/// A request refused: its index, the argument at fault (its index in the argv) and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RequestError {
    pub request: u32,
    pub arg: u32,
    pub why: RequestWhy,
}

/// A refused request in words (rule 19): which request, its argv joined by spaces with the
/// argument at fault between `>>` and `<<`, and why. `text` is the request's recorded text
/// (its argv joined by NUL, [`OutputsRef::c_requests`]).
pub struct RefusedRequest<'t> {
    pub error: RequestError,
    pub text: &'t str,
}

impl core::fmt::Display for RefusedRequest<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let RequestError { request, arg, why } = self.error;
        let Ok(index) = usize::try_from(arg) else {
            return write!(f, "request {request}, argument {arg} outside address space: {why}");
        };
        let fault = self.text.split('\0').nth(index).unwrap_or("");
        write!(f, "request {request}, argument {arg} `{fault}`: {why}: ")?;
        for (at, part) in self.text.split('\0').enumerate() {
            if at > 0 {
                f.write_str(" ")?;
            }
            if at == index {
                write!(f, ">>{part}<<")?;
            } else {
                f.write_str(part)?;
            }
        }
        Ok(())
    }
}

/// The recorded text of `error`'s request; empty when the record holds no such request.
fn request_text<'b>(outputs: &OutputsRef<'b>, error: &RequestError) -> &'b str {
    let Ok(index) = usize::try_from(error.request) else { return "" };
    outputs.c_requests().nth(index).unwrap_or("")
}

/// Where a guest path is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GuestRoot<'b> {
    Package,
    Out,
    /// A `links` dependency's tree, named by its whole spelling: its guest `OUT_DIR`
    /// (`<builds>/<name>/out`, `DEP_*_INCLUDE`) or the tree it was served
    /// (`<deps>/<links>`, dep_paths.rs `DepMount::Tree`).
    Dep(&'b str),
    Sysroot,
}

/// The guest spellings of the roots a request may name: what the script was shown.
#[derive(Clone, Copy, Debug)]
pub struct GuestRoots<'g> {
    /// The package's mount (`/package` for a dependency, D96).
    pub package: &'g str,
    /// The script's guest `OUT_DIR` ([`OutputsRef::out_dir`]).
    pub out: &'g str,
    /// The folder every crate's build folder is under (`/target/debug/build`): a dependency's
    /// `OUT_DIR` is `<builds>/<name>/out`.
    pub builds: &'g str,
    /// Where a reading script sees each `links` producer's served tree
    /// (dep_paths.rs [`crate::dep_paths::DEPS_ROOT`]): `<deps>/<links>`.
    pub deps: &'g str,
    /// The guest sysroot the script's `SDKROOT` names (a fixed spelling, never the host's).
    pub sysroot: &'g str,
}

impl<'g> GuestRoots<'g> {
    /// Writers and readers of the same output are joined by exact spelling.
    /// A second spelling would let an overwrite evade the plan's writer check.
    fn output_file(&self, path: &str) -> bool {
        self.root_of(path) == Some(GuestRoot::Out)
            && path.strip_prefix(self.out).and_then(|rest| rest.strip_prefix('/')).is_some_and(crate::outputs::valid_output_name)
    }

    /// The root `path` is under, or `None` (a host path, a relative one, or one with `..`).
    pub fn root_of<'b>(&self, path: &'b str) -> Option<GuestRoot<'b>> {
        if !path.starts_with('/') || !crate::instr::valid_guest_path(path) {
            return None;
        }
        if under(path, self.out) {
            return Some(GuestRoot::Out);
        }
        if under(path, self.package) {
            return Some(GuestRoot::Package);
        }
        if under(path, self.sysroot) {
            return Some(GuestRoot::Sysroot);
        }
        // `<deps>/<links>`: one plain part names the producer (no two packages of a graph
        // share a `links` value, the cargo book's "links").
        if let Some(rest) = path.strip_prefix(self.deps).and_then(|rest| rest.strip_prefix('/')) {
            let links = rest.split('/').next().unwrap_or("");
            if links.is_empty() || links == "." {
                return None;
            }
            return path.get(..self.deps.len() + 1 + links.len()).map(GuestRoot::Dep);
        }
        let rest = path.strip_prefix(self.builds)?.strip_prefix('/')?;
        let (name, after) = rest.split_once('/')?;
        let after_out = after.strip_prefix("out")?;
        if name.is_empty() || name == "." || !(after_out.is_empty() || after_out.starts_with('/')) {
            return None;
        }
        let end = self.builds.len() + 1 + name.len() + 1 + "out".len();
        path.get(..end).map(GuestRoot::Dep)
    }
}

/// Every `links` dependency's tree ([`GuestRoot::Dep`]) the record's deferred requests name, in
/// an argument (whole, after a flag's letters `-I/..`, or after `=`, `:` or `,`) or in a process
/// tree's folder or environment: what the runner must lay before any of them runs. Sorted,
/// each once.
pub fn dep_roots<'a, 'b>(outputs: &OutputsRef<'b>, roots: &GuestRoots<'_>, alloc: Alloc<'a>) -> GuardedVec<'a, &'b str> {
    let mut found = GuardedVec::new_in(alloc);
    let mut scan = |text: &'b str| {
        for piece in text.split(['\0', ' ', '\t', '\n', '=', ':', ',', '"', '\'']) {
            if !piece.starts_with(['/', '-']) {
                continue;
            }
            let path = piece.trim_start_matches(|ch| ch != '/');
            if let Some(GuestRoot::Dep(root)) = roots.root_of(path) {
                found.push(root);
            }
        }
    };
    for text in outputs.c_requests() {
        scan(text);
    }
    for tree in outputs.c_trees() {
        scan(tree.cwd);
        for (_, value) in tree.env() {
            scan(value);
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// Whether `path` is `root` or under it.
fn under(path: &str, root: &str) -> bool {
    path == root || path.strip_prefix(root).is_some_and(|rest| rest.starts_with('/'))
}

/// The last component of a spawned program.
fn name_of(program: &str) -> &str {
    program.rsplit('/').next().unwrap_or(program)
}

/// Flags that take their value as the next argument; those marked `true` name a path.
const SEPARATE: &[(&str, bool)] = &[
    ("-I", true),
    ("-isystem", true),
    ("-iquote", true),
    ("-idirafter", true),
    ("-include", true),
    ("-imacros", true),
    ("-isysroot", true),
    ("--sysroot", true),
    ("-MF", true),
    ("-D", false),
    ("-U", false),
    ("-x", false),
    ("-MT", false),
    ("-MQ", false),
    ("-arch", false),
    ("-target", false),
    ("--target", false),
    // `--param ssp-buffer-size=4` (aws-lc-sys): a codegen tunable, never a path. Missing here,
    // its value was taken for a source and rooted (`/package/ssp-buffer-size=4`).
    ("--param", false),
];

/// Flags that search a folder: the folder's listing is in the object's key.
const SEARCHING: &[&str] = &["-I", "-isystem", "-iquote", "-idirafter", "-isysroot", "--sysroot", "--sysroot="];

/// Flags whose joined value is a path (`-I/x`, `-include/x`; `--include=/x`, clang's spelling
/// of `-include` that aws-lc-sys passes for its prefix headers).
const JOINED_PATH: &[&str] = &["--include=", "--sysroot=", "-isystem", "-iquote", "-idirafter", "-include", "-imacros", "-isysroot", "-MF", "-I"];

/// Prefixes of the flags a compile may carry. Anything else is [`RequestWhy::UnknownFlag`].
const ADMITTED: &[&str] = &[
    "-I", "-D", "-U", "-O", "-g", "-f", "-W", "-w", "-m", "-std=", "-x", "--target=", "--sysroot=", "-target", "-isystem", "-iquote",
    "-idirafter", "-include", "-imacros", "-isysroot", "-MD", "-MMD", "-MP", "-MF", "-MT", "-MQ", "-pthread", "-pedantic",
    "-ansi", "-arch", "-nostdinc", "-no-canonical-prefixes", "-Qunused-arguments", "--include=", "--param",
];

/// Flags refused even under an admitted prefix: each reads or writes outside the task's roots,
/// loads code, or takes a second configuration.
const REFUSED: &[&str] = &[
    "-mllvm", "-fmodules", "-fimplicit-module",
    "-march=native", "-mcpu=native", "-mtune=native", "-target=native", "--target=native",
];

/// Arguments only MSVC's `cl.exe` takes.
const CL_ONLY: &[&str] = &["-nologo", "-Brepro", "-Z7", "-Zi", "-EHsc", "-GS-", "-Gy"];

/// The arguments that ask for something other than an object: a probe.
const NOT_AN_OBJECT: &[&str] = &["-E", "-S", "-M", "-MM", "-?", "--version", "-dumpversion", "-dumpfullversion", "-dumpmachine", "-###", "--help"];

/// Reads the recorded spawn `text` (argv joined by NUL), the record's `request`-th, which saw
/// the `OUT_DIR` state `state`.
pub fn read<'a, 'b>(request: u32, state: u32, text: &'b str, roots: &GuestRoots<'_>, alloc: Alloc<'a>) -> Result<Request<'a, 'b>, RequestError> {
    let argv = with alloc = alloc {
        let mut argv = Scratch::new();
        argv.extend_from_iter(text.split('\0'));
        argv
    };
    let Some(program) = argv.first().copied().filter(|p| !p.is_empty()) else {
        return Err(RequestError { request, arg: 0, why: RequestWhy::Empty });
    };
    match name_of(program) {
        "cc" | "clang" | "gcc" => compile(request, state, Driver::Clang, &argv, roots, alloc),
        "c++" | "clang++" | "g++" => compile(request, state, Driver::ClangXx, &argv, roots, alloc),
        "ar" | "llvm-ar" if matches!(argv.get(1).copied(), Some("--version" | "--help" | "-V")) => Ok(Request::Probe { request }),
        "ar" | "llvm-ar" => with alloc = alloc { append(request, &argv, roots) },
        _ if is_tree(program) => Ok(Request::Tree { request }),
        _ => Ok(Request::Probe { request }),
    }
}

/// Whether a deferred spawn of `program` is a process-tree request ([`Request::Tree`]): its
/// grain is the whole tree it starts (c_tasks_tree.rs). The one home of the names: the script
/// sandbox keeps a tree request's folder and environment by it (outputs.rs `CTree`).
pub fn is_tree(program: &str) -> bool {
    let name = name_of(program);
    // Both configure shells are deferred by probe::is_deferred_tool. The
    // runner still requires the named tool's own grant and digest.
    matches!(name, "sh" | "bash" | "cmake") || crate::probe::NATIVE_TOOLS.contains(&name)
}

/// A deferred spawn's argv as its record holds it: joined by NUL, each RELATIVE path argument
/// made absolute against `cwd`, the guest folder the spawn ran in (the package's mount, D96,
/// unless the script named another). clang and `ar` resolve a relative path against their
/// folder, and the request runs later in another one (a task folder), so the record names what
/// the script meant (hidapi-rusb's `-I etc/hidapi/hidapi ... -c etc/hidapi/mac/hid.c`, cc-rs's
/// `.file()` as given): a read is a guest path from the record on (rule 71's spirit: no
/// spelling that depends on where a step runs), and [`read`] refuses any path still relative.
///
/// Which arguments are paths is [`read`]'s own tables' answer (one home, rule 30): for a
/// compile, each positional argument, `-o`'s value, a [`SEPARATE`] flag's value marked a path
/// and a [`JOINED_PATH`] flag's joined value; for `ar`, every argument after the operation.
/// Any other program is kept as spelled. A source named relatively has the guest path as its
/// `__FILE__` (`/package/etc/hidapi/mac/hid.c`), as one named absolutely already has.
pub fn rooted(argv: &[&str], cwd: &str, out: &mut dyn core::fmt::Write) -> core::fmt::Result {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Program {
        Compile,
        Archive,
        Other,
    }
    let program = match argv.first().map(|p| name_of(p)) {
        Some("cc" | "clang" | "gcc" | "c++" | "clang++" | "g++") => Program::Compile,
        Some("ar" | "llvm-ar") => Program::Archive,
        Some(_) | None => Program::Other,
    };
    // `Some(names_path)`: the argument before was a flag whose value is this one.
    let mut value_of: Option<bool> = None;
    let mut positional_only = false;
    for (at, arg) in argv.iter().copied().enumerate() {
        if at > 0 {
            out.write_char('\0')?;
        }
        // The argument as a flag's spelling and a path to root, or `None` to keep it whole.
        let path: Option<(&str, &str)> = match program {
            Program::Compile | Program::Archive if at == 0 => None,
            Program::Other => None,
            Program::Archive => (at >= 2 && !arg.starts_with('-')).then_some(("", arg)),
            Program::Compile => match value_of.take() {
                Some(names_path) => names_path.then_some(("", arg)),
                None if positional_only || !arg.starts_with('-') => Some(("", arg)),
                None if arg == "--" => {
                    positional_only = true;
                    None
                }
                None if arg == "-o" => {
                    value_of = Some(true);
                    None
                }
                None => {
                    if let Some(&(_, names_path)) = SEPARATE.iter().find(|(flag, _)| *flag == arg) {
                        value_of = Some(names_path);
                        None
                    } else if let Some(value) = arg.strip_prefix("-o") {
                        Some(("-o", value))
                    } else {
                        JOINED_PATH.iter().find_map(|&flag| {
                            let value = arg.strip_prefix(flag)?;
                            (!value.is_empty() && !value.starts_with('-')).then_some((flag, value))
                        })
                    }
                }
            },
        };
        match path {
            Some((flag, path)) if !path.is_empty() && !path.starts_with('/') && !arg.starts_with('@') => {
                out.write_str(flag)?;
                out.write_str(cwd)?;
                let mut rest = path;
                while let Some(after) = rest.strip_prefix("./") {
                    rest = after.trim_start_matches('/');
                }
                if !rest.is_empty() && rest != "." {
                    out.write_char('/')?;
                    out.write_str(rest)?;
                }
            }
            Some(_) | None => out.write_str(arg)?,
        }
    }
    Ok(())
}

fn compile<'a, 'b>(request: u32, state: u32, driver: Driver, argv: &[&'b str], roots: &GuestRoots<'_>, alloc: Alloc<'a>) -> Result<Request<'a, 'b>, RequestError> {
    let refuse = |arg: usize, why: RequestWhy| RequestError { request, arg: u32::try_from(arg).unwrap_or(u32::MAX), why };
    let path = |at: usize, text: &'b str| -> Result<GuestRoot<'b>, RequestError> { roots.root_of(text).ok_or(refuse(at, RequestWhy::HostPath)) };
    // Response expansion happens before the driver sees even an early probe flag.
    if let Some(at) = argv.iter().position(|arg| arg.starts_with('@')) {
        return Err(refuse(at, RequestWhy::UnknownFlag));
    }
    let (mut object, mut output, mut source, mut lang) = (false, None, None, None);
    let mut args = GuardedVec::new_in(alloc);
    let mut searched = GuardedVec::new_in(alloc);
    let mut at = 1;
    let mut positional_only = false;
    while let Some(&arg) = argv.get(at) {
        if positional_only || !arg.starts_with('-') {
            // `/Gy`, `/Wall`: a cl.exe flag is one component with no other slash.
            if arg.strip_prefix('/').is_some_and(|rest| !rest.contains('/')) {
                return Err(refuse(at, RequestWhy::ClStyle));
            }
            path(at, arg)?;
            if source.replace((at, arg)).is_some() {
                return Err(refuse(at, RequestWhy::TwoSources));
            }
            at += 1;
            continue;
        }
        if CL_ONLY.contains(&arg) || arg.starts_with("-Fo") || arg.starts_with("-Fe") {
            return Err(refuse(at, RequestWhy::ClStyle));
        }
        if NOT_AN_OBJECT.contains(&arg) {
            return Ok(Request::Probe { request });
        }
        match arg {
            "--" => positional_only = true,
            "-c" => object = true,
            "-v" => args.push(arg),
            "-o" if output.is_some() => return Err(refuse(at, RequestWhy::UnknownFlag)),
            "-o" => {
                let value = *argv.get(at + 1).ok_or(refuse(at, RequestWhy::NoValue))?;
                output = Some((at + 1, value));
                at += 1;
            }
            _ if arg.starts_with("-o") => {
                let value = arg.strip_prefix("-o").ok_or(refuse(at, RequestWhy::NoValue))?;
                if output.replace((at, value)).is_some() {
                    return Err(refuse(at, RequestWhy::UnknownFlag));
                }
            }
            _ => {
                // Replay places the source last. A language switch after it would change
                // which input the switch applies to.
                // Replay strips these dependency options and supplies its own depfile.
                let depfile = matches!(arg, "-MD" | "-MMD" | "-MP") || ["-MF", "-MT", "-MQ"].iter().any(|flag| arg.starts_with(*flag));
                if (source.is_some() && arg.starts_with("-x"))
                    || (!depfile && crate::c_tasks_probe::is_extra_output_flag(arg))
                    || REFUSED.iter().any(|refused| arg.starts_with(refused))
                    || crate::c_tasks_probe::is_host_dependent_flag(arg, argv.get(at + 1).copied())
                    || (!matches!(arg, "--sysroot" | "--target") && !ADMITTED.iter().any(|prefix| arg.starts_with(prefix)))
                {
                    return Err(refuse(at, RequestWhy::UnknownFlag));
                }
                // The value is what follows the flag's first `=`. An empty define is C
                // (`-DPRINTF_FORMAT(a, b)=`, libusb1-sys: the macro expands to nothing), and a
                // value may end in `=` (`-ffile-prefix-map=/package=`, aws-lc-sys: the package
                // maps to nothing); an empty value of any other flag is a missing input
                // (`-mmacosx-version-min=`).
                if !arg.starts_with("-D") && arg.split_once('=').is_some_and(|(_, value)| value.is_empty()) {
                    return Err(refuse(at, RequestWhy::EmptyValue));
                }
                if let Some(&(flag, names_path)) = SEPARATE.iter().find(|(flag, _)| *flag == arg) {
                    let value = *argv.get(at + 1).ok_or(refuse(at, RequestWhy::NoValue))?;
                    if value.is_empty() {
                        return Err(refuse(at + 1, RequestWhy::EmptyValue));
                    }
                    // A non-path value cannot be allowed to masquerade as a
                    // driver option when replay filters depfile arguments.
                    if !names_path && value.starts_with('-') {
                        return Err(refuse(at + 1, RequestWhy::UnknownFlag));
                    }
                    if names_path {
                        path(at + 1, value)?;
                    } else if !matches!(flag, "-MT" | "-MQ") && value.split('=').any(|part| part.starts_with('/')) {
                        // The native runner rewrites absolute fields to host paths.
                        // They must never be injected into a literal macro value.
                        return Err(refuse(at + 1, RequestWhy::HostPath));
                    }
                    if SEARCHING.contains(&flag) {
                        searched.push(value);
                    }
                    if flag == "-x" {
                        lang = Some((at + 1, value));
                    }
                    args.push(arg);
                    args.push(value);
                    at += 2;
                    continue;
                }
                if let Some(flag) = JOINED_PATH.iter().find(|flag| arg.len() > flag.len() && arg.starts_with(**flag)) {
                    let value = arg.strip_prefix(*flag).ok_or(refuse(at, RequestWhy::NoValue))?;
                    // A relative value or an unmodelled longer flag (e.g. -include-pch)
                    // cannot be replayed against the task directory.
                    path(at, value)?;
                    if SEARCHING.contains(flag) {
                        searched.push(value);
                    }
                } else if crate::c_tasks_probe::is_header_search_flag(arg) {
                    // The broad -f, -m and -W families also contain options that read
                    // external files or forward an opaque argument list to another tool.
                    return Err(refuse(at, RequestWhy::UnknownFlag));
                }
                if let Some(value) = arg.strip_prefix("-x") {
                    lang = Some((at, value));
                }
                // Each `=`-separated absolute part (`-ffile-prefix-map=/a=/b`) is a guest path.
                for part in arg.split('=').skip(1) {
                    if part.starts_with('/') {
                        if arg.starts_with("-D") {
                            return Err(refuse(at, RequestWhy::HostPath));
                        }
                        path(at, part)?;
                    }
                }
                args.push(arg);
            }
        }
        at += 1;
    }
    if !object {
        return Ok(Request::Probe { request });
    }
    let (source_at, source) = source.ok_or(refuse(0, RequestWhy::NoSource))?;
    let Some((output_at, output)) = output else {
        return Err(refuse(source_at, RequestWhy::OutputOutside));
    };
    path(output_at, output)?;
    if !roots.output_file(output) {
        return Err(refuse(output_at, RequestWhy::OutputOutside));
    }
    let lang = match lang {
        Some((_, "c")) => Lang::C,
        Some((_, "c++")) => Lang::Cxx,
        Some((_, "assembler-with-cpp")) => Lang::AsmCpp,
        Some((_, "assembler")) => Lang::Asm,
        Some((at, _)) => return Err(refuse(at, RequestWhy::UnknownSource)),
        None => match source.rsplit_once('.').map(|(_, ext)| ext) {
            Some("c") => Lang::C,
            Some("cc" | "cpp" | "cxx" | "C" | "c++") => Lang::Cxx,
            Some("S") => Lang::AsmCpp,
            Some("s") => Lang::Asm,
            Some(_) | None => return Err(refuse(source_at, RequestWhy::UnknownSource)),
        },
    };
    Ok(Request::Object(Compile { request, state, driver, lang, source, output, args, searched }))
}

fn append<'a, 'b>(request: u32, argv: &[&'b str], roots: &GuestRoots<'_>) -> Result<Request<'a, 'b>, RequestError> using alloc: Alloc<'a> {
    let refuse = |arg: usize, why: RequestWhy| RequestError { request, arg: u32::try_from(arg).unwrap_or(u32::MAX), why };
    let Some(&op) = argv.get(1) else { return Err(refuse(0, RequestWhy::ArOperation)) };
    let op = op.strip_prefix('-').unwrap_or(op);
    let (mut append, mut replace) = (false, false);
    for letter in op.chars() {
        match letter {
            'q' => append = true,
            'r' => replace = true,
            // `c` (create quietly), `s` (an index: the linker indexes members itself), `D` and
            // `U` (blaze's writer is deterministic either way), `u` (only newer: all are new).
            'c' | 's' | 'D' | 'U' | 'u' => {}
            _ => return Err(refuse(1, RequestWhy::ArOperation)),
        }
    }
    if (append && replace) || (!append && !replace && !op.contains('s')) {
        return Err(refuse(1, RequestWhy::ArOperation));
    }
    let Some(archive) = argv.get(2).copied() else { return Err(refuse(1, RequestWhy::NoValue)) };
    if !roots.output_file(archive) {
        return Err(refuse(2, RequestWhy::OutputOutside));
    }
    if !append && !replace {
        // `ar s`: an index alone; nothing to make.
        if argv.len() > 3 {
            return Err(refuse(3, RequestWhy::ArOperation));
        }
        return Ok(Request::Probe { request });
    }
    for (at, member) in argv.iter().enumerate().skip(3) {
        if !roots.output_file(member) {
            return Err(refuse(at, RequestWhy::HostPath));
        }
    }
    let members = GuardedVec::from_slice(argv.get(3..).ok_or(refuse(2, RequestWhy::NoValue))?);
    Ok(Request::Archive(Append { request, archive, replace, members }))
}

// ---------------------------------------------------------------------------------------------
// The plan

/// One archive to make: its name relative to the guest `OUT_DIR` (the name the record's file
/// takes, natives.rs `names_file`), and its members, each a unit of [`Plan::units`], in order.
#[derive(Debug)]
pub struct ArchivePlan<'a, 'b> {
    pub path: &'b str,
    pub name: &'b str,
    pub members: GuardedVec<'a, u32>,
}

/// What a script's requests come to.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Counts {
    /// Every request of the record.
    pub requests: u32,
    /// Object compiles an archive asked for: tasks.
    pub objects: u32,
    /// Archives asked for: tasks.
    pub archives: u32,
    /// Compiles an `ar` request names whose archive was not asked for (a test library).
    pub unused: u32,
    /// Compiles no `ar` request names: the script's ASSUMPTIONS ([`Plan::units`] after
    /// `planned`), each a task.
    pub assumed: u32,
    /// Probes answered at the script's run.
    pub probes: u32,
    /// Process-tree requests (one task for them all).
    pub trees: u32,
}

/// The tasks one crate's demanded archives need, and its assumptions.
///
/// AN ASSUMPTION is a deferred compile no `ar` request names: the script was answered "exit 0"
/// and may have branched on it (aws-lc-sys's `compiler_check`: `c11`, `stdalign_check`,
/// `builtin_swap_check`, `neon_sha3_check`, `apple_core_services_check`). `run` and `test`
/// discharge each once (a check leaves a proof, rule 74): it is compiled or found by key like
/// any object, and a failure is [`TaskError::Assumed`]. An assumed FAILURE cannot be said
/// today: a check expected to fail on this target is answered success and the discharge
/// reports the wrong branch as an error; the end state is a pinned answer per (clang, target,
/// source digest) for compile-only checks, as tools/pins/answers/clang.json holds for flag checks.
#[derive(Debug)]
pub struct Plan<'a, 'b> {
    /// The demanded archives' objects (the first `planned`), then the assumptions.
    pub units: GuardedVec<'a, Compile<'a, 'b>>,
    pub planned: u32,
    pub archives: GuardedVec<'a, ArchivePlan<'a, 'b>>,
    /// The process-tree requests, in spawn order: one task.
    pub trees: GuardedVec<'a, u32>,
    pub counts: Counts,
}

/// Why a crate's requests make no plan.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlanError<'b> {
    /// More requests than [`MOST_REQUESTS`].
    TooMany { requests: usize },
    /// A request refused, with its recorded text (its argv joined by NUL) to name it by.
    Request { error: RequestError, text: &'b str },
    /// A demanded archive's member that no compile wrote.
    MemberNotCompiled { archive: &'b str, member: &'b str },
    /// A member two compiles wrote.
    TwoWriters { member: &'b str },
}

/// The archives the script's own link lines ask for: for each `rustc-link-lib` of kind
/// `static` or no kind (a dylib a found archive answers, natives.rs `take`), each of its
/// native search folders under the guest `OUT_DIR`, `lib<NAME>.a` (or `NAME` with
/// `+verbatim`) there, relative to `OUT_DIR`. The caller adds what a crate's `#[link]`
/// declarations ask for the same way.
pub fn script_demand<'a, 'b>(outputs: &OutputsRef<'b>, alloc: Alloc<'a>) -> GuardedVec<'a, GuardedString<'a>> {
    let mut demand = GuardedVec::new_in(alloc);
    with alloc = alloc {
        link_demand(outputs, &mut outputs.link_libs(), |file| {
            demand.push(GuardedString::from_str_in(file, alloc));
        });
    }
    demand
}

/// [`script_demand`] over the link lines `lines` (`[KIND[:MODS]=]NAME`, as `rustc -l` reads
/// them): the script's own, then a crate's `#[link]` declarations written the same way.
/// Emit each distinct file once, in order of first occurrence.
pub fn link_demand<'l>(outputs: &OutputsRef<'_>, lines: &mut dyn Iterator<Item = &'l str>, mut emit: impl FnMut(&str)) using alloc: Alloc<'_> {
    let out = outputs.out_dir();
    let mut dirs = GuardedVec::new();
    for (kind, path) in outputs.link_search() {
        if matches!(kind, SearchKind::Native | SearchKind::All | SearchKind::Unspecified) {
            if path == out {
                dirs.push("");
            } else if let Some(rest) = path.strip_prefix(out).and_then(|r| r.strip_prefix('/')) {
                dirs.push(rest.trim_end_matches('/'));
            }
        }
    }
    let mut libraries = GuardedVec::new();
    for line in lines {
        let (head, name) = line.split_once('=').map_or((None, line), |(h, n)| (Some(h), n));
        let kind = head.map(|h| h.split_once(':').map_or(h, |(k, _)| k));
        if !matches!(kind, None | Some("static") | Some("dylib")) {
            continue;
        }
        let verbatim = head.is_some_and(|h| h.split_once(':').is_some_and(|(_, mods)| mods.split(',').any(|m| m == "+verbatim")));
        libraries.push((name, verbatim));
    }
    // Form the cross product once per distinct directory and library. Repeated link
    // instructions must not multiply storage by the number of repeated search paths.
    let dirs = first_mentions(&dirs);
    let mut candidates = GuardedVec::new();
    for &(_, (name, verbatim)) in first_mentions(&libraries).iter() {
        for &(_, dir) in dirs.iter() {
            let capacity = dir.len().saturating_add(name.len()).saturating_add(6);
            let mut file = GuardedString::with_capacity(capacity);
            if !dir.is_empty() {
                file.push_str(dir);
                file.push('/');
            }
            if verbatim {
                file.push_str(name);
            } else {
                file.push_str("lib");
                file.push_str(name);
                file.push_str(".a");
            }
            if crate::outputs::valid_output_name(file.as_str()) {
                let position = candidates.len();
                candidates.push((file, position));
            }
        }
    }
    // The original position breaks ties by name, so the first surviving
    // entry in each run is the first mention on the link line.
    candidates.sort_unstable();
    candidates.dedup_by(|next, first| next.0 == first.0);
    candidates.sort_unstable_by_key(|entry| entry.1);
    for (file, _) in &candidates {
        emit(file.as_str());
    }
}

/// Equal values are adjacent after sorting, with the earliest occurrence first.
fn first_mentions<'a, T: Copy + Ord>(values: &[T]) -> GuardedVec<'a, (usize, T)> using alloc: Alloc<'a> {
    let mut ordered = GuardedVec::from_iter(values.iter().copied().enumerate());
    ordered.sort_unstable_by_key(|(at, value)| (*value, *at));
    ordered.dedup_by(|next, first| next.1 == first.1);
    ordered.sort_unstable_by_key(|(at, _)| *at);
    ordered
}

/// The plan for the archives `demand` names (relative to the guest `OUT_DIR`). A demanded name
/// no `ar` request makes is left out: the script made that file itself, or a process tree
/// does, or the link refuses it by name (natives.rs `StaticNotFound`).
pub fn plan<'a, 'b>(outputs: &OutputsRef<'b>, roots: &GuestRoots<'_>, demand: &[&str], alloc: Alloc<'a>) -> Result<Plan<'a, 'b>, PlanError<'b>> {
    let mut counts = Counts::default();
    let count = |n: usize| match u32::try_from(n) {
        Ok(count) => Ok(count),
        Err(_) => Err(PlanError::TooMany { requests: n }),
    };
    // A refused compile is an error for both demanded objects and assumptions.
    with alloc = alloc {
        let mut compiles = Scratch::new();
        let mut appends = Scratch::new();
        let mut trees: GuardedVec<'a, u32> = GuardedVec::new();
        for ((at, text), state) in outputs.c_requests().enumerate().zip(outputs.c_request_states()) {
            if at >= MOST_REQUESTS {
                return Err(PlanError::TooMany { requests: outputs.c_requests().count() });
            }
            counts.requests += 1;
            match read(count(at)?, state, text, roots, alloc) {
                Ok(Request::Object(compile)) => compiles.push((compile.output, compile.request, Ok(Some(compile)))),
                Ok(Request::Archive(append)) => {
                    let Some(name) = append.archive.strip_prefix(outputs.out_dir()).and_then(|rest| rest.strip_prefix('/')) else {
                        let error = RequestError { request: append.request, arg: 2, why: RequestWhy::OutputOutside };
                        return Err(PlanError::Request { error, text });
                    };
                    appends.push((name, append));
                }
                Ok(Request::Tree { request }) => {
                    counts.trees += 1;
                    trees.push(request);
                }
                Ok(Request::Probe { .. }) => counts.probes += 1,
                Err(error) => match refused_output(text) {
                    Some(output) => compiles.push((output, error.request, Err(error))),
                    None => return Err(PlanError::Request { error, text }),
                },
            }
        }
        // Index the requests once. Keep compiles in spawn order for the assumptions below.
        let mut writers = Scratch::with_capacity(compiles.len());
        for (at, (output, _, _)) in compiles.iter().enumerate() {
            writers.push((*output, at));
        }
        writers.sort_unstable();
        appends.sort_unstable_by_key(|(name, append)| (*name, append.request));
        let wanted = first_mentions(demand);
        let mut units: GuardedVec<'a, Compile<'a, 'b>> = GuardedVec::new();
        let mut taken = Scratch::new();
        taken.resize(compiles.len(), None);
        let mut archives: GuardedVec<'a, ArchivePlan<'a, 'b>> = GuardedVec::new();
        for &(_, target) in wanted.iter() {
            let start = appends.partition_point(|(name, _)| *name < target);
            let end = appends.partition_point(|(name, _)| *name <= target);
            let Some(group) = appends.get(start..end) else { continue };
            let Some(&(name, ref first)) = group.first() else { continue };
            let path = first.archive;
            // Even a later replacement cannot rescue an earlier append that
            // tried to read an object before the compiler wrote it.
            let writer = |member: &'b str, request: u32| {
                let start = writers.partition_point(|(output, _)| *output < member);
                let Some(&(_, at)) = writers.get(start).filter(|(output, _)| *output == member) else {
                    return Err(PlanError::MemberNotCompiled { archive: path, member });
                };
                if writers.get(start + 1).is_some_and(|(output, _)| *output == member) {
                    return Err(PlanError::TwoWriters { member });
                }
                let Some((_, produced, result)) = compiles.get(at) else {
                    return Err(PlanError::MemberNotCompiled { archive: path, member });
                };
                if *produced >= request {
                    return Err(PlanError::MemberNotCompiled { archive: path, member });
                }
                if let Err(error) = result {
                    return Err(PlanError::Request { error: *error, text: request_text(outputs, error) });
                }
                Ok(at)
            };
            let members = archive_members(group, writer)?;
            let mut indices: GuardedVec<'a, u32> = GuardedVec::new();
            for &(_, at) in members.iter() {
                let Some((output, _, result)) = compiles.get_mut(at) else {
                    return Err(PlanError::MemberNotCompiled { archive: path, member: path });
                };
                let missing = PlanError::MemberNotCompiled { archive: path, member: *output };
                let slot = taken.get_mut(at).ok_or(missing)?;
                let unit = match *slot {
                    Some(unit) => unit,
                    None => {
                        let compile = match result {
                            Err(error) => return Err(PlanError::Request { error: *error, text: request_text(outputs, error) }),
                            Ok(compile) => compile.take().ok_or(missing)?,
                        };
                        let unit = count(units.len())?;
                        units.push(compile);
                        *slot = Some(unit);
                        unit
                    }
                };
                indices.push(unit);
            }
            archives.push(ArchivePlan { path, name, members: indices });
        }
        let planned = count(units.len())?;
        // The assumptions: compiles no `ar` request names, in spawn order.
        let mut named = Scratch::new();
        for (_, append) in appends.iter() {
            named.extend_from_iter(append.members.iter().copied());
        }
        named.sort_unstable();
        for (output, _, compile) in compiles.iter_mut() {
            if named.binary_search(output).is_ok() {
                continue;
            }
            match compile {
                Err(error) => return Err(PlanError::Request { error: *error, text: request_text(outputs, error) }),
                Ok(compile) => units.push(compile.take().ok_or(PlanError::TwoWriters { member: *output })?),
            }
        }
        counts.objects = planned;
        counts.archives = count(archives.len())?;
        counts.assumed = count(units.len())? - planned;
        counts.unused = count(compiles.len() - units.len())?;
        Ok(Plan { units, planned, archives, trees, counts })
    }
}

/// Replay each basename independently, then restore archive order. `q` appends even
/// duplicate names. An `r` request matches successive existing occurrences by basename
/// (the spelling actually written to the archive) and appends any excess.
fn archive_members<'a, 'b>(
    group: &[(&str, Append<'_, 'b>)],
    writer: impl Fn(&'b str, u32) -> Result<usize, PlanError<'b>>,
) -> Result<Scratch<'a, (usize, usize)>, PlanError<'b>> using alloc: Alloc<'a> {
    let mut edits = Scratch::new();
    for (_, append) in group {
        for &path in append.members.iter() {
            let position = edits.len();
            edits.push((file_name(path), position, append.request, append.replace, writer(path, append.request)?));
        }
    }
    edits.sort_unstable();
    let mut members: Scratch<'a, (usize, usize)> = Scratch::with_capacity(edits.len());
    let mut previous = None;
    let mut start = 0;
    let mut next = 0;
    for &(name, position, request, replace, writer_index) in edits.iter() {
        if previous != Some((name, request)) {
            if previous.map(|(prior, _)| prior) != Some(name) {
                start = members.len();
            }
            next = start;
            previous = Some((name, request));
        }
        if let Some(member) = members.get_mut(next).filter(|_| replace) {
            member.1 = writer_index;
        } else {
            members.push((position, writer_index));
        }
        next += 1;
    }
    members.sort_unstable_by_key(|(position, _)| *position);
    Ok(members)
}

/// The `-o` of a refused compile's text, if it has one: an archive may still ask for it.
fn refused_output(text: &str) -> Option<&str> {
    let mut args = text.split('\0');
    let program = args.next()?;
    if !matches!(name_of(program), "cc" | "clang" | "gcc" | "c++" | "clang++" | "g++") {
        return None;
    }
    let mut args = args.peekable();
    while let Some(arg) = args.next() {
        if arg == "-o" {
            return args.next();
        }
        if let Some(rest) = arg.strip_prefix("-Fo").or_else(|| arg.strip_prefix("-o")) {
            if !rest.is_empty() {
                return Some(rest);
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------------------------
// Keys

/// The C compiler strategy (rule 78): its id is in every object's key, so objects of one never
/// answer for the other until a test holds them equal and the id is shared on purpose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompilerKind {
    /// The shelf's pinned `bin/clang-23` (tools/pins/clang.json), run under the hermetic Seatbelt
    /// grant the native script runner uses (blaze-proc-macro native_script.rs).
    ShelfClang = 1,
    /// blaze-cfront (c.md D174), the pinned clang's libraries in blaze's helper; not built yet
    /// (tools/pins/cfront.json has no target).
    Cfront = 2,
}

/// What every object's key holds of the toolchain.
#[derive(Clone, Copy, Debug)]
pub struct Toolchain<'t> {
    pub kind: CompilerKind,
    /// The compiler's identity: the shelf's digest (its folder's name), never its path.
    pub compiler: [u8; 32],
    /// The SDK's identity bytes (blaze-apple-sdk `SdkId::key`: version and build, the one
    /// identity every key holds), never its folder.
    pub sdk: &'t [u8],
    pub target: &'t str,
}

/// The object's inputs known before the work.
pub fn pre_key(unit: &Compile<'_, '_>, source: [u8; 32], toolchain: &Toolchain<'_>) -> ContentId {
    pre_key_planted(unit, source, toolchain, NoPlant)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CcKeyPlant {
    SkipCompilerIdInKey,
}

/// The object key with the same compiler-identity seam exercised by the cache simulation.
pub fn pre_key_planted(
    unit: &Compile<'_, '_>,
    source: [u8; 32],
    toolchain: &Toolchain<'_>,
    plant: impl Planted<CcKeyPlant>,
) -> ContentId {
    compile_key(unit, source, compiler_key(toolchain, plant))
}

/// Object, process-tree and whole-crate lookups must all bind the environment
/// supplied to clang, even when the recorded argv is unchanged.
pub(crate) fn compiler_key(toolchain: &Toolchain<'_>, plant: impl Planted<CcKeyPlant>) -> ContentId {
    let mut hasher = Hasher::new(FORM);
    let kind = match toolchain.kind {
        CompilerKind::ShelfClang => 1,
        CompilerKind::Cfront => 2,
    };
    hasher.part(b"compiler").update(&[kind]);
    if !plant.has(CcKeyPlant::SkipCompilerIdInKey) {
        hasher.part(&toolchain.compiler);
    }
    hasher.part(toolchain.sdk).part(toolchain.target.as_bytes());
    let env = crate::toolchain::DETERMINISTIC_SCRIPT_ENV;
    hasher.update(&crate::wire_len(env.len()).to_le_bytes());
    for (name, value) in env {
        hasher.part(name.as_bytes()).part(value.as_bytes());
    }
    hasher.finish()
}

fn compile_key(unit: &Compile<'_, '_>, source: [u8; 32], compiler: ContentId) -> ContentId {
    let mut hasher = Hasher::new(FORM);
    let driver = match unit.driver {
        Driver::Clang => 1,
        Driver::ClangXx => 2,
    };
    let lang = match unit.lang {
        Lang::C => 1,
        Lang::Cxx => 2,
        Lang::AsmCpp => 3,
        Lang::Asm => 4,
    };
    hasher.part(b"compile").id(&compiler).update(&[driver, lang]);
    for paths in [unit.args.as_slice(), unit.searched.as_slice()] {
        hasher.update(&crate::wire_len(paths.len()).to_le_bytes());
        for arg in paths {
            hasher.part(arg.as_bytes());
        }
    }
    hasher.part(unit.source.as_bytes()).part(&source).part(unit.output.as_bytes());
    hasher.finish()
}

/// A path set: the guest paths an object's compile read (the source aside, which its pre key
/// holds) and the folders whose listings decide what it would find, each list sorted, in
/// the record's bytes: `BCPS1`, the counts, then each path ended by NUL.
pub const PATH_SET_MAGIC: &[u8; 5] = b"BCPS1";

/// Encodes a path set: `reads` and `listed` sorted and without repeats.
fn encode_path_set(reads: &[&str], listed: &[&str], out: &mut blaze_own::cap::Vec<u8>) -> Result<(), &'static str> using alloc: Alloc<'_> {
    out.clear();
    out.extend_from_slice(PATH_SET_MAGIC);
    for count in [reads.len(), listed.len()] {
        let Ok(count) = u32::try_from(count) else { return Err("too many compiler dependencies") };
        out.extend_from_slice(&count.to_le_bytes());
    }
    for path in reads.iter().chain(listed.iter()) {
        if !path.starts_with('/') || !crate::instr::valid_guest_path(path) {
            return Err("invalid compiler dependency path");
        }
        out.extend_from_slice(path.as_bytes());
        out.push(0);
    }
    Ok(())
}

/// A path set read in place. Its identity covers the file/listing boundary as well as the names.
#[derive(Clone, Copy, Debug)]
pub struct PathSet<'p> {
    id: ContentId,
    files: &'p str,
    folders: &'p str,
}

impl<'p> PathSet<'p> {
    /// Opens only canonical, strictly sorted sections. No path is repaired or skipped.
    pub fn open(bytes: &'p [u8]) -> Option<PathSet<'p>> {
        let rest = bytes.strip_prefix(PATH_SET_MAGIC.as_slice())?;
        let reads = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?);
        let listed = u32::from_le_bytes(rest.get(4..8)?.try_into().ok()?);
        let text = core::str::from_utf8(rest.get(8..)?).ok()?;
        let (files, folders) = Self::section(text, reads)?;
        let (_, tail) = Self::section(folders, listed)?;
        if !tail.is_empty() {
            return None;
        }
        Some(PathSet { id: ContentId::of("blaze-build-script c path set", bytes), files, folders })
    }

    fn section(text: &'p str, count: u32) -> Option<(&'p str, &'p str)> {
        let mut tail = text;
        let mut previous = "";
        for _ in 0..count {
            let (path, next) = tail.split_once('\0')?;
            if path <= previous || !path.starts_with('/') || !crate::instr::valid_guest_path(path) {
                return None;
            }
            previous = path;
            tail = next;
        }
        Some((text.get(..text.len().checked_sub(tail.len())?)?, tail))
    }

    /// The files read.
    pub fn reads(&self) -> impl Iterator<Item = &'p str> {
        self.files.split_terminator('\0')
    }

    /// The folders listed.
    pub fn listed(&self) -> impl Iterator<Item = &'p str> {
        self.folders.split_terminator('\0')
    }
}

/// Today's facts of the guest's files: what a path set is checked against.
pub trait Today {
    /// The digest of the file at the guest path `path` now, or `None` when there is none.
    fn file(&self, path: &str) -> Result<Option<[u8; 32]>, FactError>;

    /// A state overlay can merge sorted dependency names with the record in one pass.
    /// Ordinary file providers have no overlay and answer each point query directly.
    fn state_today(&self) -> Option<&StateToday<'_, '_>> {
        None
    }
    /// The digest of the names under the guest folder `path` now, every depth, sorted (names
    /// only: an edit to a file's text does not move it), or `None` when there is no folder.
    fn listing(&self, path: &str) -> Result<Option<[u8; 32]>, FactError>;
}

/// A fact of today's files could not be had (the root's owner's words are the caller's).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FactError {
    pub code: u16,
}

/// The branch selected by the current read and search facts, including negative lookups.
pub fn object_key(parent: ContentId, set: &PathSet<'_>, today: &dyn Today) -> Result<ContentId, FactError> {
    Ok(branch(parent, set, today)?.key)
}

struct Branch<'p> {
    key: ContentId,
    missing: Option<&'p str>,
}

fn branch<'p>(parent: ContentId, set: &PathSet<'p>, today: &dyn Today) -> Result<Branch<'p>, FactError> {
    let mut hasher = Hasher::new(FORM);
    hasher.part(b"object").id(&parent).id(&set.id);
    let mut missing = None;
    let mut cursor = today.state_today().map(|state| state.sorted_files());
    for path in set.reads() {
        let file = match &mut cursor {
            Some(next) => next(path)?,
            None => today.file(path)?,
        };
        match file {
            Some(digest) => { hasher.update(&[1]).part(&digest); }
            None => {
                missing = Some(path);
                hasher.update(&[0]);
            }
        }
    }
    for path in set.listed() {
        match today.listing(path)? {
            Some(digest) => hasher.update(&[1]).part(&digest),
            None => hasher.update(&[0]),
        };
    }
    Ok(Branch { key: hasher.finish(), missing })
}

/// A file in the home's file area: its bytes are named by their sha256 (scripts.rs
/// `file_area`), as a native script's stored files are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileRef {
    pub sha256: [u8; 32],
    pub len: u64,
}

/// Proof that a [`FileRef`] was verified present in an [`Area`] with its expected byte length
/// (rule 74: verify once and carry the proof type; prevents returning LRU-evicted blobs when
/// auxiliary GC evicts `v2/build-script/files` independently of the KV store).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedFileRef(FileRef);

impl VerifiedFileRef {
    pub const fn file(self) -> FileRef {
        self.0
    }

    pub const fn sha256(self) -> [u8; 32] {
        self.0.sha256
    }

    pub const fn len(self) -> u64 {
        self.0.len
    }

    pub const fn is_empty(self) -> bool {
        self.0.len == 0
    }
}

/// Result of decoding a stored `BCOB1` file record and verifying its backing blob in [`Area`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerifiedRecord {
    /// Record decoded and its backing blob is present in [`Area`] with the recorded byte length.
    Present(VerifiedFileRef),
    /// Record decoded cleanly, but its backing blob was evicted from [`Area`] (treat as a miss).
    Evicted,
    /// Stored bytes do not match `BCOB1` (`FILE_RECORD_MAGIC` + 40 bytes).
    Damaged,
}

/// An object's or archive's record: `BCOB1`, the file's sha256 and length.
pub const FILE_RECORD_MAGIC: &[u8; 5] = b"BCOB1";

pub fn encode_file_record(file: FileRef) -> [u8; 45] {
    let mut out = [0u8; 45];
    let bytes = FILE_RECORD_MAGIC.iter().copied().chain(file.sha256).chain(file.len.to_le_bytes());
    for (slot, byte) in out.iter_mut().zip(bytes) {
        *slot = byte;
    }
    out
}

pub fn decode_file_record(bytes: &[u8]) -> Option<FileRef> {
    let rest = bytes.strip_prefix(FILE_RECORD_MAGIC.as_slice())?;
    let Ok(sha256) = rest.get(..32)?.try_into() else { return None };
    let Ok(len) = rest.get(32..)?.try_into() else { return None };
    Some(FileRef { sha256, len: u64::from_le_bytes(len) })
}

/// Decodes a `BCOB1` record and verifies its backing blob exists in `area` in one step.
pub fn decode_verified_file_record(bytes: &[u8], area: &dyn Area) -> VerifiedRecord {
    match decode_file_record(bytes) {
        None => VerifiedRecord::Damaged,
        Some(file) => match area.verify(file) {
            Some(verified) => VerifiedRecord::Present(verified),
            None => VerifiedRecord::Evicted,
        },
    }
}

/// The archive's key: its name and, in order, each member's name in the archive (its file
/// name) and its object's digest and length.
pub fn archive_key(name: &str, members: &[(&str, FileRef)]) -> ContentId {
    let mut hasher = Hasher::new(FORM);
    hasher.part(b"archive").part(name.as_bytes()).update(&crate::wire_len(members.len()).to_le_bytes());
    for (member, file) in members {
        hasher.part(member.as_bytes()).part(&file.sha256).update(&file.len.to_le_bytes());
    }
    hasher.finish()
}

// ---------------------------------------------------------------------------------------------
// The archive writer

/// The `ar` global header.
pub const AR_MAGIC: &[u8; 8] = b"!<arch>\n";

/// Writes the archive of `members` (name, bytes), in order, into `out`: BSD form, every name
/// written `#1/<len>` (blaze-native ar.rs reads it), padded with NULs (at least one) so each
/// member's data starts at a multiple of 8 from the archive's start, as Apple's `libtool`
/// lays it; date, uid and gid 0, mode `644`; no symbol index (blaze-native indexes the
/// members' own symbol tables and skips one). Equal members give equal bytes.
pub fn write_archive(members: &[(&str, &[u8])], out: &mut blaze_own::cap::Vec<u8>) -> Result<(), StoreFailed> using alloc: Alloc<'_> {
    out.clear();
    out.extend_from_slice(AR_MAGIC);
    for (name, bytes) in members {
        if !crate::outputs::valid_output_name(name) {
            return Err(StoreFailed);
        }
        // The data starts at `out.len() + 60 + padded`; members start at even offsets.
        let header_end = out.len().checked_add(60).ok_or(StoreFailed)?;
        // Round up after the mandatory NUL, checking the full padding first.
        let data = header_end.checked_add(name.len()).and_then(|n| n.checked_add(8)).ok_or(StoreFailed)? & !7usize;
        let padded = data - header_end;
        let size = padded.checked_add(bytes.len()).ok_or(StoreFailed)?;
        // The decimal size occupies ten bytes. The BSD name length is
        // smaller than that size and has thirteen bytes after its prefix.
        if crate::wire_len(size) > 9_999_999_999 || header_end.checked_add(size).ok_or(StoreFailed)? >= (usize::MAX >> 1) {
            return Err(StoreFailed);
        }
        let mut head: [u8; 60] = *b"#1/             0           0     0     644               `\n";
        put_field(head.get_mut(3..16).ok_or(StoreFailed)?, padded)?;
        put_field(head.get_mut(48..58).ok_or(StoreFailed)?, size)?;
        out.extend_from_slice(&head);
        out.extend_from_slice(name.as_bytes());
        out.resize(data, 0);
        out.extend_from_slice(bytes);
        if size % 2 == 1 {
            out.push(b'\n');
        }
    }
    Ok(())
}

/// Write decimal digits left-aligned in a space-filled field.
fn put_field(field: &mut [u8], mut n: usize) -> Result<(), StoreFailed> {
    let mut used = 0;
    loop {
        *field.get_mut(used).ok_or(StoreFailed)? = *b"0123456789".get(n % 10).ok_or(StoreFailed)?;
        used += 1;
        n /= 10;
        if n == 0 {
            field.get_mut(..used).ok_or(StoreFailed)?.reverse();
            return Ok(());
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The seams and the phases

/// The C compiler strategy (rule 78). One compile: the unit's cooked argv run against the
/// guest roots; the object put in the file area; the files it read (its depfile's), guest
/// paths. A compile that exits nonzero is [`Compiled::Failed`], with its first error lines.
pub trait CCompiler {
    const KIND: CompilerKind;
    fn compile<'a>(&mut self, unit: &Compile<'_, '_>, alloc: Alloc<'a>) -> Result<Compiled<'a>, Refused<'a>>;
}

/// What a compile came to.
#[derive(Debug)]
pub enum Compiled<'a> {
    Made { object: FileRef, reads: GuardedVec<'a, GuardedString<'a>> },
    /// The compiler said no: its status and the first [`ERROR_LINES`] lines of its standard
    /// error, its paths shown as the guest's.
    Failed { status: i32, first_lines: GuardedString<'a> },
}

/// The compile could not be run at all (the sandbox refused it, the deadline passed, the file
/// area failed): the strategy's words.
#[derive(Debug)]
pub struct Refused<'a> {
    pub words: GuardedString<'a>,
}

/// The records' store: a key's bytes, written once (other bytes at a held key are refused).
pub trait CStore {
    /// The bytes at `key` into `into` (cleared first); `false` when there are none.
    fn get(&mut self, key: ContentId, into: &mut blaze_own::cap::Vec<u8>) -> Result<bool, StoreFailed> using alloc: Alloc<'_>;
    fn put(&mut self, key: ContentId, bytes: &[u8]) -> Result<(), StoreFailed>;
}

/// The store refused (the caller's words are its own).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreFailed;

/// The file area: bytes by sha256.
pub trait Area {
    fn put(&mut self, bytes: &[u8]) -> Result<FileRef, StoreFailed>;
    fn read(&self, file: FileRef, into: &mut blaze_own::cap::Vec<u8>) -> Result<(), StoreFailed> using alloc: Alloc<'_>;
    /// Whether `file` is still present in the area with its expected byte length.
    /// Auxiliary GC (`v2/build-script/files`) can evict blobs independently of the key-value
    /// store, so a store hit is only valid while its referenced file still exists in the area.
    fn has(&self, file: FileRef) -> bool;

    /// Verifies that `file` is still present in this area with its expected byte length,
    /// returning a [`VerifiedFileRef`] proof token on hit or `None` if evicted.
    fn verify(&self, file: FileRef) -> Option<VerifiedFileRef> {
        self.has(file).then_some(VerifiedFileRef(file))
    }

    /// Stores `bytes` into this area and returns its [`VerifiedFileRef`] proof token.
    fn put_verified(&mut self, bytes: &[u8]) -> Result<VerifiedFileRef, StoreFailed> {
        self.put(bytes).map(VerifiedFileRef)
    }
}

/// Why one crate's C tasks gave no archives. Each names the crate (rule 19); a failed compile
/// names its source and its first error lines.
#[derive(Debug)]
pub enum TaskError<'a, 'b> {
    Plan { package: &'b str, why: PlanError<'b> },
    /// The source the plan names is not there.
    NoSource { package: &'b str, source: &'b str },
    Compile { package: &'b str, source: &'b str, status: i32, first_lines: GuardedString<'a> },
    /// The script assumed `source` compiles ([`Plan`]); it does not.
    Assumed { package: &'b str, source: &'b str, status: i32, first_lines: GuardedString<'a> },
    Refused { package: &'b str, source: &'b str, words: GuardedString<'a> },
    /// The compile read a path outside every guest root (its depfile's).
    ReadOutside { package: &'b str, source: &'b str, path: GuardedString<'a> },
    PathSets { package: &'b str, source: &'b str },
    Fact { package: &'b str, path: &'b str, error: FactError },
    Store { package: &'b str, what: &'static str },
    /// A record at a key that is not of its form.
    Damaged { package: &'b str, key: ContentId },
}

/// A miss names the exact unpublished branch or the evicted leaf to restore. Only
/// `look` can construct it. The native parallel driver carries it across compilation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Vacancy {
    compiler: ContentId,
    pre: ContentId,
    key: ContentId,
    depth: u32,
    destination: Destination,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Destination {
    Root,
    Child { parent: ContentId, set: ContentId },
    Restore { parent: ContentId, expected: FileRef },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Looked {
    Hit(VerifiedFileRef),
    Miss { pre: ContentId, free_slot: Vacancy },
}

fn source_digest<'a, 'b>(package: &'b str, source: &'b str, today: &dyn Today) -> Result<[u8; 32], TaskError<'a, 'b>> {
    today.file(source).map_err(|error| TaskError::Fact { package, path: source, error })?
        .ok_or(TaskError::NoSource { package, source })
}

/// Follow only the branches selected by today's facts. An object at the root would
/// bypass dependency validation and is never a valid record.
pub fn look<'a, 'b>(
    package: &'b str,
    unit: &Compile<'_, 'b>,
    toolchain: &Toolchain<'_>,
    today: &dyn Today,
    area: &dyn Area,
    store: &mut dyn CStore,
    alloc: Alloc<'_>,
) -> Result<Looked, TaskError<'a, 'b>> {
    let compiler = compiler_key(toolchain, NoPlant);
    let pre = compile_key(unit, source_digest(package, unit.source, today)?, compiler);
    let mut vacancy = Vacancy { compiler, pre, key: pre, depth: 0, destination: Destination::Root };
    with alloc = alloc {
        let mut held = Scratch::new();
        loop {
            let key = vacancy.key;
            if !store.get(key, &mut held).map_err(|StoreFailed| TaskError::Store { package, what: "an object or dependency record" })? {
                return Ok(Looked::Miss { pre, free_slot: vacancy });
            }
            if let Some(file) = decode_file_record(&held) {
                let Destination::Child { parent, .. } = vacancy.destination else {
                    return Err(TaskError::Damaged { package, key });
                };
                if let Some(present) = area.verify(file) {
                    return Ok(Looked::Hit(present));
                }
                vacancy.destination = Destination::Restore { parent, expected: file };
                return Ok(Looked::Miss { pre, free_slot: vacancy });
            }
            let set = PathSet::open(&held).ok_or(TaskError::Damaged { package, key })?;
            if vacancy.depth >= PATH_SETS {
                return Err(TaskError::PathSets { package, source: unit.source });
            }
            vacancy.destination = Destination::Child { parent: key, set: set.id };
            vacancy.depth += 1;
            vacancy.key = object_key(key, &set, today).map_err(|error| TaskError::Fact { package, path: unit.source, error })?;
        }
    }
}

/// Publish the leaf first. If the dependency set changed, publish its parent last, so
/// a failed write cannot leave a path set pointing to an incomplete new object.
#[expect(clippy::too_many_arguments, reason = "each is one input of the records, named at the call")]
pub fn admit<'a, 'b, 'r>(
    package: &'b str,
    unit: &Compile<'_, 'b>,
    pre: ContentId,
    free_slot: Vacancy,
    object: FileRef,
    reads: impl IntoIterator<Item = &'r str>,
    roots: &GuestRoots<'_>,
    today: &dyn Today,
    store: &mut dyn CStore,
    alloc: Alloc<'a>,
) -> Result<(), TaskError<'a, 'b>> {
    with alloc = alloc {
        let refused = |words: &str| TaskError::Refused { package, source: unit.source, words: GuardedString::from_str_in(words, alloc) };
        let source = source_digest(package, unit.source, today)?;
        if pre != free_slot.pre || compile_key(unit, source, free_slot.compiler) != pre {
            return Err(refused("the compile inputs changed after cache lookup"));
        }
        let mut files = Scratch::new();
        let mut folders = Scratch::new();
        let outside = |path: &str| TaskError::ReadOutside { package, source: unit.source, path: GuardedString::from_str_in(path, alloc) };
        // A quoted include can traverse siblings ("../other/header.h"). A single
        // recursive listing per participating root covers those negative probes as
        // well as each nested search directory, including absent ones.
        for path in unit.searched.iter().copied().chain(core::iter::once(unit.source)) {
            let root = roots.root_of(path).ok_or_else(|| outside(path))?;
            if let Some(folder) = listing_root(root, roots) {
                folders.push(folder);
            }
        }
        let mut saw_source = false;
        for path in reads {
            let root = roots.root_of(path).ok_or_else(|| outside(path))?;
            if path == unit.source {
                saw_source = true;
            } else if let Some(folder) = listing_root(root, roots) {
                folders.push(folder);
                files.push(path);
            }
        }
        if !saw_source {
            return Err(refused("the compiler dependency report did not include the source"));
        }
        files.sort_unstable();
        dedup_sorted(&mut files);
        folders.sort_unstable();
        dedup_sorted(&mut folders);
        let mut bytes = Scratch::new();
        encode_path_set(&files, &folders, &mut bytes).map_err(refused)?;
        let set = PathSet::open(&bytes).ok_or_else(|| refused("invalid compiler dependency paths"))?;
        let key = free_slot.key;
        let same = match free_slot.destination {
            Destination::Root => None,
            Destination::Child { parent, set: previous } => (previous == set.id).then_some(parent),
            Destination::Restore { parent, expected } => {
                if expected != object {
                    return Err(refused("rebuilding an evicted object changed its bytes"));
                }
                Some(parent)
            }
        };
        let parent_key = same.unwrap_or(key);
        let child = branch(parent_key, &set, today).map_err(|error| TaskError::Fact { package, path: unit.source, error })?;
        if let Some(path) = child.missing {
            let mut words = GuardedString::from_str("missing compiler dependency: ");
            words.push_str(path);
            return Err(TaskError::Refused { package, source: unit.source, words });
        }
        if same.is_some() && child.key != key {
            return Err(refused("compiler dependencies changed after cache lookup"));
        }
        // The leaf key also authenticates the exact dependency set on restoration.
        if same.is_none() && free_slot.depth >= PATH_SETS {
            return Err(TaskError::PathSets { package, source: unit.source });
        }
        store.put(child.key, &encode_file_record(object)).map_err(|StoreFailed| TaskError::Store { package, what: "an object" })?;
        if same.is_none() {
            store.put(key, &bytes).map_err(|StoreFailed| TaskError::Store { package, what: "a path set" })?;
        }
        Ok(())
    }
}

fn listing_root<'p>(root: GuestRoot<'p>, roots: &GuestRoots<'p>) -> Option<&'p str> {
    match root {
        GuestRoot::Package => Some(roots.package),
        GuestRoot::Out => Some(roots.out),
        GuestRoot::Dep(path) => Some(path),
        // Covered by the SDK identity in the pre key.
        GuestRoot::Sysroot => None,
    }
}

/// One archive made or found: its name relative to the guest `OUT_DIR` and its file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Made<'b> {
    pub name: &'b str,
    pub file: FileRef,
}

/// The archive `plan` names from its members' objects (`objects[unit]`): found at its key,
/// else written by [`write_archive`], put in the area and recorded. `ran` is told whether it
/// was made now.
pub fn archive<'a, 'b>(
    package: &'b str,
    plan: &ArchivePlan<'_, 'b>,
    units: &[Compile<'_, 'b>],
    objects: &[FileRef],
    area: &mut dyn Area,
    store: &mut dyn CStore,
    alloc: Alloc<'_>,
) -> Result<(Made<'b>, bool), TaskError<'a, 'b>> {
    with alloc = alloc {
        let mut members = Scratch::with_capacity(plan.members.len());
        for unit in plan.members.iter() {
            let Ok(unit) = usize::try_from(*unit) else {
                return Err(TaskError::Store { package, what: "an archive member index exceeding the address space" });
            };
            let Some((compile, object)) = units.get(unit).zip(objects.get(unit)) else {
                return Err(TaskError::Store { package, what: "an archive member without a compiled object" });
            };
            members.push((file_name(compile.output), *object));
        }
        let key = archive_key(plan.name, &members);
        let mut held = Scratch::new();
        if store.get(key, &mut held).map_err(|StoreFailed| TaskError::Store { package, what: "an archive" })? {
            match decode_verified_file_record(&held, area) {
                VerifiedRecord::Present(file) => return Ok((Made { name: plan.name, file: file.file() }, false)),
                VerifiedRecord::Evicted => {}
                VerifiedRecord::Damaged => return Err(TaskError::Damaged { package, key }),
            }
        }
        let mut bodies = Scratch::with_capacity(members.len());
        for (_, file) in members.iter() {
            if file.len >= 9_999_999_999 || file.len > crate::wire_len(usize::MAX >> 1) {
                return Err(TaskError::Store { package, what: "an object too large for an archive member" });
            }
            let mut body = Scratch::new();
            area.read(*file, &mut body).map_err(|StoreFailed| TaskError::Store { package, what: "an object's bytes" })?;
            if crate::wire_len(body.len()) != file.len {
                return Err(TaskError::Store { package, what: "an object with a mismatched length" });
            }
            bodies.push(body);
        }
        let mut named = Scratch::with_capacity(members.len());
        for (&(name, _), body) in members.iter().zip(bodies.iter()) {
            named.push((name, body.as_slice()));
        }
        let mut bytes = Scratch::new();
        write_archive(&named, &mut bytes).map_err(|StoreFailed| TaskError::Store { package, what: "an archive exceeding its format limits" })?;
        let file = area.put(&bytes).map_err(|StoreFailed| TaskError::Store { package, what: "an archive's bytes" })?;
        store.put(key, &encode_file_record(file)).map_err(|StoreFailed| TaskError::Store { package, what: "an archive" })?;
        Ok((Made { name: plan.name, file }, true))
    }
}

fn file_name(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// What one crate's tasks came to.
#[derive(Debug)]
pub struct CrateRun<'a, 'b> {
    pub made: GuardedVec<'a, Made<'b>>,
    pub counts: Counts,
    /// Object tasks run now (misses).
    pub objects_ran: u32,
    /// Archive tasks run now.
    pub archives_ran: u32,
}

/// A state a driver cannot lay ([`laid_state`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayError<'b> {
    /// The record has no state `state`.
    NoState { state: u32 },
    /// `name` is the record's final file, kept in the file area, not inline: no state of
    /// today's records names one (script.rs `c_inputs` marks only inline files final).
    Unheld { state: u32, name: &'b str },
}

impl core::fmt::Display for LayError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            LayError::NoState { state } => write!(f, "the record names OUT_DIR state {state}, which it does not hold"),
            LayError::Unheld { state, name } => write!(f, "OUT_DIR state {state}'s file {name} is neither held nor inline in the record"),
        }
    }
}

/// The `OUT_DIR` state `state` as a driver lays it for the compiles that saw it: each entry's
/// name from `OUT_DIR`, `None` for a folder, else the file's bytes as the script left them at
/// the spawn (outputs.rs, THE C INPUTS).
pub fn laid_state<'a, 'b>(outputs: &OutputsRef<'b>, state: u32, alloc: Alloc<'a>) -> Result<GuardedVec<'a, (&'b str, Option<&'b [u8]>)>, LayError<'b>> {
    let entries = outputs.c_state(state).ok_or(LayError::NoState { state })?;
    let mut laid = GuardedVec::new_in(alloc);
    let mut finals = outputs.files();
    for (name, snap) in entries {
        let bytes = match snap {
            crate::outputs::Snap::Folder => None,
            crate::outputs::Snap::Held(digest) => Some(outputs.c_held(&digest).ok_or(LayError::Unheld { state, name })?),
            crate::outputs::Snap::Final => {
                let (_, bytes) = finals.find(|(path, _)| *path == name).ok_or(LayError::Unheld { state, name })?;
                Some(bytes)
            }
        };
        laid.push((name, bytes));
    }
    Ok(laid)
}

/// [`FactError::code`] of an absent state or a final file the record cannot lay inline.
pub const NO_STATE: u16 = u16::MAX - 8;

/// Today's facts of one `OUT_DIR` state. Held and final inline files share the same
/// [`crate::outputs::snap_digest`]. Other roots are served by `rest`.
pub struct StateToday<'t, 'b> {
    pub outputs: &'t OutputsRef<'b>,
    pub state: u32,
    pub rest: &'t dyn Today,
}

impl StateToday<'_, '_> {
    /// `path` from the guest `OUT_DIR` (`""` itself), or `None` outside it.
    fn under<'p>(&self, path: &'p str) -> Option<&'p str> {
        let out = self.outputs.out_dir();
        if path == out {
            return Some("");
        }
        path.strip_prefix(out)?.strip_prefix('/')
    }

    /// One cursor per strictly sorted path set. Missing entries leave the next greater
    /// name in place. Start the state walk only on the first OUT_DIR read.
    fn sorted_files(&self) -> impl FnMut(&str) -> Result<Option<[u8; 32]>, FactError> + '_ {
        let mut entries = None;
        let mut finals = self.outputs.files();
        move |path: &str| {
            let Some(rel) = self.under(path) else { return self.rest.file(path) };
            let absent = FactError { code: NO_STATE };
            if entries.is_none() {
                entries = Some(self.outputs.c_state(self.state).ok_or(absent)?.peekable());
            }
            let cursor = entries.as_mut().ok_or(absent)?;
            while cursor.next_if(|(name, _)| *name < rel).is_some() {}
            match cursor.next_if(|(name, _)| *name == rel) {
                None | Some((_, crate::outputs::Snap::Folder)) => Ok(None),
                Some((_, crate::outputs::Snap::Held(digest))) => Ok(Some(digest)),
                Some((name, crate::outputs::Snap::Final)) => {
                    let (_, bytes) = finals.find(|(path, _)| *path == name).ok_or(absent)?;
                    Ok(Some(crate::outputs::snap_digest(bytes)))
                }
            }
        }
    }
}

impl Today for StateToday<'_, '_> {
    fn state_today(&self) -> Option<&StateToday<'_, '_>> {
        Some(self)
    }

    fn file(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        self.sorted_files()(path)
    }

    fn listing(&self, path: &str) -> Result<Option<[u8; 32]>, FactError> {
        let mut path = path.trim_end_matches('/');
        while let Some(parent) = path.strip_suffix("/.") {
            path = parent.trim_end_matches('/');
        }
        let Some(rel) = self.under(path) else { return self.rest.listing(path) };
        let entries = self.outputs.c_state(self.state).ok_or(FactError { code: NO_STATE })?;
        let mut hasher = Hasher::new("c_tasks state listing 2");
        let mut folder = rel.is_empty();
        for (name, snap) in entries {
            let is_dir = matches!(snap, crate::outputs::Snap::Folder);
            if name == rel {
                folder = is_dir;
            } else {
                let below = if rel.is_empty() { Some(name) } else { name.strip_prefix(rel).and_then(|r| r.strip_prefix('/')) };
                if let Some(below) = below {
                    // A nested entry also establishes every implicit ancestor.
                    folder = true;
                    hasher.part(below.as_bytes()).update(&[u8::from(is_dir)]);
                }
            }
        }
        Ok(folder.then(|| hasher.finish().0))
    }
}

/// Today's facts of each `OUT_DIR` state: the guest `OUT_DIR` as the state laid it, every
/// other root as it is.
pub trait Todays {
    fn of(&self, state: u32) -> &dyn Today;
}

/// The reference driver of one crate's tasks, in order: plan, look each unit up (against its
/// state's today), compile each miss with `compiler`, record it, then each archive. The
/// command's driver runs the same phases with the misses in parallel; a test holds the two
/// equal.
#[expect(clippy::too_many_arguments, reason = "each is one seam or input, named at the call")]
pub fn run_crate<'a, 'b, C: CCompiler>(
    package: &'b str,
    outputs: &OutputsRef<'b>,
    roots: &GuestRoots<'_>,
    demand: &[&str],
    toolchain: &Toolchain<'_>,
    compiler: &mut C,
    todays: &dyn Todays,
    area: &mut dyn Area,
    store: &mut dyn CStore,
    alloc: Alloc<'a>,
) -> Result<CrateRun<'a, 'b>, TaskError<'a, 'b>> {
    let plan = plan(outputs, roots, demand, alloc).map_err(|why| TaskError::Plan { package, why })?;
    if toolchain.kind != C::KIND {
        if let Some(unit) = plan.units.first() {
            return Err(TaskError::Refused {
                package,
                source: unit.source,
                words: GuardedString::from_str_in("the compiler strategy differs from the configured toolchain", alloc),
            });
        }
    }
    with alloc = alloc {
        let Ok(planned) = usize::try_from(plan.planned) else {
            return Err(TaskError::Store { package, what: "an archive plan exceeding the address space" });
        };
        let mut objects = Scratch::with_capacity(plan.units.len());
        let mut objects_ran = 0;
        for (at, unit) in plan.units.iter().enumerate() {
            let assumed = at >= planned;
            let today = todays.of(unit.state);
            let file = match look(package, unit, toolchain, today, area, store, alloc)? {
                Looked::Hit(file) => file.file(),
                Looked::Miss { pre, free_slot } => {
                    objects_ran += 1;
                    match compiler.compile(unit, alloc) {
                        Ok(Compiled::Made { object, reads }) => {
                            admit(package, unit, pre, free_slot, object, reads.iter().map(|read| read.as_str()), roots, today, store, alloc)?;
                            object
                        }
                        Ok(Compiled::Failed { status, first_lines }) if assumed => return Err(TaskError::Assumed { package, source: unit.source, status, first_lines }),
                        Ok(Compiled::Failed { status, first_lines }) => return Err(TaskError::Compile { package, source: unit.source, status, first_lines }),
                        Err(refused) => return Err(TaskError::Refused { package, source: unit.source, words: refused.words }),
                    }
                }
            };
            objects.push(file);
        }
        let mut made = GuardedVec::with_capacity(plan.archives.len());
        let mut archives_ran = 0;
        let (units, files) = plan.units.get(..planned).zip(objects.get(..planned))
            .ok_or(TaskError::Store { package, what: "an archive plan exceeding the compiled objects" })?;
        for archive_plan in plan.archives.iter() {
            let (one, ran) = archive(package, archive_plan, units, files, area, store, alloc)?;
            archives_ran += u32::from(ran);
            made.push(one);
        }
        Ok(CrateRun { made, counts: plan.counts, objects_ran, archives_ran })
    }
}

/// The script's outputs as the link reads them after its tasks ran: the record's own, its
/// requests dropped (they ran: natives.rs `DeferredC` fires only on a record whose requests did
/// not), with their states and process trees' folders; each file the process tree made or
/// changed (`tree`, c_tasks_tree.rs `run_tree`) a stored file at its name, in place of the
/// script's own file of that name; each archive a stored file at its name. The caller encodes
/// it ([`crate::Outputs::encode`]) and opens it with the file area the files were put in.
pub fn built<'a>(outputs: &OutputsRef<'_>, made: &[Made<'_>], tree: &[crate::outputs::StoredFile<'_>], alloc: Alloc<'a>) -> Result<crate::Outputs<'a>, crate::outputs::FileError> {
    let mut owned = outputs.owned_without_requests(alloc);
    // Merge all replacements once, then append in name order. Repeated retain and
    // insertion into the middle of the output would copy the whole tree per file.
    with alloc = alloc {
        let previous = core::mem::replace(&mut owned.stored, GuardedVec::new_in(alloc));
        let mut stored = Scratch::new();
        for file in tree {
            stored.push((file.name.as_str(), file.len, file.mode, file.sha256));
        }
        stored.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let replaced = |name: &str| stored.binary_search_by(|entry| entry.0.cmp(name)).is_ok();
        owned.files.retain(|file| !replaced(file.name.as_str()));
        let mut retained = Scratch::new();
        for file in previous.iter() {
            if !replaced(file.name.as_str()) {
                retained.push((file.name.as_str(), file.len, file.mode, file.sha256));
            }
        }
        stored.extend_from_iter(retained.iter().copied());
        for one in made {
            stored.push((one.name, one.file.len, crate::outputs::FileMode::Plain, one.file.sha256));
        }
        stored.sort_unstable_by(|a, b| a.0.cmp(b.0));
        for &(name, len, mode, sha256) in stored.iter() {
            owned.add_stored(name, len, mode, sha256, crate::outputs::FileLimits::DEFAULT, alloc)?;
        }
    }
    Ok(owned)
}
