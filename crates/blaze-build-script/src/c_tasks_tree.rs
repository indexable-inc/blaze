//! A build script's process-tree requests run as ONE task (c.md D174, design A): the part of
//! it that does no IO. tikv-jemalloc-sys's script spawns `sh <OUT_DIR>/build/configure ...`,
//! `make -j 1` and `make -j 1 install_lib_static install_include`, each in `<OUT_DIR>/build`
//! with `CC`, `CFLAGS`, `LDFLAGS` and `CPPFLAGS` set; `check` answers each "exit 0" and keeps
//! it (c_tasks.rs [`crate::c_tasks::Request::Tree`]) with the folder it was spawned in and its
//! environment (outputs.rs [`crate::outputs::CTree`]). `run` and `test` need what the tree
//! makes (`build/lib/libjemalloc_pic.a`, the headers it installs), so the tree runs once, its
//! requests in spawn order against one `OUT_DIR` laid from the state they saw, and its files
//! are a record found by key next time (rule 77: a second run executes nothing).
//!
//! - [`tree_job`]: the requests read into steps (argv, folder, environment), refused by name
//!   when a request has no recorded folder ([`TreeError::NoContext`]: a record made before the
//!   sandbox kept them), when two saw different `OUT_DIR` states ([`TreeError::StatesDiffer`]:
//!   the script wrote between them, and one laid folder cannot be both), or when one ran
//!   outside the guest `OUT_DIR` ([`TreeError::CwdOutside`]: the package is read-only);
//! - [`tree_key`]: what the tree's files are a function of (below);
//! - [`run_tree`]: the reference driver over the [`TreeRunner`] seam (rule 78: the sandboxed
//!   host-tool runner of blaze-proc-macro native_c_tasks.rs now; a deterministic sandbox
//!   later) and the store: found by key, or run, checked and recorded.
//!
//! THE KEY. The steps as recorded (each argv joined by NUL, its guest folder, its environment
//! with guest spellings: the host folders never enter it), the `OUT_DIR` state they saw by
//! content ([`state_digest`]), the C toolchain (the shelf's digest, the SDK's identity, the
//! target), each host tool the runner grants by its SHA-256 and its row's `runs_out_dir`
//! (`crate::key::HostToolKey`, D71), the OS's build (the host tools' libraries and `/bin/sh`'s
//! shell are the OS's: its build names them all; D112 interim), each laid source root by its
//! digest (the package), the runner's form (what it adds to the environment and how it lays
//! the state), [`FIXED_ENV`] and the link instructions that determine demand. The runner
//! refuses a demanded non-file or host-bearing log it could otherwise leave out.
//!
//! THE RECORD at the key ([`TREE_MAGIC`]): the count left out and the files the tree made or changed under `OUT_DIR`,
//! each its name, length, mode and SHA-256, sorted by name; their bytes are in the home's file
//! area. Nothing here reads a clock, a host path or the environment (rule 75).

#![blaze::sans_io]

use blaze_ids::{ContentId, Hasher};
use blaze_own::Alloc;

use crate::c_tasks::{Area, CStore, FORM, FileRef, GuestRoot, GuestRoots, LayError, Refused, Toolchain};
use crate::guarded::{GuardedString, GuardedVec, Scratch};
use crate::key::HostToolKey;
use crate::outputs::{CTreeRef, FileMode, OutputsRef, Snap, StoredFile};

/// The variables every tree runs with, whatever the script gave, sorted: one language
/// (`LANG=C`, `LC_ALL=C`), one clock (`SOURCE_DATE_EPOCH=0`, which the run's fixed clock also
/// reads), one zone (`TZ=UTC0`), and archives with no dates (`ZERO_AR_DATE=1`; Apple's `ar` and
/// `ranlib` read `ZERO_AR_DATE`; the shelf's `llvm-ar` writes none by default).
/// Shared from [`crate::toolchain::DETERMINISTIC_SCRIPT_ENV`] (Rule 30).
pub const FIXED_ENV: [(&str, &str); 5] = crate::toolchain::DETERMINISTIC_SCRIPT_ENV;

/// How many of the last lines of a failed step's standard error an error keeps.
pub const TREE_LINES: usize = 20;

/// The most files one tree's record may hold (rule 18): `make install` of a C library leaves a
/// few hundred objects and headers.
pub const MOST_TREE_FILES: usize = 1 << 14;

/// A tree record's first bytes.
pub const TREE_MAGIC: &[u8; 5] = b"BCTR2";

/// One recorded tree request: its index, its argv joined by NUL, and its folder and
/// environment.
#[derive(Clone, Copy, Debug)]
pub struct TreeStep<'b> {
    pub request: u32,
    pub text: &'b str,
    pub tree: CTreeRef<'b>,
}

impl<'b> TreeStep<'b> {
    /// Its argv, program first.
    pub fn argv(&self) -> impl Iterator<Item = &'b str> {
        self.text.split('\0')
    }
}

/// A crate's tree requests, in spawn order, and the one `OUT_DIR` state they saw.
#[derive(Debug)]
pub struct TreeJob<'a, 'b> {
    pub steps: GuardedVec<'a, TreeStep<'b>>,
    pub state: u32,
}

/// What the tree's files are a function of beyond its record ([`tree_key`]).
#[derive(Clone, Copy, Debug)]
pub struct TreeInputs<'i> {
    pub toolchain: &'i Toolchain<'i>,
    /// Each granted program by its SHA-256, in the table's order.
    pub tools: &'i [HostToolKey<'i>],
    /// The OS's build (`25B78`): the host tools' libraries and shells.
    pub os_build: &'i str,
    /// Each laid source root: its guest spelling and its digest.
    pub sources: &'i [(&'i str, [u8; 32])],
    /// The runner's form: a change to what it adds or how it lays takes another.
    pub runner: &'i str,
}

/// How a step that did not succeed ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TreeExit {
    Code(i32),
    Signal(i32),
    /// The tree's deadline passed; its process group was killed.
    Deadline,
    /// A stream or a budget passed its cap; its process group was killed.
    Over,
}

impl core::fmt::Display for TreeExit {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TreeExit::Code(code) => write!(f, "exit {code}"),
            TreeExit::Signal(signal) => write!(f, "signal {signal}"),
            TreeExit::Deadline => write!(f, "stopped at the tree's deadline, its process group killed (rule 18)"),
            TreeExit::Over => write!(f, "stopped past its output or budget cap, its process group killed (rule 18)"),
        }
    }
}

/// What a run of the tree came to.
#[derive(Debug)]
pub enum TreeRan<'a> {
    /// Every step exited 0: the files it made or changed, stored in the file area, and how many
    /// it made that are not kept (a file holding the run's host folder: a log, a depfile).
    Made { files: GuardedVec<'a, StoredFile<'a>>, left_out: u32 },
    /// Step `request` did not succeed: how, and its last [`TREE_LINES`] lines of standard error
    /// with the host folders shown as their guest spellings.
    Failed { request: u32, exit: TreeExit, last_lines: GuardedString<'a> },
    /// Every step exited 0, and the tree made `file` (relative to `OUT_DIR`) holding the host
    /// folder `host`, and `file` is none [`left_out_holding_a_host_folder`] lets go: a record of
    /// it would hold this machine (rule 25), and leaving it out would leave a later step to find
    /// it missing with no cause given (rule 3).
    HostPath { file: GuardedString<'a>, host: GuardedString<'a> },
}

/// Whether a file the tree made that holds a host folder is let go (counted in
/// [`TreeRan::Made`]'s `left_out`, never stored): a log (`*.log`: configure's `config.log`)
/// or a depfile (`*.d`: the compiler's `-MD` output, make's own input), which only the build
/// system that wrote it reads, and only in the folder it was written in. Any other is
/// [`TreeRan::HostPath`]. `name` is relative to `OUT_DIR`.
pub fn left_out_holding_a_host_folder(name: &str) -> bool {
    let base = name.rsplit('/').next().unwrap_or(name);
    base.ends_with(".log") || base.ends_with(".d")
}

/// The tree strategy (rule 78): runs `job`'s steps in order against `outputs`' state
/// `job.state` laid as the guest `OUT_DIR`, each step in its recorded folder with its recorded
/// environment, and stores what it made. `key` names the run's folder.
pub trait TreeRunner {
    fn run<'a>(&mut self, job: &TreeJob<'_, '_>, outputs: &OutputsRef<'_>, key: ContentId, alloc: Alloc<'a>) -> Result<TreeRan<'a>, Refused<'a>>;
}

/// The tree's files, found or made.
#[derive(Debug)]
pub struct TreeDone<'a> {
    pub key: ContentId,
    /// Sorted by name.
    pub files: GuardedVec<'a, StoredFile<'a>>,
    /// Whether it ran now.
    pub ran: bool,
    pub left_out: u32,
}

/// Why a crate's tree gave no files. Each names the crate (rule 19).
#[derive(Debug)]
pub enum TreeError<'a, 'b> {
    /// The crate's plan names no tree request.
    NoTrees { package: &'b str },
    /// Request `request` has no recorded folder and environment: its record was made before the
    /// script sandbox kept them (outputs.rs `CTree`); the script must run again.
    NoContext { package: &'b str, request: u32 },
    /// Request `request` saw `OUT_DIR` state `seen`, an earlier one `first`.
    StatesDiffer { package: &'b str, request: u32, first: u32, seen: u32 },
    /// Request `request` was spawned in `cwd`, outside the guest `OUT_DIR`.
    CwdOutside { package: &'b str, request: u32, cwd: &'b str },
    /// The state cannot be read from the record.
    State { package: &'b str, why: LayError<'b> },
    Failed { package: &'b str, request: u32, command: GuardedString<'a>, exit: TreeExit, last_lines: GuardedString<'a> },
    /// The runner could not run it (the sandbox, a tool not granted, the disk).
    Refused { package: &'b str, words: GuardedString<'a> },
    /// The runner gave a file name no record may hold, or one name twice, or too many files.
    BadFile { package: &'b str, name: GuardedString<'a> },
    /// The tree made `file` holding the host folder `host` ([`TreeRan::HostPath`]).
    HostPath { package: &'b str, file: GuardedString<'a>, host: GuardedString<'a> },
    Store { package: &'b str, operation: &'static str },
    RecordLength { package: &'b str, error: core::num::TryFromIntError },
    Damaged { package: &'b str, key: ContentId },
}

impl core::fmt::Display for TreeError<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TreeError::NoTrees { package } => write!(f, "the C of {package}: no process-tree request to run"),
            TreeError::NoContext { package, request } => write!(
                f,
                "the C of {package}: process-tree request {request} has no recorded folder and environment (outputs.rs `CTree`): its build script's record must be made again"
            ),
            TreeError::StatesDiffer { package, request, first, seen } => write!(
                f,
                "the C of {package}: process-tree request {request} saw OUT_DIR state {seen}, an earlier one state {first}: the script wrote between them, and one tree runs against one state"
            ),
            TreeError::CwdOutside { package, request, cwd } => {
                write!(f, "the C of {package}: process-tree request {request} was spawned in `{cwd}`, outside its OUT_DIR (the package is read-only)")
            }
            TreeError::State { package, why } => write!(f, "the C of {package}: its process tree's OUT_DIR: {why}"),
            TreeError::Failed { package, request, command, exit, last_lines } => {
                write!(f, "the C of {package}: process-tree request {request} failed ({exit}): {}\n{}", command.as_str(), last_lines.as_str())
            }
            TreeError::Refused { package, words } => write!(f, "the C of {package}: its process tree could not be run: {}", words.as_str()),
            TreeError::BadFile { package, name } => write!(f, "the C of {package}: its process tree left `{}`, which a record cannot hold (a bad name, twice, or past {MOST_TREE_FILES} files)", name.as_str()),
            TreeError::HostPath { package, file, host } => write!(
                f,
                "the C of {package}: its process tree made `$OUT_DIR/{}`, which holds this machine's folder `{}`; no record may hold a machine's path (rule 25: equal inputs, equal bytes), and only a log or a depfile is let go (c_tasks_tree.rs `left_out_holding_a_host_folder`)",
                file.as_str(),
                host.as_str()
            ),
            TreeError::Store { package, operation } => write!(f, "the C of {package}: the store refused to {operation} its process tree's record"),
            TreeError::RecordLength { package, error } => write!(f, "the C of {package}: process-tree record length: {error}"),
            TreeError::Damaged { package, key } => write!(f, "the C of {package}: the process-tree record at {key:?} is not of its form (c_tasks_tree.rs `TREE_MAGIC`)"),
        }
    }
}

/// The crate's tree requests `trees` (c_tasks.rs [`crate::c_tasks::Plan::trees`]) read into
/// one job.
pub fn tree_job<'a, 'b>(package: &'b str, outputs: &OutputsRef<'b>, roots: &GuestRoots<'_>, trees: &[u32], alloc: Alloc<'a>) -> Result<TreeJob<'a, 'b>, TreeError<'a, 'b>> {
    let mut steps: GuardedVec<'a, TreeStep<'b>> = GuardedVec::with_capacity_in(trees.len(), alloc);
    let mut state: Option<u32> = None;
    // Both the plan and the validated context table are in spawn order. Consume each
    // stream once, including any intervening non-tree requests.
    let mut requests = outputs.c_requests().zip(outputs.c_request_states()).enumerate();
    let mut contexts = outputs.c_trees();
    for &request in trees {
        let missing = TreeError::NoContext { package, request };
        let Ok(index) = usize::try_from(request) else { return Err(missing) };
        let Some((_, (text, seen))) = requests.find(|(at, _)| *at == index) else { return Err(missing) };
        let Some(tree) = contexts.find(|tree| tree.request == request) else { return Err(missing) };
        match state {
            None => state = Some(seen),
            Some(first) if first != seen => return Err(TreeError::StatesDiffer { package, request, first, seen }),
            Some(_) => {}
        }
        if roots.root_of(tree.cwd) != Some(GuestRoot::Out) {
            return Err(TreeError::CwdOutside { package, request, cwd: tree.cwd });
        }
        steps.push(TreeStep { request, text, tree });
    }
    let Some(state) = state else { return Err(TreeError::NoTrees { package }) };
    Ok(TreeJob { steps, state })
}

/// The `OUT_DIR` state `state` by content: each entry's name, kind and bytes' digest (a final
/// file's by the record's own file of its name).
pub fn state_digest<'b>(outputs: &OutputsRef<'b>, state: u32) -> Result<[u8; 32], LayError<'b>> {
    let entries = outputs.c_state(state).ok_or(LayError::NoState { state })?;
    // Both streams are sorted by name. Only inline files can supply a final snapshot.
    let mut finals = outputs.files();
    let mut hasher = Hasher::new(FORM);
    hasher.part(b"tree state");
    for (name, snap) in entries {
        hasher.part(name.as_bytes());
        match snap {
            Snap::Folder => {
                hasher.update(&[0]);
            }
            Snap::Held(digest) => {
                hasher.update(&[1]).update(&digest);
            }
            Snap::Final => {
                let (_, bytes) = finals.find(|(path, _)| *path == name).ok_or(LayError::Unheld { state, name })?;
                hasher.update(&[1]).update(&crate::outputs::snap_digest(bytes));
            }
        }
    }
    Ok(hasher.finish().0)
}

/// The tree's key (module doc, THE KEY).
pub fn tree_key(job: &TreeJob<'_, '_>, outputs: &OutputsRef<'_>, inputs: &TreeInputs<'_>, state: [u8; 32]) -> ContentId {
    let mut hasher = Hasher::new(FORM);
    hasher
        .part(b"tree")
        .part(TREE_MAGIC)
        .id(&crate::c_tasks::compiler_key(inputs.toolchain, blaze_own::planted::NoPlant))
        .part(inputs.os_build.as_bytes())
        .part(inputs.runner.as_bytes())
        .part(outputs.out_dir().as_bytes())
        .part(&state);
    // These are the two input streams of c_tasks::script_demand. Frame each separately
    // and preserve their order without materializing the search path × library product.
    hasher.update(&crate::wire_len(outputs.link_search().count()).to_le_bytes());
    for (kind, path) in outputs.link_search() {
        hasher.update(&[kind.tag()]).part(path.as_bytes());
    }
    hasher.update(&crate::wire_len(outputs.link_libs().count()).to_le_bytes());
    for lib in outputs.link_libs() {
        hasher.part(lib.as_bytes());
    }
    crate::key::hash_host_tools(&mut hasher, inputs.tools);
    hasher.update(&crate::wire_len(inputs.sources.len()).to_le_bytes());
    for (guest, digest) in inputs.sources {
        hasher.part(guest.as_bytes()).part(digest);
    }
    hasher.update(&crate::wire_len(job.steps.len()).to_le_bytes());
    for step in job.steps.iter() {
        hasher.part(step.text.as_bytes()).part(step.tree.cwd.as_bytes());
        hasher.update(&crate::wire_len(step.tree.env().count()).to_le_bytes());
        for (name, value) in step.tree.env() {
            hasher.part(name.as_bytes()).part(value.as_bytes());
        }
    }
    hasher.finish()
}

/// `files` (sorted, checked) as a tree record into `out`.
fn encode_tree(files: &[StoredFile<'_>], left_out: u32, out: &mut blaze_own::cap::Vec<u8>) -> Result<(), core::num::TryFromIntError> using alloc: Alloc<'_> {
    out.clear();
    out.extend_from_slice(TREE_MAGIC);
    out.extend_from_slice(&left_out.to_le_bytes());
    out.extend_from_slice(&u32::try_from(files.len())?.to_le_bytes());
    for file in files {
        out.extend_from_slice(&u32::try_from(file.name.len())?.to_le_bytes());
        out.extend_from_slice(file.name.as_bytes());
        out.extend_from_slice(&file.len.to_le_bytes());
        out.extend_from_slice(&file.mode.word().to_le_bytes());
        out.extend_from_slice(&file.sha256);
    }
    Ok(())
}

/// A tree record's files, checked as [`check_files`] checks a run's; `None` when the bytes are
/// not one.
pub fn decode_tree<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<GuardedVec<'a, StoredFile<'a>>> {
    Some(decode_record(bytes, alloc)?.files)
}

struct TreeRecord<'a> {
    left_out: u32,
    files: GuardedVec<'a, StoredFile<'a>>,
}

fn decode_record<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<TreeRecord<'a>> {
    let mut cur = bytes.strip_prefix(TREE_MAGIC.as_slice())?;
    let left_out = word(take(&mut cur, 4)?)?;
    let Ok(n) = usize::try_from(word(take(&mut cur, 4)?)?) else { return None };
    // Four bytes of name length, at least one name byte, size, mode and SHA-256.
    if n > MOST_TREE_FILES || n > cur.len() / (4 + 1 + 8 + 4 + 32) {
        return None;
    }
    let mut files: GuardedVec<'a, StoredFile<'a>> = GuardedVec::with_capacity_in(n, alloc);
    for _ in 0..n {
        let Ok(len) = usize::try_from(word(take(&mut cur, 4)?)?) else { return None };
        let name = core::str::from_utf8(take(&mut cur, len)?).ok()?;
        let size = u64::from_le_bytes(<[u8; 8]>::try_from(take(&mut cur, 8)?).ok()?);
        let mode = FileMode::of_word(word(take(&mut cur, 4)?)?)?;
        let sha256 = <[u8; 32]>::try_from(take(&mut cur, 32)?).ok()?;
        files.push(StoredFile { name: GuardedString::from_str_in(name, alloc), len: size, mode, sha256 });
    }
    if !cur.is_empty() {
        return None;
    }
    check_files(&mut files).ok()?;
    Some(TreeRecord { left_out, files })
}

/// The next `n` bytes of `cur`, which moves past them.
fn take<'r>(cur: &mut &'r [u8], n: usize) -> Option<&'r [u8]> {
    let (head, rest) = (cur.get(..n)?, cur.get(n..)?);
    *cur = rest;
    Some(head)
}

fn word(bytes: &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(<[u8; 4]>::try_from(bytes).ok()?))
}

/// `files` sorted by name; the first name a record cannot hold (empty, absolute, a `.` or
/// `..` or empty part), held twice, or past [`MOST_TREE_FILES`], refused.
pub fn check_files<'f>(files: &'f mut [StoredFile<'_>]) -> Result<(), &'f str> {
    files.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
    let mut previous = None;
    for (at, file) in files.iter().enumerate() {
        let name = file.name.as_str();
        if !crate::outputs::valid_output_name(name)
            || u32::try_from(name.len()).is_err()
            || at >= MOST_TREE_FILES
            || previous == Some(name)
        {
            return Err(name);
        }
        previous = Some(name);
    }
    Ok(())
}

/// The last `most` lines of `text`, each line as text (a line that is not UTF-8 named so).
pub fn last_lines<'a>(text: &[u8], most: usize) -> GuardedString<'a> using alloc: Alloc<'a> {
    let text = text.strip_suffix(b"\n").unwrap_or(text);
    let lines = text.split(|b| *b == b'\n').count();
    let mut out = GuardedString::new();
    for line in text.split(|b| *b == b'\n').skip(lines.saturating_sub(most)) {
        out.push_str(core::str::from_utf8(line).unwrap_or("(a line that is not UTF-8)"));
        out.push('\n');
    }
    out
}

/// A step's text as a command line (its argv, `\0` a space): guest paths, as the script ran it.
pub fn command<'a>(text: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    let mut out = GuardedString::with_capacity(text.len());
    for (at, word) in text.split('\0').enumerate() {
        if at > 0 {
            out.push(' ');
        }
        out.push_str(word);
    }
    out
}

/// The reference driver: the job, its key, one get; on a miss the runner runs it, and its
/// files (sorted, checked) are recorded at the key.
#[expect(clippy::too_many_arguments, reason = "each is one seam or input, named at the call")]
pub fn run_tree<'a, 'b>(
    package: &'b str,
    outputs: &OutputsRef<'b>,
    roots: &GuestRoots<'_>,
    trees: &[u32],
    inputs: &TreeInputs<'_>,
    runner: &mut dyn TreeRunner,
    area: &dyn Area,
    store: &mut dyn CStore,
    alloc: Alloc<'a>,
) -> Result<TreeDone<'a>, TreeError<'a, 'b>> {
    let job = tree_job(package, outputs, roots, trees, alloc)?;
    let state = state_digest(outputs, job.state).map_err(|why| TreeError::State { package, why })?;
    let key = tree_key(&job, outputs, inputs, state);
    let present = |file: &StoredFile<'_>| area.verify(FileRef { sha256: file.sha256, len: file.len }).is_some();
    with alloc = alloc {
        let mut held = Scratch::new();
        if store.get(key, &mut held).map_err(|crate::c_tasks::StoreFailed| TreeError::Store { package, operation: "read" })? {
            let TreeRecord { files, left_out } = decode_record(&held, alloc).ok_or(TreeError::Damaged { package, key })?;
            if files.iter().all(present) {
                return Ok(TreeDone { key, files, ran: false, left_out });
            }
        }
    }
    let (mut files, left_out) = match runner.run(&job, outputs, key, alloc) {
        Ok(TreeRan::Made { files, left_out }) => (files, left_out),
        Ok(TreeRan::Failed { request, exit, last_lines }) => {
            let step = job.steps.iter().find(|step| step.request == request).ok_or(TreeError::NoContext { package, request })?;
            return Err(TreeError::Failed { package, request, command: with alloc = alloc { command(step.text) }, exit, last_lines });
        }
        Ok(TreeRan::HostPath { file, host }) => return Err(TreeError::HostPath { package, file, host }),
        Err(refused) => return Err(TreeError::Refused { package, words: refused.words }),
    };
    if let Err(name) = check_files(&mut files) {
        return Err(TreeError::BadFile { package, name: GuardedString::from_str_in(name, alloc) });
    }
    if let Some(file) = files.iter().find(|file| !present(file)) {
        let mut words = GuardedString::from_str_in("missing or invalid stored tree file: ", alloc);
        words.push_str(file.name.as_str());
        return Err(TreeError::Refused { package, words });
    }
    let bytes = with alloc = alloc {
        let mut bytes = Scratch::new();
        encode_tree(&files, left_out, &mut bytes).map_err(|error| TreeError::RecordLength { package, error })?;
        bytes
    };
    store.put(key, &bytes).map_err(|crate::c_tasks::StoreFailed| TreeError::Store { package, operation: "write" })?;
    Ok(TreeDone { key, files, ran: true, left_out })
}
