//! What one operating-system call a test made means for its result (docs/plan/design/test.md,
//! "End state", piece 11; "Not kept, refused, own"): an ASK (an outside read, whose identity
//! is digested now and again before the next run), the test's OWN business (its temporary
//! folder, its own loopback port, `/dev/null`), NOT KEPT by a named reason (the real clock, a
//! peer outside the test, code the tracer cannot see, a descriptor it did not see opened), or
//! REFUSED (a write outside its temporary folder, a connection off the machine: the sandbox
//! refuses these and the test fails naming the thing).
//!
//! [`classify`] is pure and table-driven: an [`Op`] is reduced to its [`Kind`] and [`Site`], and
//! [`RULES`] holds one row for every pair. The wrappers that OBSERVE calls inside a forked child
//! are the launcher's (they bind the program's imports of `open`, `stat`, `readdir`, `getenv`,
//! `clock_gettime`, `connect`, `bind`, `getrandom` and `posix_spawn` to recording wrappers: a
//! later piece); each calls [`Observe::saw`] before the real call, with the path already
//! resolved against the workspace root and the test's temporary folder (no `..` left: the
//! wrapper resolves it), and does what the [`Allowed`] it gets back says.
//!
//! Three rules, each from the design:
//!
//! - Randomness (`getrandom`, `/dev/urandom`) is KEPT when the provider answered it
//!   (test.md, "Not kept, refused, own"): the sandbox answers it from a seed derived from the test's
//!   base key (the suite's tool, settings and environment, then the test's name; end-state.md
//!   D177), the same whatever ran before it, so it is an input of the key, not of the world:
//!   [`Rule::Own`]. Randomness the provider did not answer (a source no wrapper binds, such as
//!   `SecRandomCopyBytes` reached as a foreign call) is not kept, by its own row.
//! - The monotonic and CPU clocks are the process's own ([`Rule::Own`]: test.md "C. End-to-end
//!   tests"): an async runtime reads `Instant` on every poll, so marking them would make every
//!   tokio test unkeepable; a pass that rested on timing is a pass, and a failure always reruns
//!   (D81). The wall clock stays [`NotKept::Clock`]: its value is never equal twice. A
//!   `#[bstd::test]` gets the virtual clock and never reaches here.
//! - A spawned WORKSPACE binary (its `CARGO_BIN_EXE_<n>` launcher stub, [`Site::WorkspaceBinary`])
//!   is a launched program whose own calls are observed by its own wrappers and join the test's
//!   asks ([`Rule::Traced`]; test.md, "Not kept, refused, own").
//!   Any other program stays [`NotKept::Foreign`]. [`classify_with`] takes the workspace
//!   binaries; [`classify`] knows none.

#![blaze::sans_io]

use blaze_own::{Alloc, cap::String};

use crate::plan::NotKept;
use crate::postings::ReadName;
use crate::result::Refusal;

/// Domain string for hashing outside reads into deterministic [`ReadName`] keys (matches
/// `crate::child::read_name`, rule 30).
pub const READ_NAME_DOMAIN: &str = "blaze test outside read 1";

/// Maximum distinct outside reads recorded per test run; exceeding this bound marks the run
/// `NotKept::Untraced` rather than growing unboundedly (rule 18).
pub const MAX_READS_PER_TEST: usize = 4096;

/// Logical kind of an outside read persisted in `ReadCatalog` (`BZTS` v4) and evaluated by
/// `TestCache`. Every variant carries strictly checkout-relative or logical names — never a host
/// absolute path (rule 21).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ReadKind {
    /// Checkout-relative file bytes (BLAKE3 of file contents, or `ABSENT`).
    FileBytes = 0,
    /// Checkout-relative file stat facts `(kind, len, exec_bit)` (never mtime/inode).
    FileStat = 1,
    /// Checkout-relative directory listing (sorted entry names).
    DirListing = 2,
    /// Test-visible environment variable (value or `ABSENT`; excludes `TMPDIR`/`HOME`/`PWD`).
    EnvVar = 3,
    /// Spawned workspace binary (`CARGO_BIN_EXE_<n>`): logical binary name.
    WorkspaceBin = 4,
}

impl ReadKind {
    /// Stable catalog wire tag persisted in `BZTS` v4 `ReadCatalog`.
    pub const fn tag(self) -> u8 {
        match self {
            ReadKind::FileBytes => 0,
            ReadKind::FileStat => 1,
            ReadKind::DirListing => 2,
            ReadKind::EnvVar => 3,
            ReadKind::WorkspaceBin => 4,
        }
    }

    /// Decodes a catalog wire tag from `BZTS` v4 `ReadCatalog`.
    pub const fn from_tag(byte: u8) -> Option<ReadKind> {
        match byte {
            0 => Some(ReadKind::FileBytes),
            1 => Some(ReadKind::FileStat),
            2 => Some(ReadKind::DirListing),
            3 => Some(ReadKind::EnvVar),
            4 => Some(ReadKind::WorkspaceBin),
            _ => None,
        }
    }

    /// Domain-separation tag matching [`crate::child::read_name`] so `ReadKind::read_name` and
    /// `child::read_name` produce identical [`ReadName`]s for `File`/`Facts`/`Listing`/`Var`, and a
    /// disjoint tag (`7`) for `WorkspaceBin`.
    const fn hash_tag(self) -> u8 {
        match self {
            ReadKind::FileBytes => 0,
            ReadKind::FileStat => 1,
            ReadKind::DirListing => 2,
            ReadKind::EnvVar => 6,
            ReadKind::WorkspaceBin => 7,
        }
    }

    /// Computes the canonical, machine-free [`ReadName`] for `(self, name)`.
    pub fn read_name(self, name: &str) -> ReadName {
        let mut hasher = blaze_blake3::Hasher::new_derive_key(READ_NAME_DOMAIN);
        hasher.update(&[self.hash_tag()]);
        hasher.update(name.as_bytes());
        ReadName(hasher.finalize())
    }
}

/// One logical, checkout-relative outside read observed by the sandboxed test wrapper.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReadSpec<'p> {
    pub kind: ReadKind,
    pub name: &'p str,
}

impl ReadSpec<'_> {
    /// Deterministic [`ReadName`] of this read.
    pub fn read_name(&self) -> ReadName {
        self.kind.read_name(self.name)
    }
}

/// Checkout-relative classification of an observed OS call for incremental caching: never emits
/// host absolute paths into [`ReadName`] (rule 21).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CheckoutClass<'p> {
    /// Cacheable checkout-relative or logical outside read.
    Ask(ReadSpec<'p>),
    /// Process-private (`Temp`, `Constant`, `Random`, `TMPDIR`, `CLOCK_MONOTONIC`, `CLOCK_CPU`,
    /// own loopback socket): contributes no external ask.
    Own,
    /// Impure or host-dependent call: test pass is not cached and always reruns naming `NotKept`.
    NotKept(NotKept),
    /// Disallowed side effect: wrapper fails with `EPERM` and records the refusal.
    Refused { refusal: Refusal, what: &'p str },
}

/// Returns `true` for host-identity or launcher-internal environment variables that must never be
/// hashed into a machine-free [`ReadName`] (`HOME`, `PWD`, `OLDPWD`, `USER`, `LOGNAME`,
/// `HOSTNAME`, `SHELL`, `SHLVL`, `_`, `BLAZE_LAUNCH_*`). Note `TMPDIR` is handled separately as
/// [`CheckoutClass::Own`] because each test gets an isolated temporary directory.
pub fn is_host_env_var(name: &str) -> bool {
    matches!(
        name,
        "HOME" | "PWD" | "OLDPWD" | "USER" | "LOGNAME" | "HOSTNAME" | "SHELL" | "SHLVL" | "_"
    ) || name.starts_with("BLAZE_LAUNCH_")
}

/// Validates that `path` is strictly checkout-relative: no leading `/`, no `.` or `..` segments,
/// no empty segments (`//`), and no NUL bytes (`""` represents the checkout root itself).
pub fn is_valid_checkout_rel_path(path: &str) -> bool {
    if path.as_bytes().contains(&0) {
        return false;
    }
    if path.is_empty() {
        return true;
    }
    if path.starts_with('/') {
        return false;
    }
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return false;
        }
    }
    true
}

/// Normalizes `raw` (resolving relative paths against `cwd`, collapsing `.`, `..`, and `//`) into
/// `out` and classifies it as `Constant`, `Random`, `Temp`, checkout-relative `Root(rel)` (with
/// zero host prefix), or `Outside(abs)`.
pub fn resolve_path<'a>(
    raw: &str,
    cwd: &str,
    checkout_root: &str,
    temp_dir: &str,
    out: &'a mut String,
) -> Where<'a> using alloc: Alloc<'_> {
    out.clear();
    if raw.is_empty() {
        return Where::Outside("");
    }
    let mut push_part = |part: &str| {
        for seg in part.split('/') {
            if seg.is_empty() || seg == "." {
                continue;
            }
            if seg == ".." {
                if let Some(last_slash) = out.as_str().rfind('/') {
                    out.truncate(last_slash);
                } else {
                    out.clear();
                }
            } else {
                with alloc = alloc {
                    out.push('/');
                    out.push_str(seg);
                }
            }
        }
    };
    if raw.starts_with('/') {
        push_part(raw);
    } else {
        push_part(cwd);
        push_part(raw);
    }
    if out.is_empty() {
        out.push('/');
    }

    match out.as_str() {
        "/dev/null" | "/dev/zero" => return Where::Constant,
        "/dev/random" | "/dev/urandom" => return Where::Random,
        _ => {}
    }

    let strip_prefix_dir = |candidate: &str, base: &str| -> Option<usize> {
        let base = base.trim_end_matches('/');
        if base.is_empty() {
            return None;
        }
        if candidate == base {
            return Some(candidate.len());
        }
        if candidate.strip_prefix(base).is_some_and(|rest| rest.starts_with('/')) {
            return Some(base.len() + 1);
        }
        None
    };

    // Only the standard macOS aliases refer to the same tree. Treating arbitrary
    // "/private/..." paths as aliases can omit a host read from a cached result.
    fn private_alias(path: &str) -> Option<&str> {
        if !cfg!(target_os = "macos") {
            return None;
        }
        let alias = path.strip_prefix("/private")?;
        let first = alias.strip_prefix('/')?.split('/').next()?;
        matches!(first, "tmp" | "var" | "etc").then_some(alias)
    }
    let under = |candidate: &str, base: &str| {
        strip_prefix_dir(candidate, base)
            .or_else(|| private_alias(candidate).and_then(|s| strip_prefix_dir(s, base)).map(|off| off + "/private".len()))
            .or_else(|| private_alias(base).and_then(|s| strip_prefix_dir(candidate, s)))
    };

    // A temp directory under the checkout stays private.
    if under(out.as_str(), temp_dir).is_some() {
        out.clear();
        return Where::Temp;
    }
    if let Some(start) = under(out.as_str(), checkout_root) {
        // The prefix matched complete UTF-8 components and an optional slash.
        if let Some(relative) = out.as_str().get(start..) {
            return Where::Root(relative);
        }
    }

    Where::Outside(out.as_str())
}

/// Classifies an observed OS operation for checkout-relative incremental caching without leaking
/// host absolute paths into [`ReadName`].
///
/// `bins` pairs `(stub_abs_path, logical_bin_name)` for each `CARGO_BIN_EXE_<n>` exposed to the
/// test.
pub fn classify_checkout_op<'p>(op: &Op<'p>, bins: &[(&'p str, &'p str)]) -> CheckoutClass<'p> {
    match *op {
        Op::Open { at: Where::Root(rel), access: Access::Read } => {
            if is_valid_checkout_rel_path(rel) {
                CheckoutClass::Ask(ReadSpec { kind: ReadKind::FileBytes, name: rel })
            } else {
                CheckoutClass::NotKept(NotKept::Untraced)
            }
        }
        Op::Stat { at: Where::Root(rel) } => {
            if is_valid_checkout_rel_path(rel) {
                CheckoutClass::Ask(ReadSpec { kind: ReadKind::FileStat, name: rel })
            } else {
                CheckoutClass::NotKept(NotKept::Untraced)
            }
        }
        Op::ReadDir { at: Where::Root(rel) } => {
            if is_valid_checkout_rel_path(rel) {
                CheckoutClass::Ask(ReadSpec { kind: ReadKind::DirListing, name: rel })
            } else {
                CheckoutClass::NotKept(NotKept::Untraced)
            }
        }
        Op::Open { at: Where::Outside(_), access: Access::Read }
        | Op::Stat { at: Where::Outside(_) }
        | Op::ReadDir { at: Where::Outside(_) } => CheckoutClass::NotKept(NotKept::Foreign),
        Op::Env { name } => {
            if name == "TMPDIR" {
                CheckoutClass::Own
            } else if let Some(bin) = name.strip_prefix("CARGO_BIN_EXE_") {
                if !bin.is_empty() {
                    CheckoutClass::Ask(ReadSpec { kind: ReadKind::WorkspaceBin, name: bin })
                } else {
                    CheckoutClass::NotKept(NotKept::Untraced)
                }
            } else if is_host_env_var(name) {
                CheckoutClass::NotKept(NotKept::Untraced)
            } else {
                CheckoutClass::Ask(ReadSpec { kind: ReadKind::EnvVar, name })
            }
        }
        Op::Spawn { program } => match bins.iter().find(|(stub, _)| *stub == program) {
            Some((_, bin_name)) => CheckoutClass::Ask(ReadSpec { kind: ReadKind::WorkspaceBin, name: bin_name }),
            None => CheckoutClass::NotKept(NotKept::Foreign),
        },
        Op::Open { access: Access::Write, .. }
        | Op::Open { access: Access::Read, at: Where::Temp | Where::Constant | Where::Random }
        | Op::Stat { at: Where::Temp | Where::Constant | Where::Random }
        | Op::ReadDir { at: Where::Temp | Where::Constant | Where::Random }
        | Op::Change { .. }
        | Op::Clock(_)
        | Op::Random
        | Op::Connect { .. }
        | Op::Bind { .. }
        | Op::UnseenDescriptor
        | Op::Foreign { .. } => match classify(op) {
            Class::Own => CheckoutClass::Own,
            Class::NotKept(why) => CheckoutClass::NotKept(why),
            Class::Refused { refusal, what } => CheckoutClass::Refused { refusal, what },
            Class::Ask(_) => CheckoutClass::NotKept(NotKept::Untraced),
        },
    }
}

/// Where a path is, as the wrapper resolved it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Where<'p> {
    /// Under the workspace root: the path from the root, `/`-separated.
    Root(&'p str),
    /// Under the test's own temporary folder.
    Temp,
    /// `/dev/null` or `/dev/zero`: the same bytes on every machine.
    Constant,
    /// `/dev/random` or `/dev/urandom`.
    Random,
    /// Anywhere else: the absolute path.
    Outside(&'p str),
}

/// How a file is opened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Read,
    /// Write, read and write, create, truncate or append.
    Write,
}

/// Which clock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Clock {
    /// The wall clock (`CLOCK_REALTIME`, `SystemTime`).
    Wall,
    /// `CLOCK_MONOTONIC` and its kin (`Instant`).
    Monotonic,
    /// The process's or the thread's CPU time.
    Cpu,
}

/// The other end of a socket.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Peer<'p> {
    /// A loopback address, at a port this test bound itself (the wrapper tracks its binds).
    OwnLoopback,
    /// A loopback address at a port this test did not bind: a service of the host's.
    HostLoopback,
    /// Any address off the machine: `ip:port` as text.
    Remote(&'p str),
    /// A Unix socket at this place.
    Unix(Where<'p>),
}

/// One observed operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op<'p> {
    Open { at: Where<'p>, access: Access },
    /// `stat`, `lstat`, `access`, `readlink`: the file's facts, not its bytes.
    Stat { at: Where<'p> },
    ReadDir { at: Where<'p> },
    /// A file removed or renamed, a folder made: a write to the place.
    Change { at: Where<'p> },
    Clock(Clock),
    /// `getenv`: the variable's name.
    Env { name: &'p str },
    /// `getrandom`, `arc4random`, `SecRandomCopyBytes`.
    Random,
    Connect { peer: Peer<'p> },
    /// `bind` or `listen` at a loopback address (`true`) or another (`false`).
    Bind { loopback: bool },
    /// A program started: the path.
    Spawn { program: &'p str },
    /// A read through a descriptor the wrapper did not see opened (inherited, or made by a
    /// call it does not wrap).
    UnseenDescriptor,
    /// A call into a foreign function no wrapper binds, by its symbol.
    Foreign { symbol: &'p str },
}

/// What an ask names, before it is hashed into a `ReadName` (with its kind, so a file and a
/// variable of one name differ).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked<'p> {
    /// A file's bytes, by its path from the workspace root.
    File(&'p str),
    /// A file's facts (kind, length, mode; never its times), by its path from the root.
    Facts(&'p str),
    /// A folder's sorted names, by its path from the root.
    Listing(&'p str),
    /// A file outside the root by its absolute path: an ask, answered like any other, but one
    /// that holds the machine's layout, so CI's result for it meets a developer's only when the
    /// two paths are equal.
    OutsideFile(&'p str),
    OutsideFacts(&'p str),
    OutsideListing(&'p str),
    /// An environment variable, set or not.
    Var(&'p str),
}

/// The class of one operation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class<'p> {
    Ask(Asked<'p>),
    /// Nothing outside the test is read: no ask, no reason.
    Own,
    NotKept(NotKept),
    /// Refused: the wrapper fails the call (`EPERM`) and the test ends as refused, naming
    /// `what` (the sandbox would refuse it anyway; the wrapper is how it is named).
    Refused { refusal: Refusal, what: &'p str },
}

/// What a wrapper does after [`Observe::saw`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Allowed {
    /// Make the real call.
    Go,
    /// Do not make it: the child is ending as refused.
    Stop,
}

/// What the launcher's recording wrappers call inside a forked child, before each real call.
/// `child::Child` implements it: it classifies the call, keeps the asks and the first not-kept
/// reason, and on a refusal ends the test.
pub trait Observe {
    fn saw(&mut self, op: Op<'_>) -> Allowed;
}

/// An operation's kind: the first column of [`RULES`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    OpenRead,
    OpenWrite,
    Stat,
    ReadDir,
    Change,
    ClockWall,
    ClockMonotonic,
    ClockCpu,
    Env,
    Random,
    ConnectOwnLoopback,
    ConnectHostLoopback,
    ConnectRemote,
    ConnectUnix,
    BindLoopback,
    BindOther,
    Spawn,
    UnseenDescriptor,
    Foreign,
}

/// Where an operation's path is: the second column ([`Site::None`] for an operation with no
/// path).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Site {
    None,
    Root,
    Temp,
    Constant,
    Random,
    Outside,
    /// A spawned program that is one of the workspace's binaries: its path is, byte for byte,
    /// one of the `bins` given to [`key_with`] (the launcher stub `CARGO_BIN_EXE_<n>` names).
    WorkspaceBinary,
}

/// A rule's verdict, before the operation's text is put in it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    AskFile,
    AskFacts,
    AskListing,
    AskOutsideFile,
    AskOutsideFacts,
    AskOutsideListing,
    AskVar,
    Own,
    /// A launched workspace program: the spawn itself reads nothing outside the test, and the
    /// program's own calls reach its own wrappers, whose asks join the test's. Classified as
    /// [`Class::Own`] for the spawn call.
    Traced,
    NotKept(NotKept),
    Refuse(Refusal),
}

/// Every (kind, site) pair an [`Op`] can give, once. `table_covers_every_op` holds it to that.
pub const RULES: &[(Kind, Site, Rule)] = &[
    (Kind::OpenRead, Site::Root, Rule::AskFile),
    (Kind::OpenRead, Site::Temp, Rule::Own),
    (Kind::OpenRead, Site::Constant, Rule::Own),
    (Kind::OpenRead, Site::Random, Rule::Own),
    (Kind::OpenRead, Site::Outside, Rule::AskOutsideFile),
    (Kind::OpenWrite, Site::Root, Rule::Refuse(Refusal::Write)),
    (Kind::OpenWrite, Site::Temp, Rule::Own),
    (Kind::OpenWrite, Site::Constant, Rule::Own),
    (Kind::OpenWrite, Site::Random, Rule::Own),
    (Kind::OpenWrite, Site::Outside, Rule::Refuse(Refusal::Write)),
    (Kind::Stat, Site::Root, Rule::AskFacts),
    (Kind::Stat, Site::Temp, Rule::Own),
    (Kind::Stat, Site::Constant, Rule::Own),
    (Kind::Stat, Site::Random, Rule::Own),
    (Kind::Stat, Site::Outside, Rule::AskOutsideFacts),
    (Kind::ReadDir, Site::Root, Rule::AskListing),
    (Kind::ReadDir, Site::Temp, Rule::Own),
    (Kind::ReadDir, Site::Constant, Rule::Own),
    (Kind::ReadDir, Site::Random, Rule::Own),
    (Kind::ReadDir, Site::Outside, Rule::AskOutsideListing),
    (Kind::Change, Site::Root, Rule::Refuse(Refusal::Write)),
    (Kind::Change, Site::Temp, Rule::Own),
    (Kind::Change, Site::Constant, Rule::Refuse(Refusal::Write)),
    (Kind::Change, Site::Random, Rule::Refuse(Refusal::Write)),
    (Kind::Change, Site::Outside, Rule::Refuse(Refusal::Write)),
    (Kind::ClockWall, Site::None, Rule::NotKept(NotKept::Clock)),
    (Kind::ClockMonotonic, Site::None, Rule::Own),
    (Kind::ClockCpu, Site::None, Rule::Own),
    (Kind::Env, Site::None, Rule::AskVar),
    (Kind::Random, Site::None, Rule::Own),
    (Kind::ConnectOwnLoopback, Site::None, Rule::Own),
    (Kind::ConnectHostLoopback, Site::None, Rule::NotKept(NotKept::Network)),
    (Kind::ConnectRemote, Site::None, Rule::Refuse(Refusal::Connect)),
    (Kind::ConnectUnix, Site::Root, Rule::NotKept(NotKept::Network)),
    (Kind::ConnectUnix, Site::Temp, Rule::Own),
    (Kind::ConnectUnix, Site::Constant, Rule::NotKept(NotKept::Network)),
    (Kind::ConnectUnix, Site::Random, Rule::NotKept(NotKept::Network)),
    (Kind::ConnectUnix, Site::Outside, Rule::NotKept(NotKept::Network)),
    (Kind::BindLoopback, Site::None, Rule::Own),
    (Kind::BindOther, Site::None, Rule::Refuse(Refusal::Connect)),
    (Kind::Spawn, Site::None, Rule::NotKept(NotKept::Foreign)),
    (Kind::Spawn, Site::WorkspaceBinary, Rule::Traced),
    (Kind::UnseenDescriptor, Site::None, Rule::NotKept(NotKept::Descriptor)),
    (Kind::Foreign, Site::None, Rule::NotKept(NotKept::Foreign)),
];

/// The (kind, site) of an operation, and the text a verdict names (a path, a name, a peer),
/// knowing no workspace binary: every spawn is [`Site::None`]. [`key_with`] with no binaries.
pub fn key<'p>(op: &Op<'p>) -> (Kind, Site, &'p str) {
    key_with(op, &[])
}

/// [`key`], given the workspace binaries as the launcher names them to the test (each
/// `CARGO_BIN_EXE_<n>`'s value, the stub's path). A spawn whose program equals one of `bins`
/// byte for byte is [`Site::WorkspaceBinary`]; any other is [`Site::None`]. The match is exact,
/// never by file name: a `/usr/local/bin/<n>` that shares a binary's name is not the workspace's.
pub fn key_with<'p>(op: &Op<'p>, bins: &[&str]) -> (Kind, Site, &'p str) {
    let place = |at: Where<'p>| match at {
        Where::Root(path) => (Site::Root, path),
        Where::Temp => (Site::Temp, ""),
        Where::Constant => (Site::Constant, ""),
        Where::Random => (Site::Random, ""),
        Where::Outside(path) => (Site::Outside, path),
    };
    match *op {
        Op::Open { at, access } => {
            let (site, text) = place(at);
            let kind = match access {
                Access::Read => Kind::OpenRead,
                Access::Write => Kind::OpenWrite,
            };
            (kind, site, text)
        }
        Op::Stat { at } => {
            let (site, text) = place(at);
            (Kind::Stat, site, text)
        }
        Op::ReadDir { at } => {
            let (site, text) = place(at);
            (Kind::ReadDir, site, text)
        }
        Op::Change { at } => {
            let (site, text) = place(at);
            (Kind::Change, site, text)
        }
        Op::Clock(Clock::Wall) => (Kind::ClockWall, Site::None, ""),
        Op::Clock(Clock::Monotonic) => (Kind::ClockMonotonic, Site::None, ""),
        Op::Clock(Clock::Cpu) => (Kind::ClockCpu, Site::None, ""),
        Op::Env { name } => (Kind::Env, Site::None, name),
        Op::Random => (Kind::Random, Site::None, ""),
        Op::Connect { peer: Peer::OwnLoopback } => (Kind::ConnectOwnLoopback, Site::None, ""),
        Op::Connect { peer: Peer::HostLoopback } => (Kind::ConnectHostLoopback, Site::None, ""),
        Op::Connect { peer: Peer::Remote(address) } => (Kind::ConnectRemote, Site::None, address),
        Op::Connect { peer: Peer::Unix(at) } => {
            let (site, text) = place(at);
            (Kind::ConnectUnix, site, text)
        }
        Op::Bind { loopback: true } => (Kind::BindLoopback, Site::None, ""),
        Op::Bind { loopback: false } => (Kind::BindOther, Site::None, ""),
        Op::Spawn { program } => match bins.iter().any(|bin| *bin == program) {
            true => (Kind::Spawn, Site::WorkspaceBinary, program),
            false => (Kind::Spawn, Site::None, program),
        },
        Op::UnseenDescriptor => (Kind::UnseenDescriptor, Site::None, ""),
        Op::Foreign { symbol } => (Kind::Foreign, Site::None, symbol),
    }
}

/// The rule of a (kind, site) pair; `None` for a pair no [`Op`] gives.
pub fn rule(kind: Kind, site: Site) -> Option<Rule> {
    RULES.iter().find(|(k, s, _)| *k == kind && *s == site).map(|(_, _, rule)| *rule)
}

/// The class of `op`, knowing no workspace binary: [`classify_with`] with none, so every spawn
/// is [`NotKept::Foreign`].
pub fn classify<'p>(op: &Op<'p>) -> Class<'p> {
    classify_with(op, &[])
}

/// The class of `op`, given the workspace binaries ([`key_with`]). Every [`Op`] has a row
/// ([`RULES`]); a pair without one is refused by name as a call the profile does not allow,
/// never guessed. A spawn of a workspace binary is [`Rule::Traced`], which is [`Class::Own`] for
/// the spawn call itself: the launched program's own calls come through its own wrappers.
pub fn classify_with<'p>(op: &Op<'p>, bins: &[&str]) -> Class<'p> {
    let (kind, site, text) = key_with(op, bins);
    let Some(rule) = rule(kind, site) else { return Class::Refused { refusal: Refusal::Call, what: kind_name(kind) } };
    match rule {
        Rule::AskFile => Class::Ask(Asked::File(text)),
        Rule::AskFacts => Class::Ask(Asked::Facts(text)),
        Rule::AskListing => Class::Ask(Asked::Listing(text)),
        Rule::AskOutsideFile => Class::Ask(Asked::OutsideFile(text)),
        Rule::AskOutsideFacts => Class::Ask(Asked::OutsideFacts(text)),
        Rule::AskOutsideListing => Class::Ask(Asked::OutsideListing(text)),
        Rule::AskVar => Class::Ask(Asked::Var(text)),
        Rule::Own | Rule::Traced => Class::Own,
        Rule::NotKept(why) => Class::NotKept(why),
        Rule::Refuse(refusal) => Class::Refused { refusal, what: refused_what(op, text) },
    }
}

/// What a refusal names: the path, the peer; a write to a constant device names the device.
fn refused_what<'p>(op: &Op<'p>, text: &'p str) -> &'p str {
    match *op {
        Op::Change { at: Where::Constant } => "/dev/null",
        Op::Change { at: Where::Random } => "/dev/urandom",
        Op::Bind { loopback: false } => "a non-loopback address",
        Op::Change { at: Where::Root(_) | Where::Temp | Where::Outside(_) }
        | Op::Bind { loopback: true }
        | Op::Open { .. }
        | Op::Stat { .. }
        | Op::ReadDir { .. }
        | Op::Clock(_)
        | Op::Env { .. }
        | Op::Random
        | Op::Connect { .. }
        | Op::Spawn { .. }
        | Op::UnseenDescriptor
        | Op::Foreign { .. } => text,
    }
}

/// A kind's name, for a refusal of a pair without a rule.
pub const fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::OpenRead => "open for reading",
        Kind::OpenWrite => "open for writing",
        Kind::Stat => "stat",
        Kind::ReadDir => "readdir",
        Kind::Change => "a change to a folder",
        Kind::ClockWall => "the wall clock",
        Kind::ClockMonotonic => "the monotonic clock",
        Kind::ClockCpu => "a CPU clock",
        Kind::Env => "getenv",
        Kind::Random => "getrandom",
        Kind::ConnectOwnLoopback | Kind::ConnectHostLoopback | Kind::ConnectRemote | Kind::ConnectUnix => "connect",
        Kind::BindLoopback | Kind::BindOther => "bind",
        Kind::Spawn => "spawn",
        Kind::UnseenDescriptor => "a read through an unseen descriptor",
        Kind::Foreign => "a foreign call",
    }
}

/// The more telling of two not-kept reasons, so a run's reason does not depend on the order
/// its calls came in: the lesser by [`NotKept`]'s declaration order.
pub const fn first_reason(a: NotKept, b: NotKept) -> NotKept {
    match crate::result::not_kept_number(a) <= crate::result::not_kept_number(b) {
        true => a,
        false => b,
    }
}

#[cfg(test)]
mod tests {
    use super::{Class, Clock, Kind, Op, RULES, Rule, Site, classify, classify_with, key, key_with, rule};
    use crate::guarded::GuardedString;
    use crate::plan::NotKept;

    fn binary_path(root: &str, name: &str) -> GuardedString<'static> {
        let mut path = GuardedString::from_str_in(root, blaze_own::testing::heap().alloc());
        path.push_str(blaze_paths::home::BINS);
        path.push_str("/");
        path.push_str(name);
        path
    }

    /// test.md, "Not kept, refused, own", and test.md "C.
    /// End-to-end tests": a spawn of the launcher stub a `CARGO_BIN_EXE_<n>` names is traced
    /// (its asks join the test's, so the spawn call itself is the test's own); any other program,
    /// and the same program when no binaries are given, stays `NotKept::Foreign`. Planted bug
    /// it catches: matching by file name would trace `/usr/local/bin/shop-server`, which only
    /// shares the workspace binary's name.
    /// Prints: `test oscall::tests::a_workspace_binary_is_traced_and_another_program_is_not ... ok`
    #[test]
    fn a_workspace_binary_is_traced_and_another_program_is_not() {
        let stub_owned = binary_path("/work/shop/", "shop-server");
        let cli_owned = binary_path("/work/shop/", "shop-cli");
        let stub = stub_owned.as_str();
        let bins: [&str; 2] = [cli_owned.as_str(), stub];
        let ours = Op::Spawn { program: stub };
        assert_eq!(key_with(&ours, &bins), (Kind::Spawn, Site::WorkspaceBinary, stub));
        assert_eq!(rule(Kind::Spawn, Site::WorkspaceBinary), Some(Rule::Traced));
        assert_eq!(classify_with(&ours, &bins), Class::Own);
        // Without the binaries, the same spawn is foreign: `classify` knows none.
        assert_eq!(key(&ours), (Kind::Spawn, Site::None, stub));
        assert_eq!(classify(&ours), Class::NotKept(NotKept::Foreign));
        // Another program, and one sharing only the file name, stay not kept.
        for program in ["/usr/bin/git", "/usr/local/bin/shop-server", "shop-server", ""] {
            let other = Op::Spawn { program };
            assert_eq!(key_with(&other, &bins), (Kind::Spawn, Site::None, program), "{program}");
            assert_eq!(classify_with(&other, &bins), Class::NotKept(NotKept::Foreign), "{program}");
        }
        // The traced row is the only `WorkspaceBinary` row, and it is a spawn's.
        let rows = RULES.iter().filter(|(_, site, _)| *site == Site::WorkspaceBinary).count();
        assert_eq!(rows, 1);
    }

    /// test.md "C. End-to-end tests": the monotonic and CPU clocks are kept (an async runtime
    /// reads `Instant` on every poll), the wall clock is not. Given binaries change no clock's
    /// class. Planted bug it catches: the old reading (`NotKept::Clock` for `Instant`) fails the
    /// first assertion.
    /// Prints: `test oscall::tests::monotonic_and_cpu_clocks_keep_a_test ... ok`
    #[test]
    fn monotonic_and_cpu_clocks_keep_a_test() {
        let bin_owned = binary_path("/work/shop/", "shop-server");
        let bins: [&str; 1] = [bin_owned.as_str()];
        for clock in [Clock::Monotonic, Clock::Cpu] {
            assert_eq!(classify(&Op::Clock(clock)), Class::Own, "{clock:?}");
            assert_eq!(classify_with(&Op::Clock(clock), &bins), Class::Own, "{clock:?}");
        }
        assert_eq!(rule(Kind::ClockMonotonic, Site::None), Some(Rule::Own));
        assert_eq!(rule(Kind::ClockCpu, Site::None), Some(Rule::Own));
        assert_eq!(classify(&Op::Clock(Clock::Wall)), Class::NotKept(NotKept::Clock));
        assert_eq!(classify_with(&Op::Clock(Clock::Wall), &bins), Class::NotKept(NotKept::Clock));
    }

    #[test]
    fn resolve_path_canonicalizes_checkout_relative_without_host_prefix() {
        use blaze_own::{DropWith, LinearGuard, cap::String};

        use super::{Where, is_valid_checkout_rel_path, resolve_path};

        let root = "/Users/dev/worktrees/wt-a";
        let cwd = "/Users/dev/worktrees/wt-a/crates/foo";
        let temp = "/tmp/blaze-test/row-0";
        let grant = blaze_own::testing::heap().alloc();
        with alloc = grant {
            let mut buf = LinearGuard::new(String::new(), |v| v.drop_with(grant));

            assert_eq!(resolve_path("../bar/./fixtures//a.json", cwd, root, temp, &mut buf), Where::Root("crates/bar/fixtures/a.json"));
            assert!(is_valid_checkout_rel_path("crates/bar/fixtures/a.json"));
            assert!(!is_valid_checkout_rel_path("/Users/dev/worktrees/wt-a/Cargo.toml"));
            assert!(!is_valid_checkout_rel_path("../escape"));

            assert_eq!(resolve_path("/Users/dev/worktrees/wt-a/Cargo.toml", cwd, root, temp, &mut buf), Where::Root("Cargo.toml"));
            assert_eq!(resolve_path("/Users/dev/worktrees/wt-a", cwd, root, temp, &mut buf), Where::Root(""));
            assert_eq!(resolve_path("/tmp/blaze-test/row-0/scratch.bin", cwd, root, temp, &mut buf), Where::Temp);
            assert_eq!(resolve_path("/dev/null", cwd, root, temp, &mut buf), Where::Constant);
            assert_eq!(resolve_path("/dev/urandom", cwd, root, temp, &mut buf), Where::Random);
            assert_eq!(resolve_path("/etc/hosts", cwd, root, temp, &mut buf), Where::Outside("/etc/hosts"));
            let host = "/private/Users/dev/worktrees/wt-a/Cargo.toml";
            assert_eq!(resolve_path(host, cwd, root, temp, &mut buf), Where::Outside(host));
            let scratch = "/private/tmp/blaze-test/row-0/scratch.bin";
            let expected = if cfg!(target_os = "macos") { Where::Temp } else { Where::Outside(scratch) };
            assert_eq!(resolve_path(scratch, cwd, root, temp, &mut buf), expected);
            let file = "/tmp/wt/src/a.rs";
            let expected = if cfg!(target_os = "macos") { Where::Root("src/a.rs") } else { Where::Outside(file) };
            assert_eq!(resolve_path(file, cwd, "/private/tmp/wt", temp, &mut buf), expected);
        }
    }

    #[test]
    fn classify_checkout_op_handles_reads_clocks_env_and_matches_child_read_name() {
        use super::{Access, Asked, CheckoutClass, ReadKind, ReadSpec, Where, classify_checkout_op};
        use crate::child::read_name;
        use crate::result::Refusal;

        let helper_owned = binary_path("/wt/", "helper");
        let bins = [(helper_owned.as_str(), "helper")];
        assert_eq!(
            classify_checkout_op(&Op::Open { at: Where::Root("tests/fixture.txt"), access: Access::Read }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::FileBytes, name: "tests/fixture.txt" }),
        );
        assert_eq!(
            classify_checkout_op(&Op::Stat { at: Where::Root("tests/fixture.txt") }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::FileStat, name: "tests/fixture.txt" }),
        );
        assert_eq!(
            classify_checkout_op(&Op::ReadDir { at: Where::Root("tests") }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::DirListing, name: "tests" }),
        );
        assert_eq!(
            classify_checkout_op(&Op::Open { at: Where::Outside("/etc/passwd"), access: Access::Read }, &bins),
            CheckoutClass::NotKept(NotKept::Foreign),
        );
        assert_eq!(
            classify_checkout_op(&Op::Open { at: Where::Root("Cargo.toml"), access: Access::Write }, &bins),
            CheckoutClass::Refused { refusal: Refusal::Write, what: "Cargo.toml" },
        );
        assert_eq!(classify_checkout_op(&Op::Env { name: "TMPDIR" }, &bins), CheckoutClass::Own);
        assert_eq!(classify_checkout_op(&Op::Env { name: "HOME" }, &bins), CheckoutClass::NotKept(NotKept::Untraced));
        assert_eq!(classify_checkout_op(&Op::Env { name: "PWD" }, &bins), CheckoutClass::NotKept(NotKept::Untraced));
        assert_eq!(
            classify_checkout_op(&Op::Env { name: "MY_FIXTURE" }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::EnvVar, name: "MY_FIXTURE" }),
        );
        assert_eq!(
            classify_checkout_op(&Op::Env { name: "CARGO_BIN_EXE_helper" }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::WorkspaceBin, name: "helper" }),
        );
        assert_eq!(
            classify_checkout_op(&Op::Spawn { program: helper_owned.as_str() }, &bins),
            CheckoutClass::Ask(ReadSpec { kind: ReadKind::WorkspaceBin, name: "helper" }),
        );
        assert_eq!(classify_checkout_op(&Op::Clock(Clock::Monotonic), &bins), CheckoutClass::Own);
        assert_eq!(classify_checkout_op(&Op::Clock(Clock::Cpu), &bins), CheckoutClass::Own);
        assert_eq!(classify_checkout_op(&Op::Clock(Clock::Wall), &bins), CheckoutClass::NotKept(NotKept::Clock));

        // Verify ReadKind::read_name matches child::read_name byte-for-byte.
        assert_eq!(ReadKind::FileBytes.read_name("tests/a.txt"), read_name(&Asked::File("tests/a.txt")));
        assert_eq!(ReadKind::FileStat.read_name("tests/a.txt"), read_name(&Asked::Facts("tests/a.txt")));
        assert_eq!(ReadKind::DirListing.read_name("tests"), read_name(&Asked::Listing("tests")));
        assert_eq!(ReadKind::EnvVar.read_name("MY_FIXTURE"), read_name(&Asked::Var("MY_FIXTURE")));
        assert_ne!(ReadKind::WorkspaceBin.read_name("helper"), ReadKind::EnvVar.read_name("helper"));
    }
}
