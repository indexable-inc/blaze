//! What a step that runs the set is given: its guest folder and `PATH`, its fixed environment,
//! the Seatbelt lines for the set's host folder, the guard that a whole profile grants no tool
//! folder of the machine, and the `etc/answers` file the set's wrappers read.
//!
//! Guest and host. A step's key, records and environment spell the set at [`GUEST_ROOT`]
//! (`/tools`, its programs at [`GUEST_BIN`]): one spelling on every machine (rule 25). The
//! sandbox runs it from the set's folder on this machine's shelf ([`HostRoot`]); the runner
//! puts the pair `(GUEST_ROOT, host root)` among its guest/host folder pairs, so `PATH` and
//! every argument are made the host's when the step starts and the host's are made the guest's
//! again in what it leaves (the runner's existing guest/host mapping; Seatbelt matches real
//! paths, so the profile names the host's).
//!
//! The answers file ([`ANSWERS_MEMBER`], `etc/answers` in the archive) is lines of
//! `<key>=<value>\n`, sorted by key, ASCII, nothing else (no comment, no blank line, no
//! trailing blanks); a value runs to the line's end and may hold `=`. The keys are exactly
//! `hostname` and `uname.m`, `uname.n`, `uname.o`, `uname.p`, `uname.r`, `uname.s`, `uname.v`
//! (`uname.n` is the hostname). The set's `hostname` prints `hostname`'s value and a newline;
//! its `uname` prints the values its flags ask for, in `uname`'s order, space-separated (`-a`
//! all of them), and refuses a flag it has no answer for. Its `date` answers from
//! `SOURCE_DATE_EPOCH` alone (the step's, [`step_env`]), in UTC: with no operand it prints that
//! time in the format asked (`+FORMAT`, or the default); setting the clock or a missing
//! `SOURCE_DATE_EPOCH` is a failure that says so. None of the three reads the machine.

use core::fmt;

use blaze_own::cap::String;
use blaze_own::{Alloc, AllocFailure, FixedString, LinearGuard};

use crate::{guard, pins::Answers};

/// Where a step sees the set: the same folder on every machine.
pub const GUEST_ROOT: &str = "/tools";
/// The set's programs as the step sees them: the step's whole `PATH`.
pub const GUEST_BIN: &str = "/tools/bin";
/// The archive's member that holds the wrappers' answers ([`answers_file`]).
pub const ANSWERS_MEMBER: &str = "etc/answers";
/// The archive's member that lists every other member with its SHA-256 and mode.
pub const MANIFEST_MEMBER: &str = "MANIFEST";

/// The folders of the machine's own tools (and of Apple's developer tools): a set's host folder
/// is never in one, and a profile grants nothing in one outside the set and the SDK
/// ([`os_tool_in_profile`]).
pub const OS_TOOL_FOLDERS: [&str; 10] = [
    "/Applications",
    "/Library/Developer",
    "/bin",
    "/opt",
    "/private/var/select",
    "/sbin",
    "/usr/bin",
    "/usr/libexec",
    "/usr/local",
    "/usr/sbin",
];

/// The folders a set's host folder is never under besides [`OS_TOOL_FOLDERS`]: the system's
/// own.
const SYSTEM_FOLDERS: [&str; 6] = ["/System", "/Library", "/dev", "/etc", "/private/etc", "/usr"];

/// Words that name Apple's developer tools wherever they are installed.
const DEVELOPER_WORDS: [&str; 2] = ["Xcode", "CommandLineTools"];

/// Whether `path` is `folder` or under it.
fn within(path: &str, folder: &str) -> bool {
    path.strip_prefix(folder).map_or(false, |rest| rest.is_empty() || rest.starts_with('/'))
}

/// Whether `path` is a folder above `below` (`/a` above `/a/b`).
fn above(path: &str, below: &str) -> bool {
    path == "/" || below.strip_prefix(path).map_or(false, |rest| rest.starts_with('/'))
}

/// Whether `path` is one of the machine's tool folders or under one, or names Apple's
/// developer tools.
fn os_tool_path(path: &str) -> bool {
    OS_TOOL_FOLDERS.iter().any(|folder| protected_tree(path, folder))
        || DEVELOPER_WORDS.iter().any(|word| path.as_bytes().windows(word.len()).any(|part| part.eq_ignore_ascii_case(word.as_bytes())))
}

// The host volume may be case-insensitive. Fold only for denials, never grants.
fn protected_tree(path: &str, folder: &str) -> bool {
    path.get(..folder.len()).map_or(false, |head| head.eq_ignore_ascii_case(folder))
        && matches!(path.as_bytes().get(folder.len()), None | Some(b'/'))
}

fn canonical(path: &str) -> bool {
    path.strip_prefix('/').map_or(false, |rest| rest.split('/').all(|part| !matches!(part, "" | "." | "..")))
}

/// The set's folder on this machine: its real path (Seatbelt matches real paths), absolute,
/// canonical, sayable in a profile, and in no folder of the machine's own tools or system.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HostRoot<'h> {
    path: &'h str,
}

/// A host folder refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostRootError<'h> {
    /// Not absolute, the root itself, or with an empty, `.` or `..` part, or a trailing `/`.
    NotCanonical { path: &'h str },
    /// Unsafe in a profile string or in a single PATH entry.
    Unsayable { path: &'h str },
    /// In a folder of the machine's own tools or system, or named for Apple's developer tools.
    OsFolder { path: &'h str },
}

impl fmt::Display for HostRootError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostRootError::NotCanonical { path } => write!(f, "{path}: the base tool set's folder must be an absolute real path without `.` or `..` (D192)"),
            HostRootError::Unsayable { path } => write!(f, "{path:?}: a quote, backslash, colon or control character cannot be put in the sandbox's profile or PATH (D192)"),
            HostRootError::OsFolder { path } => write!(f, "{path}: the base tool set's folder is in a folder of the machine's own tools or system (D192)"),
        }
    }
}

impl core::error::Error for HostRootError<'_> {}

impl<'h> HostRoot<'h> {
    pub fn new(path: &'h str) -> Result<HostRoot<'h>, HostRootError<'h>> {
        if path.chars().any(|c| matches!(c, '"' | '\\' | ':') || c.is_control()) {
            return Err(HostRootError::Unsayable { path });
        }
        if !canonical(path) {
            return Err(HostRootError::NotCanonical { path });
        }
        if os_tool_path(path) || SYSTEM_FOLDERS.iter().any(|folder| protected_tree(path, folder))
            || OS_TOOL_FOLDERS.iter().any(|folder| protected_tree(folder, path)) {
            return Err(HostRootError::OsFolder { path });
        }
        Ok(HostRoot { path })
    }

    pub fn path(&self) -> &'h str {
        self.path
    }

    /// The pair the runner maps guest spellings by: `(GUEST_ROOT, the host folder)`.
    pub fn guest_pair(&self) -> (&'static str, &'h str) {
        (GUEST_ROOT, self.path)
    }
}

/// `SOURCE_DATE_EPOCH`: the step's one time, in seconds since 1970, handed in by the caller
/// (the commit's or the record's; never the clock: rule 75).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SourceDateEpoch(pub u64);

/// The pinned variables of a step that runs the set, sorted by name: `LC_ALL=C`,
/// `PATH=/tools/bin` (the set's programs and nothing else), `SOURCE_DATE_EPOCH`, `TZ=UTC`. The
/// runner sets them over the step's captured environment (base-tools.md, "Rules"); `PATH` is
/// spelled at the guest folder (the runner's guest/host pairs make it the host's at the start).
/// All four values fit inline, including the 20 decimal digits of `u64::MAX`.
pub fn step_env(epoch: SourceDateEpoch) -> Result<[(&'static str, FixedString<20>); 4], fmt::Error> {
    let text = |value: &str| -> Result<FixedString<20>, fmt::Error> {
        let mut out = FixedString::<20>::new();
        fmt::Write::write_str(&mut out, value)?;
        Ok(out)
    };
    let mut seconds = FixedString::<20>::new();
    fmt::write(&mut seconds, format_args!("{}", epoch.0))?;
    Ok([("LC_ALL", text("C")?), ("PATH", text(GUEST_BIN)?), ("SOURCE_DATE_EPOCH", seconds), ("TZ", text("UTC")?)])
}

fn line(out: &mut String, op: &str, filter: &str, path: &str) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
    for part in ["(allow ", op, " (", filter, " \"", path, "\"))\n"] {
        out.try_push_str(part)?;
    }
    Ok(())
}

/// The Seatbelt lines that let a step start and read the set at `root`, in bstd's hermetic
/// profile's spelling (blaze-std procs/hermetic/seatbelt.rs `profile`: one rule a line; this is
/// its rule `{ path: root, subtree: true, access: Exec }`): start and read anything under the
/// set's folder (the programs, clang's resource headers, perl's and python's libraries, the
/// answers), and the metadata of each folder above it (a path's resolution stats each one).
/// Nothing under `/bin`, `/usr/bin` or a developer-tools folder: [`HostRoot`] cannot be one.
pub fn profile_lines(root: &HostRoot<'_>) -> Result<String, AllocFailure> using alloc: Alloc<'_> {
    let path = root.path;
    let mut out = guard(String::new(), alloc);
    line(&mut out, "process-exec", "subpath", path)?;
    line(&mut out, "file-read*", "subpath", path)?;
    for (at, _) in path.match_indices('/').filter(|(at, _)| *at > 0) {
        if let Some(parent) = path.get(..at) {
            line(&mut out, "file-read-metadata", "literal", parent)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// The folders a profile may name although they hold the machine's tools: the set's own, and
/// the Apple SDK's (read, as [`crate::FromMachine::AppleSdk`]) when the step reads one.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ProfileAllows<'p> {
    pub set_root: &'p HostRoot<'p>,
    pub sdk_root: Option<&'p str>,
}

/// A profile line that grants a folder of the machine's tools.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OsToolGrant<'p> {
    /// 1-based, in the profile.
    pub line: usize,
    pub path: &'p str,
}

impl fmt::Display for OsToolGrant<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the sandbox's profile grants {} (line {}), a folder of the machine's own tools: a step runs only the pinned base tool set (D192)",
            self.path.escape_debug(), self.line
        )
    }
}

impl core::error::Error for OsToolGrant<'_> {}

/// The first path a whole profile grants in a folder of the machine's tools
/// ([`OS_TOOL_FOLDERS`], or a path naming Apple's developer tools) outside the folders `allows`
/// names: the guard a runner holds its assembled profile to before it starts anything. Inside
/// the set's folder or the SDK's anything goes; the metadata (`file-read-metadata` of a
/// `literal`) of a folder above either is not a grant of what is in it. Every quoted string of
/// the profile is a path (a profile string holds no quote).
pub fn os_tool_in_profile<'p>(profile: &'p str, allows: ProfileAllows<'_>) -> Result<(), OsToolGrant<'p>> {
    let set = allows.set_root.path;
    let sdk_root = allows.sdk_root.filter(|sdk| canonical(sdk) && !OS_TOOL_FOLDERS.iter().any(|folder| protected_tree(folder, sdk)));
    let inside = |path: &str| within(path, set) || sdk_root.map_or(false, |sdk| within(path, sdk));
    let over = |path: &str| above(path, set) || sdk_root.map_or(false, |sdk| above(path, sdk));
    for (at, text) in profile.lines().enumerate() {
        let mut metadata = text.trim_start().starts_with("(allow file-read-metadata (literal ");
        // Each quoted string is an odd piece of the line split at its quotes; the word before
        // its opening quote is its filter.
        let mut pieces = text.split('"');
        let mut before = pieces.next().unwrap_or("");
        while let Some(path) = pieces.next() {
            let literal = before.trim_end().ends_with("(literal");
            let subtree = before.trim_end().ends_with("(subpath");
            let invalid = (literal || subtree || path.starts_with('/'))
                && ((path != "/" && !canonical(path)) || path.chars().any(|c| c == '\\' || c.is_control()));
            let covers_tools = subtree && (path == "/" || OS_TOOL_FOLDERS.iter().any(|folder| protected_tree(folder, path)));
            if invalid || covers_tools || (!inside(path) && !(metadata && literal && over(path)) && os_tool_path(path)) {
                return Err(OsToolGrant { line: at + 1, path });
            }
            before = pieces.next().unwrap_or("");
            metadata = metadata && before.trim() == ") (literal";
        }
    }
    Ok(())
}

/// An invalid answer or a failure writing the answers file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BadAnswer<'t> {
    Invalid { key: &'static str, value: &'t str },
    Memory(AllocFailure),
}

impl fmt::Display for BadAnswer<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid { key, value } => write!(f, "the answer {key} = {value:?} must be 1..={} printable ASCII bytes without trailing spaces (D192)", crate::pins::MOST_NAME),
            Self::Memory(why) => write!(f, "writing {ANSWERS_MEMBER}: {why}"),
        }
    }
}

impl core::error::Error for BadAnswer<'_> {}

impl<'t> Answers<'t> {
    pub(crate) fn lines(&self) -> [(&'static str, &'t str); 8] {
        let uname = &self.uname;
        [
            ("hostname", self.hostname),
            ("uname.m", uname.m),
            ("uname.n", self.hostname),
            ("uname.o", uname.o),
            ("uname.p", uname.p),
            ("uname.r", uname.r),
            ("uname.s", uname.s),
            ("uname.v", uname.v),
        ]
    }
}

/// The `etc/answers` file of a set whose answers are `answers` (the module's doc states the
/// format): what the archive's build writes, so the file's bytes, and the set's digest, follow
/// from the pins file. An answer the file cannot hold is refused (the pins reader refuses it
/// first; a hand-made [`Answers`] meets it here).
pub fn answers_file<'t>(answers: &Answers<'t>) -> Result<String, BadAnswer<'t>> using alloc: Alloc<'_> {
    let mut out = guard(String::new(), alloc);
    for (key, value) in answers.lines() {
        if !crate::pins::answer_ok(value) {
            return Err(BadAnswer::Invalid { key, value });
        }
        for part in [key, "=", value, "\n"] {
            out.try_push_str(part).map_err(BadAnswer::Memory)?;
        }
    }
    Ok(LinearGuard::dismiss(out))
}
