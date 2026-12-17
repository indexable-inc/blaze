//! The `git` a script spawns, answered by blaze from the checkout, read-only (decision D53 in
//! docs/plan/design/build-scripts.md). Sans-IO: the files of `.git` come through
//! [`GitFiles`], and each is a tracked read of the run's record (an absent one too), so a new
//! commit or checkout reruns exactly the scripts that asked.
//!
//! Answered, shaped like the `rustc` table of [`crate::probe`]:
//! - `git --version`: the fixed [`VERSION`], a stated string, not a real git's;
//! - `rev-parse HEAD` (and `--verify HEAD`): the commit HEAD names, through a loose ref, a
//!   packed ref or a detached head, in a checkout or a linked worktree (`gitdir:` and
//!   `commondir` followed inside the served tree);
//! - `rev-parse --is-inside-work-tree`: `true` when a `.git` is found from the script's folder up;
//! - `rev-parse --git-dir` and `--git-common-dir`: the folder, relative to the one asked in
//!   ([`relative_to`]);
//! - `log -1` and `show -s` of HEAD with a `--pretty=format:` or `--format=` string of the
//!   placeholders [`Placeholder`] names;
//! - with no `.git` from the script's folder up to the served tree's root: every question but
//!   `--version` gets git's own failure, exit 128 and [`NOT_A_REPOSITORY`];
//! - the branch: `rev-parse --abbrev-ref [--symbolic-full-name] HEAD`, `branch --show-current`,
//!   `symbolic-ref HEAD` (on a detached head: git's own exit 128 and message).
//!
//! - `status --porcelain` (with `-uno` or `-uall`) and `describe --dirty`: from the index, a stat
//!   of each tracked file and the ignore files; after a change, from the previous answer and the
//!   journal's paths ([`status_after`]);
//!
//! Refused by name ([`Refused`]), never answered with a guess:
//! - whether the tree is dirty asked another way (`diff-index`, another `status` form, a
//!   `--dirty=<mark>` other than `-dirty`);
//! - an abbreviated commit (`--short`, with or without a length): git lengthens the prefix until
//!   it is unique among the repository's objects, so its length needs the object store;
//! - every other question (`describe`, `log`, `rev-list`, ...): "cannot answer yet".
//!
//! The clock is not git's to answer: a build timestamp is the sandbox's fixed instant.

use blaze_own::Alloc;
use blaze_own::cap::{String as CapString, Vec};

use crate::guarded::{Guarded, GuardedString, GuardedVec, Scratch, guard};

/// What `git --version` prints, without its newline: blaze's fixed answer, not a real git's.
pub const VERSION: &str = "git version 2.51.0";

/// The checkout's files as the sandbox serves them.
pub trait GitFiles {
    /// Appends the bytes of the file `rel` (`/`-separated, from the served tree's root) to
    /// `into`; `false` when it is absent or a folder. Every call is a read the run's record
    /// lists, an absent file too, so creating it later reruns the script.
    fn read(&mut self, rel: &str, into: &mut Vec<u8>) -> bool using alloc: Alloc<'_>;
    /// Appends `len` bytes of the file `rel` from byte `at`; `false` when absent or shorter.
    /// (A pack is read by the ranges of the entries asked for, not whole.)
    fn read_range(&mut self, rel: &str, at: u64, len: u64, into: &mut Vec<u8>) -> bool using alloc: Alloc<'_>;
    /// The file `rel`'s stat, not following a symlink; `None` when absent.
    fn stat(&mut self, rel: &str) -> Option<FileStat>;
    /// The names in the folder `rel`, sorted by bytes, into `into`; nothing when it is absent.
    fn list<'a>(&mut self, rel: &str, into: &mut Vec<GuardedString<'a>>) using alloc: Alloc<'a>;
    /// `path`, absolute as a worktree's `.git` file names it, from the served tree's root;
    /// `None` when it is outside the tree.
    fn within<'p>(&self, path: &'p str) -> Option<&'p str>;
    /// Appends the target text of the symlink `rel` (its own bytes, as `readlink` gives them) to
    /// `into`. The link is never followed: git stores a link as a blob of exactly this text
    /// (`ce_compare_link`), so its target may name anything, inside the tree or not. A reader
    /// that cannot read links keeps this default, and `status` refuses by name.
    fn read_link(&mut self, rel: &str, into: &mut Vec<u8>) -> Result<(), LinkUnread> using alloc: Alloc<'_> {
        let _ = (rel, into);
        Err(LinkUnread::ReaderCannot)
    }
}

/// Why [`GitFiles::read_link`] gave no target.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinkUnread {
    /// `rel` is absent or not a symlink (it changed since its stat).
    NotALink,
    /// The link is there and `readlink` failed (permissions, or an I/O error).
    Unreadable,
    /// This reader of the checkout does not serve link targets.
    ReaderCannot,
}

pub use crate::git_attributes::Attribute;
pub use crate::git_objects::{After, CoveredSince, Gen, Made, StatusAnswer, StatusPlant, WholeWhy};
pub use blaze_git_fetch::Oid;
pub use blaze_git_fetch::store::{CommitWhy, StoreWhy};

/// What a file is, as `status` compares it with an index entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FileKind {
    File,
    Dir,
    Symlink,
    Other,
}

/// A file's stat as `status` compares it with an index entry (times as seconds and
/// nanoseconds since the epoch).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileStat {
    pub kind: FileKind,
    pub size: u64,
    pub mtime: (i64, u32),
    pub ctime: (i64, u32),
    pub ino: u64,
    pub uid: u32,
    pub gid: u32,
    pub executable: bool,
}

/// One piece of a `log --pretty=format:` string.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Piece {
    Byte(u8),
    Placeholder(Placeholder),
}

/// The placeholders answered for `log` / `show` (D54, #2908); any other is refused naming it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Placeholder {
    /// `%cI` (committer date, strict ISO 8601)
    CommitterIsoStrict,
    /// `%ci` (committer date, ISO 8601-like: `YYYY-MM-DD HH:MM:SS ±HHMM`)
    CommitterIso,
    /// `%cs` (committer date, short `YYYY-MM-DD`)
    CommitterShort,
    /// `%ct` (committer date, UNIX timestamp)
    CommitterSeconds,
    /// `%cd` (committer date, formatted according to `--date=...`)
    CommitterDate,
    /// `%aI` (author date, strict ISO 8601)
    AuthorIsoStrict,
    /// `%ai` (author date, ISO 8601-like: `YYYY-MM-DD HH:MM:SS ±HHMM`)
    AuthorIso,
    /// `%as` (author date, short `YYYY-MM-DD`)
    AuthorShort,
    /// `%at` (author date, UNIX timestamp)
    AuthorSeconds,
    /// `%ad` (author date, formatted according to `--date=...`)
    AuthorDate,
    /// `%H` (commit hash)
    Hash,
    /// `%%` (literal `%`)
    Percent,
}

/// One piece of a `--date=format:<strftime>` string.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StrftimePiece {
    Byte(u8),
    /// `%Y`: 4-digit year (`0000`..`9999`)
    Year,
    /// `%m`: 2-digit month (`01`..`12`)
    Month,
    /// `%d`: 2-digit day of month (`01`..`31`)
    Day,
    /// `%e`: space-padded day of month (` 1`..`31`)
    DaySpace,
    /// `%H`: 2-digit hour (`00`..`23`)
    Hour,
    /// `%M`: 2-digit minute (`00`..`59`)
    Minute,
    /// `%S`: 2-digit second (`00`..`59`)
    Second,
    /// `%z`: timezone offset `±HHMM`
    Zone,
    /// `%:z`: timezone offset `±HH:MM`
    ZoneColon,
    /// `%F`: ISO date `%Y-%m-%d`
    IsoDate,
    /// `%T`: ISO time `%H:%M:%S`
    IsoTime,
    /// `%s`: UNIX seconds since epoch
    UnixSeconds,
    /// `%a`: abbreviated weekday name (`Sun`..`Sat`)
    WeekdayShort,
    /// `%b` / `%h`: abbreviated month name (`Jan`..`Dec`)
    MonthShort,
    /// `%%`: literal `%`
    Percent,
}

/// The most pieces of a `--date=format:` string read.
pub const MOST_DATE_FORMAT: usize = 32;

/// A parsed `--date=format:<strftime>` format string.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StrftimeFormat {
    pieces: [StrftimePiece; MOST_DATE_FORMAT],
    len: u8,
}

impl StrftimeFormat {
    pub fn parse(text: &str) -> Result<StrftimeFormat, Refused> {
        let mut out = StrftimeFormat { pieces: [StrftimePiece::Byte(0); MOST_DATE_FORMAT], len: 0 };
        let bytes = text.as_bytes();
        let mut at = 0;
        while let Some(&byte) = bytes.get(at) {
            if usize::from(out.len) == MOST_DATE_FORMAT {
                return Err(Refused::DateFormatTooLong);
            }
            let piece = if byte == b'%' {
                let rest = bytes.get(at + 1..).ok_or(Refused::DateFormatTooLong)?;
                let (spec, used) = match rest {
                    [b'Y', ..] => (StrftimePiece::Year, 1),
                    [b'm', ..] => (StrftimePiece::Month, 1),
                    [b'd', ..] => (StrftimePiece::Day, 1),
                    [b'e', ..] => (StrftimePiece::DaySpace, 1),
                    [b'H', ..] => (StrftimePiece::Hour, 1),
                    [b'M', ..] => (StrftimePiece::Minute, 1),
                    [b'S', ..] => (StrftimePiece::Second, 1),
                    [b'z', ..] => (StrftimePiece::Zone, 1),
                    [b':', b'z', ..] => (StrftimePiece::ZoneColon, 2),
                    [b'F', ..] => (StrftimePiece::IsoDate, 1),
                    [b'T', ..] => (StrftimePiece::IsoTime, 1),
                    [b's', ..] => (StrftimePiece::UnixSeconds, 1),
                    [b'a', ..] => (StrftimePiece::WeekdayShort, 1),
                    [b'b' | b'h', ..] => (StrftimePiece::MonthShort, 1),
                    [b'%', ..] => (StrftimePiece::Percent, 1),
                    _ => return Err(Refused::DateFormat([rest.first().copied().unwrap_or(0), rest.get(1).copied().unwrap_or(0)])),
                };
                at += 1 + used;
                spec
            } else {
                at += 1;
                StrftimePiece::Byte(byte)
            };
            *out.pieces.get_mut(usize::from(out.len)).ok_or(Refused::DateFormatTooLong)? = piece;
            out.len += 1;
        }
        Ok(out)
    }

    pub fn pieces(&self) -> &[StrftimePiece] {
        self.pieces.split_at(usize::from(self.len).min(self.pieces.len())).0
    }
}

/// Deterministic `--date=<mode>` formatting for `%ad` / `%cd` (always using the commit's stored
/// author/committer timezone offset — zero dependence on host timezone or wall clock, rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DateFormat {
    /// Git's default date format (`DATE_NORMAL`): `Wed Dec 2 11:57:51 2026 -0800`.
    Default,
    /// `--date=short`: `YYYY-MM-DD`.
    Short,
    /// `--date=iso` / `--date=iso8601`: `YYYY-MM-DD HH:MM:SS ±HHMM`.
    Iso,
    /// `--date=iso-strict` / `--date=iso8601-strict`: `YYYY-MM-DDTHH:MM:SS±HH:MM` (or `Z`).
    IsoStrict,
    /// `--date=unix`: seconds since the UNIX epoch.
    Unix,
    /// `--date=raw`: `<seconds> ±HHMM`.
    Raw,
    /// `--date=format:<strftime>`.
    Strftime(StrftimeFormat),
}

impl DateFormat {
    pub fn parse(mode: &str) -> Result<DateFormat, Refused> {
        match mode {
            "default" => Ok(DateFormat::Default),
            "short" => Ok(DateFormat::Short),
            "iso" | "iso8601" => Ok(DateFormat::Iso),
            "iso-strict" | "iso8601-strict" => Ok(DateFormat::IsoStrict),
            "unix" => Ok(DateFormat::Unix),
            "raw" => Ok(DateFormat::Raw),
            _ => match mode.strip_prefix("format:") {
                Some(fmt) => Ok(DateFormat::Strftime(StrftimeFormat::parse(fmt)?)),
                None => Err(Refused::DateMode),
            },
        }
    }
}

/// The most pieces of a `log` format string read.
pub const MOST_FORMAT: usize = 32;

/// A `log --pretty=format:` string, read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LogFormat {
    pieces: [Piece; MOST_FORMAT],
    len: u8,
    /// `tformat:` (what `--format=<f>` means): a newline after the commit. `format:` separates
    /// commits instead, so the one commit gets none.
    terminated: bool,
    /// The `--date=...` mode applied to `%ad` / `%cd` (default: [`DateFormat::Default`]).
    date: DateFormat,
}

impl LogFormat {
    /// `text` read as `--pretty=format:<text>`: plain bytes and the [`Placeholder`]s; an
    /// unknown placeholder is refused naming its first two bytes, a longer string as
    /// [`Refused::FormatTooLong`].
    pub fn parse(text: &str) -> Result<LogFormat, Refused> {
        LogFormat::read(text, false, DateFormat::Default)
    }

    /// `text` read as `--format=<text>`, which is `--pretty=tformat:<text>` (git-log(1),
    /// "PRETTY FORMATS"): the same pieces, then a newline.
    pub fn parse_terminated(text: &str) -> Result<LogFormat, Refused> {
        LogFormat::read(text, true, DateFormat::Default)
    }

    /// `text` read with an explicit `terminated` flag and `--date=` [`DateFormat`].
    pub fn parse_with_date(text: &str, terminated: bool, date: DateFormat) -> Result<LogFormat, Refused> {
        LogFormat::read(text, terminated, date)
    }

    fn read(text: &str, terminated: bool, date: DateFormat) -> Result<LogFormat, Refused> {
        let mut out = LogFormat { pieces: [Piece::Byte(0); MOST_FORMAT], len: 0, terminated, date };
        let bytes = text.as_bytes();
        let mut at = 0;
        while let Some(&byte) = bytes.get(at) {
            if usize::from(out.len) == MOST_FORMAT {
                return Err(Refused::FormatTooLong);
            }
            let piece = if byte == b'%' {
                let rest = bytes.get(at + 1..).ok_or(Refused::FormatTooLong)?;
                let (placeholder, used) = match rest {
                    [b'c', b'I', ..] => (Placeholder::CommitterIsoStrict, 2),
                    [b'c', b'i', ..] => (Placeholder::CommitterIso, 2),
                    [b'c', b's', ..] => (Placeholder::CommitterShort, 2),
                    [b'c', b't', ..] => (Placeholder::CommitterSeconds, 2),
                    [b'c', b'd', ..] => (Placeholder::CommitterDate, 2),
                    [b'a', b'I', ..] => (Placeholder::AuthorIsoStrict, 2),
                    [b'a', b'i', ..] => (Placeholder::AuthorIso, 2),
                    [b'a', b's', ..] => (Placeholder::AuthorShort, 2),
                    [b'a', b't', ..] => (Placeholder::AuthorSeconds, 2),
                    [b'a', b'd', ..] => (Placeholder::AuthorDate, 2),
                    [b'H', ..] => (Placeholder::Hash, 1),
                    [b'%', ..] => (Placeholder::Percent, 1),
                    _ => return Err(Refused::Placeholder([rest.first().copied().unwrap_or(0), rest.get(1).copied().unwrap_or(0)])),
                };
                at += 1 + used;
                Piece::Placeholder(placeholder)
            } else {
                at += 1;
                Piece::Byte(byte)
            };
            *out.pieces.get_mut(usize::from(out.len)).ok_or(Refused::FormatTooLong)? = piece;
            out.len += 1;
        }
        Ok(out)
    }

    pub fn pieces(&self) -> &[Piece] {
        self.pieces.split_at(usize::from(self.len).min(self.pieces.len())).0
    }

    /// Whether a newline follows the commit ([`LogFormat::parse_terminated`]).
    pub fn terminated(&self) -> bool {
        self.terminated
    }

    /// The `--date=...` format applied to `%ad` / `%cd`.
    pub fn date(&self) -> DateFormat {
        self.date
    }
}

/// Where a script's `git` answers come from (D54).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vcs {
    /// A `.git` in the served tree, from the script's folder up (a workspace checkout). A tree
    /// with none (a registry crate, a checkout copied without its `.git`) gets git's own answer
    /// outside a repository, [`NOT_A_REPOSITORY`] with exit 128.
    Served,
    /// A fetched git source: the lock's commit, whose tree is exactly the served files
    /// (digest-verified at fetch), with no `.git` and no history beyond the commit.
    Fetched(Oid),
}

/// What a `git` spawn asks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Question {
    Version,
    InsideWorkTree,
    /// The full commit HEAD names.
    Head,
    /// `rev-parse --git-dir`: the repository's own git folder, as a path from the folder asked
    /// in ([`relative_to`]).
    GitDir,
    /// `rev-parse --git-common-dir`: the folder holding refs and objects (a linked worktree's
    /// `commondir`), from the folder asked in.
    CommonDir,
    /// The branch's short name, `HEAD` when detached.
    Branch,
    /// The branch's short name, empty when detached.
    ShowCurrent,
    /// The full name of the ref HEAD points to.
    SymbolicRef,
    /// An abbreviated `HEAD` commit (`rev-parse --short[=N] HEAD`), lengthened until unique in
    /// the object store.
    Short { min_len: Option<usize> },
    /// `status --porcelain`, listing untracked files when `untracked` (git's default) and not
    /// with `--untracked-files=no`; `all` selects `--untracked-files=all` instead of Git's
    /// directory-collapsed default.
    Status { untracked: bool, all: bool },
    /// Whether the tree is dirty, asked another way (`diff-index`, another `status` form, a
    /// `describe --dirty=<mark>` with a mark other than git's own `-dirty`).
    Dirty,
    /// `log -1` with a `--pretty=format:` or `--format=` string, or `show -s` (`--no-patch`)
    /// with one, of HEAD: the HEAD commit object. The format as read, or why it is refused.
    Log(Result<LogFormat, Refused>),
    /// `describe` with only `--always`, `--tags`, `--match` and `--dirty`: a walk of history to
    /// a tag; with `always`, the abbreviated commit when no tag is found; with `dirty`, `-dirty`
    /// after it when a tracked file differs ([`dirty_marked`]: the tracked status not empty).
    Describe { always: bool, dirty: bool },
    /// Anything else.
    Other,
}

/// Reads `git`'s arguments (the program name not among them).
pub fn question(args: &[&str]) -> Question {
    if args.iter().any(|arg| arg.contains('\0')) {
        return Question::Other;
    }
    match args {
        ["--version"] | ["version"] => Question::Version,
        ["rev-parse", "--is-inside-work-tree"] => Question::InsideWorkTree,
        ["rev-parse", "HEAD"] | ["rev-parse", "--verify", "HEAD"] => Question::Head,
        ["rev-parse", "--git-dir"] => Question::GitDir,
        ["rev-parse", "--git-common-dir"] => Question::CommonDir,
        ["rev-parse", "--abbrev-ref", "HEAD"]
        | ["rev-parse", "--abbrev-ref", "--symbolic-full-name", "HEAD"]
        | ["rev-parse", "--symbolic-full-name", "--abbrev-ref", "HEAD"] => Question::Branch,
        ["branch", "--show-current"] => Question::ShowCurrent,
        ["symbolic-ref", "HEAD"] => Question::SymbolicRef,
        ["rev-parse", rest @ ..] if rest.iter().any(|arg| *arg == "--short" || arg.starts_with("--short=")) => rev_parse_short(rest),
        ["status", "--porcelain"] => Question::Status { untracked: true, all: false },
        ["status", "--porcelain", "--untracked-files=no"] | ["status", "--porcelain", "-uno"] => Question::Status { untracked: false, all: false },
        ["status", "--porcelain", "--untracked-files=all"] | ["status", "--porcelain", "-uall"] => Question::Status { untracked: true, all: true },
        ["status", ..] | ["diff-index", ..] => Question::Dirty,
        ["describe", rest @ ..] => describe(rest),
        ["log", rest @ ..] => log_args(rest, false),
        // `show` of one commit with its diff off: the commit's line in the format (turso_core's
        // build.rs: `show -s --format=%ct HEAD`; #2908: `show --no-patch --format=%ad --date=...`).
        ["show", rest @ ..] => log_args(rest, true),
        _ => Question::Other,
    }
}

/// Parses `log` (`is_show = false`, requiring `-1` / `-n1` / `-n 1`) or `show` (`is_show = true`,
/// requiring `-s` / `--no-patch`) arguments in any order: one `--pretty=format:` /
/// `--pretty=tformat:` / `--format=` argument, optional `--date=<mode>` / `--date <mode>`, and
/// optional `HEAD`.
fn log_args(args: &[&str], is_show: bool) -> Question {
    let mut saw_limit_or_no_patch = false;
    let mut saw_head = false;
    let mut format: Option<(&str, bool)> = None;
    let mut date: Option<Result<DateFormat, Refused>> = None;
    let mut at = 0;
    while let Some(&arg) = args.get(at) {
        if !is_show && matches!(arg, "-1" | "-n1" | "-n=1" | "--max-count=1") {
            saw_limit_or_no_patch = true;
        } else if !is_show && arg == "-n" && args.get(at + 1) == Some(&"1") {
            saw_limit_or_no_patch = true;
            at += 1;
        } else if is_show && matches!(arg, "-s" | "--no-patch") {
            saw_limit_or_no_patch = true;
        } else if let Some(text) = arg.strip_prefix("--pretty=").or_else(|| arg.strip_prefix("--format=")) {
            if format.is_some() {
                return Question::Other;
            }
            // Both spellings accept explicit prefixes. Without one, a bare
            // name such as "oneline" selects a preset, not literal output.
            format = Some(if let Some(body) = text.strip_prefix("format:") {
                (body, false)
            } else if let Some(body) = text.strip_prefix("tformat:") {
                (body, true)
            } else if text.contains('%') {
                (text, true)
            } else {
                return Question::Other;
            });
        } else if let Some(mode) = arg.strip_prefix("--date=") {
            date = Some(DateFormat::parse(mode));
        } else if arg == "--date" {
            at += 1;
            let Some(&mode) = args.get(at) else { return Question::Other };
            date = Some(DateFormat::parse(mode));
        } else if arg == "HEAD" && !saw_head {
            saw_head = true;
        } else {
            return Question::Other;
        }
        at += 1;
    }
    if !saw_limit_or_no_patch {
        return Question::Other;
    }
    let Some((text, terminated)) = format else {
        return Question::Other;
    };
    let parsed_date = match date {
        Some(Ok(d)) => d,
        Some(Err(why)) => return Question::Log(Err(why)),
        None => DateFormat::Default,
    };
    Question::Log(LogFormat::parse_with_date(text, terminated, parsed_date))
}

/// git's own answer to a question that needs a repository, asked where there is none (setup.c
/// `setup_git_directory_gently`: `die(_("not a git repository (or any of the parent
/// directories): %s"), DEFAULT_GIT_DIR_ENVIRONMENT)`), exit 128.
pub const NOT_A_REPOSITORY: &str = "fatal: not a git repository (or any of the parent directories): .git\n";

/// `target` (from the served tree's root) as a path from `folder` (from the same root): `..`
/// per part of `folder` below the parts they share, then the rest of `target`; `.` when they are
/// one folder. git prints `--git-dir` relative "to the current working directory" (git-rev-parse(1));
/// at a worktree's top that is `.git`, exactly git's answer. Below the top git prints the
/// absolute path, which in the sandbox is the mount (`/workspace/..`), not the host's; the
/// relative form names the same folder from the script's folder and holds nothing of the
/// machine (rule 25), so it is the answer in every folder.
pub fn relative_to<'a>(folder: &str, target: &str, alloc: Alloc<'a>) -> GuardedString<'a> {
    with alloc = alloc { relative_path(folder, target) }
}

fn relative_path<'a>(folder: &str, target: &str) -> GuardedString<'a> using alloc: Alloc<'a> {
    let parts = |path: &'_ str| path.split('/').filter(|part| !part.is_empty()).count();
    let mut from = folder.split('/').filter(|part| !part.is_empty()).peekable();
    let mut to = target.split('/').filter(|part| !part.is_empty()).peekable();
    let mut shared = 0;
    while let (Some(a), Some(b)) = (from.peek(), to.peek()) {
        if a != b {
            break;
        }
        from.next();
        to.next();
        shared += 1;
    }
    let mut out = GuardedString::new();
    for _ in shared..parts(folder) {
        if !out.is_empty() {
            out.push('/');
        }
        out.push_str("..");
    }
    for part in to {
        if !out.is_empty() {
            out.push('/');
        }
        out.push_str(part);
    }
    if out.is_empty() {
        out.push('.');
    }
    out
}

/// The most bytes of a `sh -c` command read as one `git` call; a longer one is refused as the
/// shell it is.
pub const MOST_SHELL_COMMAND: usize = 4096;

/// The paths of `.git/index`'s entries (`bytes`), in the index's order: what `status` stats,
/// one each. Read as `status` reads them, refusals included.
pub fn index_paths<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Result<GuardedVec<'a, GuardedString<'a>>, Refused> {
    let mut index = with alloc = alloc { crate::git_objects::parse_index(bytes) }?;
    let mut paths = GuardedVec::with_capacity_in(index.entries.len(), alloc);
    while let Some(entry) = index.entries.pop() {
        paths.push(entry.path);
    }
    paths.reverse();
    Ok(paths)
}

/// The words of `sh -c <command>` after `git` when the command is one plain `git` call. Words
/// split at spaces; a `'...'` part is literal; a `"..."` part is literal when it holds no `$`,
/// `` ` ``, `\` or `!` (the only characters POSIX `sh` treats specially inside double quotes,
/// with `!` for bash's history); parts join into one word (`--pretty=format:'%cI'` is
/// `--pretty=format:%cI`). Outside quotes no expansion, glob, redirection or second command is
/// read. `None` for anything else (or a command over [`MOST_SHELL_COMMAND`] bytes), which the
/// sandbox refuses as the shell it is.
pub fn shell_git<'a>(command: &str, alloc: Alloc<'a>) -> Option<GuardedVec<'a, GuardedString<'a>>> {
    with alloc = alloc { shell_words(command) }
}

fn shell_words<'a>(command: &str) -> Option<GuardedVec<'a, GuardedString<'a>>> using alloc: Alloc<'a> {
    const SPECIAL: &[char] = &[
        '\\', '$', '`', ';', '&', '|', '<', '>', '(', ')', '{', '}', '*', '?', '[', ']', '~', '#', '!', '\n',
    ];
    const IN_DOUBLE: &[char] = &['$', '`', '\\', '!'];
    if command.len() > MOST_SHELL_COMMAND || command.contains('\0') {
        return None;
    }
    let mut words = GuardedVec::new();
    let mut word = None;
    let mut rest = command;
    while let Some(c) = rest.chars().next() {
        rest = rest.strip_prefix(c)?;
        match c {
            ' ' | '\t' => {
                if let Some(done) = word.take() {
                    words.push(done);
                }
            }
            '\'' | '"' => {
                let (part, tail) = rest.split_once(c)?;
                if c == '"' && part.contains(IN_DOUBLE) {
                    return None;
                }
                word.get_or_insert_with(|| GuardedString::new_in(alloc)).push_str(part);
                rest = tail;
            }
            c if SPECIAL.contains(&c) => return None,
            c => word.get_or_insert_with(|| GuardedString::new_in(alloc)).push(c),
        }
    }
    if let Some(done) = word.take() {
        words.push(done);
    }
    if words.first().map(|first| first.as_str()) != Some("git") {
        return None;
    }
    words.remove_shift(0);
    Some(words)
}

/// A file of `.git` a refusal is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GitFile {
    Head,
    /// A `.git` file's `gitdir: <path>` (a linked worktree or a submodule).
    Gitdir,
    Commondir,
    LooseRef,
    PackedRefs,
    /// `objects/info/alternates`
    Alternates,
    /// A name in `objects/pack` that is `pack-<not an id>.idx`.
    PackName,
    /// `index`, absent or unreadable.
    Index,
}

/// An object-store file, named by the id in its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreFile {
    /// `objects/ab/cdef..`
    Loose(Oid),
    /// `objects/pack/pack-<id>.idx`
    Idx(Oid),
    /// `objects/pack/pack-<id>.pack`
    Pack(Oid),
}

/// Why a `git` question is not answered: the script stops, naming the command and this.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// Whether the tree is dirty, asked in a form not answered ([`Question::Dirty`]).
    Dirty,
    /// An abbreviated commit, whose length git makes unique among the objects.
    Short,
    /// No `.git` from the script's folder up to the served tree's root. [`answer`] turns it into
    /// git's own failure ([`NOT_A_REPOSITORY`]); it stops a script only when the spawn's folder
    /// is outside the served tree (script_sandbox.rs).
    NoRepository,
    /// HEAD names no commit: an unborn branch or a ref in neither a loose file nor `packed-refs`.
    NoCommit,
    /// A file of `.git` that is not what git writes.
    Malformed(GitFile),
    /// A text field starting at `at` is invalid UTF-8.
    FileUtf8 { file: GitFile, at: usize, why: core::str::Utf8Error },
    /// A literal in a date or log format was split inside a character.
    FormatUtf8(core::str::Utf8Error),
    /// A `gitdir:` or `commondir` leading outside the served tree.
    Outside(GitFile),
    /// An object-store file that is not what git writes, at this byte.
    Store { file: StoreFile, at: u64, why: StoreWhy },
    /// A commit object that is not what git writes, at this byte of its body.
    Commit { commit: Oid, at: u64, why: CommitWhy },
    /// An object in no loose file and no pack.
    ObjectMissing(Oid),
    /// An object asked for as a commit is another kind.
    NotCommit(Oid),
    /// A delta chain longer than git's own `pack.depth` ceiling, in this pack.
    DepthOver { pack: Oid },
    /// A `multi-pack-index` (its object count is part of the abbreviation's length; not read).
    MultiPackIndex,
    /// An alternate with alternates of its own (git follows five deep; blaze one).
    NestedAlternates,
    TooManyPacks,
    /// A commit date outside the years 0 to 9999.
    DateOutOfRange,
    DateConversion(core::num::TryFromIntError),
    /// An unsupported `--date=<mode>` value (e.g. `relative`, `local`).
    DateMode,
    /// An unsupported `--date=format:` strftime specifier (its first two bytes).
    DateFormat([u8; 2]),
    /// A `--date=format:` string longer than [`MOST_DATE_FORMAT`] pieces.
    DateFormatTooLong,
    /// A `log` format placeholder no unit asks for (its first two bytes).
    Placeholder([u8; 2]),
    FormatTooLong,
    /// `.git/index` is not what git writes, at this byte.
    IndexMalformed { at: u64 },
    IndexSize { at: usize, why: core::num::TryFromIntError },
    /// Too many index entries or worktree names, or too many decoded index path bytes.
    TooManyEntries,
    WorktreeDepth,
    IgnoreMatchLimit,
    /// A sparse or split index, or a skip-worktree entry.
    SparseCheckout,
    /// An unmerged entry (a conflict): `status` would print `UU`.
    Conflict,
    /// A path git would print quoted.
    QuotedPath,
    /// The index's cache tree is invalid or not HEAD's tree: staged changes are not proven
    /// absent (walking HEAD's tree against the index is not built).
    StagedUnproven,
    /// `core.filemode` may be off; blaze does not read git's config.
    ConfigNotRead,
    /// A checked-out submodule: its own status counts.
    Submodule,
    /// A tracked file whose type changed (a folder or link where a file was).
    TypeChanged,
    /// A tracked symlink whose stat changed, whose target text could not be read to compare.
    LinkUnread(LinkUnread),
    /// A file holding a CR, to hash with no `text` attribute in force: git then converts by
    /// `core.autocrlf`, which blaze does not read (a global config may set it).
    AttributesNotApplied,
    /// An attributes file names a byte-changing form blaze does not apply (only `* text=auto`
    /// in the top `.gitattributes` or `info/attributes` is applied).
    AttributeNotBuilt(Attribute),
    /// Kept for malformed-reader compatibility. Served status now prints an untracked path after
    /// evaluating the checkout's `.gitignore` files and `info/exclude`.
    Untracked,
    /// An index entry, starting at byte `at`, whose path is absolute or has an empty, `.`, `..`
    /// or `.git` component: git never writes one (`verify_path`).
    IndexPath { at: u64 },
    /// `describe` with tags present: the capped walk of history to a tag is not built.
    DescribeNotBuilt,
    /// A question no row answers yet.
    CannotAnswerYet,
}

impl core::fmt::Display for Refused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Refused::Dirty => f.write_str("whether the tree is dirty, asked in a form not answered (`diff-index`, a `status` form other than `--porcelain` with `-uno`/`-uall`, a `--dirty=<mark>` other than `-dirty`); `status --porcelain` and `describe --dirty` are"),
            Refused::Short => f.write_str("an abbreviated commit: git lengthens it until it is unique among the repository's objects, which needs the object store"),
            Refused::NoRepository => f.write_str("the script asked from a folder outside the served tree, where no `.git` can be looked for"),
            Refused::NoCommit => f.write_str("HEAD names no commit (an unborn branch, or a ref neither loose nor packed)"),
            Refused::Malformed(file) => write!(f, "the {file:?} file of `.git` is not what git writes"),
            Refused::FileUtf8 { file, at, why } => write!(f, "the {file:?} field at byte {at} is invalid UTF-8: {why}"),
            Refused::FormatUtf8(why) => write!(f, "invalid git format literal: {why}"),
            Refused::Outside(file) => write!(f, "the {file:?} file of `.git` leads outside the served tree"),
            Refused::Store { file, at, why } => write!(f, "{file:?} is not what git writes at byte {at}: {why:?}"),
            Refused::Commit { commit, at, why } => write!(f, "the commit {commit} is not what git writes at byte {at} of its body: {why:?}"),
            Refused::ObjectMissing(oid) => write!(f, "the object {oid} is in no loose file and no pack"),
            Refused::NotCommit(oid) => write!(f, "the object {oid} is not a commit"),
            Refused::DepthOver { pack } => write!(f, "a delta chain in pack-{pack} is longer than git's own ceiling of 4095"),
            Refused::MultiPackIndex => f.write_str("a multi-pack-index (it counts toward the abbreviation's length; not read)"),
            Refused::NestedAlternates => f.write_str("an alternate object folder with alternates of its own (followed one level)"),
            Refused::TooManyPacks => f.write_str("more than 1024 packs"),
            Refused::DateOutOfRange => f.write_str("a commit date outside the years 0 to 9999"),
            Refused::DateConversion(why) => write!(f, "a commit date component is out of range: {why}"),
            Refused::DateMode => f.write_str("an unsupported `--date=` mode (answered: default, short, iso, iso-strict, unix, raw, format:<strftime>)"),
            Refused::DateFormat(bytes) => {
                f.write_str("the `--date=format:` specifier `%")?;
                for &byte in bytes {
                    if byte != 0 {
                        write!(f, "{}", char::from(byte))?;
                    }
                }
                f.write_str("` (answered: %Y %m %d %e %H %M %S %z %:z %F %T %s %a %b %h %%)")
            }
            Refused::DateFormatTooLong => f.write_str("a `--date=format:` string longer than 32 pieces"),
            Refused::Placeholder(bytes) => {
                f.write_str("the `log` placeholder `%")?;
                for &byte in bytes {
                    if byte != 0 {
                        write!(f, "{}", char::from(byte))?;
                    }
                }
                f.write_str("` (answered: %H %cI %ci %cs %ct %cd %aI %ai %as %at %ad %%)")
            }
            Refused::FormatTooLong => f.write_str("a `log` format longer than 32 pieces"),
            Refused::IndexMalformed { at } => write!(f, "`.git/index` is not what git writes at byte {at}"),
            Refused::IndexSize { at, why } => write!(f, "`.git/index` extension size at byte {at} is out of range: {why}"),
            Refused::TooManyEntries => f.write_str("more than 4194304 index entries or worktree names, or over 256 MiB of decoded index paths"),
            Refused::WorktreeDepth => f.write_str("more than 128 levels of worktree directories"),
            Refused::IgnoreMatchLimit => f.write_str("an ignore pattern exceeded the matching work limit"),
            Refused::SparseCheckout => f.write_str("a sparse or split index, or a skip-worktree entry"),
            Refused::Conflict => f.write_str("an unmerged index entry (a conflict)"),
            Refused::QuotedPath => f.write_str("a path git would print quoted"),
            Refused::IndexPath { at } => write!(f, "`.git/index` names a path outside the worktree or inside `.git` at byte {at}"),
            Refused::StagedUnproven => f.write_str("the index's cache tree is not HEAD's tree: staged changes are not proven absent (walking HEAD's tree is not built)"),
            Refused::ConfigNotRead => f.write_str("`core.filemode` may be off in git's config, which blaze does not read"),
            Refused::Submodule => f.write_str("a checked-out submodule (its own status counts)"),
            Refused::TypeChanged => f.write_str("a tracked file whose type changed"),
            Refused::LinkUnread(LinkUnread::NotALink) => f.write_str("a tracked symlink is no longer a link"),
            Refused::LinkUnread(LinkUnread::Unreadable) => f.write_str("a tracked symlink whose stat changed cannot be read (`readlink` failed)"),
            Refused::LinkUnread(LinkUnread::ReaderCannot) => f.write_str("a tracked symlink whose stat changed, served by a reader that cannot read link targets (`GitFiles::read_link` not given)"),
            Refused::AttributesNotApplied => f.write_str("a file holding a CR, to hash with no `text` attribute in force: git would consult `core.autocrlf`, which blaze does not read"),
            Refused::AttributeNotBuilt(which) => write!(f, "an attributes file names the byte-changing form {which:?}, which blaze does not apply (gitattributes(5); only `* text=auto` in the top `.gitattributes` or `info/attributes` is)"),
            Refused::Untracked => f.write_str("an untracked file was refused by the status reader"),
            Refused::DescribeNotBuilt => f.write_str("`describe` with tags present walks history to a tag; blaze's capped walk (D54) is not built yet"),
            Refused::CannotAnswerYet => f.write_str("blaze cannot answer this git question yet"),
        }
    }
}

/// A `git` answer: the exit code and the two outputs.
#[derive(Debug)]
pub struct Answer<'a> {
    pub code: i32,
    pub stdout: GuardedString<'a>,
    pub stderr: &'static str,
}

impl Answer<'_> {
    /// The answer's bytes as a read's digest hashes them: the exit code, then stdout and stderr,
    /// each length-first (D54: the record lists the question and this, not the files behind it).
    pub fn digest_bytes(&self, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        out.extend_from_slice(&self.code.to_le_bytes());
        for part in [self.stdout.as_bytes(), self.stderr.as_bytes()] {
            out.extend_from_slice(&crate::wire_len(part.len()).to_le_bytes());
            out.extend_from_slice(part);
        }
    }
}

/// Both log and date formats split UTF-8 at ASCII `%`, so each literal run is whole text.
pub(crate) fn flush_literal(out: &mut CapString, run: &mut Scratch<'_, u8>) -> Result<(), Refused> using alloc: Alloc<'_> {
    let text = core::str::from_utf8(run).map_err(Refused::FormatUtf8)?;
    out.push_str(text);
    run.clear();
    Ok(())
}

/// `question`, asked in `folder` (from the served tree's root), answered from `vcs`: a
/// fetched source's commit, or the served tree's `.git` through `files`.
pub fn answer<'a>(question: Question, folder: &str, vcs: Vcs, files: &mut impl GitFiles) -> Result<Answer<'a>, Refused> using alloc: Alloc<'a> {
    let ok = |text: &str| with alloc = alloc {
        let mut stdout = GuardedString::from_str(text);
        if !text.is_empty() {
            stdout.push('\n');
        }
        Answer { code: 0, stdout, stderr: "" }
    };
    if let Vcs::Fetched(commit) = vcs {
        // The served files are exactly the commit's tree (digest-verified at fetch), and a
        // fetched source is checked out detached at the lock's commit.
        let mut digits = [0; 40];
        let hex = blaze_hex::encode_array_str(&commit.0, &mut digits);
        return match question {
            Question::Version => Ok(ok(VERSION)),
            Question::InsideWorkTree => Ok(ok("true")),
            Question::Head => Ok(ok(hex)),
            Question::Branch => Ok(ok("HEAD")),
            Question::ShowCurrent => Ok(ok("")),
            Question::SymbolicRef => Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: "fatal: ref HEAD is not a symbolic ref\n" }),
            // Clean: no tracked file differs from the commit, and no file is untracked.
            Question::Status { .. } => Ok(ok("")),
            Question::Short { min_len } => {
                let len = min_len.unwrap_or(FALLBACK_DEFAULT_ABBREV).clamp(4, 40);
                Ok(ok(hex.get(..len).ok_or(Refused::Malformed(GitFile::Head))?))
            }
            Question::Log(Err(why)) => Err(why),
            // The record keeps the commit id, not the commit object (D54): git's own failure,
            // which every unit asking tolerates with no value (smolgen: no commit-date keys).
            Question::Log(Ok(_)) => Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: FETCHED_NO_COMMIT_OBJECT }),
            // D54: a fetched source is a shallow, tagless checkout of the commit, so no tag is
            // reachable: without `--always` git's own failure; with it the abbreviated commit
            // at git's automatic length, `max(7, ceil((msb(n) + 1) / 2))` (object-name.c), which
            // is 7 while the commit's objects number under 2^14.
            // Clean, as for `status`: no `-dirty` mark.
            Question::Describe { always: false, .. } => Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: NO_NAMES }),
            Question::Describe { always: true, .. } => Ok(ok(hex.get(..FALLBACK_DEFAULT_ABBREV).ok_or(Refused::Malformed(GitFile::Head))?)),
            // A fetched source serves no `.git` folder to name: a script would read files under
            // it that are not there.
            Question::GitDir | Question::CommonDir | Question::Dirty | Question::Other => Err(Refused::CannotAnswerYet),
        };
    }
    match question {
        Question::Version => return Ok(ok(VERSION)),
        Question::Dirty => return Err(Refused::Dirty),
        Question::Other => return Err(Refused::CannotAnswerYet),
        Question::Log(Err(why)) => return Err(why),
        Question::InsideWorkTree | Question::GitDir | Question::CommonDir | Question::Short { .. }
        | Question::Log(Ok(_)) | Question::Status { .. } | Question::Describe { .. }
        | Question::Head | Question::Branch | Question::ShowCurrent | Question::SymbolicRef => {}
    }
    let repo = find(folder, files);
    let repo = match repo {
        Ok(repo) => repo,
        // git's own answer: every question left needs a repository ([`NOT_A_REPOSITORY`]).
        // The served tree's root is the ceiling (as `GIT_CEILING_DIRECTORIES` makes one):
        // nothing above it is served, so nothing above it is looked at. The answer is a fact of
        // the run's record like any other (D54): `find` read `.git` and `.git/HEAD` at each
        // folder up, a command recomputes the answer, and a repository made later changes it,
        // which reruns the script.
        Err(Refused::NoRepository) => return Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: NOT_A_REPOSITORY }),
        Err(why) => return Err(why),
    };
    match question {
        Question::InsideWorkTree => return Ok(ok("true")),
        Question::GitDir => {
            let path = relative_path(folder, &repo.gitdir.0);
            return Ok(ok(&path));
        }
        Question::CommonDir => {
            let path = relative_path(folder, &repo.common.0);
            return Ok(ok(&path));
        }
        Question::Short { min_len } => {
            let commit = head_commit(&repo, files)?;
            let mut store = crate::git_objects::Store::open(&repo.common.0, files)?;
            let len = store.abbrev_min(&commit, min_len, files)?;
            let mut digits = [0; 40];
            let hex = blaze_hex::encode_array_str(&commit.0, &mut digits);
            let prefix = hex.get(..len).ok_or(Refused::Malformed(GitFile::Head))?;
            return Ok(ok(prefix));
        }
        Question::Log(Ok(format)) => {
            let commit = head_commit(&repo, files)?;
            let mut store = crate::git_objects::Store::open(&repo.common.0, files)?;
            return crate::git_objects::read_commit(&mut store, &commit, files, |parsed| with alloc = alloc {
                let mut stdout = guard(CapString::new(), alloc);
                let mut run = Scratch::new();
                for piece in format.pieces() {
                    match *piece {
                        Piece::Byte(byte) => run.push(byte),
                        Piece::Placeholder(which) => {
                            flush_literal(&mut stdout.0, &mut run)?;
                            crate::git_objects::placeholder(&mut stdout.0, &mut run, which, format.date(), parsed, &commit)?;
                        }
                    }
                }
                flush_literal(&mut stdout.0, &mut run)?;
                // `format:` separates commits: no newline after the one commit; `tformat:`
                // (`--format=`) ends it with one.
                if format.terminated() {
                    stdout.0.push('\n');
                }
                let stdout = GuardedString::from_guarded(stdout);
                Ok(Answer { code: 0, stdout, stderr: "" })
            });
        }
        Question::Status { untracked, all } => {
            let tree = head_tree(&repo, files)?;
            let text = crate::git_objects::status(&repo.gitdir.0, &repo.common.0, &repo.work.0, untracked, all, tree, files)?;
            let stdout = GuardedString::from_guarded(text);
            return Ok(Answer { code: 0, stdout, stderr: "" });
        }
        Question::Describe { always, dirty } => {
            let commit = head_commit(&repo, files)?;
            let has_tags = crate::git_objects::has_tags(&repo.common.0, files)?;
            if has_tags {
                return Err(Refused::DescribeNotBuilt);
            }
            if !always {
                return Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: NO_NAMES });
            }
            // No tag at all: `describe --always` prints the abbreviated commit (git's describe
            // documentation: "Show uniquely abbreviated commit object as fallback").
            let mut store = crate::git_objects::Store::open(&repo.common.0, files)?;
            let len = store.abbrev(&commit, files)?;
            let mut digits = [0; 40];
            let hex = blaze_hex::encode_array_str(&commit.0, &mut digits);
            let prefix = hex.get(..len).ok_or(Refused::Malformed(GitFile::Head))?;
            let answer = ok(prefix);
            if !dirty {
                return Ok(answer);
            }
            let tree = crate::git_objects::read_commit(&mut store, &commit, files, |parsed| Ok(parsed.tree))?;
            let tracked = crate::git_objects::status(&repo.gitdir.0, &repo.common.0, &repo.work.0, false, false, tree, files)?;
            return Ok(dirty_marked(answer, &tracked.0));
        }
        Question::Version | Question::Dirty | Question::Other | Question::Log(Err(_)) => return Err(Refused::CannotAnswerYet),
        Question::Head => Ok(ok(resolve(&repo, files)?.commit()?)),
        Question::Branch | Question::ShowCurrent => {
            let head = resolve(&repo, files)?;
            if question == Question::Branch {
                head.commit()?;
            }
            match head {
                Head::Detached(_) => Ok(ok(if question == Question::Branch { "HEAD" } else { "" })),
                Head::Symbolic { name, .. } => Ok(ok(name.strip_prefix("refs/heads/").ok_or(Refused::CannotAnswerYet)?)),
            }
        }
        Question::SymbolicRef => match resolve(&repo, files)? {
            Head::Symbolic { name, .. } => Ok(ok(&name)),
            Head::Detached(_) => Ok(Answer { code: 128, stdout: GuardedString::new(), stderr: "fatal: ref HEAD is not a symbolic ref\n" }),
        },
    }
}

/// git's `describe` with no tag reachable and no `--always` (exit 128).
pub const NO_NAMES: &str = "fatal: No names found, cannot describe anything.\n";

/// git's `FALLBACK_DEFAULT_ABBREV`: the shortest automatic abbreviation (`core.abbrev` unset
/// or `auto`).
pub const FALLBACK_DEFAULT_ABBREV: usize = 7;

/// What a fetched source answers to `log`: git's failure, stated (D54).
pub const FETCHED_NO_COMMIT_OBJECT: &str = "fatal: blaze: a fetched git source keeps no commit object, only its id (D54)\n";

/// `rev-parse` with `--short` or `--short=N` (optionally `--verify`) for `HEAD`.
fn rev_parse_short(args: &[&str]) -> Question {
    let mut min_len: Option<usize> = None;
    let mut saw_short = false;
    let mut saw_head = false;
    for &arg in args {
        if arg == "--short" {
            saw_short = true;
            min_len = None;
        } else if let Some(rest) = arg.strip_prefix("--short=") {
            let Ok(n) = rest.parse::<usize>() else {
                return Question::Other;
            };
            saw_short = true;
            min_len = Some(n);
        } else if arg == "--verify" {
            continue;
        } else if arg == "HEAD" && !saw_head {
            saw_head = true;
        } else {
            return Question::Other;
        }
    }
    if saw_short && saw_head {
        Question::Short { min_len }
    } else {
        Question::Other
    }
}

/// `describe`'s arguments read: only `--always`, `--tags` and `--match <glob>` (which change
/// nothing when no tag exists) and `--dirty` (or `--dirty=-dirty`, git's own mark); another
/// mark is [`Question::Dirty`], any other argument [`Question::Other`].
fn describe(args: &[&str]) -> Question {
    let mut always = false;
    let mut dirty = false;
    let mut at = 0;
    while let Some(&arg) = args.get(at) {
        match arg {
            "--always" => always = true,
            "--tags" => {}
            "--match" if at + 1 < args.len() => at += 1,
            arg if arg.starts_with("--match=") => {}
            "--dirty" | "--dirty=-dirty" => dirty = true,
            arg if arg.starts_with("--dirty=") => return Question::Dirty,
            _ => return Question::Other,
        }
        at += 1;
    }
    Question::Describe { always, dirty }
}

/// git's `--dirty` mark on a `describe` answer (describe.c: `-dirty` appended when
/// `diff-index HEAD` finds a change, which is a tracked file differing, staged changes being
/// refused by the status): `answer` with `-dirty` before its newline when it succeeded and
/// `tracked_status` (the `status --porcelain --untracked-files=no` text) is not empty. The one
/// home of the mark: [`answer`] and a checkout sweep that answers the status after a change
/// (blaze-cli engine_script_reads.rs) both make it here.
pub fn dirty_marked<'a>(mut answer: Answer<'a>, tracked_status: &str) -> Answer<'a> {
    if answer.code == 0 && !tracked_status.is_empty() {
        if answer.stdout.ends_with('\n') {
            let len = answer.stdout.len();
            answer.stdout.truncate(len - 1);
        }
        answer.stdout.push_str("-dirty\n");
    }
    answer
}

/// The commit HEAD names, through its ref.
fn head_commit(repo: &Repo<'_>, files: &mut impl GitFiles) -> Result<Oid, Refused> using alloc: Alloc<'_> {
    let head = resolve(repo, files)?;
    Oid::parse_hex(head.commit()?.as_bytes()).ok_or(Refused::Malformed(GitFile::Head))
}

/// The tree of the commit HEAD names: what the index's cache tree must equal.
fn head_tree(repo: &Repo<'_>, files: &mut impl GitFiles) -> Result<Oid, Refused> using alloc: Alloc<'_> {
    let commit = head_commit(repo, files)?;
    let mut store = crate::git_objects::Store::open(&repo.common.0, files)?;
    crate::git_objects::read_commit(&mut store, &commit, files, |parsed| Ok(parsed.tree))
}

/// `status --porcelain` ([`Question::Status`]'s `untracked` and `all`) asked in `folder`,
/// answered from the `previous` answer and the paths the journal named since its place
/// (`covered`, each relative to the served tree's root, as the journal names them), sans-IO
/// through `files` (E3): byte-equal to [`answer`]'s, and computed whole where the change-driven
/// answer is not covered, saying why ([`Made::Whole`]). `now`: the journal's place this command
/// took before reading any file, kept with the answer for the next.
///
/// Each named path is rebased onto the repository's worktree: one under it loses the
/// worktree's prefix, one above it (a lost subtree holding the worktree) names the worktree
/// itself, and one beside it changes nothing of this status.
pub fn status_after<'a, F: GitFiles>(
    folder: &str,
    untracked: bool,
    all: bool,
    previous: Option<&StatusAnswer<'_>>,
    covered: Option<&CoveredSince<'_>>,
    now: Gen,
    files: &mut F,
    alloc: Alloc<'a>,
    plant: impl blaze_own::planted::Planted<StatusPlant>,
) -> Result<After<'a>, Refused> {
    let repo = with alloc = alloc { find(folder, files) }?;
    let work = repo.work.0.as_str();
    let mut rebased = with alloc = alloc { Scratch::new() };
    let mut proof = None;
    if let Some(covered) = covered {
        for path in covered.changed() {
            let rel = if work.is_empty() {
                Some(*path)
            } else if *path == work {
                Some("")
            } else if let Some(rest) = path.strip_prefix(work).and_then(|rest| rest.strip_prefix('/')) {
                Some(rest)
            } else if path.is_empty() || work.strip_prefix(*path).is_some_and(|rest| rest.starts_with('/')) {
                // A folder holding the worktree: all of it named.
                Some("")
            } else {
                None
            };
            with alloc = alloc { rebased.extend_from_iter(rel) }
        }
        // The ignored folder (if any) is rebased with the paths: a proof made anew here would
        // drop it, and the walk under blaze's own folder would run every command.
        proof = Some(covered.rebased(work, &rebased));
    }
    // HEAD's tree is read only for a whole computation (git_objects.rs `status_after`).
    let tree = |files: &mut F, alloc: Alloc<'a>| with alloc = alloc { head_tree(&repo, files) };
    with alloc = alloc {
        crate::git_objects::status_after(previous, proof.as_ref(), untracked, all, &repo.gitdir.0, &repo.common.0, work, tree, now, files, plant)
    }
}

/// A repository: its own git folder (HEAD, index), the common one (refs, objects), and its
/// worktree (the folder holding `.git`), from the tree's root.
struct Repo<'a> {
    head: GuardedString<'a>,
    gitdir: Guarded<'a, CapString>,
    common: Guarded<'a, CapString>,
    work: Guarded<'a, CapString>,
}

/// The repository from `folder` up: a `.git` file (`gitdir: <path>`) or a `.git` folder with a
/// `HEAD`, the nearest first. Each place looked at is a read.
fn find<'a>(folder: &str, files: &mut impl GitFiles) -> Result<Repo<'a>, Refused> using alloc: Alloc<'a> {
    if !folder.is_empty() && (invalid_path(folder) || folder.split('/').any(|part| matches!(part, "" | "." | ".."))) {
        return Err(Refused::Outside(GitFile::Gitdir));
    }
    let mut at = folder;
    let mut bytes = Scratch::new();
    loop {
        let dot = join(at, ".git");
        bytes.clear();
        let linked = files.read(&dot.0, &mut bytes);
        let gitdir = if linked {
            let text = single_line(&bytes, GitFile::Gitdir)?;
            let path = text.strip_prefix("gitdir: ").ok_or(Refused::Malformed(GitFile::Gitdir))?;
            locate(at, path, GitFile::Gitdir, files)?
        } else {
            dot
        };
        bytes.clear();
        if files.read(&join(&gitdir.0, "HEAD").0, &mut bytes) {
            let text = single_line(&bytes, GitFile::Head)?;
            if !is_commit(text) && !text.strip_prefix("ref: ").is_some_and(valid_ref) {
                return Err(Refused::Malformed(GitFile::Head));
            }
            let head = GuardedString::from_str(text);
            let common = common_dir(&gitdir.0, files)?;
            return Ok(Repo { head, gitdir, common, work: guard(CapString::from_str(at), alloc) });
        }
        if linked {
            return Err(Refused::Malformed(GitFile::Head));
        }
        if at.is_empty() {
            return Err(Refused::NoRepository);
        }
        at = at.rsplit_once('/').map_or("", |(parent, _)| parent);
    }
}

/// The common folder of `gitdir`: its `commondir` file's, or itself.
fn common_dir<'a>(gitdir: &str, files: &mut impl GitFiles) -> Result<Guarded<'a, CapString>, Refused> using alloc: Alloc<'a> {
    let mut bytes = Scratch::new();
    if !files.read(&join(gitdir, "commondir").0, &mut bytes) {
        return Ok(guard(CapString::from_str(gitdir), alloc));
    }
    let text = single_line(&bytes, GitFile::Commondir)?;
    locate(gitdir, text, GitFile::Commondir, files)
}

/// Strip only the record terminator. Whitespace can be part of a directory name.
fn single_line(bytes: &[u8], file: GitFile) -> Result<&str, Refused> {
    let text = core::str::from_utf8(bytes).map_err(|why| Refused::FileUtf8 { file, at: 0, why })?;
    let line = text.strip_suffix("\r\n").or_else(|| text.strip_suffix('\n')).unwrap_or(text);
    if line.is_empty() || line.bytes().any(|b| b.is_ascii_control()) {
        return Err(Refused::Malformed(file));
    }
    Ok(line)
}

fn invalid_path(path: &str) -> bool {
    path.bytes().any(|b| b.is_ascii_control() || matches!(b, b'\\' | b':'))
}

/// `path` as a `.git` file in `base` names it (absolute, or relative to `base`), from the
/// tree's root. Resolve relative parents lexically within the served tree.
pub(crate) fn locate<'a>(base: &str, path: &str, file: GitFile, files: &impl GitFiles) -> Result<Guarded<'a, CapString>, Refused> using alloc: Alloc<'a> {
    if path.is_empty() || invalid_path(path) {
        return Err(Refused::Malformed(file));
    }
    let (root, relative) = if path.starts_with('/') {
        if path.split('/').any(|part| part == "..") {
            return Err(Refused::Outside(file));
        }
        let mapped = files.within(path).ok_or(Refused::Outside(file))?;
        if mapped.starts_with('/') || invalid_path(mapped) || mapped.split('/').any(|part| part == "..") {
            return Err(Refused::Outside(file));
        }
        ("", mapped)
    } else {
        (base, path)
    };
    let mut out = guard(CapString::from_str(root), alloc);
    for part in relative.split('/').filter(|part| !matches!(*part, "" | ".")) {
        if part == ".." {
            if out.0.is_empty() {
                return Err(Refused::Outside(file));
            }
            let end = out.0.rfind('/').unwrap_or(0);
            out.0.truncate(end);
            continue;
        }
        if !out.0.is_empty() {
            out.0.push('/');
        }
        out.0.push_str(part);
    }
    Ok(out)
}

/// Git's refname rules also ensure the name can be joined to the common directory.
fn valid_ref(name: &str) -> bool {
    name.starts_with("refs/")
        && !name.ends_with('.')
        && !name.contains("..")
        && !name.contains("@{")
        && !name.bytes().any(|b| b.is_ascii_control() || matches!(b, b' ' | b'~' | b'^' | b':' | b'?' | b'*' | b'[' | b'\\'))
        && name.split('/').all(|part| !part.is_empty() && !part.starts_with('.') && !part.ends_with(".lock"))
}

/// A symbolic name may still be unborn. Branch-name queries need its terminal
/// name, whereas reading a commit requires a value even for a symbolic HEAD.
enum Head<'a> {
    Detached(GuardedString<'a>),
    Symbolic { name: GuardedString<'a>, commit: Option<GuardedString<'a>> },
}

impl Head<'_> {
    fn commit(&self) -> Result<&str, Refused> {
        match self {
            Head::Detached(id) | Head::Symbolic { commit: Some(id), .. } => Ok(id.as_str()),
            Head::Symbolic { commit: None, .. } => Err(Refused::NoCommit),
        }
    }
}

fn resolve<'a>(repo: &Repo<'_>, files: &mut impl GitFiles) -> Result<Head<'a>, Refused> using alloc: Alloc<'a> {
    let Some(first) = repo.head.strip_prefix("ref: ") else {
        return Ok(Head::Detached(GuardedString::from_str(&repo.head)));
    };
    let mut name = GuardedString::from_str(first);
    let mut bytes = Scratch::new();
    for _ in 0..=5 {
        bytes.clear();
        let loose_path = join(&repo.common.0, &name);
        if !files.read(&loose_path.0, &mut bytes) {
            bytes.clear();
            let packed_path = join(&repo.common.0, "packed-refs");
            let mut commit = None;
            if files.read(&packed_path.0, &mut bytes) {
                let (found, _) = packed_refs(&bytes, Some(&name))?;
                if let Some(id) = found {
                    commit = Some(GuardedString::from_str(id));
                }
            }
            return Ok(Head::Symbolic { name, commit });
        }
        let text = single_line(&bytes, GitFile::LooseRef)?;
        if let Some(next) = text.strip_prefix("ref: ") {
            if !valid_ref(next) {
                return Err(Refused::Malformed(GitFile::LooseRef));
            }
            name = GuardedString::from_str(next);
        } else if is_commit(text) {
            return Ok(Head::Symbolic { name, commit: Some(GuardedString::from_str(text)) });
        } else {
            return Err(Refused::Malformed(GitFile::LooseRef));
        }
    }
    Err(Refused::Malformed(GitFile::LooseRef))
}

pub(crate) fn packed_has_tags(bytes: &[u8]) -> Result<bool, Refused> {
    packed_refs(bytes, None).map(|(_, tags)| tags)
}

/// Validate all records before answering, even when the requested name appears first.
fn packed_refs<'a>(bytes: &'a [u8], wanted: Option<&str>) -> Result<(Option<&'a str>, bool), Refused> {
    let malformed = Refused::Malformed(GitFile::PackedRefs);
    let text = core::str::from_utf8(bytes).map_err(|why| Refused::FileUtf8 { file: GitFile::PackedRefs, at: 0, why })?;
    // A truncated refname can itself be a valid refname.
    if !text.is_empty() && !text.ends_with('\n') {
        return Err(malformed);
    }
    let mut found = None;
    let mut tags = false;
    let mut width = None;
    let mut may_peel = false;
    for (at, line) in text.lines().enumerate() {
        if at == 0 && line.starts_with("# pack-refs with:") && !line.bytes().any(|b| b.is_ascii_control()) {
            may_peel = false;
        } else if let Some(peeled) = line.strip_prefix('^') {
            if !may_peel || !is_commit(peeled) || width != Some(peeled.len()) {
                return Err(malformed);
            }
            may_peel = false;
        } else {
            let (commit, name) = line.split_once(' ').ok_or(malformed)?;
            if !is_commit(commit) || width.is_some_and(|n| n != commit.len()) || !valid_ref(name) {
                return Err(malformed);
            }
            width = Some(commit.len());
            may_peel = true;
            tags |= name.starts_with("refs/tags/");
            if wanted == Some(name) && found.replace(commit).is_some() {
                return Err(malformed);
            }
        }
    }
    Ok((found, tags))
}

/// A full object name: 40 (SHA-1) or 64 (SHA-256) lowercase hex digits.
fn is_commit(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// `base/name`, or `name` when `base` is the root.
pub(crate) fn join<'a>(base: &str, name: &str) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let mut out = guard(CapString::from_str(base), alloc);
    if !base.is_empty() && !name.is_empty() {
        out.0.push('/');
    }
    out.0.push_str(name);
    out
}
