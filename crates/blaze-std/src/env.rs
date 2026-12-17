//! Environment variables (docs/plan/design/std.md, `Env`): the world's, read once when it
//! was made (handed in by the entry until `bstd::rt` reads the start block), and narrowed to
//! named ones by [`Env::only`], which never widens.
//!
//! A variable is named by a [`VarName`], never a string ("Names are typed, and authority is
//! stored"): checked as it is made, by [`VarName::new`] or, for a literal, by
//! [`crate::var!`] as the crate compiles.

use alloc::{borrow::ToOwned, string::String, sync::Arc};
use core::fmt;

use blaze_own::{NotRooted, OsStr, RootedPath};
use blaze_text::{Put, Show, Writes as _};

use crate::{Plant, Stopped};

/// An environment variable's name: not empty, with no `=` and no NUL.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] // clone: a refcount, no allocation
pub struct VarName(Arc<str>);

/// What [`VarName::new`] refused.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct VarNameError {
    pub name: String,
    pub why: VarNameWhy,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VarNameWhy {
    Empty,
    /// It holds a `=`, which ends a name in the environment block.
    Equals,
    /// It holds a NUL, which ends the environment block's entry.
    Nul,
}

impl VarNameWhy {
    const fn says(self) -> &'static str {
        match self {
            VarNameWhy::Empty => "is empty",
            VarNameWhy::Equals => "holds a `=`, which would end the name in the environment block",
            VarNameWhy::Nul => "holds a NUL, which would end its entry in the environment block",
        }
    }
}

impl fmt::Display for VarNameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "environment variable name {:?} {}", self.name, self.why.says())
    }
}

impl core::error::Error for VarNameError {}

/// Why `raw` is no variable name, if it is not. A `const fn`, so [`crate::var!`] checks a
/// literal as the crate compiles with the same rule [`VarName::new`] checks at run time.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn refused(raw: &str) -> Option<VarNameWhy> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() {
        return Some(VarNameWhy::Empty);
    }
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'=' => return Some(VarNameWhy::Equals),
            0 => return Some(VarNameWhy::Nul),
            _ => {}
        }
        at += 1;
    }
    None
}

/// [`refused`], as a compile-time panic: what [`crate::var!`] evaluates in a `const`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn check_literal(raw: &str) {
    if let Some(why) = refused(raw) {
        panic!("{}", why.says());
    }
}

impl VarName {
    #[blaze::pure(trusted = "Arc::from(raw) allocates a fresh immutable Arc<str> and never mutates ambient state")]
    #[blaze::nonblocking]
    pub fn new(raw: &str) -> Result<VarName, VarNameError> {
        if let Some(why) = refused(raw) {
            // alloc: an error's message.
            return Err(VarNameError { name: raw.to_owned(), why });
        }
        // alloc: once per name, its text.
        Ok(VarName(Arc::from(raw)))
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for VarName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for VarName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VarName({:?})", self.as_str())
    }
}

impl TryFrom<&str> for VarName {
    type Error = VarNameError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn try_from(raw: &str) -> Result<VarName, VarNameError> {
        VarName::new(raw)
    }
}

impl core::str::FromStr for VarName {
    type Err = VarNameError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn from_str(raw: &str) -> Result<Self, Self::Err> {
        Self::new(raw)
    }
}

/// A borrowed, compile-time- or runtime-validated environment variable name (non-empty,
/// no `=`, no NUL). Macro-free replacement for [`crate::var!`]:
/// `const HOME: EnvVar<'static> = EnvVar::new("HOME");`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EnvVar<'a>(&'a str);

impl<'a> EnvVar<'a> {
    /// Validates `raw` at compile time or runtime without allocating.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn parse(raw: &'a str) -> Result<Self, VarNameWhy> {
        match refused(raw) {
            None => Ok(Self(raw)),
            Some(why) => Err(why),
        }
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn as_str(&self) -> &'a str {
        self.0
    }

    /// Converts this validated borrowed name into an owned [`VarName`] without re-validating.
    #[blaze::pure(trusted = "Arc::from allocates an immutable Arc<str> for a pre-validated name")]
    #[blaze::nonblocking]
    pub fn to_var_name(&self) -> VarName {
        VarName(Arc::from(self.0))
    }
}

impl EnvVar<'static> {
    /// Validates a name literal. Empty names and names containing `=` or NUL panic,
    /// so use a constant for compile-time checking and [`EnvVar::parse`] for runtime input.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[track_caller]
    pub const fn new(raw: &'static str) -> Self {
        check_literal(raw);
        Self(raw)
    }
}

impl<'a> TryFrom<&'a str> for EnvVar<'a> {
    type Error = VarNameWhy;

    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn try_from(raw: &'a str) -> Result<Self, Self::Error> {
        Self::parse(raw)
    }
}

impl AsRef<str> for EnvVar<'_> {
    fn as_ref(&self) -> &str {
        self.0
    }
}

impl fmt::Display for EnvVar<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl fmt::Debug for EnvVar<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EnvVar({:?})", self.0)
    }
}

impl From<EnvVar<'_>> for VarName {
    fn from(var: EnvVar<'_>) -> VarName {
        var.to_var_name()
    }
}

/// A [`VarName`] from a string literal, checked as the crate compiles: `var!("HOME")`. A bad
/// literal (`var!("A=B")`) is a compile error saying why.
///
/// The macro checks the literal with [`EnvVar::new`] before calling [`EnvVar::to_var_name`].
#[macro_export]
macro_rules! var {
    ($raw:literal) => {{
        const VAR: $crate::env::EnvVar<'static> = $crate::env::EnvVar::new($raw);
        VAR.to_var_name()
    }};
}

/// A variable an [`Env`] was asked for and may not read: it was narrowed away from it
/// ([`Env::only`]). Whether the variable is set is not said.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct NotAllowed {
    pub name: VarName,
}

impl fmt::Display for NotAllowed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bstd::env get of {}: this Env was narrowed to other variables (Env::only) and may not read it", self.name)
    }
}

impl core::error::Error for NotAllowed {}

/// The variable [`Env::temp_dir`] reads.
const TMPDIR: &str = "TMPDIR";

/// Why [`Env::temp_dir`] gave no folder.
#[derive(Clone, Copy)] // copy: a borrow of the value, or nothing
pub enum TempDirError<'a> {
    /// The `Env` was narrowed away from `TMPDIR` ([`Env::only`]); whether it is set is not said.
    NotAllowed,
    /// `TMPDIR` is set to a path that does not start at the root: the value, borrowed.
    NotRooted(NotRooted<'a>),
}

/// `bstd::env temp_dir: ...`, naming `TMPDIR` and, for a relative value, the value (lossy).
impl Show for TempDirError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bstd::env temp_dir: ");
        match self {
            TempDirError::NotAllowed => {
                out.str("this Env was narrowed to other variables (Env::only) and may not read TMPDIR");
            }
            TempDirError::NotRooted(refused) => {
                out.str("TMPDIR is set, and its ").show(refused);
            }
        }
    }
}

/// A world's environment: what an [`Env`] reads. A native world's is a view over the
/// process's start block, where the kernel left it, scanned when a variable is asked for and
/// never sorted or copied (std.md, "What a program pays for at start"); a run spec's or a
/// simulated world's is owned text. Either way only variables whose name and value are UTF-8
/// are in it: one that is not reads as unset (a stated gap until `Env` holds bytes).
#[derive(Clone)] // clone: a refcount, or a `&'static`
pub struct Vars(Source);

#[derive(Clone)]
enum Source {
    /// `NAME=value` entries, as the process was started with them ([`crate::rt::block`]).
    Process(&'static [&'static core::ffi::CStr]),
    Given(Arc<[(String, String)]>),
    Owned(
        blaze_own::Arc<
            blaze_own::Vec<
                (blaze_own::String<blaze_own::SharedAlloc<'static>>, blaze_own::String<blaze_own::SharedAlloc<'static>>),
                blaze_own::SharedAlloc<'static>,
            >,
            blaze_own::SharedAlloc<'static>,
        >,
    ),
}

impl Vars {
    /// An environment of owned text: a run spec's, or a test's.
    pub fn given(vars: alloc::vec::Vec<(String, String)>) -> Vars {
        // alloc: once per world, its environment.
        Vars(Source::Given(vars.into()))
    }

    /// An environment built from borrowed `(key, value)` slices in an explicit shared allocator
    /// (e.g. a resident daemon request).
    pub fn from_pairs_in(vars: &[(&str, &str)], alloc: blaze_own::SharedAlloc<'static>) -> Vars {
        let mut owned = blaze_own::Vec::with_capacity_in(vars.len(), alloc);
        for &(k, v) in vars {
            owned.push((blaze_own::String::from_str_in(k, alloc), blaze_own::String::from_str_in(v, alloc)));
        }
        Vars(Source::Owned(blaze_own::Arc::new_in(owned, alloc)))
    }

    /// The process's own, borrowed from its start block.
    pub(crate) fn process(block: &'static crate::rt::block::Block) -> Vars {
        Vars(Source::Process(&block.env))
    }

    /// The first value of `name`, as the C library's `getenv` finds it.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn get(&self, name: &str) -> Option<&str> {
        match &self.0 {
            Source::Process(entries) => {
                for entry in *entries {
                    if let Some((it, value)) = split(entry.to_bytes()) {
                        if process_var_eq(it.as_bytes(), name.as_bytes()) {
                            return Some(value);
                        }
                    }
                }
                None
            }
            Source::Given(vars) => {
                for (it, value) in vars.iter() {
                    if it.as_str() == name {
                        return Some(value.as_str());
                    }
                }
                None
            }
            Source::Owned(vars) => {
                for (it, value) in vars.iter() {
                    if it.as_str() == name {
                        return Some(value.as_str());
                    }
                }
                None
            }
        }
    }

    /// The first value of the variable whose name is the bytes `name`, as the host spells it:
    /// a native world's is read from the start block whatever its bytes (a value that is not
    /// UTF-8 is found here, where [`Vars::get`] reads it as unset); a given world's is its text.
    /// A scan, no allocation.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn get_os(&self, name: &[u8]) -> Option<&OsStr> {
        match &self.0 {
            Source::Process(entries) => {
                for entry in *entries {
                    if let Some((it, value)) = OsStr::from_bytes(entry.to_bytes()).split_once(b'=') {
                        if process_var_eq(it.as_bytes(), name) {
                            return Some(value);
                        }
                    }
                }
                None
            }
            Source::Given(vars) => {
                for (it, value) in vars.iter() {
                    if it.as_bytes() == name {
                        return Some(OsStr::from_text(value));
                    }
                }
                None
            }
            Source::Owned(vars) => {
                for (it, value) in vars.iter() {
                    if it.as_bytes() == name {
                        return Some(OsStr::from_text(value.as_str()));
                    }
                }
                None
            }
        }
    }

    /// Each variable as the host spells it, in the world's order: a native world's every
    /// `NAME=value` entry of the start block (an entry with no `=` is no variable and is
    /// skipped), a given world's text.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn each_os(&self) -> impl Iterator<Item = (&OsStr, &OsStr)> {
        let (process, given, owned) = match &self.0 {
            Source::Process(entries) => (Some(entries.iter().filter_map(|entry| OsStr::from_bytes(entry.to_bytes()).split_once(b'='))), None, None),
            Source::Given(vars) => (None, Some(vars.iter().map(|(name, value)| (OsStr::from_text(name), OsStr::from_text(value)))), None),
            Source::Owned(vars) => (None, None, Some(vars.iter().map(|(name, value)| (OsStr::from_text(name.as_str()), OsStr::from_text(value.as_str()))))),
        };
        process.into_iter().flatten().chain(given.into_iter().flatten()).chain(owned.into_iter().flatten())
    }

    /// Each variable, in the world's order.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn each(&self) -> impl Iterator<Item = (&str, &str)> {
        let (process, given, owned) = match &self.0 {
            Source::Process(entries) => (Some(entries.iter().filter_map(|entry| split(entry.to_bytes()))), None, None),
            Source::Given(vars) => (None, Some(vars.iter().map(|(name, value)| (name.as_str(), value.as_str()))), None),
            Source::Owned(vars) => (None, None, Some(vars.iter().map(|(name, value)| (name.as_str(), value.as_str())))),
        };
        process.into_iter().flatten().chain(given.into_iter().flatten()).chain(owned.into_iter().flatten())
    }
}

/// Names only: a value may be a secret.
impl fmt::Debug for Vars {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.each().map(|(name, _)| name)).finish()
    }
}

/// `NAME=value` as its two halves, when there is a `=` and both are UTF-8.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
fn split(entry: &[u8]) -> Option<(&str, &str)> {
    let at = entry.iter().position(|byte| *byte == b'=')?;
    Some((core::str::from_utf8(&entry[..at]).ok()?, core::str::from_utf8(&entry[at + 1..]).ok()?))
}

/// Process environment variable name equality: exact on POSIX, ASCII case-insensitive on Windows
/// (where `GetEnvironmentStringsW` exposes mixed-case keys such as `Path` and `UserProfile`).
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
fn process_var_eq(a: &[u8], b: &[u8]) -> bool {
    if cfg!(windows) { a.eq_ignore_ascii_case(b) } else { a == b }
}

/// The variables a holder may read.
#[blaze::capability]
#[derive(Clone)]
pub struct Env {
    vars: Vars,
    /// The names it may read; `None` for every one.
    allowed: Option<Arc<[VarName]>>,
    plant: Plant,
}

impl Env {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn new(vars: Vars, plant: Plant) -> Env {
        Env { vars, allowed: None, plant }
    }

    /// Wraps [`Vars`] as an unrestricted [`Env`] capability (e.g. a resident daemon serving a
    /// client request's environment without mutating process state).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn from_vars(vars: Vars) -> Env {
        Env { vars, allowed: None, plant: Plant::None }
    }

    /// The variable `name`: its value, `None` when it is not set, or [`NotAllowed`] when
    /// this may not read it. The two are never one answer: a program that was narrowed away
    /// from a variable does not take it for unset.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get(&self, name: &VarName) -> Result<Option<&str>, NotAllowed> {
        if !self.may_read(name) {
            // clone: an error's name of its variable, a refcount.
            return Err(NotAllowed { name: name.clone() });
        }
        Ok(self.vars.get(name.as_str()))
    }

    /// Whether this may read `name`, set or not.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn may_read(&self, name: &VarName) -> bool {
        self.may_read_str(name.as_str())
    }

    fn may_read_str(&self, name: &str) -> bool {
        self.may_read_bytes(name.as_bytes())
    }

    /// Whether this may read the variable whose name is the bytes `name`: a name that is not
    /// UTF-8 is never a [`VarName`], so only an unnarrowed `Env` reads one.
    fn may_read_bytes(&self, name: &[u8]) -> bool {
        self.allowed.as_deref().map_or(true, |allowed| allowed.iter().any(|it| it.as_str().as_bytes() == name))
    }

    /// The variable `name` as the host spells it (std's `var_os`): its bytes whatever they
    /// are, `None` when it is not set, [`NotAllowed`] when this may not read it. Where
    /// [`Env::get`] reads a value that is not UTF-8 as unset, this finds it. A scan of the
    /// world's environment, no allocation; the refusal clones the name (a refcount).
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get_os(&self, name: &VarName) -> Result<Option<&OsStr>, NotAllowed> {
        if !self.may_read(name) {
            // clone: an error's name of its variable, a refcount.
            return Err(NotAllowed { name: name.clone() });
        }
        Ok(self.vars.get_os(name.as_str().as_bytes()))
    }

    /// Each variable this may read that is set, as the host spells it, in the world's order
    /// (std's `vars_os`). No allocation.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn each_os(&self) -> impl Iterator<Item = (&OsStr, &OsStr)> {
        self.vars.each_os().filter(|(name, _)| self.may_read_bytes(name.as_bytes()))
    }

    /// The variables this may read, as pairs in `alloc`, for code below bstd that takes a
    /// [`blaze_own::EnvView`] (`EnvView { vars: &pairs }`): what this `Env` allows, never one
    /// more, borrowed from the world (no name or value is copied). Cost: one scan to count, one
    /// allocation of that many pairs, one scan to fill. An allocator that refuses is
    /// [`Stopped::OutOfMemory`] naming `bstd::env pairs_in` and the bytes asked; nothing is
    /// read from the process here, the world's environment was read when it was made.
    #[blaze::nonblocking]
    pub fn pairs_in(&self) -> Result<blaze_own::cap::Vec<(&OsStr, &OsStr)>, Stopped>
    using alloc: blaze_own::Alloc<'_> {
        let mut count = 0usize;
        match &self.vars.0 {
            Source::Process(entries) => {
                for entry in *entries {
                    if let Some((name, _)) = OsStr::from_bytes(entry.to_bytes()).split_once(b'=') {
                        if self.may_read_bytes(name.as_bytes()) {
                            count += 1;
                        }
                    }
                }
            }
            Source::Given(vars) => {
                for (name, _) in vars.iter() {
                    if self.may_read_bytes(name.as_bytes()) {
                        count += 1;
                    }
                }
            }
            Source::Owned(vars) => {
                for (name, _) in vars.iter() {
                    if self.may_read_bytes(name.as_bytes()) {
                        count += 1;
                    }
                }
            }
        }
        let mut pairs = blaze_own::cap::Vec::try_with_capacity(count)
            .map_err(|error| crate::mem::scratch_oom(error, "bstd::env pairs_in"))?;
        match &self.vars.0 {
            Source::Process(entries) => {
                for entry in *entries {
                    if let Some((name, value)) = OsStr::from_bytes(entry.to_bytes()).split_once(b'=') {
                        if self.may_read_bytes(name.as_bytes()) {
                            pairs.push((name, value));
                        }
                    }
                }
            }
            Source::Given(vars) => {
                for (name, value) in vars.iter() {
                    if self.may_read_bytes(name.as_bytes()) {
                        pairs.push((OsStr::from_text(name), OsStr::from_text(value)));
                    }
                }
            }
            Source::Owned(vars) => {
                for (name, value) in vars.iter() {
                    if self.may_read_bytes(name.as_bytes()) {
                        pairs.push((OsStr::from_text(name.as_str()), OsStr::from_text(value.as_str())));
                    }
                }
            }
        }
        Ok(pairs)
    }

    /// The folder for temporary files the environment names (std's `temp_dir`): the value of
    /// `TMPDIR`, which must start at the root. `None` when `TMPDIR` is not set: std then picks
    /// `/tmp` for its caller, and here the caller says what it takes instead, at the call
    /// (`.unwrap_or(..)`), so no folder is chosen silently. A scan of the environment, no
    /// allocation. Refused: [`TempDirError::NotAllowed`] when this `Env` was narrowed away from
    /// `TMPDIR`, [`TempDirError::NotRooted`] (naming the value) when it is set to a relative
    /// path. A temporary folder of a program's own is made beneath a `Dir` it holds
    /// ([`crate::fs::Dir::temp_dir`]), not here.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn temp_dir(&self) -> Result<Option<&RootedPath>, TempDirError<'_>> {
        if !self.may_read_str(TMPDIR) {
            return Err(TempDirError::NotAllowed);
        }
        match self.vars.get_os(TMPDIR.as_bytes()) {
            None => Ok(None),
            Some(value) => match RootedPath::new(blaze_own::HostPath::from_os_str(value)) {
                Ok(rooted) => Ok(Some(rooted)),
                Err(refused) => Err(TempDirError::NotRooted(refused)),
            },
        }
    }

    /// Only the variables of `names` this may read already: never one more.
    #[blaze::nonblocking]
    pub fn only(&self, names: &[VarName]) -> Env {
        // alloc: once per narrowing, the names kept (each a refcount).
        let mut kept = alloc::vec::Vec::new();
        for name in names {
            let keep = match self.plant {
                Plant::EnvOnlyReplaces => true,
                Plant::None | Plant::SubdirKeepsParent | Plant::OpenCreates | Plant::LexicalParent | Plant::WaitIgnoresDeadline | Plant::UntilWidens | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::KvPutUnsynced | Plant::LocalDropsChunk | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::KeyIgnoresLast | Plant::MemoNeverEvicts | Plant::MemoSharesPoints | Plant::NestedUnderGrandparent | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::ParJoinsInRunOrder | Plant::FreezeLeaks | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::ChanPassesCapacity | Plant::PublishOnceOverwrites | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => self.may_read(name),
            };
            if keep {
                kept.push(name.clone());
            }
        }
        let allowed: Arc<[VarName]> = Arc::from(kept);
        // clone: the world's environment, a refcount or a `&'static`.
        Env { vars: self.vars.clone(), allowed: Some(allowed), plant: self.plant }
    }

    /// Each variable this may read that is set, in the world's order.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn each(&self) -> impl Iterator<Item = (&str, &str)> {
        self.vars.each().filter(|(name, _)| self.may_read_str(name))
    }
}

impl fmt::Debug for Env {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.allowed {
            None => f.write_str("Env(all)"),
            Some(allowed) => write!(f, "Env(only {allowed:?})"),
        }
    }
}

/// The host-spelled reads ([`Env::get_os`], [`Env::each_os`], [`Env::pairs_in`]) and
/// [`Env::temp_dir`] on a simulated world's environment: known answers, a narrowing that
/// refuses, and the pairs handed down as a `blaze_own::EnvView` answering as the `Env` does.
#[cfg(test)]
mod tests {
    use std::{borrow::ToOwned, vec::Vec};

    use blaze_own::{EnvView, OsStr};

    use super::{Env, EnvVar, TempDirError, VarName, VarNameWhy};
    use crate::io::{Io, Limits, SimWorld};

    fn env_of(vars: &[(&str, &str)]) -> Env {
        let mut world = SimWorld::new(7, Limits::USUAL);
        world.env = vars.iter().map(|(name, value)| ((*name).to_owned(), (*value).to_owned())).collect();
        match Io::simulated(world).need_env() {
            Ok(env) => env,
            Err(_) => panic!("Io::simulated offers env"),
        }
    }

    fn name(raw: &str) -> VarName {
        match VarName::new(raw) {
            Ok(name) => name,
            Err(_) => panic!("a test's variable name"),
        }
    }

    #[test]
    fn os_reads_answer_as_text_reads_and_refuse_as_they_do() {
        let env = env_of(&[("HOME", "/home/b"), ("LANG", "C")]);
        assert_eq!(env.get_os(&name("HOME")).ok().flatten().map(OsStr::as_bytes), Some(&b"/home/b"[..]));
        assert!(matches!(env.get_os(&name("UNSET")), Ok(None)));
        let narrowed = env.only(&[name("LANG")]);
        assert!(narrowed.get_os(&name("HOME")).is_err(), "a variable narrowed away is refused, not unset");
        let seen: Vec<&[u8]> = narrowed.each_os().map(|(name, _)| name.as_bytes()).collect();
        assert_eq!(seen, [&b"LANG"[..]]);
    }

    #[test]
    fn pairs_hand_down_exactly_what_the_env_allows() {
        let env = env_of(&[("HOME", "/home/b"), ("TOKEN", "secret"), ("LANG", "C")]).only(&[name("HOME"), name("LANG")]);
        let h = blaze_own::testing::heap();
        let result = with alloc = h.alloc() { env.pairs_in() };
        let pairs = match result {
            Ok(pairs) => pairs,
            Err(_) => panic!("the test heap has room for three pairs"),
        };
        let view = EnvView { vars: pairs.as_slice() };
        assert_eq!(view.get_str(OsStr::from_text("HOME")).ok().flatten(), Some("/home/b"));
        assert!(view.get(OsStr::from_text("TOKEN")).is_none(), "a narrowed-away variable is not handed down");
        assert_eq!(pairs.len(), 2);
        with alloc = h.alloc() { pairs.free() }
    }

    #[test]
    fn temp_dir_is_tmpdir_rooted_or_said_why_not() {
        let set = env_of(&[("TMPDIR", "/var/tmp/x")]);
        assert_eq!(set.temp_dir().ok().flatten().map(|it| it.as_bytes()), Some(&b"/var/tmp/x"[..]));
        assert!(matches!(env_of(&[]).temp_dir(), Ok(None)), "unset is said, not replaced by /tmp");
        assert!(matches!(env_of(&[("TMPDIR", "tmp")]).temp_dir(), Err(TempDirError::NotRooted(_))));
        assert!(matches!(set.only(&[name("HOME")]).temp_dir(), Err(TempDirError::NotAllowed)));
    }

    #[test]
    fn env_var_literal_and_parsers_agree() {
        const HOME: EnvVar<'static> = EnvVar::new("HOME");
        const EMPTY: Result<EnvVar<'static>, VarNameWhy> = EnvVar::parse("");
        const EQUALS: Result<EnvVar<'static>, VarNameWhy> = EnvVar::parse("A=B");
        const NUL: Result<EnvVar<'static>, VarNameWhy> = EnvVar::parse("A\0B");
        assert_eq!(HOME.as_str(), "HOME");
        assert_eq!(EnvVar::try_from("HOME"), Ok(HOME));
        assert_eq!(EnvVar::try_from("A=B"), EQUALS);
        assert_eq!("HOME".parse::<VarName>(), Ok(HOME.to_var_name()));
        assert_eq!("A=B".parse::<VarName>().map_err(|err| err.why), Err(VarNameWhy::Equals));
        assert_eq!(EMPTY, Err(VarNameWhy::Empty));
        assert_eq!(EQUALS, Err(VarNameWhy::Equals));
        assert_eq!(NUL, Err(VarNameWhy::Nul));
        let owned: VarName = HOME.into();
        assert_eq!(owned.as_str(), "HOME");
        let env = env_of(&[("HOME", "/home/b")]);
        assert_eq!(env.get(&HOME.to_var_name()).ok().flatten(), Some("/home/b"));
    }
}
