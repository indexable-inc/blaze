//! The rustc, Blaze and Clippy lint registry. It holds the builtin lints in the order rustc
//! registers them, their groups (those `register_builtins` adds, and `future_incompatible` and
//! the edition groups rustc builds from the lints), the renamed, removed and ignored names, the
//! internal `rustc::` lints of `-Z unstable-options`, rustc's check of a lint name, and the lint
//! options of the command line. rustc's `rustc_lint_defs`, with the tables of its lint store
//! and `rustc_session`'s `lint_opts` and `lint_cap`: no queries and no syntax, so base-db holds
//! a crate's [`LintOptions`] and the front end (`hir-lint-levels`) and blaze-diagnostics read
//! one copy of the lints. The suggestion of a similar name for an unknown one is
//! blaze-diagnostics' (`no_lint_suggestion`); [`Checked::NoLint`] says when to look for one.
//!
//! Follows rustc's `compiler/rustc_lint_defs/src/{lib,builtin}.rs` (`declare_lint!`,
//! `FutureIncompatibleInfo`), every `declare_lint!` of `compiler/rustc_lint/src/`,
//! `compiler/rustc_lint/src/lib.rs` (`register_builtins`, `register_internals`),
//! `compiler/rustc_lint/src/context.rs` (`LintStore::register_lints`, `check_lint_name`,
//! `check_tool_name_for_backwards_compat`), `compiler/rustc_session/src/config.rs`
//! (`get_cmd_lint_options`), of rust-lang/rust 16d1ffac17ad8b739e32483ac2e65fe7e1804977 (MIT
//! or Apache-2.0); the pinned nightly is `nightly-2026-10-27`.
//!
//! Every lint knows its [`LintId`], and every name is found by a perfect hash built as blaze
//! is: see `index`. Nothing is built at run time but the groups' lists of lints, once. The
//! tables are hand-ported `const` data (`lints`, `names`) against the pinned nightly's
//! `declare_lint!`s, `register_builtins` and `register_internals`; `tests` holds their counts
//! and hashes to rustc's.

#![no_std]
#![forbid(unsafe_code)]


// The crate's own collections: `LintOptions`'s flags (options.rs), left for phase 2 of the
// bstd wave (amendment 1: the unmanaged containers).
extern crate alloc;
pub mod batteries;
mod clippy;
mod index;
mod lints;
mod names;
mod options;
pub mod ready;
mod rustc;
mod set;

use core::fmt;
use core::ops::Range;

use blaze_own::FixedVec;
use blaze_swiss::sync::Once as OnceLock;

use edition::Edition;

use self::index::{
    ALL, BLAZE_END, BUILTIN_END, CLIPPY_END, Entry, FIRST_GROUP, GROUP_COUNT, INTERNAL_END,
    INTERNAL_GROUP, Joined, KNOWN_TOOLS, LINTS_BY_NAME, NO_GROUP, OTHER_KEYS, REFS, other,
};
pub use self::{
    options::{Args, LintOptions, OptionsError},
    set::LintSet,
};

// Const table indices are zero-extended explicitly; `From` is not const.
const fn index_from_le_bytes<const N: usize>(bytes: [u8; N]) -> usize {
    let mut index = [0; size_of::<usize>()];
    let mut at = 0;
    while at < N {
        index[at] = bytes[at];
        at += 1;
    }
    usize::from_le_bytes(index)
}

// Keep the low bits, matching the table builders' narrowing operation.
const fn low_u16(value: usize) -> u16 {
    let bytes = value.to_le_bytes();
    u16::from_le_bytes([bytes[0], bytes[1]])
}

/// A lint level, in rustc's order: where one is capped, the lower wins.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    Allow,
    Expect,
    Warn,
    ForceWarn,
    Deny,
    Forbid,
}

impl Level {
    /// As an attribute and rustc's notes name it.
    pub fn as_str(self) -> &'static str {
        match self {
            Level::Allow => "allow",
            Level::Expect => "expect",
            Level::Warn => "warn",
            Level::ForceWarn => "force-warn",
            Level::Deny => "deny",
            Level::Forbid => "forbid",
        }
    }

    /// The level an attribute named `name` sets: rustc's `Level::from_symbol`, by one perfect
    /// hash.
    pub fn of_attr(name: &str) -> Option<Level> {
        LEVEL_ATTRS.get(name).map(|at| ATTR_LEVELS[at])
    }

    /// The level `--cap-lints` names: rustc's `Level::from_str`, which has no `expect` nor
    /// `force-warn`.
    pub fn of_cap(name: &str) -> Option<Level> {
        Some(match name {
            "allow" => Level::Allow,
            "warn" => Level::Warn,
            "deny" => Level::Deny,
            "forbid" => Level::Forbid,
            _ => return None,
        })
    }

    /// The flag that sets it. `expect` has none; rustc never asks for it.
    pub fn to_cmd_flag(self) -> &'static str {
        match self {
            Level::Allow => "-A",
            Level::Expect | Level::Warn => "-W",
            Level::ForceWarn => "--force-warn",
            Level::Deny => "-D",
            Level::Forbid => "-F",
        }
    }

    pub fn is_error(self) -> bool {
        matches!(self, Level::Deny | Level::Forbid)
    }
}

/// The attributes that set a level, at the indices of their levels in [`ATTR_LEVELS`].
const LEVEL_ATTR_NAMES: &[&str] = &["allow", "expect", "warn", "deny", "forbid"];
const ATTR_LEVELS: [Level; 5] =
    [Level::Allow, Level::Expect, Level::Warn, Level::Deny, Level::Forbid];

blaze_phf::phf_table!(static LEVEL_ATTRS = LEVEL_ATTR_NAMES;);

/// Why a lint is future-incompatible: rustc's `FutureIncompatibilityReason`, with its issue or
/// the edition guide's page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// An error in a future release, in every edition.
    FutureReleaseError(u32),
    /// A change of meaning in a future release.
    FutureReleaseSemanticsChange(u32),
    /// As `FutureReleaseError`, said in the lint's own words.
    Custom(&'static str, u32),
    /// An error from the edition on.
    EditionError(Edition, &'static str),
    /// A change of meaning from the edition on.
    EditionSemanticsChange(Edition, &'static str),
    EditionAndFutureReleaseError(Edition, &'static str),
    EditionAndFutureReleaseSemanticsChange(Edition, &'static str),
}

impl Reason {
    /// The edition it is tied to, if any: such a lint is of that edition's compatibility group,
    /// any other of `future_incompatible`.
    pub const fn edition(self) -> Option<Edition> {
        match self {
            Reason::EditionError(edition, _)
            | Reason::EditionSemanticsChange(edition, _)
            | Reason::EditionAndFutureReleaseError(edition, _)
            | Reason::EditionAndFutureReleaseSemanticsChange(edition, _) => Some(edition),
            Reason::FutureReleaseError(_)
            | Reason::FutureReleaseSemanticsChange(_)
            | Reason::Custom(..) => None,
        }
    }

    /// Where to read more: rustc's `FutureIncompatibilityReason::reference`, written into the
    /// caller's sink as a diagnostic is built (nothing allocated).
    pub const fn reference(self) -> Reference {
        Reference(self)
    }

    /// What rustc warns of it, in a crate of edition `current`, written into the caller's sink.
    pub const fn explanation(self, current: Edition) -> Explanation {
        Explanation { reason: self, current }
    }
}

/// [`Reason::reference`]: an issue's link, or the edition guide's page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reference(Reason);

impl fmt::Display for Reference {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Reason::FutureReleaseError(issue)
            | Reason::FutureReleaseSemanticsChange(issue)
            | Reason::Custom(_, issue) => {
                write!(f, "issue #{issue} <https://github.com/rust-lang/rust/issues/{issue}>")
            }
            Reason::EditionError(edition, page)
            | Reason::EditionSemanticsChange(edition, page)
            | Reason::EditionAndFutureReleaseError(edition, page)
            | Reason::EditionAndFutureReleaseSemanticsChange(edition, page) => write!(
                f,
                "<https://doc.rust-lang.org/edition-guide/rust-{}/{page}.html>",
                edition.number()
            ),
        }
    }
}

/// [`Reason::explanation`]: what rustc warns of a reason in a crate of edition `current`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Explanation {
    reason: Reason,
    current: Edition,
}

impl fmt::Display for Explanation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            Reason::FutureReleaseError(_) => f.write_str("this was previously accepted by the compiler but is being phased out; it will become a hard error in a future release!"),
            Reason::FutureReleaseSemanticsChange(_) => {
                f.write_str("this will change its meaning in a future release!")
            }
            Reason::EditionError(edition, _) => write!(
                f,
                "this is accepted in the current edition (Rust {}) but is a hard error in Rust {}!",
                self.current.number(),
                edition.number()
            ),
            Reason::EditionSemanticsChange(edition, _) => {
                write!(f, "this changes meaning in Rust {}", edition.number())
            }
            Reason::EditionAndFutureReleaseError(edition, _) => write!(
                f,
                "this was previously accepted by the compiler but is being phased out; it will become a hard error in Rust {} and in a future release in all editions!",
                edition.number()
            ),
            Reason::EditionAndFutureReleaseSemanticsChange(edition, _) => write!(
                f,
                "this changes meaning in Rust {} and in a future release in all editions!",
                edition.number()
            ),
            Reason::Custom(text, _) => f.write_str(text),
        }
    }
}

/// rustc's `FutureIncompatibleInfo`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FutureIncompatible {
    pub reason: Reason,
    /// Whether rustc warns of the reason; off for a lint whose message says it already.
    pub explain_reason: bool,
    /// Whether it shows in cargo's future-incompatibility report of dependencies.
    pub report_in_deps: bool,
}

/// The feature a lint is unknown without.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Feature {
    pub name: &'static str,
    /// Its tracking issue, as `rustc_feature` has it.
    pub issue: Option<u32>,
}

/// A lint: rustc's `Lint`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lint {
    /// Lowercase, as attributes name it; a tool's with its tool: `rustc::bad_opt_access`.
    pub name: &'static str,
    pub default_level: Level,
    pub desc: &'static str,
    /// From this edition on, this level is its default.
    pub edition_level: Option<(Edition, Level)>,
    /// Whether it is given in the expansion of another crate's macro.
    pub report_in_external_macro: bool,
    pub future_incompatible: Option<FutureIncompatible>,
    pub feature_gate: Option<Feature>,
    /// Whether only the crate's own attributes set its level.
    pub crate_level_only: bool,
    /// Whether rustc runs it when it is allowed.
    pub eval_always: bool,
    /// Whether `-D warnings` leaves it a warning.
    pub ignore_deny_warnings: bool,
    /// Whether a tool other than the compile gives it (rustc's, for clippy's lints): blaze-lints'
    /// under `blaze check`, which also says which of its `#[expect]`s are unfulfilled.
    pub is_externally_loaded: bool,
    /// Its index in the tables, set as they are numbered (`index::ALL`).
    id: LintId,
}

impl Lint {
    /// Its id: one load, no lookup.
    #[inline]
    pub const fn id(&self) -> LintId {
        self.id
    }

    /// Its default level in a crate of edition `edition`: rustc's `Lint::default_level`.
    pub fn default_level(&self, edition: Edition) -> Level {
        match self.edition_level {
            Some((since, level)) if since <= edition => level,
            Some(_) | None => self.default_level,
        }
    }

    const fn new(name: &'static str, default_level: Level, desc: &'static str) -> Lint {
        Lint {
            name,
            default_level,
            desc,
            edition_level: None,
            report_in_external_macro: false,
            future_incompatible: None,
            feature_gate: None,
            crate_level_only: false,
            eval_always: false,
            ignore_deny_warnings: false,
            is_externally_loaded: false,
            id: LintId::UNNUMBERED,
        }
    }

    const fn external(mut self) -> Lint {
        self.report_in_external_macro = true;
        self
    }

    const fn crate_level(mut self) -> Lint {
        self.crate_level_only = true;
        self
    }

    const fn eval_always(mut self) -> Lint {
        self.eval_always = true;
        self
    }

    const fn ignore_deny_warnings(mut self) -> Lint {
        self.ignore_deny_warnings = true;
        self
    }

    const fn externally_loaded(mut self) -> Lint {
        self.is_externally_loaded = true;
        self
    }

    const fn edition(mut self, edition: Edition, level: Level) -> Lint {
        self.edition_level = Some((edition, level));
        self
    }

    const fn gate(mut self, name: &'static str, issue: Option<u32>) -> Lint {
        self.feature_gate = Some(Feature { name, issue });
        self
    }

    const fn fcw(mut self, reason: Reason) -> Lint {
        self.future_incompatible =
            Some(FutureIncompatible { reason, explain_reason: true, report_in_deps: false });
        self
    }

    /// `fcw` with `report_in_deps: true`.
    const fn fcw_deps(mut self, reason: Reason) -> Lint {
        self.future_incompatible =
            Some(FutureIncompatible { reason, explain_reason: true, report_in_deps: true });
        self
    }

    const fn unexplained(mut self) -> Lint {
        if let Some(it) = &mut self.future_incompatible {
            it.explain_reason = false;
        }
        self
    }
}

/// A lint group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub name: &'static str,
    /// In rustc's order: the order of `add_lint_group!`, or of registration. A range of the one
    /// table of every group's lints ([`members`]); an alias shares its group's.
    pub lints: &'static [&'static Lint],
    /// For an alias rustc keeps without saying so (`bad_style`): the group it stands for.
    pub alias_of: Option<&'static str>,
    /// [`Group::lints`] as a set.
    members: LintSet,
}

impl Group {
    fn new(name: &'static str, lints: &'static [&'static Lint], alias_of: Option<&'static str>) -> Group {
        // alloc: none, a `LintSet` is inline
        let members = lints.iter().map(|it| it.id).collect();
        Group { name, lints, alias_of, members }
    }

    /// Whether the lint `id` is of it: one bit test.
    #[inline]
    pub fn has(&self, id: LintId) -> bool {
        self.members.contains(id)
    }

    /// Its lints as a set.
    pub fn members(&self) -> &LintSet {
        &self.members
    }
}

/// What a name stands for in rustc's lint store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Named {
    Lint(&'static Lint),
    Group(&'static Group),
    /// Renamed: the new name.
    Renamed(&'static str),
    /// Removed: why.
    Removed(&'static str),
    /// A rustdoc lint of old, which rustc takes and does nothing with.
    Ignored,
    Unknown,
}

/// The tools every crate has registered for lints and attributes (rustc_resolve's
/// `PREDEFINED_TOOLS`); `rustc` and `rustdoc` are tools of lints too, though not of attributes.
pub const PREDEFINED_TOOLS: &[&str] = &["clippy", "rustfmt", "diagnostic", "miri", "rust_analyzer"];

/// rustc's builtin lints, in the order it registers them.
pub fn lints() -> &'static [Lint] {
    &ALL[..BUILTIN_END]
}

/// The internal lints rustc registers under `-Z unstable-options`: `rustc::`.
pub fn internal_lints() -> &'static [Lint] {
    &ALL[CLIPPY_END..INTERNAL_END]
}

/// The tool of blaze's own lints, which every crate has, as rustc has `rustc` and `rustdoc`.
pub const BLAZE_TOOL: &str = "blaze";

/// blaze's own lints, `blaze::`, registered in every crate after rustc's builtin ones.
pub fn blaze_lints() -> &'static [Lint] {
    &ALL[BUILTIN_END..BLAZE_END]
}

/// Clippy's canonical lints, sorted by name.
pub fn clippy_lints() -> &'static [Lint] {
    &ALL[BLAZE_END..CLIPPY_END]
}

/// A lint as a `u16`: its index in the builtin, Blaze, Clippy, internal and unregistered lints.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LintId(u16);

const _: () = assert!(size_of::<LintId>() == 2);

impl LintId {
    /// The id of a lint before the tables are numbered; no lint of them keeps it.
    const UNNUMBERED: LintId = LintId(u16::MAX);

    pub const WARNINGS: LintId = LintId::named("warnings");
    pub const UNFULFILLED_LINT_EXPECTATIONS: LintId =
        LintId::named("unfulfilled_lint_expectations");
    pub const RENAMED_AND_REMOVED_LINTS: LintId = LintId::named("renamed_and_removed_lints");
    pub const UNKNOWN_LINTS: LintId = LintId::named("unknown_lints");
    pub const UNUSED_ATTRIBUTES: LintId = LintId::named("unused_attributes");
    pub const FORBIDDEN_LINT_GROUPS: LintId = LintId::named("forbidden_lint_groups");
    pub const DEAD_CODE: LintId = LintId::named("dead_code");
    pub const SINGLE_USE_LIFETIMES: LintId = LintId::named("single_use_lifetimes");
    pub const MISSING_DOCS: LintId = LintId::named("missing_docs");
    pub const LONG_RUNNING_CONST_EVAL: LintId = LintId::named("long_running_const_eval");

    /// Resolve a registry constant. Use [`crate::lint`] for names from source or command lines.
    ///
    /// # Panics
    /// An unknown constant is a registry error. Declare these IDs in const contexts
    /// so a typo fails during compilation.
    pub const fn named(name: &str) -> LintId {
        match index::scan(name, CLIPPY_END) {
            Some(at) => LintId(low_u16(at)),
            None => panic!("a named `LintId` names no registered lint"),
        }
    }

    /// The id of `lint`: [`Lint::id`].
    #[inline]
    pub const fn of(lint: &Lint) -> LintId {
        lint.id
    }

    /// The lint of this id: one load.
    #[inline]
    pub fn lint(self) -> &'static Lint {
        &ALL[usize::from(self.0)]
    }

    /// Its index in the tables: `0..` the number of lints.
    #[inline]
    pub const fn index(self) -> usize {
        index_from_le_bytes(self.0.to_le_bytes())
    }

    /// `&'static [&'static Lint]` of it alone.
    fn alone(self) -> &'static [&'static Lint] {
        core::slice::from_ref(&REFS[usize::from(self.0)])
    }
}

/// Every named [`LintId`] is evaluated, and so checked against the table, as this crate
/// compiles.
const _: [LintId; 10] = [
    LintId::WARNINGS,
    LintId::UNFULFILLED_LINT_EXPECTATIONS,
    LintId::RENAMED_AND_REMOVED_LINTS,
    LintId::UNKNOWN_LINTS,
    LintId::UNUSED_ATTRIBUTES,
    LintId::FORBIDDEN_LINT_GROUPS,
    LintId::DEAD_CODE,
    LintId::SINGLE_USE_LIFETIMES,
    LintId::MISSING_DOCS,
    LintId::LONG_RUNNING_CONST_EVAL,
];

/// The registered builtin, Blaze or Clippy lint named `name`, by one perfect hash.
pub fn lint(name: &str) -> Option<&'static Lint> {
    let at = LINTS_BY_NAME.get(name)?;
    (at < CLIPPY_END).then(|| &ALL[at])
}

/// The lints rustc declares and does not register; their names are unknown to attributes.
pub fn unregistered() -> &'static [Lint] {
    &ALL[INTERNAL_END..]
}

/// Every lint by [`LintId`]: builtin, Blaze, Clippy, internal and unregistered.
pub fn all() -> &'static [Lint] {
    &ALL
}

/// The lint a diagnostic named `name` is of: a builtin one, an internal one, or one rustc
/// emits without registering it (`private_macro_use`).
pub fn declared(name: &str) -> Option<&'static Lint> {
    LINTS_BY_NAME.get(name).map(|at| &ALL[at])
}

/// The registered lint group named `name`, aliases included.
pub fn group(name: &str) -> Option<&'static Group> {
    if let Some(Entry::Group(at)) = other(name.as_bytes()) {
        Some(&groups()[usize::from(at)])
    } else {
        None
    }
}

/// rustc's lint groups, in the order it adds them: those it makes of the future-incompatible
/// lints as it registers them, those of `register_builtins`, then the alias `bad_style`;
/// Blaze and Clippy groups follow.
pub fn groups() -> &'static [Group] {
    &built_groups().all
}

/// The internal group, `rustc::internal`.
pub fn internal_group() -> &'static Group {
    &built_groups().internal
}

/// What `name` stands for among rustc's builtin lints and groups.
pub fn named(name: &str) -> Named {
    if let Some(lint) = lint(name) {
        return Named::Lint(lint);
    }
    match other(name.as_bytes()) {
        Some(Entry::Group(at)) => Named::Group(&groups()[usize::from(at)]),
        Some(Entry::Renamed(new)) => Named::Renamed(new),
        Some(Entry::Removed(reason)) => Named::Removed(reason),
        Some(Entry::Ignored) => Named::Ignored,
        Some(Entry::InternalGroup) | None => Named::Unknown,
    }
}

/// The renamed lints: the old name and the new.
pub fn renamed() -> &'static [(&'static str, &'static str)] {
    names::RENAMED
}

/// The removed lints and why.
pub fn removed() -> &'static [(&'static str, &'static str)] {
    names::REMOVED
}

/// The lint `name` is renamed to, following each renaming.
pub fn renamed_to(name: &str) -> Option<&'static str> {
    if let Some(Entry::Renamed(new)) = other(name.as_bytes()) {
        Some(new)
    } else {
        None
    }
}

/// Capacity for future-incompatible group members, the explicitly registered groups,
/// and the internal lints. An alias shares its group's range.
const MEMBER_ROOM: usize = BUILTIN_END
    + members_named(names::GROUPS)
    + members_named(names::BLAZE_GROUPS)
    + clippy::MEMBER_COUNT
    + (INTERNAL_END - CLIPPY_END);

/// How many members `groups` name, all told.
const fn members_named(groups: &[(&str, &[&str])]) -> usize {
    let mut count = 0;
    let mut at = 0;
    while at < groups.len() {
        count += groups[at].1.len();
        at += 1;
    }
    count
}

/// Every group's lints end to end, in the order of [`groups`] and then the internal group's,
/// with each group's name, range and alias: made once, the one setup this crate does at run time.
struct Members {
    lints: FixedVec<&'static Lint, MEMBER_ROOM>,
    /// Each of [`groups`], at the indices the perfect hash of names gives them
    /// (`index::OTHER_KEYS`): its name, its range of `lints` and what it is an alias of.
    heads: FixedVec<(&'static str, Range<usize>, Option<&'static str>), GROUP_COUNT>,
    /// The internal group's range of `lints`.
    internal: Range<usize>,
}

/// The groups, made from [`members`]'s ranges.
struct Groups {
    all: FixedVec<Group, GROUP_COUNT>,
    internal: Group,
}

fn members() -> &'static Members {
    static MEMBERS: OnceLock<Members> = OnceLock::new();
    MEMBERS.get_or_init(build_members)
}

fn built_groups() -> &'static Groups {
    static GROUPS: OnceLock<Groups> = OnceLock::new();
    GROUPS.get_or_init(|| {
        let members = members();
        let mut all = FixedVec::new();
        for (name, range, alias_of) in members.heads.iter() {
            let group = Group::new(*name, &members.lints[range.clone()], *alias_of);
            if all.push(group).is_err() {
                panic!("more groups than GROUP_COUNT");
            }
        }
        let internal = Group::new(INTERNAL_GROUP, &members.lints[members.internal.clone()], None);
        Groups { all, internal }
    })
}

/// `lint` added to the end of `lints`; [`MEMBER_ROOM`] counts every one, so a full table is a
/// bug of that count.
fn put(lints: &mut FixedVec<&'static Lint, MEMBER_ROOM>, lint: &'static Lint) {
    if lints.push(lint).is_err() {
        panic!("the groups' lints are more than MEMBER_ROOM");
    }
}

fn put_head(
    heads: &mut FixedVec<(&'static str, Range<usize>, Option<&'static str>), GROUP_COUNT>,
    head: (&'static str, Range<usize>, Option<&'static str>),
) {
    if heads.push(head).is_err() {
        panic!("more groups than GROUP_COUNT");
    }
}

/// The groups' lints and ranges, at the indices the perfect hash of names gives them
/// (`index::OTHER_KEYS`).
fn build_members() -> Members {
    let builtin = lints();
    let mut lints = FixedVec::new();
    let mut heads = FixedVec::new();
    for (name, kind) in index::fcw_groups() {
        let start = lints.len();
        for lint in builtin.iter().filter(|it| index::fcw_group(it) == Some(kind)) {
            put(&mut lints, lint);
        }
        put_head(&mut heads, (name, start..lints.len(), None));
    }
    for &(name, named) in names::GROUPS {
        let start = lints.len();
        for member in named {
            match LINTS_BY_NAME.get(member) {
                Some(at) if at < BUILTIN_END => put(&mut lints, &ALL[at]),
                Some(_) | None => panic!("group `{name}` names no lint `{member}`"),
            }
        }
        put_head(&mut heads, (name, start..lints.len(), None));
    }
    for &(alias, of) in names::ALIASES {
        let range = match other(of.as_bytes()) {
            Some(Entry::Group(at)) if usize::from(at) < heads.len() => heads[usize::from(at)].1.clone(),
            Some(
                Entry::Group(_)
                | Entry::InternalGroup
                | Entry::Ignored
                | Entry::Renamed(_)
                | Entry::Removed(_),
            )
            | None => panic!("alias `{alias}` of no group `{of}`"),
        };
        put_head(&mut heads, (alias, range, Some(of)));
    }
    for &(name, named) in names::BLAZE_GROUPS {
        let start = lints.len();
        for member in named {
            match LINTS_BY_NAME.get(member) {
                Some(at) if (BUILTIN_END..BLAZE_END).contains(&at) => put(&mut lints, &ALL[at]),
                Some(_) | None => panic!("group `{name}` names no lint of blaze's `{member}`"),
            }
        }
        put_head(&mut heads, (name, start..lints.len(), None));
    }
    for &(name, category) in names::CLIPPY_GROUPS {
        let start = lints.len();
        for (index, lint) in clippy_lints().iter().enumerate() {
            if clippy::is_member(index, category) {
                put(&mut lints, lint);
            }
        }
        put_head(&mut heads, (name, start..lints.len(), None));
    }
    for (at, (name, _, _)) in heads.iter().enumerate() {
        assert_eq!(OTHER_KEYS[at], *name, "the groups are where the perfect hash has them");
    }
    let start = lints.len();
    for name in names::INTERNAL_GROUP {
        match LINTS_BY_NAME.get(name) {
            Some(at) if (CLIPPY_END..INTERNAL_END).contains(&at) => put(&mut lints, &ALL[at]),
            Some(_) | None => panic!("no internal lint `{name}`"),
        }
    }
    let internal = start..lints.len();
    Members { lints, heads, internal }
}

/// The group rustc puts the lints of an edition in: `Edition::lint_name`.
pub const fn edition_group(edition: Edition) -> &'static str {
    match edition {
        Edition::Edition2015 => "rust_2015_compatibility",
        Edition::Edition2018 => "rust_2018_compatibility",
        Edition::Edition2021 => "rust_2021_compatibility",
        Edition::Edition2024 => "rust_2024_compatibility",
    }
}

/// A name of the store that is renamed, removed or ignored: what rustc's `by_name` has of it
/// that is neither a lint nor a group.
fn renaming(name: &[u8]) -> Option<Entry> {
    other(name).filter(|it| matches!(it, Entry::Renamed(_) | Entry::Removed(_) | Entry::Ignored))
}

/// What rustc's `check_lint_name` finds of a name: `CheckLintNameResult`. The lists are the
/// tables' own, with nothing allocated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Checked<'n> {
    /// The lints it stands for: one, a group's, or none for an ignored name.
    Ok(&'static [&'static Lint]),
    /// Unknown. rustc suggests a similar name when `suggest`: of `tool::name` when a tool was
    /// written, else of `name` among clippy's (blaze-diagnostics' `no_lint_suggestion`).
    NoLint {
        suggest: bool,
    },
    /// Of a tool rustc does not know.
    NoTool,
    Renamed(&'static str),
    Removed(&'static str),
    /// Of a tool, with the name to use instead when this one is deprecated.
    Tool(&'static [&'static Lint], Option<ToolName<'n>>),
    /// Of a tool that is not loaded: rustc says nothing of it.
    MissingTool,
}

/// A lint's name with its tool, as a warning suggests it be written (`clippy::name`): the
/// tool's and the written name's words, joined only when shown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ToolName<'n> {
    pub tool: &'static str,
    pub name: &'n str,
}

impl fmt::Display for ToolName<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.tool)?;
        f.write_str("::")?;
        f.write_str(self.name)
    }
}

/// rustc's lint store as one crate is checked with it: the builtin lints, the internal ones
/// under `-Z unstable-options`, and the tools of `#![register_tool]` and
/// `#![register_lint_tool]` (those of [`PREDEFINED_TOOLS`] always), lent by the caller.
#[derive(Clone, Copy, Debug, Default)]
pub struct Store<'t> {
    pub internal: bool,
    pub registered_tools: &'t [&'t str],
}

impl Store<'_> {
    /// The lints registered, in rustc's order.
    pub fn lints(&self) -> impl Iterator<Item = &'static Lint> {
        let end = if self.internal { INTERNAL_END } else { CLIPPY_END };
        ALL[..end].iter()
    }

    /// The groups, in rustc's order, aliases included.
    pub fn groups(&self) -> impl Iterator<Item = &'static Group> {
        let internal = self.internal.then(internal_group);
        groups().iter().chain(internal)
    }

    /// Whether some lint registered is `tool`'s.
    fn has_lints_of(&self, tool: &str) -> bool {
        index::has_lints_of(tool, self.internal)
    }

    /// The lint registered of the name `name`: one perfect hash.
    fn by_name(&self, name: &[u8]) -> Option<&'static Lint> {
        let at = LINTS_BY_NAME.index(name)?;
        (at < CLIPPY_END || (self.internal && at < INTERNAL_END)).then(|| &ALL[at])
    }

    fn group(&self, name: &[u8]) -> Option<&'static Group> {
        match other(name)? {
            Entry::Group(at) => Some(&groups()[usize::from(at)]),
            Entry::InternalGroup if self.internal => Some(internal_group()),
            Entry::InternalGroup | Entry::Ignored | Entry::Renamed(_) | Entry::Removed(_) => None,
        }
    }

    /// Whether `name` is a group's, or `warnings`: rustc's `is_lint_group`.
    pub fn is_lint_group(&self, name: &str) -> bool {
        name == "warnings" || self.group(name.as_bytes()).is_some()
    }

    /// The lints `name` stands for: rustc's `find_lints`.
    pub fn find_lints(&self, name: &str) -> Option<&'static [&'static Lint]> {
        if let Some(lint) = self.by_name(name.as_bytes()) {
            return Some(lint.id.alone());
        }
        match other(name.as_bytes())? {
            Entry::Renamed(new) => Some(self.by_name(new.as_bytes())?.id.alone()),
            Entry::Removed(_) => None,
            Entry::Ignored => Some(&[][..]),
            Entry::Group(at) => Some(groups()[usize::from(at)].lints),
            Entry::InternalGroup => self.internal.then(|| &internal_group().lints[..]),
        }
    }

    /// The lints a lint attribute's or a lint flag's name `name`, of `tool` when one is
    /// written, sets the level of: those [`Store::check`] gives it, the new name's for a
    /// renamed one, none for an unknown one. Two perfect hashes at most, and nothing allocated
    /// or suggested; a tool this store does not know of is not told apart from one it does,
    /// as no lint of the tables is an unknown tool's.
    pub fn lints_named(&self, tool: Option<&str>, name: &str) -> &'static [&'static Lint] {
        let joined = tool.map(|tool| Joined::new(tool, name));
        let complete = match &joined {
            Some(joined) => joined.bytes(),
            None => name.as_bytes(),
        };
        if let Some(lint) = self.by_name(complete) {
            return lint.id.alone();
        }
        match other(complete) {
            Some(Entry::Renamed(new)) => self.find_lints(new).unwrap_or(&[]),
            Some(Entry::Group(at)) => &groups()[usize::from(at)].lints[..],
            Some(Entry::InternalGroup) if self.internal => &internal_group().lints[..],
            Some(Entry::InternalGroup | Entry::Ignored | Entry::Removed(_)) => &[],
            None if tool.is_some() => &[],
            None => {
                let clippy = Joined::new("clippy", name);
                match self.by_name(clippy.bytes()) {
                    Some(lint) => lint.id.alone(),
                    None => self.group(clippy.bytes()).map_or(&[][..], |it| &it.lints[..]),
                }
            }
        }
    }

    /// rustc's `check_lint_name` of `name`, written with `tool::` before it when `tool` is
    /// given. Nothing is allocated unless the name is deprecated.
    pub fn check<'n>(&self, name: &'n str, tool: Option<&str>) -> Checked<'n> {
        if let Some(tool) = tool {
            if KNOWN_TOOLS.get(tool).is_none() && !self.registered_tools.contains(&tool) {
                return Checked::NoTool;
            }
        }
        let joined = tool.map(|tool| Joined::new(tool, name));
        let complete = match &joined {
            Some(joined) => joined.bytes(),
            None => name.as_bytes(),
        };
        let lints = if let Some(lint) = self.by_name(complete) {
            lint.id.alone()
        } else {
            match other(complete) {
                Some(Entry::Renamed(new)) => return Checked::Renamed(new),
                Some(Entry::Removed(reason)) => return Checked::Removed(reason),
                Some(Entry::Ignored) => return Checked::Ok(&[]),
                Some(Entry::Group(at)) => groups()[usize::from(at)].lints,
                Some(Entry::InternalGroup) if self.internal => internal_group().lints,
                Some(Entry::InternalGroup) | None => {
                    return match tool {
                        Some(tool) if self.has_lints_of(tool) => Checked::NoLint { suggest: true },
                        Some(_) => Checked::MissingTool,
                        None => self.backwards_compat(name, "clippy"),
                    };
                }
            }
        };
        match tool {
            Some(_) => Checked::Tool(lints, None),
            None => Checked::Ok(lints),
        }
    }

    /// rustc's `check_tool_name_for_backwards_compat`: a name of clippy's written without
    /// `clippy::`.
    fn backwards_compat<'n>(&self, name: &'n str, tool: &'static str) -> Checked<'n> {
        let joined = Joined::new(tool, name);
        let complete = joined.bytes();
        // The name a warning suggests, for a clippy lint written without `clippy::`.
        let suggested = ToolName { tool, name };
        if let Some(lint) = self.by_name(complete) {
            return Checked::Tool(lint.id.alone(), Some(suggested));
        }
        if renaming(complete).is_some() {
            return Checked::NoLint { suggest: false };
        }
        match self.group(complete) {
            Some(group) => Checked::Tool(group.lints, Some(suggested)),
            None => Checked::NoLint { suggest: true },
        }
    }

    /// The first group containing the lint, with aliases left out.
    pub fn group_of(&self, lint: &'static Lint) -> Option<&'static str> {
        let at = lint.id().index();
        if (BLAZE_END..CLIPPY_END).contains(&at) {
            return clippy::first_group(at - BLAZE_END);
        }
        match FIRST_GROUP.get(at) {
            Some(&first) => (first != NO_GROUP).then(|| OTHER_KEYS[usize::from(first)]),
            None => (self.internal && internal_group().has(lint.id)).then_some(INTERNAL_GROUP),
        }
    }
}

#[cfg(test)]
mod tests;
