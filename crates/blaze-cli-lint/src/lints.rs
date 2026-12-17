//! Lints in `blaze check` (docs/plan/design/lints-stage.md; key.rs `Kind::Lint`). A file's lint
//! units are blaze-lint's ([`blaze_lint::Units`]): unit 0 the file, its top-level items left out
//! as holes; unit `i + 1` the outline's entry `i`, its children left out. Each is a `Lint` part
//! of its file's `FileItems` record ([`parts_in`]), named by its file and its entry's chain
//! ([`unit_name`]) and located by what the unit IS ([`UnitKey`], [`Structural`]): its OWN text
//! (blaze-lint `Units::own`: its bytes with each child one `HOLE_MARK`, never a child's offset
//! or length), the scope its parent's text gives it and any file facts the unit reads;
//! its kind's tool holds the rule set's id (home.rs `tools`). So its key is computed before the
//! work from exactly what its pass reads, and the task reads nothing: an edit inside one item
//! relints that item and units depending on changed file facts. With `unused-import` enabled,
//! top-level imports depend on the entire file because siblings may reference their names.
//!
//! A unit is NOT a task (rule 77, sparse rows): the file is ([`file_lints_name`], [`file_part`],
//! one row a file), its record listing every unit's name and key and the findings of the units
//! that have any (engine_lints.rs `file_record`). A unit listed with its key and no findings is
//! clean and valid by its key: no row of its own, nothing entered for it on a replay; an
//! entered file relints only the units whose key its last record does not list.
//!
//! A unit's record ([`lint_batch`], [`record`]): one drive finding a lint finding, numbered [`LINT_BASE`]
//! plus its rule's id, its range a range of the unit's OWN text (rule 71: no child's length is
//! in it, so a child that grows moves no stored place; the printer gives each child before it
//! its length again from today's outline, [`own_to_item`]), its message the engine's words
//! ([`blaze_lint::show_message`]); its payload the engine's findings with their fixes, for
//! `--fix` ([`payload`]), their ranges own ranges too. No level is stored (rule 81): print.rs
//! gives each the level the step's [`blaze_lint::Levels`] say, at print time.
//!
//! The Lints stage reads of a file only what its asked units need ([`lint_units_in`]): each asked
//! unit's own text, and its ancestors' own texts walked with no rule for the scope each gives its
//! child; `OwnHeads` and `variant-count`'s whole-file lexes only when a rule of the set reads
//! them. What it did is counted ([`LintCounts`]) and printed in the profile.
//!
//! Which rules run is what the root `Cargo.toml` names under `[workspace.metadata.blaze]`
//! ([`lints_of`]): the step (`lints = "rust" | "suggest" | "edition" | "strict"`; none named is
//! [`Step::Rust`]) and the rules it adds by name (`lints-add = ["ambient-heap", ..]`, rules no
//! step runs). An empty rule set lists no `Lint` part and runs no task.

use blaze_drive::{Kind, Locate, Name, Part, Why};
use blaze_ids::{ContentId, Hasher};
use blaze_lint::{Findings, Geometry, Level, OwnHeads, OwnUnit, RootMarks, Rule, RuleSet, Scope, Span, Step, TestBits, UnitPlan, Units, Variants, VariantsView, is_fmt_impl_path, statics_of_path};
use blaze_own::{Alloc, Vec};
use blaze_tool_rt::guarded::{Scratch, dedup_sorted};
use core::alloc::Allocator;

/// The first finding number of a lint: a finding numbered `LINT_BASE + rule.id()` is the lint
/// `rule`'s. Far from every other number the cli and the drive use (1..=0x40, 0xC0F6..).
pub const LINT_BASE: u16 = 0x4C00;

const UNIT_NAME_DOMAIN: &str = "blaze-cli lint unit name 1";
/// 5: `Scope::key` is 32 bytes (`ScopeKey`), including `battery_bound` for item-grain
/// `prefer-bstd-battery` scoping; 4: the marks' key is blaze-lint's `MarksKey` bytes (every lint
/// level, `allow` and `warn` too, and a module declared in test code), where 3 hashed a `u128` of
/// the denied rules and flags; 3: `variant-count`'s read is in a unit's source only when the rule
/// runs ([`parts_in`]: the outline is handed the rule set); 2 held it whatever the rules; 2: a
/// unit's source is its own text ([`Structural`]); 1 hashed its children's offsets.
const UNIT_SOURCE_DOMAIN: &str = "blaze-cli lint unit source 5";
/// The name of a file's ONE `Lint` task ([`file_lints_name`]).
const FILE_LINTS_NAME_DOMAIN: &str = "blaze-cli lint file name 1";
/// The source of a file's `Lint` part ([`file_part`]): its units' names and keys.
const FILE_LINTS_SOURCE_DOMAIN: &str = "blaze-cli lint file source 1";
/// 2: a record's ranges are ranges of the unit's own text; in 1 they held its children's lengths.
const UNIT_OUT_DOMAIN: &str = "blaze-cli lint unit out 2";

/// The finding number of lint `rule`: the one derivation, for a typed rule's findings that the
/// body check files (body_types.rs, `args-inline`) as for the token pass's.
pub const fn number_of(rule: Rule) -> u16 {
    LINT_BASE + rule.id()
}

/// The lint rule a finding number is, if it is one.
pub fn rule_of(number: u16) -> Option<Rule> {
    let id = number.checked_sub(LINT_BASE)?;
    Rule::ALL.into_iter().find(|rule| rule.id() == id)
}

/// Whether finding number `number` is a lint's.
pub fn is_lint(number: u16) -> bool {
    rule_of(number).is_some()
}

/// Effective token-lint rule set for `path`, combining workspace `base`, file/crate `marks`,
/// and the mandatory deny-by-default complexity & bump-arena leak rules on core compiler crates.
pub fn effective_rules(marks: RootMarks, base: RuleSet, path: &str) -> RuleSet {
    let marked = marks.rules(base);
    if blaze_lint::is_core_compiler_crate_path(path) {
        marked.with_complexity_deny()
    } else {
        marked
    }
}

/// The level a lint finding numbered `number` prints at under `step`, in a file whose crate root
/// and own top say `marks` (rule 81: decided now, from the configuration and the crate's own
/// words, never stored): the step's level, an error where the crate denies the rule's lint
/// (blaze-lint `RootMarks::levels`).
pub fn level_in(step: Step, marks: RootMarks, number: u16) -> Level {
    match rule_of(number) {
        // A recorded edition finding proves that the gate was active when checked.
        Some(rule) if rule.is_blaze_edition_gate() => Level::Error,
        Some(rule) => marks.levels(step.levels()).of(rule),
        None => Level::Off,
    }
}

/// Where a file is linted: as its crate's root (its own top is all its marks), or as a module
/// file under what the file declaring it gives it (blaze-lint `CrateMarks`: the crate root's
/// lint levels and crate-wide marks, joined down the declaring modules, and whether a parent
/// declared it in test code). The one value a driver must hand each file's outline and lint
/// task for a crate root's `#![deny(blaze::..)]` to reach the crate's other files, and what
/// their keys then hold ([`marks_in`]; the unit key has [`RootMarks::key`] of the result).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileIn {
    /// The file is a crate target's root (`src/lib.rs`, a binary's, `tests/it.rs`).
    CrateRoot,
    /// A module file: what its declaring file's marks give it (`RootMarks::inherited`).
    Module(blaze_lint::CrateMarks),
}

/// The marks a file lints under, `file_in` as [`FileIn`] says and its own `text`'s top.
pub fn marks_in(file_in: FileIn, text: &str) -> RootMarks {
    match file_in {
        FileIn::CrateRoot => RootMarks::read(text),
        FileIn::Module(given) => given.under(RootMarks::read(text)),
    }
}

/// Marks available to a file task, including its package's edition.
pub fn marks_for_file(blaze_edition: bool, text: &str) -> RootMarks {
    let marks = marks_in(FileIn::CrateRoot, text);
    marks.with_blaze_edition(marks.blaze_edition || blaze_edition)
}

/// The marks a file lints under: its crate root's inner attributes (`#![blaze::sans_io]`,
/// `#![blaze::driver]`, the lint levels `#![allow|warn|deny|forbid(blaze::..)]`) joined with
/// its own top's (a module file may be a core in a crate that is not; its own level overrides
/// the root's but a `forbid`). For the crate root itself both texts are the same file.
pub fn marks_of(crate_root_text: &str, text: &str) -> RootMarks {
    if core::ptr::eq(crate_root_text, text) {
        return marks_in(FileIn::CrateRoot, text);
    }
    marks_in(FileIn::Module(RootMarks::read(crate_root_text).inherited()), text)
}

/// Why the root manifest's lints could not be read: each names the key (rule 19).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError<S> {
    /// The root `Cargo.toml` is not TOML: the layout's finding names where.
    Manifest,
    /// `lints` is not a string; at its line and column.
    NotAString { line: usize, column: usize },
    /// `lints` names no step; at its line and column.
    NoSuchStep { line: usize, column: usize },
    /// `lints-add` is not an array; at its line and column.
    AddNotAnArray { line: usize, column: usize },
    /// An entry of `lints-add` is not a string; at its line and column.
    AddNotAString { line: usize, column: usize },
    /// An entry of `lints-add` names no rule: the word, at its line and column.
    NoSuchRule { line: usize, column: usize, word: S },
    /// An entry of `lints-add` names a typed rule (`args-inline`), which the step turns on, never
    /// a name (blaze-lint `Rule::typed`); at its line and column.
    TypedRule { line: usize, column: usize, rule: Rule },
}

impl<S: core::fmt::Display> core::fmt::Display for StepError<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            StepError::Manifest => f.write_str("the root `Cargo.toml` is not TOML, so its `[workspace.metadata.blaze] lints` could not be read"),
            StepError::NotAString { line, column } => {
                write!(f, "Cargo.toml:{line}:{column}: `[workspace.metadata.blaze] lints` is not a string: name one of `rust`, `suggest`, `edition`, `strict`")
            }
            StepError::NoSuchStep { line, column } => {
                write!(f, "Cargo.toml:{line}:{column}: `[workspace.metadata.blaze] lints` names no step: name one of `rust`, `suggest`, `edition`, `strict`")
            }
            StepError::AddNotAnArray { line, column } => {
                write!(f, "Cargo.toml:{line}:{column}: `[workspace.metadata.blaze] lints-add` is not an array: write the rules' names, `lints-add = [\"ambient-heap\"]`")
            }
            StepError::AddNotAString { line, column } => {
                write!(f, "Cargo.toml:{line}:{column}: an entry of `[workspace.metadata.blaze] lints-add` is not a string: write a rule's name")
            }
            StepError::NoSuchRule { line, column, word } => {
                write!(f, "Cargo.toml:{line}:{column}: `[workspace.metadata.blaze] lints-add` names `{word}`, which is no rule: name one of")?;
                for (at, rule) in Rule::ALL.into_iter().enumerate() {
                    write!(f, "{} `{}`", if at == 0 { "" } else { "," }, rule.name())?;
                }
                Ok(())
            }
            StepError::TypedRule { line, column, rule } => write!(
                f,
                "Cargo.toml:{line}:{column}: `[workspace.metadata.blaze] lints-add` names `{}`, a rule the body check decides from types: the step turns it on (`edition` as advice, `strict` as an error), so set `lints` instead",
                rule.name()
            ),
        }
    }
}

/// What a command lints with: the step (its levels, print.rs) and the rules that run, the step's
/// and those `lints-add` names. The rule set's id is in the `FileItems` and `Lint` kinds' tools
/// (home.rs `tools`), so an edit of either key relints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lints {
    pub step: Step,
    pub rules: RuleSet,
}

impl Lints {
    /// No rule: every command but `check`.
    pub const NONE: Lints = Lints { step: Step::Rust, rules: Step::Rust.rules() };
}

/// What the root manifest's text names under `[workspace.metadata.blaze]`: the step (`lints`;
/// none named is [`Step::Rust`]) and the rules `lints-add` adds to it (absent: none). A bad value
/// or an unknown name is refused by name, never read as the default or skipped (rule 3).
pub fn lints_of<A: Allocator + Copy>(manifest: &str, alloc: A) -> Result<Lints, StepError<blaze_own::String<A>>> {
    blaze_toml::Document::with_parsed(manifest, blaze_toml::Limits::CARGO, alloc, |doc| {
        let blaze = doc.root().get("workspace").and_then(|it| it.get("metadata")).and_then(|it| it.get("blaze"));
        let step = match blaze.and_then(|it| it.get("lints")) {
            None => Step::Rust,
            Some(item) => {
                let (line, column) = item.line_col();
                let name = item.as_str().ok_or(StepError::NotAString { line, column })?;
                Step::from_name(name).ok_or(StepError::NoSuchStep { line, column })?
            }
        };
        let mut rules = step.rules();
        if let Some(added) = blaze.and_then(|it| it.get("lints-add")) {
            let (line, column) = added.line_col();
            if !added.is_array() {
                return Err(StepError::AddNotAnArray { line, column });
            }
            for entry in added.children() {
                let (line, column) = entry.line_col();
                let word = entry.as_str().ok_or(StepError::AddNotAString { line, column })?;
                let rule = Rule::from_name(word).ok_or_else(|| StepError::NoSuchRule { line, column, word: blaze_own::String::from_str_in(word, alloc) })?;
                if rule.typed() {
                    return Err(StepError::TypedRule { line, column, rule });
                }
                rules = rules.with(rule);
            }
        }
        Ok(Lints { step, rules })
    })
    .map_err(|_| StepError::<blaze_own::String<A>>::Manifest)?
}

/// A file's root scope from its path, as blaze-lint's example reads it: a test file (under
/// `tests/` or `benches/`, or `tests.rs`, `test.rs`), a binary's root, a build script. A module
/// declared in test code in ANOTHER file is not test code here (owed: its parent's `Lint` record
/// would say so, which is a read of another item).
/// The scope a file's units are linted in: its path's ([`file_scope`]), in a core where its
/// marks say so, with the facts of its own text and crate (blaze-lint `Scope::with_file_facts`):
/// the IO module names the file makes its own (`OwnHeads::read`, only where a rule reads them:
/// [`reads_own_heads`]) and its crate's rows of the allowed statics (`statics_of_path`, by
/// `path` relative to the workspace's root). All of it is in the scope's key, so it is in every
/// unit's source ([`UnitKey`]).
pub fn file_scope_in(marks: RootMarks, path: &str, text: &str) -> Scope {
    file_scope_counted(marks, path, text).0
}

fn file_scope_counted(marks: RootMarks, path: &str, text: &str) -> (Scope, bool) {
    let base = marks.scope(file_scope(path));
    let read_heads = base.reads_own_heads(&marks.rules(RuleSet::only(&[])));
    let heads = if read_heads { OwnHeads::read(text) } else { OwnHeads::NONE };
    (base.with_file_facts(heads, statics_of_path(path)), read_heads)
}

/// Whether a file's passes read the IO module names its text makes its own (`OwnHeads::read`,
/// a lex of the whole file): only in a sans-IO core, where its marks run `sans-io-core` whatever
/// the step (blaze-lint `RootMarks::rules`), the one rule that reads them
/// (`Scope::reads_own_heads`). Elsewhere the fact is `OwnHeads::NONE` in the key and the pass
/// alike, and no lex is made for it (rule 77). The one decision, for the outline's keys (work.rs
/// `outline_file`) and the Lints stage.
pub fn reads_own_heads(marks: RootMarks, path: &str) -> bool {
    marks.scope(file_scope(path)).reads_own_heads(&marks.rules(RuleSet::only(&[])))
}

pub fn file_scope(path: &str) -> Scope {
    let mut parts = path.split('/');
    let name = parts.next_back().unwrap_or("");
    let mut test = matches!(name, "tests.rs" | "test.rs" | "tests.bl" | "test.bl");
    let mut prev: Option<&str> = None;
    let mut last: Option<&str> = None;
    for dir in parts {
        if matches!(dir, "tests" | "benches") {
            test = true;
        }
        prev = last;
        last = Some(dir);
    }
    let build_script = name == "build.rs" && matches!(last, Some(dir) if dir != "src");
    let is_main = matches!(name, "main.rs" | "main.bl");
    let bin_dir = |dir: &str| matches!(dir, "bin" | "examples");
    let bin_root = match (prev, last) {
        (Some(up), Some(_)) if is_main && bin_dir(up) => true,
        (_, Some(dir)) if is_main && dir == "src" => true,
        (_, Some(dir)) => bin_dir(dir),
        (_, None) => false,
    };
    let scope = Scope::file(if test { TestBits::CFG } else { TestBits::NONE }, bin_root, build_script);
    if is_fmt_impl_path(path) { scope.in_fmt_impl() } else { scope }
}

/// Unit `at`'s name: its file's subject (signature.rs `file_subject`, of its real path) and,
/// for an item, its entry's chain (work.rs
/// `item_chain`), so it stands while other items move and its own text changes.
pub fn unit_name(
    file: ContentId,
    outline: &blaze_zir::file_items::Outline<'_>,
    at: usize,
    text: &str,
    item_chain: impl Fn(&blaze_zir::file_items::Outline<'_>, &blaze_surface::Item, &str) -> u64,
) -> Name {
    unit_name_of(file, at.checked_sub(1).and_then(|i| outline.items().get(i)).map(|item| item_chain(outline, item, text)))
}

/// A unit's name from its item's chain (work.rs `item_chain`; `None`: the file's unit): the one
/// derivation, for an outline ([`unit_name`]) and for a stored outline (engine_lints.rs).
pub fn unit_name_of(file: ContentId, chain: Option<u64>) -> Name {
    let mut h = Hasher::new(UNIT_NAME_DOMAIN);
    h.id(&file);
    match chain {
        None => h.update(b"file"),
        Some(chain) => h.update(b"item").update(&chain.to_le_bytes()),
    };
    Name::new(Kind::Lint, h.finish())
}

/// The name of file `file`'s ONE `Lint` task (engine_lints.rs `plan`): its units are not tasks,
/// they are listed with their keys in the file's `FileItems` record (each a `Lint` part) and in
/// its lint record, and a clean one has no row (rule 77: valid by its key).
pub fn file_lints_name(file: ContentId) -> Name {
    let mut h = Hasher::new(FILE_LINTS_NAME_DOMAIN);
    h.id(&file);
    Name::new(Kind::Lint, h.finish())
}

/// File `file`'s `Lint` part over its unit parts `units` (as [`parts_with`] pushed them, in unit
/// order): named [`file_lints_name`], located by every unit's name and key in that order, so it
/// moves exactly when one unit's key does, or a unit comes or goes (the forward wake wakes it by
/// its source, engine_ready_edit.rs `keyed`). At place 0, as the file's unit.
pub fn file_part(file: ContentId, units: &[Part]) -> Option<Part> {
    let mut h = Hasher::new(FILE_LINTS_SOURCE_DOMAIN);
    let Ok(count) = u32::try_from(units.len()) else { return None };
    h.update(&count.to_le_bytes());
    for unit in units.iter() {
        h.update(&unit.name.subject.0);
        match unit.locate {
            Locate::Source(key) => h.update(&[1]).update(&key.0),
            Locate::File { .. } | Locate::Key(_) => h.update(&[0]),
        };
    }
    Some(Part { name: file_lints_name(file), locate: Locate::Source(h.finish()), place: 0 })
}

/// What a unit's key (its `Lint` part's source) reads of it: the one seam where how a unit is
/// keyed is chosen (rule 78). [`Keyed`] is the build's; `ByOffsets`, the key before it, is the
/// planted control of the tests (rule 23). A source is what the unit's findings are a function
/// of, but the rule set (in the task's tool): the unit, its scope's key, its file's marks
/// ([`RootMarks::key`]: the rules a crate's deny or core mark adds to the workspace's set are a
/// function of them) and what `variant-count` reads of the rest of its file (the enums of its
/// literals' counts; nothing when none, or when the rule does not run: `variants` is `None`).
pub trait UnitKey {
    /// Unit `at` of `text` (`units` planned from it), whose own text is `own`, in `scope`.
    fn source(units: &Units<'_>, at: usize, text: &str, own: &OwnUnit<'_>, scope: Scope, marks: RootMarks, variants: Option<&Variants<'_>>) -> Result<ContentId, &'static str>;
}

/// The unit as its pass reads it ([`OwnUnit`]): its own text, each child one mark, with the
/// marks' places in it; `variant-count`'s read at its own places (blaze-lint
/// `VariantsView::unit_key_own`). No child's offset or length is in it: an edit inside a child
/// moves that child's key alone, whatever it does to the child's length, and a child added or
/// removed moves its parent's (a mark more or less), never a sibling's.
pub struct Structural;

impl UnitKey for Structural {
    fn source(units: &Units<'_>, at: usize, _text: &str, own: &OwnUnit<'_>, scope: Scope, marks: RootMarks, variants: Option<&Variants<'_>>) -> Result<ContentId, &'static str> {
        let read = variants.and_then(|variants| variants.view().unit_key_own(geometry(units, at)));
        let mut h = Hasher::new(UNIT_SOURCE_DOMAIN);
        let len = u32::try_from(own.text.len()).map_err(|_| "lint unit text exceeds 4 GiB")?;
        h.update(&len.to_le_bytes()).update(&scope.key().0).update(&marks.key().0);
        match read {
            Some(read) => h.update(&[1]).update(&read),
            None => h.update(&[0]),
        };
        // The marks' places: a literal `{}` of the unit's text is not a child's mark.
        let holes = u32::try_from(own.holes.len()).map_err(|_| "too many child marks in lint unit")?;
        h.update(&holes.to_le_bytes());
        for mark in own.holes.iter() {
            h.update(&mark.start.to_le_bytes());
        }
        h.update(own.text.as_bytes());
        Ok(h.finish())
    }
}

/// The key before [`Structural`], kept as the tests' planted control (rule 23): the unit's
/// whole range, each child's bytes left out but its unit-relative start and end hashed, the
/// unit's length, and `variant-count`'s read at unit-relative places. A child that grows moves
/// its parent's key and every ancestor's (their holes moved).
#[cfg(any(test, feature = "test-support"))]
pub struct ByOffsets;

#[cfg(any(test, feature = "test-support"))]
impl UnitKey for ByOffsets {
    fn source(units: &Units<'_>, at: usize, text: &str, _own: &OwnUnit<'_>, scope: Scope, marks: RootMarks, variants: Option<&Variants<'_>>) -> Result<ContentId, &'static str> {
        let plan = units.list[at];
        let own = &text.as_bytes()[bstd::int::idx(plan.base)..bstd::int::idx(plan.end)];
        let mut h = Hasher::new("blaze-cli lint unit source 1");
        h.update(&(plan.end - plan.base).to_le_bytes()).update(&scope.key().0).update(&marks.key().0);
        if let Some(read) = variants.and_then(|variants| variants.unit_key(plan.base, plan.end - plan.base, units.holes_of(at))) {
            h.update(b"variant-count").update(&read);
        }
        let mut from = 0;
        for hole in units.holes_of(at) {
            h.update(&own[from..bstd::int::idx(hole.start)]).update(&hole.start.to_le_bytes()).update(&hole.end.to_le_bytes());
            from = bstd::int::idx(hole.end);
        }
        h.update(&own[from..]);
        Ok(h.finish())
    }
}

/// THE SWITCH of how a unit is keyed ([`UnitKey`]).
pub type Keyed = Structural;

/// Unit `at`'s place in its file, as `variant-count` finds its sites by.
fn geometry<'u>(units: &'u Units<'_>, at: usize) -> Geometry<'u> {
    let plan = units.list[at];
    Geometry { base: plan.base, len: plan.end - plan.base, holes: units.holes_of(at) }
}

/// Why a file's units could not be planned or linted: blaze-lint's refusal, named.
const UNPLANNED: &str = "a file's outline is not one of lint units (blaze-lint `Units::plan`)";
const UNLINTED: &str = "a lint unit could not be linted (blaze-lint `lint`)";
const UNGATHERED: &str = "a file's `variant-count` fact could not be gathered (blaze-lint `Variants::gather`)";

/// Names use the path subject. Whole-file dependencies use the verified byte digest,
/// computed lazily for callers that only have the text and subject.
#[derive(Clone, Copy)]
pub enum LintFile {
    Verified { subject: ContentId, digest: ContentId },
    FromText(ContentId),
}

impl From<ContentId> for LintFile {
    fn from(subject: ContentId) -> Self {
        Self::FromText(subject)
    }
}

/// Each unit of `text` as a `Lint` part, pushed on `parts`, keyed by [`Keyed`] ([`parts_with`]),
/// then the file's own `Lint` part over them ([`file_part`]): the file's one task.
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; its one caller is the outline job")]
pub fn parts_in<A: Allocator + Copy>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: impl Into<LintFile>,
    marks: RootMarks,
    rules: &RuleSet,
    alloc: Alloc<'_>,
    parts: &mut Vec<Part, A>,
    item_chain: impl Fn(&blaze_zir::file_items::Outline<'_>, &blaze_surface::Item, &str) -> u64,
) -> Result<(), &'static str> {
    let file = file.into();
    let subject = match file {
        LintFile::Verified { subject, .. } | LintFile::FromText(subject) => subject,
    };
    let from = parts.len();
    parts_with::<Keyed, A>(outline, text, path, file, marks, rules, alloc, parts, item_chain)?;
    let whole = file_part(subject, &parts[from..]).ok_or("too many lint units in one file")?;
    parts.push(whole);
    Ok(())
}

/// Fast zero-lex pre-screen for `Rule::VariantCount` over a whole file: returns `false` ONLY
/// when `text` provably produces an empty `Variants` match set for every unit (no `enum`
/// keyword, no integer literal >= 3, or none of the three counting-site byte patterns: `..`,
/// `;` + `]`, or `const`/`static` + `=`).
fn file_may_have_variant_count(text: &str) -> bool {
    if !text.contains("enum") {
        return false;
    }
    let bytes = text.as_bytes();
    let mut has_ge3 = false;
    for (i, &b) in bytes.iter().enumerate() {
        if matches!(b, b'3'..=b'9') {
            has_ge3 = true;
            break;
        }
        if matches!(b, b'0'..=b'2')
            && bytes.get(i + 1).map_or(false, |&next| {
                next.is_ascii_digit() || matches!(next, b'_' | b'x' | b'X' | b'o' | b'O' | b'b' | b'B')
            })
        {
            has_ge3 = true;
            break;
        }
    }
    if !has_ge3 {
        return false;
    }
    text.contains("..")
        || (bytes.contains(&b';') && bytes.contains(&b']'))
        || (bytes.contains(&b'=') && (text.contains("const") || text.contains("static")))
}

/// Enriches a module unit's scope (`unit == 0` for the file root, or an inline `mod` item) with
/// name bindings collected from its direct child `use`, `mod`, and `extern crate` items when
/// `PreferBstdBattery` or `AmbientHeap` is enabled. Shared by [`parts_with_bindings`] and [`prepare_units`]
/// so cache keys and item-grain passes always see identical scopes (rule 21, rule 30).
#[inline]
fn scope_with_module_bindings(
    scope: Scope,
    items: &[blaze_surface::Item],
    unit: usize,
    text: &str,
    reads_bindings: bool,
) -> Scope {
    if !reads_bindings || scope.test != TestBits::NONE {
        return scope;
    }
    let is_module = unit == 0
        || items
            .get(unit - 1)
            .map_or(false, |item| item.kind() == blaze_surface::ItemKind::Module);
    if !is_module {
        return scope;
    }
    scope.with_module_bindings(blaze_lint::module_bindings(items, unit, text), unit != 0)
}

/// Each unit of `text` as a `Lint` part keyed by `K`, pushed on `parts` in unit order: each
/// unit's own text walked in pre-order by a pass of no rule for the scope it gives each child
/// (what a scope is does not depend on the rules; leaf units have no children and skip the lex
/// pass completely), from the file's scope as `marks` make it (in a core or not); each unit's
/// place its start in the file. `variant-count`'s whole-file fact (a lex of the file) gathered
/// only when `rules` with what `marks` add run it and [`file_may_have_variant_count`] holds
/// (rule 77). Scratch in `alloc`.
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named")]
pub fn parts_with<K: UnitKey, A: Allocator + Copy>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: impl Into<LintFile>,
    marks: RootMarks,
    rules: &RuleSet,
    alloc: Alloc<'_>,
    parts: &mut Vec<Part, A>,
    item_chain: impl Fn(&blaze_zir::file_items::Outline<'_>, &blaze_surface::Item, &str) -> u64,
) -> Result<(), &'static str> {
    parts_with_bindings::<K>(outline, text, path, file, marks, rules, blaze_lint::ModuleBindings::default(), alloc, |part| parts.push(part), item_chain)
}

/// [`parts_with`] with an explicit initial `base_bindings` (used by incremental `resplit`
/// outlines in `engine_check.rs`, which pass the full file's top-level bindings when
/// re-keying a changed top-level item slice).
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named")]
pub fn parts_with_bindings<K: UnitKey>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: impl Into<LintFile>,
    marks: RootMarks,
    rules: &RuleSet,
    base_bindings: blaze_lint::ModuleBindings,
    alloc: Alloc<'_>,
    mut push: impl FnMut(Part),
    item_chain: impl Fn(&blaze_zir::file_items::Outline<'_>, &blaze_surface::Item, &str) -> u64,
) -> Result<(), &'static str> {
    let (file, mut digest) = match file.into() {
        LintFile::Verified { subject, digest } => (subject, Some(digest)),
        LintFile::FromText(subject) => (subject, None),
    };
    let units = Units::plan(outline.items(), text.len(), alloc).map_err(|_| UNPLANNED)?;
    let marked = effective_rules(marks, *rules, path);
    let runs_unused_import = marked.runs(Rule::UnusedImport);
    let reads_bindings = marked.reads_module_bindings();
    let none = RuleSet::only(&[]);
    let count = units.list.len();
    let mut root_scope = file_scope_in(marks, path, text);
    if reads_bindings && root_scope.test == TestBits::NONE {
        root_scope = root_scope.with_module_bindings(base_bindings, false);
    }
    let mut scopes = with alloc = alloc {
        let mut scopes = Scratch::with_capacity(count);
        scopes.resize(count, root_scope);
        scopes
    };
    let variants = if marked.runs(Rule::VariantCount) && file_may_have_variant_count(text) {
        Some(Variants::gather(text, alloc).map_err(|_| UNGATHERED)?)
    } else {
        None
    };
    let mut findings = Findings::new_in(alloc);
    let mut scratch = blaze_lint::Scratch::new_in(alloc);
    for at in 0..count {
        let own = units.own(at, text, alloc).map_err(|_| UNLINTED)?;
        let scope = scope_with_module_bindings(
            scopes.get(at).copied().ok_or(UNLINTED)?,
            outline.items(),
            at,
            text,
            reads_bindings,
        );
        let children = units.children_of(at);
        // Only non-leaf units propagate `Scope` to child units; leaf units (95%+ of items and
        // bytes in large files) have zero children so skipping `lint_own_with` preserves 100%
        // byte-identical scopes and keys while avoiding a full-file re-lex at outline time.
        if !children.is_empty() {
            findings.clear();
            let linted = blaze_lint::lint_own_with(&none, &own, scope, geometry(&units, at), None, &mut scratch, &mut findings).map_err(|_| UNLINTED)?;
            for (child, given) in children.iter().zip(linted.children.iter()) {
                let idx = usize::try_from(*child).map_err(|_| UNLINTED)?;
                *scopes.get_mut(idx).ok_or(UNLINTED)? = *given;
            }
        }
        let mut source = K::source(&units, at, text, &own, scope, marks, variants.as_ref())?;
        // Top-level `use` items under `Rule::UnusedImport` read identifier uses from sibling
        // items in the file, so mix the whole-file digest into their unit key (rule 65).
        if runs_unused_import && is_top_level_use_unit(outline.items(), at) {
            let mut h = Hasher::new(UNIT_SOURCE_DOMAIN);
            let whole = digest.get_or_insert_with(|| ContentId::of(blaze_zir::FILE_ITEMS_DOMAIN, text.as_bytes()));
            h.update(&source.0).update(&whole.0);
            source = h.finish();
        }
        push(Part { name: unit_name(file, outline, at, text, &item_chain), locate: Locate::Source(source), place: units.list[at].base });
    }
    Ok(())
}

const UNSCOPED: &str = "a lint unit's parent was not walked before it (blaze-cli lints.rs `lint_units_in`)";
const UNPOOLED: &str = "a batch of a file's lint units failed on the pool (a panic or a stop: its task's error names it)";

/// One asked `Lint` task of a file: its name (its unit's: the part's) and its unit's first byte
/// in the file (the part's `place`), by which its unit is found and then checked by its name.
pub type AskedUnit = (Name, u32);

/// What the Lints stage did, counted per file job and summed for the profile
/// (engine_lints.rs `profile`). The floor of an edit inside one function (rule 67): its file
/// read 1 (the outline job's read is the other, owed: the outline keeps no text), outlined 0
/// (the planner's outline, handed over), units linted 1, units walked = its ancestors (no rule: the scope each
/// gives its child), bytes lexed = their own texts and its own (each byte of the file once at
/// most), the whole-file facts 0 but where a rule of the set reads them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LintCounts {
    /// Files read (each checked against its outline's id).
    pub files_read: u64,
    /// Files the lint job outlined again: none since the job is handed its planner's outline
    /// record (its entries and chains read in place, engine_lints.rs `lint_text`); kept as the
    /// count that shows it.
    pub files_outlined: u64,
    /// Ancestors of asked units walked with no rule, for the scopes they give.
    pub units_walked: u64,
    /// Asked units linted by the rules: each its record.
    pub units_linted: u64,
    /// The own bytes of every unit walked or linted: what the passes lexed.
    pub bytes_lexed: u64,
    /// Whole-file `variant-count` facts gathered (a lex of the file each).
    pub variants_gathered: u64,
    /// Whole-file `OwnHeads` read (a lex of the file each).
    pub heads_read: u64,
    /// Pool tasks a file's asked units were split into ([`Split`]); 0 when linted in the file's
    /// own task.
    pub batches: u64,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LintCounts>() == 64);

impl LintCounts {
    /// The counts as one row, in the order the fields are written: the one list a sum reads.
    pub const fn row(&self) -> [u64; 8] {
        [self.files_read, self.files_outlined, self.units_walked, self.units_linted, self.bytes_lexed, self.variants_gathered, self.heads_read, self.batches]
    }

    /// [`LintCounts::row`]'s inverse.
    pub const fn of_row(row: [u64; 8]) -> LintCounts {
        let [files_read, files_outlined, units_walked, units_linted, bytes_lexed, variants_gathered, heads_read, batches] = row;
        LintCounts { files_read, files_outlined, units_walked, units_linted, bytes_lexed, variants_gathered, heads_read, batches }
    }
}

/// How a file's asked units are spread over the workers: the one seam (rule 78), [`Splitting`]
/// the build's. Either way each unit's record is a function of its own inputs alone, and the
/// records are merged in unit order, so both answer the same bytes (lint_holes_tests.rs).
pub trait Split {
    /// The most asked units one pool task lints; `None`: every one in its file's own task.
    const BATCH: Option<usize>;
}

/// Every asked unit of a file in the file's own task: the control.
pub struct Serial;

impl Split for Serial {
    const BATCH: Option<usize> = None;
}

/// A file with more asked units than [`UNITS_A_BATCH`] split into pool tasks of that many, so
/// one huge file (a cold check of a generated file of thousands of items) is not one worker's.
pub struct Batched;

impl Split for Batched {
    const BATCH: Option<usize> = Some(UNITS_A_BATCH);
}

/// THE SWITCH of how a file's asked units are spread ([`Split`]).
pub type Splitting = Batched;

/// The asked units one pool task lints: a few milliseconds of passes (a function's unit is tens
/// of microseconds), far above a task's cost, and small enough that a file of 10,000 items is
/// 157 tasks for the pool's workers.
const UNITS_A_BATCH: usize = 64;

/// A batch's frame: its units' own texts and findings (each unit's at most its file's bytes).
const BATCH_FRAME: usize = 1 << 26;

/// One asked unit as a batch lints it: plain values a worker can take.
#[derive(Clone, Copy)]
struct Lone {
    name: Name,
    plan: UnitPlan,
    scope: Scope,
    imports: blaze_lint::Run,
}

/// Render against the original file while the argument spans still refer to it.
/// Workers borrow only the message and encoded unit-relative fix bytes, never
/// the file task's allocator-backed Findings.
struct ImportRow {
    range: Span,
    words: core::ops::Range<usize>,
    fixes: core::ops::Range<usize>,
}

#[derive(Clone, Copy)]
struct Imports<'s> {
    rows: &'s [ImportRow],
    bytes: &'s [u8],
}

impl<'s> Imports<'s> {
    fn unit(self, run: blaze_lint::Run) -> Result<Self, &'static str> {
        let from = usize::try_from(run.from).map_err(|_| UNLINTED)?;
        let to = usize::try_from(run.to).map_err(|_| UNLINTED)?;
        Ok(Self { rows: self.rows.get(from..to).ok_or(UNLINTED)?, ..self })
    }
}

/// What every batch of a file reads: plain borrows a worker can take.
#[derive(Clone, Copy)]
struct Shared<'s> {
    text: &'s str,
    imports: Imports<'s>,
    /// Every unit's holes ([`Units::holes`]).
    holes: &'s [Span],
    rules: &'s RuleSet,
    variants: Option<VariantsView<'s>>,
}

fn is_top_level_use_unit(items: &[blaze_surface::Item], unit: usize) -> bool {
    unit.checked_sub(1)
        .and_then(|i| items.get(i))
        .map_or(false, |item| item.kind() == blaze_surface::ItemKind::Use && item.parent.is_none())
}

fn unit_bounds(items: &[blaze_surface::Item], unit: usize, text_len: u32) -> Result<(u32, u32), SparseLintError> {
    match unit.checked_sub(1) {
        None => Ok((0, text_len)),
        Some(entry) => {
            let item = items.get(entry).ok_or(SparseLintError::Unplanned)?;
            Ok((item.range.start, item.range.end))
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SiteG {
    Ident,
    Int,
    Other,
    P(u8),
}

#[derive(Clone, Copy)]
struct SiteTok {
    start: u32,
    end: u32,
    g: SiteG,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SiteTok>() == 12);

/// Matches `blaze-lint`'s `variants.rs::int_value` (`MIN_COUNT = 3`): true iff `lit` parses as an
/// integer literal in `3..=u32::MAX`.
fn int_at_least_min(lit: &str) -> bool {
    const MIN_VARIANT_COUNT: u32 = 3;
    let b = lit.as_bytes();
    let (radix, mut at) = match b {
        [b'0', b'x', ..] => (16u32, 2usize),
        [b'0', b'o', ..] => (8u32, 2usize),
        [b'0', b'b', ..] => (2u32, 2usize),
        _ => (10u32, 0usize),
    };
    let mut value = 0u32;
    let mut digits = 0usize;
    while let Some(c) = b.get(at).copied() {
        let digit = match c {
            b'_' => {
                at += 1;
                continue;
            }
            b'0'..=b'9' => u32::from(c - b'0'),
            b'a'..=b'f' if radix == 16 => u32::from(c - b'a') + 10,
            b'A'..=b'F' if radix == 16 => u32::from(c - b'A') + 10,
            _ => break,
        };
        if digit >= radix {
            return false;
        }
        let Some(next) = value.checked_mul(radix).and_then(|v| v.checked_add(digit)) else {
            return false;
        };
        value = next;
        digits += 1;
        at += 1;
    }
    digits > 0 && value >= MIN_VARIANT_COUNT
}

/// Conservative per-segment pre-screen for `Rule::VariantCount` (`blaze-lint/src/variants.rs`
/// `site_at`): returns `false` ONLY when `seg` (`text[seg_start..seg_end]`) provably contains no
/// integer literal >= 3 in any of the three counting positions (`const`/`static` initializer,
/// `[T; N]` array length, `..N` range end). Any cross-boundary token ambiguity returns `true`.
fn segment_may_have_variant_count_site(
    seg: &str,
    seg_start: usize,
    seg_end: usize,
    file_len: usize,
    toks: &mut blaze_own::cap::Vec<SiteTok>,
) -> bool using alloc: Alloc<'_> {
    if !seg.as_bytes().iter().any(u8::is_ascii_digit) {
        return false;
    }
    toks.clear();
    let mut pos = 0u32;
    let mut has_int = false;
    for token in blaze_lex::tokenize(seg, blaze_lex::FrontmatterAllowed::No, blaze_lex::Cpu::BASELINE) {
        let start = pos;
        let end = pos.saturating_add(token.len);
        pos = end;
        let g = match token.kind {
            blaze_lex::TokenKind::Whitespace
            | blaze_lex::TokenKind::LineComment { .. }
            | blaze_lex::TokenKind::BlockComment { .. } => continue,
            blaze_lex::TokenKind::Eof => break,
            blaze_lex::TokenKind::Ident => SiteG::Ident,
            blaze_lex::TokenKind::Literal { kind: blaze_lex::LiteralKind::Int { .. }, .. } => {
                has_int = true;
                SiteG::Int
            }
            blaze_lex::TokenKind::Semi => SiteG::P(b';'),
            blaze_lex::TokenKind::Comma => SiteG::P(b','),
            blaze_lex::TokenKind::Dot => SiteG::P(b'.'),
            blaze_lex::TokenKind::OpenParen => SiteG::P(b'('),
            blaze_lex::TokenKind::CloseParen => SiteG::P(b')'),
            blaze_lex::TokenKind::OpenBrace => SiteG::P(b'{'),
            blaze_lex::TokenKind::CloseBrace => SiteG::P(b'}'),
            blaze_lex::TokenKind::OpenBracket => SiteG::P(b'['),
            blaze_lex::TokenKind::CloseBracket => SiteG::P(b']'),
            blaze_lex::TokenKind::Pound => SiteG::P(b'#'),
            blaze_lex::TokenKind::Colon => SiteG::P(b':'),
            blaze_lex::TokenKind::Eq => SiteG::P(b'='),
            blaze_lex::TokenKind::Bang => SiteG::P(b'!'),
            blaze_lex::TokenKind::Lt => SiteG::P(b'<'),
            blaze_lex::TokenKind::Gt => SiteG::P(b'>'),
            blaze_lex::TokenKind::Minus => SiteG::P(b'-'),
            blaze_lex::TokenKind::And => SiteG::P(b'&'),
            blaze_lex::TokenKind::Or => SiteG::P(b'|'),
            blaze_lex::TokenKind::Plus => SiteG::P(b'+'),
            blaze_lex::TokenKind::Star => SiteG::P(b'*'),
            blaze_lex::TokenKind::Slash => SiteG::P(b'/'),
            blaze_lex::TokenKind::Caret => SiteG::P(b'^'),
            blaze_lex::TokenKind::Percent => SiteG::P(b'%'),
            blaze_lex::TokenKind::Frontmatter { .. } | blaze_lex::TokenKind::InvalidIdent
            | blaze_lex::TokenKind::RawIdent | blaze_lex::TokenKind::ForcedKeywordIdent
            | blaze_lex::TokenKind::UnknownPrefix | blaze_lex::TokenKind::UnknownPrefixLifetime
            | blaze_lex::TokenKind::RawLifetime | blaze_lex::TokenKind::GuardedStrPrefix
            | blaze_lex::TokenKind::Literal { kind: blaze_lex::LiteralKind::Float { .. }
                | blaze_lex::LiteralKind::Char { .. } | blaze_lex::LiteralKind::Byte { .. }
                | blaze_lex::LiteralKind::Str { .. } | blaze_lex::LiteralKind::ByteStr { .. }
                | blaze_lex::LiteralKind::CStr { .. } | blaze_lex::LiteralKind::RawStr { .. }
                | blaze_lex::LiteralKind::RawByteStr { .. } | blaze_lex::LiteralKind::RawCStr { .. }, .. }
            | blaze_lex::TokenKind::Lifetime { .. } | blaze_lex::TokenKind::At
            | blaze_lex::TokenKind::Tilde | blaze_lex::TokenKind::Question
            | blaze_lex::TokenKind::Dollar | blaze_lex::TokenKind::Unknown => SiteG::Other,
        };
        toks.push(SiteTok { start, end, g });
    }
    if !has_int {
        return false;
    }
    for (i, &t) in toks.iter().enumerate() {
        if t.g != SiteG::Int {
            continue;
        }
        let (Ok(ts), Ok(te)) = (usize::try_from(t.start), usize::try_from(t.end)) else {
            return true;
        };
        let Some(lit) = seg.get(ts..te) else {
            return true;
        };
        if !int_at_least_min(lit) {
            continue;
        }
        let prev = i.checked_sub(1).and_then(|j| toks.get(j).copied());
        let Some(prev) = prev else {
            if seg_start > 0 {
                return true;
            }
            continue;
        };
        let next = toks.get(i + 1).copied();
        let at_seg_end = next.is_none() && seg_end < file_len;
        match prev.g {
            // (b) `[T; N]` / `[x; N]`
            SiteG::P(b';') => {
                if at_seg_end || matches!(next, Some(SiteTok { g: SiteG::P(b']'), .. })) {
                    return true;
                }
            }
            // (c) `a..N` / `..N`
            SiteG::P(b'.') => {
                let b2 = i.checked_sub(2).and_then(|j| toks.get(j).copied());
                let Some(b2) = b2 else {
                    if seg_start > 0 {
                        return true;
                    }
                    continue;
                };
                if b2.g != SiteG::P(b'.') || b2.end != prev.start {
                    continue;
                }
                let b3 = i.checked_sub(3).and_then(|j| toks.get(j).copied());
                if b3.map_or(false, |tok| tok.g == SiteG::P(b'.') && tok.end == b2.start) {
                    continue;
                }
                let ends = match next {
                    None => true,
                    Some(n) => matches!(n.g, SiteG::P(b')' | b']' | b'}' | b',' | b';' | b'{')),
                };
                if ends {
                    return true;
                }
            }
            // (a) `const N: T = K;` / `static N: T = K;`
            SiteG::P(b'=') => {
                if !at_seg_end && !matches!(next, Some(SiteTok { g: SiteG::P(b';'), .. })) {
                    continue;
                }
                let b2 = i.checked_sub(2).and_then(|j| toks.get(j).copied());
                if b2.map_or(false, |b2| {
                    b2.end == prev.start
                        && matches!(b2.g, SiteG::P(b'=' | b'<' | b'>' | b'!' | b'+' | b'-' | b'*' | b'/' | b'%' | b'^' | b'&' | b'|'))
                }) {
                    continue;
                }
                let mut depth = 0usize;
                for n in 2..=65usize {
                    let Some(b) = i.checked_sub(n).and_then(|j| toks.get(j).copied()) else {
                        if seg_start > 0 {
                            return true;
                        }
                        break;
                    };
                    match b.g {
                        SiteG::P(b')' | b']') => depth += 1,
                        SiteG::P(b'(' | b'[') => {
                            let Some(next_depth) = depth.checked_sub(1) else { break };
                            depth = next_depth;
                        }
                        SiteG::P(b';' | b'{' | b'}' | b'=') if depth == 0 => break,
                        SiteG::Ident if depth == 0 => {
                            let word = usize::try_from(b.start)
                                .ok()
                                .zip(usize::try_from(b.end).ok())
                                .and_then(|(s, e)| seg.get(s..e));
                            match word {
                                Some("const" | "static") => return true,
                                Some("let") => break,
                                Some(_) | None => {}
                            }
                        }
                        SiteG::Ident | SiteG::Int | SiteG::Other | SiteG::P(_) => {}
                    }
                }
            }
            SiteG::Ident | SiteG::Int | SiteG::Other | SiteG::P(_) => {}
        }
    }
    false
}

/// Whether unit `plan` (with child `holes`) may contain a `Rule::VariantCount` counting site in
/// its own bytes. Scans only the unit's own slices, never the untouched rest of the file.
fn may_have_variant_count_site(
    text: &str,
    plan: UnitPlan,
    holes: &[Span],
    toks: &mut blaze_own::cap::Vec<SiteTok>,
) -> bool using alloc: Alloc<'_> {
    let Ok(base) = usize::try_from(plan.base) else { return true };
    let Ok(end) = usize::try_from(plan.end) else { return true };
    let Some(whole) = text.get(base..end) else { return true };
    let mut from = 0usize;
    for hole in holes {
        let Ok(h_start) = usize::try_from(hole.start) else { return true };
        let Ok(h_end) = usize::try_from(hole.end) else { return true };
        let Some(seg) = whole.get(from..h_start) else { return true };
        if segment_may_have_variant_count_site(seg, base + from, base + h_start, text.len(), toks) {
            return true;
        }
        from = h_end;
    }
    let Some(rest) = whole.get(from..) else { return true };
    segment_may_have_variant_count_site(rest, base + from, end, text.len(), toks)
}

/// Dense planning hands over the existing blaze-lint buffer without copying it.
enum UnitHoles<'a> {
    Sparse(Scratch<'a, Span>),
    Dense(blaze_lint::LintOutput<'a, blaze_own::cap::Vec<Span>>),
}

impl UnitHoles<'_> {
    fn as_slice(&self) -> &[Span] {
        match self {
            Self::Sparse(holes) => holes.as_slice(),
            Self::Dense(holes) => holes.as_slice(),
        }
    }
}

/// Prepared unit plans, ancestor-derived scopes, holes, and optional `variant-count` facts shared
/// by [`lint_units_in`] and [`lint_units_sparse`].
struct PreparedUnits<'a> {
    jobs: Scratch<'a, (usize, usize)>,
    lone: Scratch<'a, (usize, Lone)>,
    holes: UnitHoles<'a>,
    variants: Option<Variants<'a>>,
    imports: Scratch<'a, ImportRow>,
    import_bytes: Scratch<'a, u8>,
}

impl PreparedUnits<'_> {
    fn shared<'s>(&'s self, text: &'s str, rules: &'s RuleSet) -> Shared<'s> {
        Shared {
            text,
            rules,
            holes: self.holes.as_slice(),
            variants: self.variants.as_ref().map(Variants::view),
            imports: Imports { rows: self.imports.as_slice(), bytes: self.import_bytes.as_slice() },
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "shared unit planning & scoping core for lint_units_in and lint_units_sparse")]
fn prepare_units<'a>(
    items: &[blaze_surface::Item],
    chain_of: &dyn Fn(usize) -> u64,
    text: &str,
    path: &str,
    file: ContentId,
    asked: &[AskedUnit],
    rules: &RuleSet,
    marks: RootMarks,
    counts: &mut LintCounts,
) -> Result<PreparedUnits<'a>, SparseLintError> using alloc: Alloc<'a> {
    let text_len = u32::try_from(text.len()).map_err(|_| SparseLintError::Unplanned)?;
    let mut jobs = Scratch::with_capacity(asked.len());
    for (task, (name, place)) in asked.iter().enumerate() {
        if let Some(unit) = unit_at(items, chain_of, file, *name, *place) {
            jobs.push((unit, task));
        }
    }
    jobs.sort_unstable();
    let (root_scope, read_heads) = file_scope_counted(marks, path, text);
    if read_heads {
        counts.heads_read += 1;
    }
    let reads_bindings = rules.reads_module_bindings();
    let none = RuleSet::only(&[]);
    let sparse_plan = jobs.len().saturating_mul(8) < items.len().saturating_add(1);
    let (mut lone, holes) = if jobs.is_empty() {
        (Scratch::new(), UnitHoles::Sparse(Scratch::new()))
    } else if sparse_plan {
        // Sparse path: plan and scope ONLY the asked units and their ancestor chain — avoiding
        // O(items.len()) planning and scope/walked table allocations on large files.
        let mut ancestors = Scratch::new();
        let mut needed = Scratch::with_capacity(jobs.len().saturating_add(4));
        for &(unit, _) in jobs.iter() {
            needed.push(unit);
            let mut up = Units::parent_of(items, unit);
            let mut hops = 0usize;
            while let Some(parent) = up {
                hops += 1;
                if hops > items.len().saturating_add(1) {
                    return Err(SparseLintError::Unplanned);
                }
                ancestors.push(parent);
                needed.push(parent);
                up = Units::parent_of(items, parent);
            }
        }
        ancestors.sort_unstable();
        dedup_sorted(&mut ancestors);
        needed.sort_unstable();
        dedup_sorted(&mut needed);
        let mut scopes = Scratch::with_capacity(needed.len());
        scopes.resize(needed.len(), None);
        if needed.first() == Some(&0) {
            scopes[0] = Some(root_scope);
        }
        let mut findings = Findings::new_in(alloc);
        let mut scratch = blaze_lint::Scratch::new_in(alloc);
        let mut parent_holes = Scratch::new();
        let mut parent_children = Scratch::new();
        for &parent in ancestors.iter() {
            let slot = needed.binary_search(&parent).map_err(|_| SparseLintError::Unscoped)?;
            let scope = scope_with_module_bindings(
                scopes.get(slot).copied().flatten().ok_or(SparseLintError::Unscoped)?,
                items,
                parent,
                text,
                reads_bindings,
            );
            let (base, end) = unit_bounds(items, parent, text_len)?;
            parent_holes.clear();
            parent_children.clear();
            let mut children = blaze_lint::ChildHoles::of(items, parent);
            for (entry, hole) in children.by_ref() {
                parent_holes.push(hole);
                parent_children.push(entry + 1);
            }
            if children.bad.is_some() {
                return Err(SparseLintError::Unplanned);
            }
            let child_count = u32::try_from(parent_holes.len()).map_err(|_| SparseLintError::Unplanned)?;
            let plan = UnitPlan { base, end, children: blaze_lint::Run { from: 0, to: child_count } };
            let own = blaze_lint::own_text(plan, &parent_holes, text, alloc).map_err(|_| SparseLintError::Unlinted)?;
            findings.clear();
            let at = Geometry { base, len: end.saturating_sub(base), holes: &parent_holes };
            let linted = blaze_lint::lint_own_with(&none, &own, scope, at, None, &mut scratch, &mut findings).map_err(|_| SparseLintError::Unlinted)?;
            let mut ni = 0usize;
            for (&child, &given) in parent_children.iter().zip(linted.children.iter()) {
                while needed.get(ni).map_or(false, |&want| want < child) {
                    ni += 1;
                }
                let Some(&want) = needed.get(ni) else { break };
                if want == child {
                    if let Some(dst) = scopes.get_mut(ni) {
                        *dst = Some(given);
                    }
                    ni += 1;
                }
            }
            counts.units_walked += 1;
            counts.bytes_lexed += u64::try_from(own.text.len()).unwrap_or(u64::MAX);
        }
        let mut holes = Scratch::new();
        let mut lone = Scratch::with_capacity(jobs.len());
        for &(unit, task) in jobs.iter() {
            let name = asked.get(task).ok_or(SparseLintError::Unplanned)?.0;
            let (base, end) = unit_bounds(items, unit, text_len)?;
            let from = u32::try_from(holes.len()).map_err(|_| SparseLintError::Unplanned)?;
            let mut children = blaze_lint::ChildHoles::of(items, unit);
            for (_, hole) in children.by_ref() {
                holes.push(hole);
            }
            if children.bad.is_some() {
                return Err(SparseLintError::Unplanned);
            }
            let to = u32::try_from(holes.len()).map_err(|_| SparseLintError::Unplanned)?;
            let plan = UnitPlan { base, end, children: blaze_lint::Run { from, to } };
            let slot = needed.binary_search(&unit).map_err(|_| SparseLintError::Unscoped)?;
            let scope = scope_with_module_bindings(
                scopes.get(slot).copied().flatten().ok_or(SparseLintError::Unscoped)?,
                items,
                unit,
                text,
                reads_bindings,
            );
            lone.push((unit, Lone { name, plan, scope, imports: blaze_lint::Run::default() }));
        }
        (lone, UnitHoles::Sparse(holes))
    } else {
        // Dense path (cold / whole-file lint): plan all units once into flat arrays.
        let units = Units::plan(items, text.len(), alloc).map_err(|_| SparseLintError::Unplanned)?;
        let count = units.list.len();
        let mut scopes = Scratch::with_capacity(count);
        scopes.resize(count, None);
        if let Some(slot) = scopes.first_mut() {
            *slot = Some(root_scope);
        }
        let mut walked = Scratch::with_capacity(count);
        walked.resize(count, false);
        let mut findings = Findings::new_in(alloc);
        let mut stack = Scratch::new();
        let mut scratch = blaze_lint::Scratch::new_in(alloc);
        for &(unit, _) in jobs.iter() {
            stack.clear();
            let mut up = Units::parent_of(items, unit);
            while let Some(parent) = up {
                if walked.get(parent).copied().unwrap_or(false) {
                    break;
                }
                stack.push(parent);
                up = Units::parent_of(items, parent);
            }
            while let Some(parent) = stack.pop() {
                let scope = scope_with_module_bindings(
                    scopes.get(parent).copied().flatten().ok_or(SparseLintError::Unscoped)?,
                    items,
                    parent,
                    text,
                    reads_bindings,
                );
                let own = units.own(parent, text, alloc).map_err(|_| SparseLintError::Unlinted)?;
                findings.clear();
                let linted = blaze_lint::lint_own_with(&none, &own, scope, geometry(&units, parent), None, &mut scratch, &mut findings).map_err(|_| SparseLintError::Unlinted)?;
                for (child, given) in units.children_of(parent).iter().zip(linted.children.iter()) {
                    let idx = usize::try_from(*child).map_err(|_| SparseLintError::Unscoped)?;
                    *scopes.get_mut(idx).ok_or(SparseLintError::Unscoped)? = Some(*given);
                }
                if let Some(slot) = walked.get_mut(parent) {
                    *slot = true;
                }
                counts.units_walked += 1;
                counts.bytes_lexed += u64::try_from(own.text.len()).unwrap_or(u64::MAX);
            }
        }
        let mut lone = Scratch::with_capacity(jobs.len());
        for &(unit, task) in jobs.iter() {
            let name = asked.get(task).ok_or(SparseLintError::Unplanned)?.0;
            let plan = *units.list.get(unit).ok_or(SparseLintError::Unplanned)?;
            let scope = scope_with_module_bindings(
                scopes.get(unit).copied().flatten().ok_or(SparseLintError::Unscoped)?,
                items,
                unit,
                text,
                reads_bindings,
            );
            lone.push((unit, Lone { name, plan, scope, imports: blaze_lint::Run::default() }));
        }
        (lone, UnitHoles::Dense(units.holes))
    };
    let variants = if rules.runs(Rule::VariantCount) {
        let need_gather = if lone.is_empty() {
            false
        } else {
            let asked_bytes = lone
                .iter()
                .map(|&(_, one)| usize::try_from(one.plan.end.saturating_sub(one.plan.base)).unwrap_or(usize::MAX))
                .fold(0usize, usize::saturating_add);
            if asked_bytes < text.len() / 2 {
                let mut tok_buf = with alloc = alloc { Scratch::new() };
                lone.iter().any(|&(_, one)| {
                    let unit_holes = blaze_lint::holes_in(one.plan, holes.as_slice());
                    with alloc = alloc {
                        may_have_variant_count_site(text, one.plan, unit_holes, &mut tok_buf)
                    }
                })
            } else {
                true
            }
        };
        if need_gather {
            counts.variants_gathered += 1;
            Some(Variants::gather(text, alloc).map_err(|_| SparseLintError::Ungathered)?)
        } else {
            Some(Variants::new_in(alloc))
        }
    } else {
        None
    };
    let mut imports = Scratch::new();
    let mut import_bytes = Scratch::new();
    if rules.runs(Rule::UnusedImport) && lone.iter().any(|(unit, _)| is_top_level_use_unit(items, *unit)) {
        let mut found = Findings::new_in(alloc);
        blaze_lint::lint_file_imports(text, root_scope, alloc, &mut found).map_err(|_| SparseLintError::Unlinted)?;
        let mut msg = blaze_own::String::new_in(alloc);
        // Both the requested units and the import pass are in source order.
        let mut remaining = found.list.as_slice();
        let mut previous = None;
        for (unit, one) in lone.iter_mut() {
            if !is_top_level_use_unit(items, *unit) {
                continue;
            }
            if let Some((prior, run)) = previous {
                if prior == *unit {
                    one.imports = run;
                    continue;
                }
            }
            let UnitPlan { base, end, .. } = one.plan;
            let from = u32::try_from(imports.len()).map_err(|_| SparseLintError::Unlinted)?;
            while let Some((finding, rest)) = remaining.split_first() {
                if finding.range.start >= end {
                    break;
                }
                remaining = rest;
                if finding.range.start < base || finding.range.end > end {
                    continue;
                }
                msg.clear();
                blaze_lint::show_message(rules, text, &found, finding, &mut msg);
                let start = import_bytes.len();
                import_bytes.extend_from_slice(msg.as_bytes());
                let middle = import_bytes.len();
                let range = encode_finding(&found, finding, Span::new(base, end), |chunk| {
                    with alloc = alloc { import_bytes.extend_from_slice(chunk); }
                }).map_err(SparseLintError::Payload)?;
                imports.push(ImportRow { range, words: start..middle, fixes: middle..import_bytes.len() });
            }
            one.imports = blaze_lint::Run { from, to: u32::try_from(imports.len()).map_err(|_| SparseLintError::Unlinted)? };
            previous = Some((*unit, one.imports));
        }
    }
    Ok(PreparedUnits { jobs, lone, holes, variants, imports, import_bytes })
}

/// A driver-owned lint record. The lint pass writes findings first, then encodes
/// the payload and hashes its findings and messages before appending costs.
pub trait RecordSink<A: Allocator>: Send {
    fn new(name: Name, alloc: A) -> Self;
    fn finding(&mut self, rule: u16, range: (u32, u32), words: &str);
    fn fields(&mut self) -> (&mut Vec<u8, A>, &[u8], &mut ContentId);
}

/// The asked units of one file, linted by `rules` and what `marks` add to them (each rule whose
/// lint the crate denies, `sans-io-core` in a core): each its unit's number and record, or why
/// it failed, pushed on `did` in the order asked. Only what the asked units need is read
/// ([`LintCounts`]): each asked unit found by its place and checked by its name; its ancestors'
/// own texts walked once each with no rule for the scope each gives its child; the asked units'
/// own texts linted, split by `S` ([`Split`]); `variant-count`'s and `OwnHeads`' whole-file
/// facts only where a rule of the set reads them. A unit's source is not computed again: the
/// file's text was checked against the id the outline's keys were made from (rule 74).
/// `items` are the outline's entries (an outline's, or its stored record's: the planner's,
/// handed over, never outlined again); `chain_of` entry `i`'s chain (work.rs `item_chain`), by
/// which an asked unit is checked by its name.
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; a struct would be built at its one caller")]
pub fn lint_units_in<S: Split, A: Allocator + Copy + Send + Sync, R: RecordSink<A>>(
    cx: &bstd::cx::Cx,
    items: &[blaze_surface::Item],
    chain_of: &dyn Fn(usize) -> u64,
    text: &str,
    path: &str,
    file: ContentId,
    asked: &[AskedUnit],
    rules: &RuleSet,
    marks: RootMarks,
    alloc: Alloc<'_>,
    out_alloc: A,
    counts: &mut LintCounts,
    did: &mut Vec<Result<(usize, R), Why>, A>,
) -> Result<(), &'static str> {
    let marked = effective_rules(marks, *rules, path);
    let rules = &marked;
    let prepared = with alloc = alloc {
        prepare_units(items, chain_of, text, path, file, asked, rules, marks, counts)
    }.map_err(SparseLintError::as_str)?;
    let shared = prepared.shared(text, rules);
    // 4. The asked units linted, merged in unit order.
    let mut made: Vec<R, A> = Vec::with_capacity_in(prepared.lone.len(), out_alloc);
    match S::BATCH {
        Some(0) => return Err("zero lint batch size"),
        Some(batch) if prepared.lone.len() > batch => {
            let scope = cx.scope();
            let chunks = prepared.lone.chunks(batch);
            let mut running = Vec::with_capacity_in(chunks.len(), out_alloc);
            for chunk in chunks {
                running.push(scope.may_overlap("lint units, a batch of a file's", BATCH_FRAME, move |cx: &bstd::cx::Cx| {
                    let erased = blaze_own::Erased::new(cx.frame());
                    Ok::<_, core::convert::Infallible>(lint_batch::<A, R>(shared, chunk, erased.handle(), out_alloc))
                }));
            }
            counts.batches += u64::try_from(running.len()).unwrap_or(u64::MAX);
            let mut ran = Vec::with_capacity_in(running.len(), out_alloc);
            for handle in running.into_iter() {
                ran.push(handle.join(cx).map_err(|_| UNPOOLED));
            }
            scope.join(cx).map_err(|_| UNPOOLED)?;
            for one in ran.into_iter() {
                let (records, bytes) = one??;
                made.extend(records);
                counts.bytes_lexed += bytes;
            }
        }
        Some(_) | None => {
            let (records, bytes) = lint_batch::<A, R>(shared, &prepared.lone, alloc, out_alloc)?;
            made.extend(records);
            counts.bytes_lexed += bytes;
        }
    }
    counts.units_linted += u64::try_from(made.len()).unwrap_or(u64::MAX);
    // 5. Each answer in the order asked.
    let mut answers = with alloc = alloc {
        let mut answers = Scratch::with_capacity(asked.len());
        for _ in asked {
            answers.push(None);
        }
        answers
    };
    for (&(unit, task), record) in prepared.jobs.iter().zip(made) {
        if let Some(slot) = answers.get_mut(task) {
            *slot = Some((unit, record));
        }
    }
    for answer in answers.iter_mut() {
        did.push(answer.take().ok_or(Why::Refused { what: "a `Lint` part whose file holds no unit of its name at its place", rule: "blaze-cli lints.rs, lint_units_in" }));
    }
    Ok(())
}

/// The unit of `items` whose `Lint` part is `name` at `place`: the entry starting there (an
/// outline's entries start in pre-order, so their starts rise), or the file's unit at 0,
/// checked by its name ([`unit_name_of`], each entry's chain by `chain_of`). `None`: no unit of
/// that name starts there (its task fails by name).
fn unit_at(items: &[blaze_surface::Item], chain_of: &dyn Fn(usize) -> u64, file: ContentId, name: Name, place: u32) -> Option<usize> {
    let from = items.partition_point(|item| item.range.start < place);
    let entries = items[from..].iter().take_while(|item| item.range.start == place).enumerate().map(|(k, _)| from + k + 1);
    entries.chain((place == 0).then_some(0)).find(|&at| unit_name_of(file, at.checked_sub(1).map(chain_of)) == name)
}

/// Why [`lint_units_sparse`] could not finish linting a file's asked units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SparseLintError {
    Payload(&'static str),
    Unplanned,
    Unscoped,
    Unlinted,
    Ungathered,
    Unpooled,
}

impl SparseLintError {
    pub const fn as_str(self) -> &'static str {
        match self {
            SparseLintError::Payload(why) => why,
            SparseLintError::Unplanned => UNPLANNED,
            SparseLintError::Unscoped => UNSCOPED,
            SparseLintError::Unlinted => UNLINTED,
            SparseLintError::Ungathered => UNGATHERED,
            SparseLintError::Unpooled => UNPOOLED,
        }
    }
}

impl core::fmt::Display for SparseLintError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Findings, messages, and serialized fixes for a single non-clean lint unit.
pub struct SparseFound<A: Allocator> {
    pub findings: Vec<(u16, u32, u32, usize, usize), A>,
    pub words: Vec<u8, A>,
    pub fixes: Vec<u8, A>,
}

/// Sparse result of linting one asked unit (used by `engine_lints.rs`): carries the unit's index,
/// name, token/rule cost, and (ONLY when non-empty) its findings, message bytes, and serialized
/// fixes. Clean units perform zero output heap allocations and zero wasted per-unit hashing.
pub struct SparseUnit<A: Allocator> {
    pub unit: usize,
    pub name: Name,
    pub tokens: u32,
    pub cost: blaze_lint::Cost,
    pub found: Option<SparseFound<A>>,
}

/// Sparse twin of [`lint_units_in`] for `engine_lints.rs`: runs the exact same scope walk,
/// batching (`S`), and `LintCounts` accounting, but skips per-unit `Record` allocation
/// and `UNIT_OUT_DOMAIN` hashing for clean units and moves findings/words/fixes directly into
/// `did` with zero intermediate copies.
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; matches lint_units_in")]
pub fn lint_units_sparse<S: Split, A: Allocator + Copy + Send + Sync>(
    cx: &bstd::cx::Cx,
    items: &[blaze_surface::Item],
    chain_of: &dyn Fn(usize) -> u64,
    text: &str,
    path: &str,
    file: ContentId,
    asked: &[AskedUnit],
    rules: &RuleSet,
    marks: RootMarks,
    alloc: Alloc<'_>,
    out_alloc: A,
    counts: &mut LintCounts,
    did: &mut blaze_own::cap::Vec<Result<SparseUnit<A>, Why>>,
) -> Result<(), SparseLintError> {
    let marked = effective_rules(marks, *rules, path);
    let rules = &marked;
    let prepared = with alloc = alloc {
        prepare_units(items, chain_of, text, path, file, asked, rules, marks, counts)
    }?;
    let shared = prepared.shared(text, rules);
    let mut answers = with alloc = alloc {
        let mut answers = Scratch::with_capacity(asked.len());
        for _ in asked {
            answers.push(None);
        }
        answers
    };
    // Batches are joined in submission order, so each result goes straight to its task.
    let mut jobs = prepared.jobs.iter();
    let mut linted = 0usize;
    let mut accept = |units: Vec<SparseUnit<A>, A>| -> Result<(), SparseLintError> {
        linted += units.len();
        for (unit, &(_, task)) in units.into_iter().zip(jobs.by_ref()) {
            *answers.get_mut(task).ok_or(SparseLintError::Unplanned)? = Some(unit);
        }
        Ok(())
    };
    match S::BATCH {
        Some(0) => return Err(SparseLintError::Unpooled),
        Some(batch) if prepared.lone.len() > batch => {
            let scope = cx.scope();
            let chunks = prepared.lone.chunks(batch);
            let mut running = Vec::with_capacity_in(chunks.len(), out_alloc);
            for chunk in chunks {
                running.push(scope.may_overlap("lint units, a batch of a file's", BATCH_FRAME, move |cx: &bstd::cx::Cx| {
                    let erased = blaze_own::Erased::new(cx.frame());
                    Ok::<_, core::convert::Infallible>(lint_batch_sparse(shared, chunk, erased.handle(), out_alloc))
                }));
            }
            counts.batches += u64::try_from(running.len()).unwrap_or(u64::MAX);
            let mut ran = Vec::with_capacity_in(running.len(), out_alloc);
            for handle in running.into_iter() {
                ran.push(handle.join(cx).map_err(|_| SparseLintError::Unpooled));
            }
            scope.join(cx).map_err(|_| SparseLintError::Unpooled)?;
            for one in ran.into_iter() {
                let (units_out, bytes) = one??;
                accept(units_out)?;
                counts.bytes_lexed += bytes;
            }
        }
        Some(_) | None => {
            let (units_out, bytes) = lint_batch_sparse(shared, &prepared.lone, alloc, out_alloc)?;
            accept(units_out)?;
            counts.bytes_lexed += bytes;
        }
    }
    counts.units_linted += u64::try_from(linted).unwrap_or(u64::MAX);
    with alloc = alloc {
        for answer in answers.iter_mut() {
            did.push(answer.take().ok_or(Why::Refused { what: "a `Lint` part whose file holds no unit of its name at its place", rule: "blaze-cli lints.rs, lint_units_sparse" }));
        }
    }
    Ok(())
}

fn lint_batch_sparse<A: Allocator + Copy>(
    shared: Shared<'_>,
    lone: &[(usize, Lone)],
    alloc: Alloc<'_>,
    out_alloc: A,
) -> Result<(Vec<SparseUnit<A>, A>, u64), SparseLintError> {
    let mut out = Vec::with_capacity_in(lone.len(), out_alloc);
    let mut bytes = 0u64;
    let mut findings = Findings::new_in(alloc);
    let mut scratch = blaze_lint::Scratch::new_in(alloc);
    let mut msg = blaze_own::String::new_in(alloc);
    let mut fix_tmp = with alloc = alloc { Scratch::new() };
    for &(unit, one) in lone {
        let holes = blaze_lint::holes_in(one.plan, shared.holes);
        let own = blaze_lint::own_text(one.plan, holes, shared.text, alloc).map_err(|_| SparseLintError::Unlinted)?;
        findings.clear();
        let at = Geometry { base: one.plan.base, len: one.plan.end.saturating_sub(one.plan.base), holes };
        let linted = blaze_lint::lint_own_with(shared.rules, &own, one.scope, at, shared.variants, &mut scratch, &mut findings).map_err(|_| SparseLintError::Unlinted)?;
        let imports = shared.imports.unit(one.imports).map_err(SparseLintError::Payload)?;
        bytes += u64::try_from(own.text.len()).unwrap_or(u64::MAX);
        let run = linted.findings;
        let from = usize::try_from(run.from).map_err(|_| SparseLintError::Unlinted)?;
        let to = usize::try_from(run.to).map_err(|_| SparseLintError::Unlinted)?;
        let list = findings.list.get(from..to).ok_or(SparseLintError::Unlinted)?;
        if list.is_empty() && imports.rows.is_empty() {
            out.push(SparseUnit { unit, name: one.name, tokens: linted.tokens, cost: linted.cost, found: None });
            continue;
        }
        let capacity = list.len().checked_add(imports.rows.len()).ok_or(SparseLintError::Unlinted)?;
        let mut unit_findings = Vec::with_capacity_in(capacity, out_alloc);
        let mut words = Vec::new_in(out_alloc);
        for finding in list {
            msg.clear();
            blaze_lint::show_message(shared.rules, own.text.as_str(), &findings, finding, &mut msg);
            let first = words.len();
            words.extend_from_slice(msg.as_bytes());
            unit_findings.push((LINT_BASE + finding.rule().id(), finding.range.start, finding.range.end, first, words.len()));
        }
        for row in imports.rows {
            let first = words.len();
            words.extend_from_slice(imports.bytes.get(row.words.clone()).ok_or(SparseLintError::Unlinted)?);
            unit_findings.push((number_of(Rule::UnusedImport), row.range.start, row.range.end, first, words.len()));
        }
        fix_tmp.clear();
        payload(&findings, list, imports, |bytes| {
            with alloc = alloc { fix_tmp.extend_from_slice(bytes); }
        }).map_err(SparseLintError::Payload)?;
        let mut fixes = Vec::with_capacity_in(fix_tmp.len(), out_alloc);
        fixes.extend_from_slice(&fix_tmp);
        out.push(SparseUnit {
            unit,
            name: one.name,
            tokens: linted.tokens,
            cost: linted.cost,
            found: Some(SparseFound { findings: unit_findings, words, fixes }),
        });
    }
    Ok((out, bytes))
}

/// The units `lone` linted by `shared.rules` in `alloc`: each one's record, in order, and the
/// own bytes lexed. A function of its inputs alone, so a batch on a worker answers what the
/// file's own task would ([`Split`]).
fn lint_batch<A: Allocator + Copy, R: RecordSink<A>>(
    shared: Shared<'_>,
    lone: &[(usize, Lone)],
    alloc: Alloc<'_>,
    out_alloc: A,
) -> Result<(Vec<R, A>, u64), &'static str> {
    let mut records = Vec::with_capacity_in(lone.len(), out_alloc);
    let mut bytes = 0u64;
    let mut findings = Findings::new_in(alloc);
    let mut scratch = blaze_lint::Scratch::new_in(alloc);
    for &(_, one) in lone {
        let holes = blaze_lint::holes_in(one.plan, shared.holes);
        let own = blaze_lint::own_text(one.plan, holes, shared.text, alloc).map_err(|_| UNLINTED)?;
        findings.clear();
        let at = Geometry { base: one.plan.base, len: one.plan.end.saturating_sub(one.plan.base), holes };
        let linted = blaze_lint::lint_own_with(shared.rules, &own, one.scope, at, shared.variants, &mut scratch, &mut findings).map_err(|_| UNLINTED)?;
        let imports = shared.imports.unit(one.imports)?;
        bytes += u64::try_from(own.text.len()).unwrap_or(u64::MAX);
        records.push(record(one.name, shared.rules, own.text.as_str(), &findings, &linted, imports, out_alloc)?);
    }
    Ok((records, bytes))
}

/// A stored own range of a unit's record placed in its file as it is today: the unit found at
/// `start` (its item's start, the item found by its chain; `None`: the file's unit), and each of
/// its children's lengths given back to the places after it (blaze-lint `real_place`, walking
/// today's outline: rule 71). The unit's start and the range from it, as print.rs places a
/// finding; `None` when no entry starts there or its children do not walk (it is listed
/// unplaced, as a finding whose item is gone).
pub fn own_to_item(outline: &blaze_zir::file_items::Outline<'_>, start: Option<u32>, own: (u32, u32)) -> Option<(u32, (u32, u32))> {
    let items = outline.items();
    let (unit, base) = match start {
        None => (0, 0),
        Some(start) => {
            let at = items.partition_point(|item| item.range.start < start);
            (items.get(at).filter(|item| item.range.start == start).map(|_| at + 1)?, start)
        }
    };
    let place = |own: u32| {
        let mut holes = blaze_lint::ChildHoles::of(items, unit);
        let real = blaze_lint::real_place(holes.by_ref().map(|(_, hole)| hole), own);
        real.filter(|_| holes.bad.is_none())
    };
    Some((base, (place(own.0)?, place(own.1)?)))
}

/// One unit's record, named `name`: each finding of the pass `linted` (in `findings`) a drive
/// finding with its message's words; the payload the findings in the engine's form ([`payload`])
/// and then the pass's cost ([`COST_BYTES`]); the out a digest of the findings and words alone,
/// so a reader moves only when what it prints moves (a comment that adds a token moves the cost,
/// never the out).
fn record<A: Allocator + Copy, R: RecordSink<A>>(
    name: Name,
    rules: &RuleSet,
    item: &str,
    findings: &Findings<'_>,
    linted: &blaze_lint::Linted<'_>,
    imports: Imports<'_>,
    alloc: A,
) -> Result<R, &'static str> {
    let mut made = R::new(name, alloc);
    let run = linted.findings;
    let from = usize::try_from(run.from).map_err(|_| UNLINTED)?;
    let to = usize::try_from(run.to).map_err(|_| UNLINTED)?;
    let list = findings.list.get(from..to).ok_or(UNLINTED)?;
    for finding in list {
        let mut words = blaze_own::String::new_in(alloc);
        blaze_lint::show_message(rules, item, findings, finding, &mut words);
        made.finding(number_of(finding.rule()), (finding.range.start, finding.range.end), words.as_str());
    }
    for row in imports.rows {
        let words = core::str::from_utf8(imports.bytes.get(row.words.clone()).ok_or(UNLINTED)?).map_err(|_| UNLINTED)?;
        made.finding(number_of(Rule::UnusedImport), (row.range.start, row.range.end), words);
    }
    let (bytes, messages, out) = made.fields();
    payload(findings, list, imports, |chunk| bytes.extend_from_slice(chunk))?;
    let mut h = Hasher::new(UNIT_OUT_DOMAIN);
    h.update(bytes).update(messages);
    *out = h.finish();
    bytes.extend_from_slice(&linted.tokens.to_le_bytes());
    for sites in linted.cost.0 {
        bytes.extend_from_slice(&sites.to_le_bytes());
    }
    Ok(made)
}

/// The bytes a unit's cost takes at the end of its record's payload: its own tokens, then the
/// sites of each rule by id, each a little-endian `u32`.
pub const COST_BYTES: usize = 4 * (1 + Rule::COUNT);

/// A unit record's cost, read back from the end of its `payload` ([`record`]): its tokens and
/// each rule's sites. `None` for a payload shorter than a cost (not a unit's record).
pub fn cost_of(payload: &[u8]) -> Option<(u32, blaze_lint::Cost)> {
    let at = payload.len().checked_sub(COST_BYTES)?;
    let mut words = payload.get(at..)?.chunks_exact(4);
    let mut word = || Some(u32::from_le_bytes(words.next()?.try_into().ok()?));
    let tokens = word()?;
    let mut cost = blaze_lint::Cost::NONE;
    for sites in &mut cost.0 {
        *sites = word()?;
    }
    Some((tokens, cost))
}

/// A unit record's findings in the engine's form ([`payload`]), its `payload` before the cost:
/// what its file's lint record keeps of it (engine_lints.rs `file_record`). `None` for a
/// payload shorter than a cost.
pub fn fixes_of(payload: &[u8]) -> Option<&[u8]> {
    payload.len().checked_sub(COST_BYTES).map(|at| &payload[..at])
}

/// The engine's findings `list` as bytes (each little-endian): their count; then each finding's
/// template, range and fixes, each fix its edits, each edit its range and replacement text, every
/// range one of the unit's OWN text (a reader places it as [`own_to_item`] does). What `--fix`
/// is to read back to apply a fix (blaze-lint `apply`; nothing reads it yet); the drive's
/// findings hold only the words.
fn payload(findings: &Findings<'_>, list: &[blaze_lint::Finding], imports: Imports<'_>, mut append: impl FnMut(&[u8])) -> Result<(), &'static str> {
    let total = list.len().checked_add(imports.rows.len()).ok_or(UNLINTED)?;
    append(&payload_count(total)?);
    for finding in list {
        encode_finding(findings, finding, Span::new(0, u32::MAX), &mut append)?;
    }
    for row in imports.rows {
        append(imports.bytes.get(row.fixes.clone()).ok_or(UNLINTED)?);
    }
    Ok(())
}

fn payload_count(len: usize) -> Result<[u8; 4], &'static str> {
    u32::try_from(len).map(u32::to_le_bytes).map_err(|_| "lint payload length exceeds u32")
}

fn encode_finding(
    findings: &Findings<'_>,
    finding: &blaze_lint::Finding,
    unit: Span,
    mut append: impl FnMut(&[u8]),
) -> Result<Span, &'static str> {
    let range = Span::new(
        finding.range.start.checked_sub(unit.start).ok_or(UNLINTED)?,
        finding.range.end.checked_sub(unit.start).ok_or(UNLINTED)?,
    );
    append(&finding.template.id().to_le_bytes());
    append(&range.start.to_le_bytes());
    append(&range.end.to_le_bytes());
    let fixes = findings.fixes_of(finding);
    append(&payload_count(fixes.len())?);
    for fix in fixes {
        let edits = findings.edits_of(fix);
        append(&payload_count(edits.len())?);
        for edit in edits {
            // A whole-line removal can include indentation and a trailing newline
            // outside the use item. Only its intersection belongs in this record.
            let start = edit.range.start.max(unit.start);
            let end = edit.range.end.min(unit.end);
            if start > end {
                return Err(UNLINTED);
            }
            let text = findings.text_of(edit);
            append(&(start - unit.start).to_le_bytes());
            append(&(end - unit.start).to_le_bytes());
            append(&payload_count(text.len())?);
            append(text.as_bytes());
        }
    }
    Ok(range)
}

#[cfg(test)]
mod tests {
    use std::alloc::Global;
    use super::{
        Alloc, AskedUnit, ContentId, FileIn, Findings, Hasher, LINT_BASE, Level,
        LintCounts, Lints, Locate, Name, OwnHeads, Part, RootMarks, Rule, RuleSet, Scope,
        Scratch, Serial, SparseUnit, Step, StepError, Structural, TestBits, UNIT_SOURCE_DOMAIN,
        UnitKey, Units, Variants, Vec, Why, effective_rules, file_lints_name,
        file_may_have_variant_count, file_part, file_scope, file_scope_in, geometry,
        is_top_level_use_unit, level_in, lint_units_sparse, lints_of, marks_in, marks_of,
        number_of, parts_in, reads_own_heads, rule_of, scope_with_module_bindings, unit_name,
        unit_name_of,
    };

    // The planner and the reader must use the same chain. Only the CLI
    // applies its record domain to the outline digest.
    fn item_chain(outline: &blaze_zir::file_items::Outline<'_>, item: &blaze_surface::Item, text: &str) -> u64 {
        let [a, b, c, d, e, f, g, h, ..] = blaze_zir::item_chain(outline, item, text).0;
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }

    /// Expected: "test lints::tests::the_step_is_read_and_a_bad_one_is_refused_by_name ... ok".
    #[test]
    fn the_step_is_read_and_a_bad_one_is_refused_by_name() {
        let lints_of = |manifest: &str| lints_of(manifest, Global);
        let step_of = |manifest: &str| lints_of(manifest).map(|lints| lints.step);
        assert_eq!(step_of("[workspace]\nmembers = []\n"), Ok(Step::Rust));
        assert_eq!(lints_of("[workspace]\nmembers = []\n"), Ok(Lints::NONE));
        assert_eq!(step_of("[workspace.metadata.blaze]\nlints = \"strict\"\n"), Ok(Step::Strict));
        assert!(matches!(step_of("[workspace.metadata.blaze]\nlints = \"strct\"\n"), Err(StepError::NoSuchStep { line: 2, .. })));
        assert!(matches!(step_of("[workspace.metadata.blaze]\nlints = 3\n"), Err(StepError::NotAString { .. })));
        assert_eq!(rule_of(LINT_BASE + Rule::Stops.id()), Some(Rule::Stops));
        assert_eq!(rule_of(1), None);

        // `lints-add`: two names read and run beside the step's rules, and the rule set's id (in
        // the `FileItems` and `Lint` tools) moves with them, so an edit of the key relints.
        let heap = Rule::from_name("ambient-heap").unwrap_or_else(|| panic!("`ambient-heap` is a rule"));
        let no_async = Rule::from_name("no-async").unwrap_or_else(|| panic!("`no-async` is a rule"));
        let added = lints_of("[workspace.metadata.blaze]\nlints = \"strict\"\nlints-add = [\"ambient-heap\", \"no-async\"]\n").unwrap_or_else(|error| panic!("two rules added: {error:?}"));
        assert_eq!(added, Lints { step: Step::Strict, rules: Step::Strict.rules().with(heap).with(no_async) });
        assert!(added.rules.runs(heap) && added.rules.runs(no_async) && !Step::Strict.rules().runs(heap));
        assert_ne!(added.rules.id(), Step::Strict.rules().id(), "`lints-add` moves the rule set's id");
        // No step named: the empty set and the named rules.
        let alone = lints_of("[workspace.metadata.blaze]\nlints-add = [\"no-async\"]\n").unwrap_or_else(|error| panic!("one rule added: {error:?}"));
        assert_eq!(alone, Lints { step: Step::Rust, rules: Step::Rust.rules().with(no_async) });
        assert_ne!(alone.rules.id(), Lints::NONE.rules.id());
        // An unknown name is refused naming the word and its line; nothing is skipped.
        let unknown = lints_of("[workspace.metadata.blaze]\nlints-add = [\"no-async\",\n  \"ambient-heep\"]\n");
        assert!(matches!(&unknown, Err(StepError::NoSuchRule { line: 3, word, .. }) if *word == "ambient-heep"), "{unknown:?}");
        assert!(matches!(lints_of("[workspace.metadata.blaze]\nlints-add = [3]\n"), Err(StepError::AddNotAString { line: 2, .. })));
        assert!(matches!(lints_of("[workspace.metadata.blaze]\nlints-add = \"no-async\"\n"), Err(StepError::AddNotAnArray { line: 2, .. })));
    }

    /// Expected: "test lints::tests::a_crates_marks_reach_its_rules_levels_and_keys ... ok".
    #[test]
    fn a_crates_marks_reach_its_rules_levels_and_keys() {
        let root = "#![no_std]\n#![blaze::sans_io]\n#![deny(blaze::std_use)]\n\nmod m;\n";
        let module = "//! A module of the core.\nfn f() {}\n";
        let marks = marks_of(root, module);
        assert!(marks.sans_io && marks.denies(Rule::Ambient));
        // The crate's deny makes its own finding an error; another crate's stays the step's.
        let ambient = number_of(Rule::Ambient);
        assert_eq!(level_in(Step::Strict, marks, ambient), Level::Error);
        assert_eq!(level_in(Step::Strict, RootMarks::NONE, ambient), Step::Strict.levels().of(Rule::Ambient));
        assert_eq!(level_in(Step::Strict, marks_of("", module), ambient), level_in(Step::Strict, RootMarks::NONE, ambient));
        // A core's files are in the core, and the core's rule runs there.
        assert!(marks.scope(file_scope("crates/c/src/m.rs")).sans_io);
        assert!(file_scope_in(marks, "crates/c/src/m.rs", module).sans_io);
        // The file's own facts reach its scope: its crate's statics, and in a core (the one place
        // a rule reads it) a declared `mod io`. Outside a core no lex is made for it.
        let facts = file_scope_in(RootMarks::NONE, "crates/blaze-trace/src/record.rs", "mod io;\n");
        assert!(facts.own_heads == OwnHeads::NONE && facts.statics != 0);
        assert!(!reads_own_heads(RootMarks::NONE, "crates/blaze-trace/src/record.rs"));
        let core = file_scope_in(marks_of(root, "mod io;\n"), "crates/c/src/m.rs", "mod io;\n");
        assert!(core.own_heads != OwnHeads::NONE, "a core's file reads its own heads");
        assert!(marks.rules(Step::Rust.rules()).runs(Rule::SansIoCore));
        // The marks are in the key: a unit of a marked file is not the unmarked one's.
        assert_ne!(marks.key(), marks_of("", module).key());
        // Same-slice fast path matches joining `RootMarks::read` with itself.
        assert_eq!(marks_of(root, root), RootMarks::read(root).inherited().under(RootMarks::read(root)));
    }

    /// A crate root's lint levels are an input of every unit of its module files, and nothing
    /// else of the root's text is: the unit's key (its `Lint` part's source, [`Structural`])
    /// moves when the root's deny line does and stands when the root gains an item. Taking the
    /// file's levels alone in blaze-lint's `RootMarks::join` flips the first two asserts; keying
    /// by the root's text instead of `RootMarks::key` flips the third; keeping the root's file
    /// marks in `RootMarks::inherited` flips the fourth.
    /// Expected: "test lints::tests::the_root_levels_key_every_file_of_its_crate ... ok".
    #[test]
    fn the_root_levels_key_every_file_of_its_crate() {
        let module = "use std::fs;\npub fn f() {}\n";
        let path = "crates/c/src/m.rs";
        let file = ContentId::of("lints root levels key test", path.as_bytes());
        let alloc = blaze_own::testing::heap().alloc();
        let outline = blaze_zir::file_items::outline(module, blaze_surface::Edition::E2024, alloc);
        let rules = Step::Strict.rules();
        let keys = |root: &str| {
            let mut parts = Vec::new_in(Global);
            parts_in(&outline, module, path, file, marks_of(root, module), &rules, alloc, &mut parts, item_chain).unwrap_or_else(|error| panic!("lint parts: {error:?}"));
            parts.iter().map(|part| part.locate).collect::<std::vec::Vec<_>>()
        };
        let denied = "#![no_std]\n#![deny(blaze::std_use)]\n\nmod m;\n";
        assert_ne!(keys(denied), keys("#![no_std]\n\nmod m;\n"), "the root's deny is an input of its module's units");
        assert_ne!(keys(denied), keys("#![no_std]\n#![allow(blaze::std_use)]\n\nmod m;\n"));
        assert_eq!(keys(denied), keys("//! Docs.\n#![no_std]\n#![deny(blaze::std_use)]\n\nmod m;\npub fn g() {}\n"), "the root's other text is not");
        // The root's file mark is not inherited: no input of the module's units.
        assert_eq!(keys(denied), keys("#![no_std]\n#![blaze::host_glue]\n#![deny(blaze::std_use)]\n\nmod m;\n"));
        // What prints: the module's `std::` finding is an error under the root's deny.
        assert_eq!(level_in(Step::Strict, marks_of(denied, module), number_of(Rule::Ambient)), Level::Error);
        assert_eq!(level_in(Step::Strict, marks_in(FileIn::CrateRoot, module), number_of(Rule::Ambient)), Step::Strict.levels().of(Rule::Ambient));
    }

    #[test]
    fn file_scope_matches_all_path_shapes_without_alloc() {
        assert_eq!(file_scope("app/src/lib.rs"), Scope::file(TestBits::NONE, false, false));
        assert_eq!(file_scope("app/src/main.rs"), Scope::file(TestBits::NONE, true, false));
        assert_eq!(file_scope("app/src/bin/tool.rs"), Scope::file(TestBits::NONE, true, false));
        assert_eq!(file_scope("app/src/bin/tool/main.rs"), Scope::file(TestBits::NONE, true, false));
        assert_eq!(file_scope("app/examples/demo.rs"), Scope::file(TestBits::NONE, true, false));
        assert_eq!(file_scope("app/examples/demo/main.rs"), Scope::file(TestBits::NONE, true, false));
        assert_eq!(file_scope("app/tests/it.rs"), Scope::file(TestBits::CFG, false, false));
        assert_eq!(file_scope("app/benches/b.rs"), Scope::file(TestBits::CFG, false, false));
        assert_eq!(file_scope("app/src/tests.rs"), Scope::file(TestBits::CFG, false, false));
        assert_eq!(file_scope("app/src/test.rs"), Scope::file(TestBits::CFG, false, false));
        assert_eq!(file_scope("app/build.rs"), Scope::file(TestBits::NONE, false, true));
        assert_eq!(file_scope("app/src/build.rs"), Scope::file(TestBits::NONE, false, false));
        assert_eq!(file_scope("build.rs"), Scope::file(TestBits::NONE, false, false));
    }

    /// Sparse 1-unit lint on a large synthetic multi-enum file must match full-file lint
    /// byte-for-byte (unit, name, tokens, cost, findings, words, fixes) while skipping
    /// whole-file `Variants::gather` when the asked unit has no counting site and never running
    /// whole-file `UnusedImport` on non-`use` units.
    #[test]
    fn sparse_single_unit_lint_matches_full_file_on_large_multi_enum_file() {
        use bstd::io::{Io, Limits, SimWorld};

        type SparseSnap = (
            usize,
            Name,
            u32,
            blaze_lint::Cost,
            Option<(Vec<(u16, u32, u32, usize, usize), Global>, Vec<u8, Global>, Vec<u8, Global>)>,
        );

        let snap = |res: Result<SparseUnit<Global>, Why>| -> SparseSnap {
            let u = res.unwrap_or_else(|error| panic!("unit linted: {error:?}"));
            let found = u.found.map(|f| (f.findings, f.words, f.fixes));
            (u.unit, u.name, u.tokens, u.cost, found)
        };

        let mut text = std::string::String::from(
            "//! Synthetic large multi-enum module.\n\
             use core::fmt::Display;\n\
             use core::fmt::Debug;\n\
             pub enum Three { A, B, C }\n\
             pub enum Five { A, B, C, D, E }\n\
             pub enum Seven { A, B, C, D, E, F, G }\n\
             pub const SITE_CONST: usize = 3;\n\
             pub struct Big;\n\
             impl Big {\n",
        );
        for i in 0..200usize {
            if i == 100 {
                text.push_str(
                    "    pub fn refuse_user(&self, n: u32) -> u32 {\n\
                         let x = 5;\n\
                         for _ in 0..=7 {}\n\
                         let _ = 0..7 + 1;\n\
                         x + n\n\
                     }\n",
                );
            } else if i == 110 {
                text.push_str("    pub fn site_array(&self) -> [u8; 5] { [0u8; 5] }\n");
            } else if i == 120 {
                text.push_str("    pub fn site_range(&self) { for _ in 0..7 {} }\n");
            } else {
                text.push_str(&std::format!("    pub fn f{i:03}(&self, n: u32) -> u32 {{ n + 1 }}\n"));
            }
        }
        text.push_str("}\n");

        let io = Io::simulated(SimWorld::new(101, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|error| panic!("root context: {error:?}"));
        let alloc = blaze_own::testing::heap().alloc();
        let path = "app/src/big.rs";
        let file = ContentId::of("lints sparse multi enum test", path.as_bytes());
        let outline = blaze_zir::file_items::outline(&text, blaze_surface::Edition::E2024, alloc);
        let items = outline.items();
        let chain_of = |at: usize| item_chain(&outline, &items[at], &text);
        let marks = marks_of(&text, &text);
        let rules = Step::Strict.rules().with(Rule::UnusedImport);

        let mut parts = Vec::new_in(Global);
        parts_in(&outline, &text, path, file, marks, &rules, alloc, &mut parts, item_chain).unwrap_or_else(|error| panic!("lint parts: {error:?}"));
        let whole = file_lints_name(file);
        let all_asked: std::vec::Vec<AskedUnit> = parts.iter().filter(|p| p.name != whole).map(|p| (p.name, p.place)).collect();

        let mut full_counts = LintCounts::default();
        let mut full_did = with alloc = alloc { Scratch::with_capacity(all_asked.len()) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &all_asked, &rules, marks, alloc, Global, &mut full_counts, &mut full_did)
            .unwrap_or_else(|error| panic!("full lint: {error:?}"));
        let full_snaps: std::vec::Vec<SparseSnap> = full_did.into_iter().map(snap).collect();
        assert_eq!(full_counts.variants_gathered, 1, "full-file lint gathers variants once");

        let find_asked = |needle: &str| -> (AskedUnit, &SparseSnap) {
            let start = u32::try_from(text.find(needle).unwrap_or_else(|| panic!("needle present"))).unwrap_or_else(|error| panic!("u32 offset: {error:?}"));
            let idx = all_asked
                .iter()
                .enumerate()
                .position(|(i, &(_, place))| place == start && full_snaps[i].0 > 0)
                .unwrap_or_else(|| panic!("asked item unit at needle"));
            (all_asked[idx], &full_snaps[idx])
        };

        // 1. Plain method containing decoys (`let x = 5`, `0..=7`, `0..7 + 1`) and substring `"use"`:
        //    byte-identical to full-file lint AND skips whole-file `Variants::gather`.
        let (asked_plain, full_plain) = find_asked("pub fn refuse_user");
        let mut counts = LintCounts::default();
        let mut did = with alloc = alloc { Scratch::with_capacity(1) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &[asked_plain], &rules, marks, alloc, Global, &mut counts, &mut did)
            .unwrap_or_else(|error| panic!("sparse plain lint: {error:?}"));
        let got_plain = snap(did.pop().unwrap_or_else(|| panic!("one answer")));
        assert_eq!(&got_plain, full_plain, "sparse plain unit must match full-file lint byte-for-byte");
        assert_eq!(counts.variants_gathered, 0, "non-site unit must skip whole-file Variants::gather");
        assert_eq!((counts.units_walked, counts.units_linted), (2, 1));

        // 2. Method with array counting site `[0u8; 5]`: gathers variants and matches full-file lint.
        let (asked_array, full_array) = find_asked("pub fn site_array");
        let mut counts = LintCounts::default();
        let mut did = with alloc = alloc { Scratch::with_capacity(1) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &[asked_array], &rules, marks, alloc, Global, &mut counts, &mut did)
            .unwrap_or_else(|error| panic!("sparse array site lint: {error:?}"));
        let got_array = snap(did.pop().unwrap_or_else(|| panic!("one answer")));
        assert_eq!(&got_array, full_array, "sparse array-site unit must match full-file lint byte-for-byte");
        assert_eq!(counts.variants_gathered, 1);
        assert!(
            got_array.4.as_ref().is_some_and(|f| f.0.iter().any(|row| row.0 == number_of(Rule::VariantCount))),
            "array site must emit VariantCount finding"
        );

        // 3. Method with range counting site `0..7`: gathers variants and matches full-file lint.
        let (asked_range, full_range) = find_asked("pub fn site_range");
        let mut counts = LintCounts::default();
        let mut did = with alloc = alloc { Scratch::with_capacity(1) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &[asked_range], &rules, marks, alloc, Global, &mut counts, &mut did)
            .unwrap_or_else(|error| panic!("sparse range site lint: {error:?}"));
        let got_range = snap(did.pop().unwrap_or_else(|| panic!("one answer")));
        assert_eq!(&got_range, full_range, "sparse range-site unit must match full-file lint byte-for-byte");
        assert_eq!(counts.variants_gathered, 1);
        assert!(
            got_range.4.as_ref().is_some_and(|f| f.0.iter().any(|row| row.0 == number_of(Rule::VariantCount))),
            "range site must emit VariantCount finding"
        );

        // 4. Top-level `const` counting site `const SITE_CONST: usize = 3;`: matches full-file lint.
        let (asked_const, full_const) = find_asked("pub const SITE_CONST");
        let mut counts = LintCounts::default();
        let mut did = with alloc = alloc { Scratch::with_capacity(1) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &[asked_const], &rules, marks, alloc, Global, &mut counts, &mut did)
            .unwrap_or_else(|error| panic!("sparse const site lint: {error:?}"));
        let got_const = snap(did.pop().unwrap_or_else(|| panic!("one answer")));
        assert_eq!(&got_const, full_const, "sparse const-site unit must match full-file lint byte-for-byte");
        assert_eq!(counts.variants_gathered, 1);
        assert!(
            got_const.4.as_ref().is_some_and(|f| f.0.iter().any(|row| row.0 == number_of(Rule::VariantCount))),
            "const site must emit VariantCount finding"
        );

        // 5. Top-level unused `use` item: matches full-file lint and skips Variants::gather.
        let (asked_use, full_use) = find_asked("use core::fmt::Debug;");
        let mut counts = LintCounts::default();
        let mut did = with alloc = alloc { Scratch::with_capacity(1) };
        lint_units_sparse::<Serial, Global>(&cx, items, &chain_of, &text, path, file, &[asked_use], &rules, marks, alloc, Global, &mut counts, &mut did)
            .unwrap_or_else(|error| panic!("sparse use lint: {error:?}"));
        let got_use = snap(did.pop().unwrap_or_else(|| panic!("one answer")));
        assert_eq!(&got_use, full_use, "sparse top-level use unit must match full-file lint byte-for-byte");
        assert_eq!(counts.variants_gathered, 0);
        assert!(
            got_use.4.as_ref().is_some_and(|f| f.0.iter().any(|row| {
                row.0 == number_of(Rule::UnusedImport) && (row.1, row.2) == (15, 20)
                    && f.1.get(row.3..row.4).is_some_and(|words| words.windows(7).any(|w| w == b"`Debug`"))
            })),
            "the second import must carry its own unit-relative range and message"
        );
    }

    #[test]
    fn core_compiler_crates_enforce_complexity_lints_deny_by_default() {
        let core = effective_rules(RootMarks::NONE, Step::Rust.rules(), "crates/blaze-emit/src/opt/misel.rs");
        let ext = effective_rules(RootMarks::NONE, Step::Rust.rules(), "examples/hello/src/main.rs");
        for rule in Rule::COMPLEXITY_DENY {
            assert!(core.runs(rule), "core compiler crate must run {}", rule.name());
            assert!(!ext.runs(rule), "non-core crate under Step::Rust stays opt-in for {}", rule.name());
            assert_eq!(level_in(Step::Rust, RootMarks::NONE, number_of(rule)), Level::Error);
        }
    }

    /// Outline-time `parts_with` skipping `Variants::gather` when `file_may_have_variant_count` is
    /// false and skipping `lint_own_with` on leaf units must produce 100% byte-identical `Part`
    /// lists (names, source keys, places) compared to unconditionally running full `Variants::gather`
    /// and `lint_own_with` on every unit.
    #[test]
    fn parts_with_fast_path_matches_full_lex_byte_for_byte() {
        fn full_reference<'a>(
            outline: &blaze_zir::file_items::Outline<'_>,
            text: &str,
            path: &str,
            file: ContentId,
            marks: RootMarks,
            rules: &RuleSet,
        ) -> Scratch<'a, Part> using alloc: Alloc<'a> {
            let units = Units::plan(outline.items(), text.len(), alloc).unwrap_or_else(|error| panic!("plan: {error:?}"));
            let marked = effective_rules(marks, *rules, path);
            let digest = marked.runs(Rule::UnusedImport).then(|| ContentId::of(blaze_zir::FILE_ITEMS_DOMAIN, text.as_bytes()));
            let reads_bindings = marked.reads_module_bindings();
            let none = RuleSet::only(&[]);
            let count = units.list.len();
            let mut scopes = Scratch::with_capacity(count);
            scopes.resize(count, file_scope_in(marks, path, text));
            let variants = marked.runs(Rule::VariantCount).then(|| Variants::gather(text, alloc).unwrap_or_else(|error| panic!("gather: {error:?}")));
            let mut findings = Findings::new_in(alloc);
            let mut scratch = blaze_lint::Scratch::new_in(alloc);
            let mut out = Scratch::with_capacity(count + 1);
            for at in 0..count {
                let own = units.own(at, text, alloc).unwrap_or_else(|error| panic!("own: {error:?}"));
                let scope = scope_with_module_bindings(scopes[at], outline.items(), at, text, reads_bindings);
                findings.clear();
                let linted = blaze_lint::lint_own_with(&none, &own, scope, geometry(&units, at), None, &mut scratch, &mut findings).unwrap_or_else(|error| panic!("lint: {error:?}"));
                for (child, given) in units.children_of(at).iter().zip(linted.children.iter()) {
                    let idx = usize::try_from(*child).unwrap_or_else(|error| panic!("u32 index: {error:?}"));
                    scopes[idx] = *given;
                }
                let mut source = Structural::source(&units, at, text, &own, scope, marks, variants.as_ref()).unwrap_or_else(|error| panic!("lint source: {error:?}"));
                if let Some(whole) = digest.filter(|_| is_top_level_use_unit(outline.items(), at)) {
                    let mut h = Hasher::new(UNIT_SOURCE_DOMAIN);
                    h.update(&source.0).update(&whole.0);
                    source = h.finish();
                }
                out.push(Part { name: unit_name(file, outline, at, text, item_chain), locate: Locate::Source(source), place: units.list[at].base });
            }
            let whole = file_part(file, &out).unwrap_or_else(|| panic!("lint file part"));
            out.push(whole);
            out
        }

        let alloc = blaze_own::testing::heap().alloc();
        let rules = Step::Strict.rules().with(Rule::UnusedImport).with(Rule::VariantCount);
        let cases: [(&str, &str, bool); 4] = [
            (
                "app/src/no_enums.rs",
                "use core::fmt::Debug;\n\
                 pub struct S;\n\
                 impl S {\n\
                     // SAFETY: trivial\n\
                     #[warn(dead_code)]\n\
                     pub unsafe fn a(&self) -> u32 { 10 }\n\
                     // clone: small handle\n\
                     pub fn b(&self) -> u32 { 20 }\n\
                 }\n\
                 #[cfg(test)]\n\
                 mod tests {\n\
                     #[test]\n\
                     fn t() { let _ = [0u8; 5]; }\n\
                 }\n",
                false,
            ),
            (
                "app/src/enum_no_sites.rs",
                "pub enum Small { A, B, C, D }\n\
                 pub fn f(x: u8) -> u8 { x + 1 + 2 }\n",
                false,
            ),
            (
                "app/src/enum_with_sites.rs",
                "pub enum Kind { A, B, C, D }\n\
                 pub const COUNT: usize = 4;\n\
                 pub fn make() -> [u8; 4] { [0; 4] }\n\
                 pub fn range() { for _ in 0..4 {} }\n",
                true,
            ),
            (
                "app/src/cfg_test_inner.rs",
                "#![cfg(test)]\n\
                 use core::mem;\n\
                 pub trait T { fn m(&self) -> usize { 1 } }\n\
                 pub fn helper() -> usize { 42 }\n",
                false,
            ),
        ];
        for (path, text, expect_variants_prescreen) in cases {
            assert_eq!(file_may_have_variant_count(text), expect_variants_prescreen, "pre-screen mismatch for {path}");
            let file = ContentId::of("parts_with fast path test", path.as_bytes());
            let outline = blaze_zir::file_items::outline(text, blaze_surface::Edition::E2024, alloc);
            let marks = marks_of(text, text);
            let mut got = Vec::new_in(alloc);
            parts_in(&outline, text, path, file, marks, &rules, alloc, &mut got, item_chain).unwrap_or_else(|error| panic!("parts_in: {error:?}"));
            let want = with alloc = alloc { full_reference(&outline, text, path, file, marks, &rules) };
            assert_eq!(got.as_slice(), want.as_slice(), "parts_with mismatch for {path}");
            got.clear();
            let verified = super::LintFile::Verified {
                subject: file,
                digest: ContentId::of(blaze_zir::FILE_ITEMS_DOMAIN, text.as_bytes()),
            };
            assert_eq!(parts_in(&outline, text, path, verified, marks, &rules, alloc, &mut got, item_chain), Ok(()));
            assert_eq!(got.as_slice(), want.as_slice(), "verified digest mismatch for {path}");
        }
    }

    /// Regression for PR #3014 P2: production item-grain `lint_units_sparse` + `parts_in` must
    /// preserve `use bstd::url;` across sibling items (0 findings), flag bare `url::Url::parse`
    /// when `use bstd::url;` is absent (1 finding), and move `fn f`'s `Part` key when the import
    /// changes (rule 21).
    #[test]
    fn item_grain_prefer_bstd_battery_respects_file_imports_and_keys() {
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(107, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|error| panic!("root context: {error:?}"));
        let alloc = blaze_own::testing::heap().alloc();
        let path = "app/src/fetch.rs";
        let file = ContentId::of("lints battery bound test", path.as_bytes());
        let with_use = "use bstd::url;\n\nfn f() {\n    let _ = url::Url::parse(\"https://example.com\");\n}\n";
        let without_use = "fn f() {\n    let _ = url::Url::parse(\"https://example.com\");\n}\n";

        let run = |src: &str, rule: Rule| -> (Locate, usize) {
            let rules = if rule == Rule::AmbientHeap { RuleSet::only(&[rule]) } else { Step::Suggest.rules() };
            let outline = blaze_zir::file_items::outline(src, blaze_surface::Edition::E2024, alloc);
            let items = outline.items();
            let chain_of = |at: usize| item_chain(&outline, &items[at], src);
            let marks = marks_of(src, src);
            let mut parts = Vec::new_in(Global);
            parts_in(&outline, src, path, file, marks, &rules, alloc, &mut parts, item_chain).unwrap_or_else(|error| panic!("parts_in: {error:?}"));
            let fn_start = u32::try_from(src.find("fn f()").unwrap_or_else(|| panic!("fn f"))).unwrap_or_else(|error| panic!("u32: {error:?}"));
            let file_unit_name = unit_name_of(file, None);
            let fn_part = parts
                .iter()
                .find(|p| p.place == fn_start && p.name != file_unit_name)
                .copied()
                .unwrap_or_else(|| panic!("fn f part"));
            let mut counts = LintCounts::default();
            let mut did = with alloc = alloc { Scratch::with_capacity(1) };
            lint_units_sparse::<Serial, Global>(
                &cx,
                items,
                &chain_of,
                src,
                path,
                file,
                &[(fn_part.name, fn_part.place)],
                &rules,
                marks,
                alloc,
                Global,
                &mut counts,
                &mut did,
            )
            .unwrap_or_else(|error| panic!("lint_units_sparse: {error:?}"));
            let unit = did.pop().unwrap_or_else(|| panic!("one answer")).unwrap_or_else(|error| panic!("unit ok: {error:?}"));
            let hits = unit
                .found
                .map_or(0, |f| f.findings.iter().filter(|row| row.0 == number_of(rule)).count());
            (fn_part.locate, hits)
        };

        let (key_with, hits_with) = run(with_use, Rule::PreferBstdBattery);
        let (key_without, hits_without) = run(without_use, Rule::PreferBstdBattery);
        assert_eq!(hits_with, 0, "file-level `use bstd::url;` must suppress bare `url::Url` in item-grain lint");
        assert_eq!(hits_without, 1, "bare `url::Url` without `use bstd::url;` must emit 1 prefer-bstd-battery finding");
        assert_ne!(key_with, key_without, "changing `battery_bound` must invalidate `fn f`'s unit cache key");

        // Ask only for f. Extra siblings switch prepare_units from the dense to the sparse path.
        for siblings in ["", "fn a() {} fn b() {} fn c() {} fn d() {} fn e() {} fn g() {} fn h() {}"] {
            let check = |import: &str| {
                let src = std::format!("use {import};\nfn f() {{ let v = Vec::new(); }}\n{siblings}");
                run(&src, Rule::AmbientHeap)
            };
            let (cap_key, cap_hits) = check("blaze_own::cap::Vec");
            let (std_key, std_hits) = check("std::vec::Vec");
            assert_eq!((cap_hits, std_hits), (0, 1));
            assert_ne!(cap_key, std_key, "a changed collection binding invalidates f's key");
        }
    }
}
