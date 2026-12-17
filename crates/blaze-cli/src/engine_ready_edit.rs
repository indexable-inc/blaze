//! THE EDIT'S PLANNER (D187): which tasks an edit of checkout files enters, found forward from
//! what moved, over the stored answer read in place. It replaces, for an edit the stored answer
//! certifies everywhere else, the planner loops (engine_seeds.rs, engine_check.rs's pipelined
//! loop, engine_heads.rs `complete`) and every producer-header read (pages/headers.rs): a row is
//! found on its own page (`page_of`), never through a header shard.
//!
//! The steps, each a function here so the dry run (engine_dry.rs) and the `Ready` edit path
//! share one home (rule 30):
//!
//! 1. [`moved_cells`]: an outlined file's cells today against the ones its stored row defines
//!    (a cell gone is [`ABSENT`] today, a new one was [`ABSENT`]).
//! 2. [`keyed`]: the parts whose source moved (a body, a signature, a lint unit): entered by
//!    their keys whatever their reads say. A part new today has no row yet.
//! 3. [`readers`]: each moved cell's readers, from the readers section of the cell's own page.
//! 4. [`forward`]: each woken task's stored read list scanned; it enters when a read of a moved
//!    cell saw another digest than today's. A read of a cell the edit did not move holds its
//!    stored digest by the precondition (the answer certifies every other file), so it is not
//!    looked up. Woken tasks times their reads: never a sweep.
//!
//! What an entering task then defines can move more cells (a signature edit moves its head's
//! cell): the Ready driver's merge finds those readers the same way, on the pages of the tasks
//! it merged ([`readers`] again, one wave at a time), so this planner never guesses a second
//! wave. Measured on tempo (the scoreboard's edit, dry): 5 cells moved, 2 tasks woken and both
//! entering, 3 pages, 0 header shards, 2.3 ms warm for all four steps.

use blaze_drive::cells::Cell;
use blaze_drive::key::{ABSENT, Name};
use blaze_drive::{Locate, Part};
use blaze_engine::pages::VerifiedPage;
use blaze_engine::{CellId, SVec};
use blaze_ids::ContentId;

use crate::CliError;
use crate::engine_answer::Stored;
use crate::engine_check::EngineCheckError;

/// Every task the outlined files plan, onto `into`: each file's outline, its bodies (none for a
/// file of a skipped target only, `skipped` sorted), its heads (when the crates' names are
/// planned, `heads`) and its lint units under `rules`. THE ONE PLAN OF A FILE for both drivers
/// (rule 30): the phase path's whole plan (engine_check.rs `checking`) and the ready path's
/// edited files call it, so a file's plan, and its digest (pages.rs `plan_digest`, which decides
/// whether the file is in the edit), are one function's: a ready edit that planned a file
/// without its heads would drop their rows.
/// `reach`: which member units reach each file (engine_body_plan.rs `Reach`, D191), made once a
/// request by engine_bodies.rs `BodiesStage::plan_reach`: a body's row is planned at each unit
/// that reaches its file; `None` (no crate list) plans each body's base row alone.
pub(crate) fn file_tasks<'h>(outlined: &[crate::engine_tasks::Outlined<'_>], skipped: &[Name], external: &[Name], heads: bool, rules: Option<&blaze_lint::RuleSet>, reach: Option<&crate::engine_body_plan::Reach>, alloc: blaze_own::SharedAlloc<'h>, into: &mut SVec<'h, blaze_engine::Planned>) -> Result<(), EngineCheckError> {
    for one in outlined.iter() {
        into.push(blaze_engine::Planned { name: one.name, phase: blaze_engine::Phase::new(blaze_engine::Stage::Outlines, 0), source: one.outline_source, file: one.name });
    }
    into.extend(crate::engine_bodies::plan_views::<blaze_drive::view::Production>(outlined, skipped, external, reach, alloc)?);
    if heads {
        into.extend(crate::engine_heads::plan_items(outlined, external, alloc));
    }
    into.extend(crate::engine_lints::plan(outlined, external, rules, alloc));
    Ok(())
}

/// The driver a `check` runs an edit on (D187). Chosen once per request, before any task is
/// planned, by [`choose_driver`] (and, for an edit the root admits, [`decide_ready`] before the
/// ready path writes anything); never switched after. `--driver=ready|phases` (main.rs
/// `Flags::driver`, `Some` of one) forces one: a forced driver that cannot serve the request is
/// the request's error ([`ReadyRefused`]), never the other driver run in its place (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Driver {
    Phases,
    Ready,
}

impl Driver {
    pub(crate) fn parse(word: &str) -> Option<Driver> {
        match word {
            "phases" => Some(Driver::Phases),
            "ready" => Some(Driver::Ready),
            _ => None,
        }
    }
}

/// The ready commit's planted bug (D165), the control of tests/engine_ready_edit_tests.rs:
/// shipped code passes `None`. `DropsMovedPage` leaves the first entered task's cause out of the
/// commit's `Kept` (blaze-engine pages.rs `Kept::after`) before `engine_answer::save_changes`
/// encodes it, so that row's page keeps the last request's cause and its key, and the root's,
/// is not the phase path's: the world test's oracle (the two drivers' roots equal) must then
/// fail. Planted in engine_check.rs `checking`'s commit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CommitPlant {
    None,
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    DropsMovedPage,
    /// The ready path's head entries, found on their pages (engine_seeds.rs `PagedHeads`),
    /// answer every name "no head task": a body reading a member's head is refused, so the
    /// answer is not the phase path's (the control of rule 78's seam).
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    PagedHeadsMiss,
    /// The ready setup's members taken from the members record (engine_members_record.rs) give
    /// no head subjects: a body reading a standing member's head is placed otherwise or refused,
    /// so the answer is not the phase path's (the control of the setup's seam, rule 78).
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    StandingDropsHeads,
    /// The ready setup reads back no visited member's tree (engine_check.rs `read_needed` gets no
    /// `closed` names, only the entering tasks' files): a visited member's file the edit did not
    /// touch has no outline, so its walk is refused by name (`Unoutlined`), typed. The control of
    /// piece B2: the reads it chooses are the ones the bodies' setup needs.
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    ReadsNoVisitedTree,
    /// Every member's listing row keyed by its unit and the tool alone, without its names
    /// record's `out` or its files' heads (engine_member_rows.rs `row_key`), on either driver:
    /// an edit that moves a row's fields reads the old row. The control of the row's key (piece
    /// A): the tests' oracle (`RowCounts::unequal`) sees it.
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    RowKeyUnitOnly,
    /// The ready setup's stand below the heads (engine_bodies.rs `groups`, piece A) compares a
    /// moved held file by its text, not its listing facts: no member holding an edited file
    /// stands, so every holder is visited again (the control of the visit count: a file two
    /// units hold is visited twice).
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    HoldersKeyedByText,
    /// The ready setup never visits a member it stood below its heads, even where an entered
    /// body no unit ranked before it holds needs its claims (engine_bodies.rs `groups`, piece A):
    /// a body only the test unit holds is then decided by no unit, so the answer is not the
    /// phase path's (the control of the deferral's decision).
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only tests/engine_ready_edit_tests.rs takes it (rule 23)"))]
    DeferredNeverVisited,
}

/// One leaf of the sweep that differs from the stored answer's (sweep.rs: a stamp or content id
/// moved, or the leaf came or went): its kind, and whether it is in both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Changed {
    pub(crate) kind: crate::sweep::LeafKind,
    /// Present in the stored sweep and today (a text edit), not added or removed.
    pub(crate) both: bool,
}

/// The sweep's changed leaves ([`choose_driver`]'s input): each row of the stored table whose state
/// today differs (sweep.rs `Followed::changed`), by its kind, and whether it is present both in
/// the table and today. A moved layout with no row of its own moved is a manifest's change.
pub(crate) fn changed_leaves<'h>(followed: &crate::sweep::Followed<'_>, alloc: blaze_own::SharedAlloc<'h>) -> SVec<'h, Changed> {
    changed_at(followed, 0..followed.now.rows.len(), alloc)
}

/// Compact the journal's mark column without loading the corresponding leaf metadata.
/// Follow also recomputes three ranges even without a mark (sweep.rs
/// `follow_served_by_with_sdk`). The wire table verifies (kind, path) order.
pub(crate) fn dirty_rows<'f>(
    followed: &crate::sweep::Followed<'_>,
    marked: Option<&[bool]>,
    frame: &'f bstd::mem::Frame,
) -> Result<(bool, Option<blaze_run::guarded::GuardedVec<'f, usize>>), CliError> {
    use crate::sweep::{FACT_MOUNT, LeafKind};
    let rows = &followed.now;
    if followed.was.len() != rows.rows.len() {
        return Err(CliError::Text { what: "the sweep's previous and current leaf counts differ" });
    }
    let Some(marks) = marked else {
        return Ok((followed.layout_moved || (0..rows.rows.len()).any(|at| followed.changed(at)), None));
    };
    if marks.len() != rows.rows.len() {
        return Err(CliError::Text { what: "the journal mark count differs from the sweep's leaf count" });
    }
    let mut ids = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
    for (kind, prefix) in [(LeafKind::MacroFiles, ""), (LeafKind::ScriptFile, FACT_MOUNT), (LeafKind::DepProbes, "")] {
        let start = rows.rows.partition_point(|leaf| (leaf.kind, rows.path(leaf)) < (kind, prefix));
        for (at, leaf) in rows.rows.iter().enumerate().skip(start) {
            if leaf.kind != kind || !rows.path(leaf).starts_with(prefix) {
                break;
            }
            if !marks[at] && followed.changed(at) {
                ids.push(at);
            }
        }
    }
    ids.extend(marks.iter().enumerate().filter_map(|(at, &marked)| (marked && followed.changed(at)).then_some(at)));
    Ok((followed.layout_moved || !ids.is_empty(), Some(ids)))
}

/// Row IDs belong to exactly one sweep. Journal candidates may include unchanged rows.
pub(crate) fn changed_at<'h>(
    followed: &crate::sweep::Followed<'_>,
    ids: impl IntoIterator<Item = usize>,
    alloc: blaze_own::SharedAlloc<'h>,
) -> SVec<'h, Changed> {
    let mut changed = SVec::new_in(alloc);
    for at in ids {
        if !followed.changed(at) {
            continue;
        }
        let Some(now) = followed.now.rows.get(at) else {
            // A stale journal index cannot prove the edit was confined to source files.
            changed.push(Changed { kind: crate::sweep::LeafKind::Manifest, both: false });
            continue;
        };
        let was_absent = followed.was.get(at).map_or(true, |was| was.0 & crate::sweep::ABSENT != 0);
        changed.push(Changed { kind: now.kind, both: !now.absent() && !was_absent });
    }
    if followed.layout_moved && changed.iter().all(|one| matches!(one.kind, crate::sweep::LeafKind::Slot)) {
        changed.push(Changed { kind: crate::sweep::LeafKind::Manifest, both: true });
    }
    changed
}

/// Which path a `check` takes, decided before any task runs and named on the profile's
/// `driver:` line: the edit path on `Ready` over exactly the names the forward wake entered, or
/// the phase path and why. Made in two steps, each a typed decision: [`choose_driver`] from the
/// facts read before anything is planned (no row read but a build script's readers), then
/// [`decide_ready`] over the ready preflight's refusal, whose last step is [`admit`] over the
/// wake's entering names (their kinds alone); the preflight writes nothing, so its decision is
/// made before the ready path mutates or publishes anything. Under `--driver=ready` either
/// step's refusal is the request's error ([`ReadyRefused`]), never the phase path run in its
/// place (rule 3); a refusal that is a failure ([`ReadyRefused::not_ready_edit`] `None`) is the
/// request's error under every driver. The phase path is the first-check path while its stages
/// are unported, never a second try.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EditPath<'e> {
    /// Only source files' texts moved, every one already in the stored answer, the answer owes
    /// nothing, and every entering task is of a kind the `Ready` path runs ([`READY_KINDS`]).
    Ready(Entering<'e>),
    /// The phase path, and why.
    Phases(PhasesWhy),
}

/// Ready starts with an empty frontier on a missing answer. Discovery supplies
/// its candidates instead of a stored reader index. Both plans require admission.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Chosen {
    Wake { files: usize },
    Phases(PhasesWhy),
}

/// The kinds the `Ready` edit path runs (engine_ready_check.rs: one `TaskKind` each).
/// Editing a function signature or impl header enters `FileItems -> Signature/ImplBucket ->
/// affected BodyChecks (+ Lint)` directly on the fast `Ready` path without falling back to the
/// full phase path; an entering task of any other kind (e.g. `CrateScope`, `Script`, `MacroModule`)
/// is refused by [`admit`].
pub(crate) const READY_KINDS: [blaze_drive::Kind; 6] = [
    blaze_drive::Kind::FileItems,
    blaze_drive::Kind::Given,
    blaze_drive::Kind::Signature,
    blaze_drive::Kind::ImplBucket,
    blaze_drive::Kind::Lint,
    blaze_drive::Kind::BodyCheck,
];

/// Why the ready driver cannot serve this request. Under `--driver=ready` every one stops the
/// request and says why (rule 3: the other driver is never run in its place; rule 19: the first
/// entering name of another kind is named); with no override, [`ReadyRefused::not_ready_edit`]
/// says which choose the phase path (decided before the ready path writes anything) and which
/// are failures, the request's error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReadyRefused {
    /// The facts say this is no text edit the wake plans ([`choose_driver`]).
    Root(PhasesWhy),
    /// The first entering task, by name, of a kind the `Ready` path does not run yet.
    Kind { name: Name },
    /// The entering names were not sorted and each once (a bug of the caller).
    Unsorted { at: usize },
    /// The ready setup (engine_check.rs `ready_setup`) found no row of `name` in the stored
    /// answer: it reads the unit graph's row in place of the units stage.
    NoRow { name: Name },
    /// The unit graph's record was not read back, or its crate list does not open
    /// (engine_units.rs `BackRefused`, the units stage's own words).
    Graph(crate::engine_units::BackRefused),
    /// The graph's record holds no crate list: its world was not made when it was sealed, and
    /// the finding of that is made again only on the phase path.
    NoList,
    /// A row of the crate list whose fact this crate cannot read (names.rs `NamesError::ListFact`).
    ListFact { row: usize, what: &'static str },
    /// An edited file the last root keeps no place for (blaze-engine pages.rs `FilePlace`): the
    /// ready setup outlines an edited file from its place alone.
    NoPlace { file: Name },
    /// `targets` target(s) their features skip have no note in the last lines record: the ready
    /// tail carries each such note from it (engine_check.rs `lines_of`, a layout that did not
    /// move skips the same targets with the same files), and never walks the plan to make it.
    /// Every request since the note was a `FileItems` block's Told entry writes it.
    SkippedTargets { targets: usize },
    /// An edited file's outline names other files than its stored outline (a `mod x;` added,
    /// removed or moved, or an edition): the module tree moved, and the ready setup plans no
    /// file walk ([`wake`], the first file whose file parts differ).
    ModuleTree { file: Name },
    /// The ready plan reads which member units reach each file from the last members record
    /// (engine_body_plan.rs `Reach::of_members`, D191), and none opens over today's graph
    /// (`unit: None`), or it holds no entry of member `unit`: the phase path walks the trees.
    Members { unit: Option<Name> },
    /// The last members record is there but its bytes do not read (a form or version of its
    /// own, [`crate::engine_members_record::MembersRefused::Magic`], is `Members { unit: None }`:
    /// made again by D160): the stored answer contradicts itself.
    MembersRecord(crate::engine_members_record::MembersRefused),
}

impl core::fmt::Display for ReadyRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReadyRefused::Root(why) => write!(f, "--driver=ready cannot serve this request: {} (engine_ready_edit.rs `choose_driver`)", why.words()),
            ReadyRefused::Kind { name } => write!(f, "--driver=ready cannot serve this request: the edit enters {name}, a {} task, and the ready path runs only FileItems, Given, Signature, ImplBucket, Lint and BodyCheck tasks yet (engine_ready_edit.rs `admit`)", name.kind.name()),
            ReadyRefused::Unsorted { at } => write!(f, "the entering names are not sorted and each once at {at} (engine_ready_edit.rs `admit`)"),
            ReadyRefused::NoRow { name } => write!(f, "the stored answer has a root but holds no row of {name}, which the ready setup reads in place of the units stage (engine_check.rs `ready_setup`): the answer contradicts itself"),
            ReadyRefused::Graph(why) => write!(f, "the stored answer's unit graph record does not read back for the ready setup: {why} (engine_check.rs `ready_setup`)"),
            ReadyRefused::NoList => f.write_str("--driver=ready cannot serve this request: the unit graph's record holds no crate list (its world was not made) (engine_check.rs `ready_setup`)"),
            ReadyRefused::ListFact { row, what } => write!(f, "the stored unit graph's crate list does not read at row {row}: {what} (names.rs `of_list`, engine_check.rs `ready_setup`)"),
            ReadyRefused::NoPlace { file } => write!(f, "the file {file}, in the stored answer's sweep, has no place in its root (engine_check.rs `ready_setup`): the answer contradicts itself"),
            ReadyRefused::SkippedTargets { targets } => write!(f, "--driver=ready cannot serve this request: {targets} target(s) skipped by their features have no note in the last lines record, which the ready path carries (engine_check.rs `ready_setup`; a request on the phase path writes it)"),
            ReadyRefused::ModuleTree { file } => write!(f, "--driver=ready cannot serve this request: the edited file {file} names other files than its stored outline (its module tree moved), and the ready path walks no module tree (engine_ready_edit.rs `wake`)"),
            ReadyRefused::Members { unit: None } => f.write_str("--driver=ready cannot serve this request: no members record opens over today's unit graph, and the ready plan reads which units reach each file from it (engine_bodies.rs `plan_reach`; a request on the phase path writes it)"),
            ReadyRefused::Members { unit: Some(unit) } => write!(f, "--driver=ready cannot serve this request: the last members record holds no entry of the member unit {unit}, and the ready plan reads which files its module tree reaches from it (engine_bodies.rs `plan_reach`; a request on the phase path writes it)"),
            ReadyRefused::MembersRecord(why) => write!(f, "the stored answer's members record does not read for the ready plan: {why} (engine_bodies.rs `plan_reach`): the answer contradicts itself"),
        }
    }
}

impl ReadyRefused {
    /// What this refusal is to a request that forced no driver ([`decide_ready`]): `Some(why)`
    /// when it says this edit is not one the ready path serves yet (a fact of the edit, or of a
    /// stored answer whole and true that a request on the phase path completes), so the phase
    /// path is chosen and `why` is its `driver:` line; `None` when it is a failure (a caller's
    /// bug, or a stored answer that contradicts itself: a row, a record or a place it names
    /// that is not there or does not decode), the request's error under every driver, never
    /// papered over by the phases rebuilding it (rule 3).
    pub(crate) fn not_ready_edit(self) -> Option<PhasesWhy> {
        match self {
            ReadyRefused::Root(why) => Some(why),
            ReadyRefused::Kind { name } => Some(PhasesWhy::ReadyKind(name.kind)),
            ReadyRefused::ModuleTree { .. } => Some(PhasesWhy::ModuleTree),
            ReadyRefused::Members { .. } => Some(PhasesWhy::Members),
            ReadyRefused::NoList => Some(PhasesWhy::NoList),
            ReadyRefused::SkippedTargets { targets } => Some(PhasesWhy::SkippedTargets { targets }),
            ReadyRefused::Unsorted { .. }
            | ReadyRefused::NoRow { .. }
            | ReadyRefused::Graph(_)
            | ReadyRefused::ListFact { .. }
            | ReadyRefused::NoPlace { .. }
            | ReadyRefused::MembersRecord(_) => None,
        }
    }
}

/// The second step of the precondition: the wake's entering names (sorted, each once) admitted
/// to the `Ready` path when every one is of a kind it runs ([`READY_KINDS`]); a woken `Script`
/// task refuses with [`ReadyRefused::Root`]`(`[`PhasesWhy::ScriptRead`]`)`, else the first
/// unsupported task is refused by name ([`ReadyRefused::Kind`]). Reads no page: a name carries
/// its kind.
pub(crate) fn admit(names: &[Name]) -> Result<EditPath<'_>, ReadyRefused> {
    let entering = Entering::new(names).map_err(|unsorted| ReadyRefused::Unsorted { at: unsorted.at })?;
    if names.iter().any(|name| name.kind == blaze_drive::Kind::Script) {
        return Err(ReadyRefused::Root(PhasesWhy::ScriptRead));
    }
    match names.iter().find(|name| !READY_KINDS.contains(&name.kind)) {
        Some(&name) => Err(ReadyRefused::Kind { name }),
        None => Ok(EditPath::Ready(entering)),
    }
}

/// Why a `check` takes the phase path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PhasesWhy {
    /// `--driver=phases` asked explicitly for the phase path.
    Chosen,
    /// No stored answer for this checkout: a first check.
    NoAnswer,
    /// The stored answer owes tasks or cells (a fault, a fetch that failed): the request that
    /// reaches them enters them, which the phase path's plan does today.
    Owed { tasks: usize, cells: usize },
    /// A leaf that is not a source file moved (a manifest, the lock, a listing, the home's
    /// module listing): the units stage's facts may move, which only the phase path plans yet.
    Layout,
    /// A source file came or went: the module tree moved (the Units and Names stages' input).
    FileAddedOrRemoved,
    /// A build script's read of the checkout moved (sweep.rs `LeafKind::by_script`: a file, a
    /// listing, a stat or a git fact it read; the first edit after a clean tree moves its
    /// `git status` answer): its `Given` cell moves and wakes the `Script` tasks that read it,
    /// which only the phase path runs yet.
    ScriptRead,
    /// Nothing moved: the certificate answers (engine_check.rs's own path).
    NothingMoved,
    /// A tool moved since the stored answer (its pointer's tools digest, engine_answer.rs
    /// `Pointer::certifies_under`): the rows whose kind's producer moved are entered by their
    /// keys, which the wake (from moved files alone) does not find; the phase path plans them.
    ToolsMoved,
    /// Scoped reuse needs standing producers and a complete edit of the requested files.
    ScopedCoverage,
    MissingProducer,
    /// The forward wake entered a task whose kind is not yet on the ready path (e.g. a
    /// signature, crate scope, or impl bucket).
    ReadyKind(blaze_drive::Kind),
    /// An edited file's outline changed the module tree (`mod ...;` added, removed, or moved).
    ModuleTree,
    /// No members record over today's unit graph, or none with an entry of a member unit
    /// (engine_bodies.rs `plan_reach`): the phase path walks the trees and writes it.
    Members,
    /// The stored answer has no last lines record read (the ready tail carries notes from it).
    NoLines,
    /// The unit graph's record was sealed with no crate list (its world was not made then).
    NoList,
    /// `targets` target(s) skipped by their features have no note in the last lines record
    /// (written by a request on the phase path).
    SkippedTargets { targets: usize },
}

/// What the stored answer a request starts from is to it: a precondition of the certificate
/// and of the wake.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum StoredBase {
    /// This checkout's own answer, written under today's tools.
    Own,
    /// This checkout's own answer, written under other tools (engine_answer.rs
    /// `Pointer::certifies_under`).
    ToolsMoved,
    /// Another checkout's whole-workspace answer under today's tools, fully swept against this
    /// checkout (`marked == None`), eligible for zero-phase certificate adoption (0 files differ)
    /// and `Ready` edit admission (`k` files differ).
    OtherCheckout,
    /// Same checkout, different scope. Only a complete plan can prove this overlap.
    ScopedNarrow { overlap: usize },
}

/// Standing rows whose planned keys differ from the stored answer. A new task
/// has no old key, and a missing producer does not erase a standing row.
#[derive(Default)]
pub(crate) struct MovedRows {
    counts: [usize; blaze_drive::key::KINDS],
}

impl MovedRows {
    pub(crate) fn record(&mut self, kind: blaze_drive::Kind) {
        self.counts[kind.index()] += 1;
    }
}

impl core::fmt::Display for MovedRows {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "tools moved ({}): ", crate::producers::producer_inputs_kind())?;
        let mut separator = "";
        for kind in blaze_drive::Kind::ALL {
            let count = self.counts[kind.index()];
            if count != 0 {
                write!(f, "{separator}{}={count}", kind.name())?;
                separator = ", ";
            }
        }
        if separator.is_empty() {
            f.write_str("no standing planned keys changed")?;
        }
        Ok(())
    }
}

impl PhasesWhy {
    pub(crate) fn words(self) -> &'static str {
        match self {
            PhasesWhy::Chosen => "--driver=phases",
            PhasesWhy::NoAnswer => "no stored answer",
            PhasesWhy::Owed { .. } => "the stored answer owes tasks or cells",
            PhasesWhy::Layout => "a manifest, the lock or a listing moved",
            PhasesWhy::FileAddedOrRemoved => "a source file came or went",
            PhasesWhy::ScriptRead => "a build script's read of the checkout moved (a `Given` cell and the `Script` tasks reading it, not on the ready path yet)",
            PhasesWhy::NothingMoved => "nothing moved",
            PhasesWhy::ToolsMoved => "a tool moved since the stored answer (its rows are entered by their keys)",
            PhasesWhy::ScopedCoverage => "no verified scoped overlap or the delta needs units, names or file retirement",
            PhasesWhy::MissingProducer => "a standing row lacks its producer record",
            PhasesWhy::ReadyKind(kind) => match kind {
                blaze_drive::Kind::Signature => "the edit enters a Signature task (not on the ready path yet)",
                blaze_drive::Kind::CrateScope => "the edit enters a CrateScope task (not on the ready path yet)",
                blaze_drive::Kind::ImplBucket => "the edit enters an ImplBucket task (not on the ready path yet)",
                blaze_drive::Kind::Units | blaze_drive::Kind::UnitGraph | blaze_drive::Kind::Fetch
                | blaze_drive::Kind::FileItems | blaze_drive::Kind::ModuleScope | blaze_drive::Kind::Group
                | blaze_drive::Kind::Expansion | blaze_drive::Kind::BodyCheck | blaze_drive::Kind::Code
                | blaze_drive::Kind::Test | blaze_drive::Kind::MacroModule | blaze_drive::Kind::Surface
                | blaze_drive::Kind::Owners | blaze_drive::Kind::Script | blaze_drive::Kind::Links
                | blaze_drive::Kind::Native | blaze_drive::Kind::Given | blaze_drive::Kind::Lint => "the edit enters a task kind not on the ready path yet",
            },
            PhasesWhy::ModuleTree => "an edited file's module tree moved",
            PhasesWhy::Members => "no members record over today's unit graph holds every member unit",
            PhasesWhy::NoLines => "no last lines record was read",
            PhasesWhy::NoList => "the stored unit graph was sealed with no crate list",
            PhasesWhy::SkippedTargets { .. } => "a target skipped by its features has no note in the last lines record",
        }
    }
}

impl core::fmt::Display for EditPath<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            EditPath::Ready(entering) => write!(f, "driver: ready ({} tasks entering)", entering.len()),
            EditPath::Phases(why) => write!(f, "driver: phases ({})", why.words()),
        }
    }
}

/// The override, base and sweep proofs. A sibling scope also needs a complete
/// comparison of the planned files and their producers before driver admission.
#[derive(Clone, Copy)]
pub(crate) struct DriverFacts<'r, 'a> {
    /// `--driver=ready|phases` (main.rs `Flags::driver`), or `None`: chosen from the facts.
    pub(crate) forced: Option<Driver>,
    /// The stored answer's root (`None`: none stored).
    pub(crate) root: Option<&'r blaze_engine::pages::Root<'a>>,
    /// What that answer is to this request.
    pub(crate) base: StoredBase,
    /// The sweep's changed leaves ([`changed_leaves`]).
    pub(crate) changed: &'r [Changed],
    /// The sweep proved no layout row moved (engine_units.rs `Stood::of`): what the ready setup
    /// stands on in place of the units stage.
    pub(crate) stood: bool,
    /// The last request's lines record was read: the ready tail carries notes from it.
    pub(crate) lines: bool,
}

/// THE ONE CHOICE OF A CHECK'S DRIVER (rule 78: chosen once, up front, from stated facts, and
/// reported): from [`DriverFacts`], and, last and only when every other fact admits the wake,
/// `script_wakes` (engine_check.rs passes [`wakes_script`] over the moved build-script leaves:
/// whether a `Script` task reads a moved `Given` cell, read from the stored pages, nothing
/// planned). Under `--driver=phases` the phase path; with no override the wake when the facts
/// admit it, else the phase path and why; under `--driver=ready` the wake, or the refusal that
/// stops the request (`Ok(Err(`[`ReadyRefused::Root`]`))`), never the phase path in its place.
/// The decision is the profile's `driver:` line (engine_check.rs `DriverLine`) every request.
pub(crate) fn choose_driver(facts: &DriverFacts<'_, '_>, script_wakes: impl FnOnce() -> Result<bool, CliError>) -> Result<Result<Chosen, ReadyRefused>, CliError> {
    if facts.forced == Some(Driver::Phases) {
        return Ok(Ok(Chosen::Phases(PhasesWhy::Chosen)));
    }
    let refuse = |why: PhasesWhy| match facts.forced {
        Some(Driver::Ready) => Ok(Err(ReadyRefused::Root(why))),
        None | Some(Driver::Phases) => Ok(Ok(Chosen::Phases(why))),
    };
    let scoped = matches!(facts.base, StoredBase::ScopedNarrow { .. });
    let Some(root) = facts.root else {
        return if scoped { refuse(PhasesWhy::ScopedCoverage) } else { Ok(Ok(Chosen::Wake { files: 0 })) };
    };
    match facts.base {
        StoredBase::Own | StoredBase::OtherCheckout => {}
        StoredBase::ToolsMoved => return refuse(PhasesWhy::ToolsMoved),
        StoredBase::ScopedNarrow { overlap: 0 } => return refuse(PhasesWhy::ScopedCoverage),
        StoredBase::ScopedNarrow { .. } => {}
    }
    // Leaf check tasks (`BodyCheck` / `Lint`) define no cells read by other tasks: an unrelated
    // owed leaf task outside the edited files/entering closure does not block `Ready` (checked in
    // `wake`), while any owed cell or non-leaf owed task (Units/Graph/Fetch/Script/Names/Heads)
    // still refuses up front.
    let blocking_owed = !root.owed_cells.is_empty()
        || root
            .owed_tasks
            .keys()
            .any(|name| !matches!(name.kind, blaze_drive::Kind::BodyCheck | blaze_drive::Kind::Lint));
    if blocking_owed {
        return refuse(PhasesWhy::Owed { tasks: root.owed_tasks.len(), cells: root.owed_cells.len() });
    }
    let changed = facts.changed;
    if changed.is_empty() && !scoped {
        return refuse(PhasesWhy::NothingMoved);
    }
    if !facts.stood || changed.iter().any(|one| !matches!(one.kind, crate::sweep::LeafKind::Slot) && !one.kind.by_script()) {
        return refuse(PhasesWhy::Layout);
    }
    if changed.iter().any(|one| matches!(one.kind, crate::sweep::LeafKind::Slot) && !one.both) {
        return refuse(PhasesWhy::FileAddedOrRemoved);
    }
    if !facts.lines {
        return refuse(PhasesWhy::NoLines);
    }
    if changed.iter().any(|one| one.kind.by_script()) && script_wakes()? {
        return refuse(PhasesWhy::ScriptRead);
    }
    Ok(Ok(Chosen::Wake { files: changed.len() }))
}

/// Cold discovery publishes the units rows before dispatch. A plan requiring
/// the live names/scripts pipeline or a head without a precomputed result
/// needs that producer before its bodies can run.
pub(crate) fn cold_candidates<'a>(
    planned: &[blaze_engine::Planned],
    tools: &blaze_engine::Tools,
    alloc: blaze_own::SharedAlloc<'a>,
) -> Result<(SVec<'a, Name>, SVec<'a, blaze_engine::Task>), ReadyRefused> {
    use blaze_drive::Kind;
    if let Some(one) = planned.iter().find(|one| {
        !matches!(one.name.kind, Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems | Kind::Lint | Kind::BodyCheck)
    }) {
        return Err(ReadyRefused::Kind { name: one.name });
    }
    let mut tasks = SVec::with_capacity_in(planned.len(), alloc);
    tasks.extend(planned.iter().map(|&one| blaze_engine::Task { planned: one, key: tools.key(one.name, &one.source) }));
    tasks.sort_unstable_by_key(|task| task.planned.name);
    let mut names = SVec::with_capacity_in(tasks.len(), alloc);
    names.extend(tasks.iter().map(|task| task.planned.name));
    Ok((names, tasks))
}

/// The second step of the choice: the ready preflight's refusal (engine_check.rs, the ready
/// setup, the reach, the wake and [`admit`], none of which writes to the store, the answer or
/// the stages) decided once. With no override, a refusal that is a fact of the edit or of the
/// stored answer ([`ReadyRefused::not_ready_edit`]) chooses the phase path, named on the
/// profile's `driver:` line; under `--driver=ready` every refusal is the request's error; a
/// refusal that is a failure is the request's error under every driver (rule 3).
pub(crate) fn decide_ready(forced: Option<Driver>, refused: ReadyRefused) -> Result<PhasesWhy, crate::engine_check::EngineCheckError> {
    match (forced, refused.not_ready_edit()) {
        (None, Some(why)) => Ok(why),
        (Some(_), _) | (None, None) => Err(crate::engine_check::EngineCheckError::ReadyRefused(refused)),
    }
}

/// The authenticated readers index is the reverse script index. Each changed
/// checkout question maps directly to its Given cell. Follow preserves every
/// question, including missing files (their answer is NONE). A retired question
/// dropped by keep_rows has no readers, so it cannot wake a script.
pub(crate) fn wakes_script(
    stored: &Stored<'_>,
    followed: &crate::sweep::Followed<'_>,
    dirty: Option<&[usize]>,
    alloc: blaze_own::SharedAlloc<'_>,
) -> Result<bool, CliError> {
    let mut moved = SVec::new_in(alloc);
    for (file, answer) in changed_questions(followed, dirty) {
        moved_given(stored, file, answer, &mut moved)?;
    }
    let mut scripts = SVec::new_in(alloc);
    for change in &moved {
        scripts.clear();
        visit_readers(stored, change, |name| {
            if name.kind == blaze_drive::Kind::Script {
                scripts.push(name);
            }
        })?;
        // The reverse index supplies the candidate. Verify only this read,
        // even when the script watched thousands of other cells.
        for &script in &scripts {
            let Some(row) = row_for(stored, script)? else { continue };
            let enters = if row.is_gen_reads() {
                let Some(tasks) = stored.task_table().map_err(crate::engine_answer::page_error)? else { continue };
                row.read_of_gen(&change.id, tasks).0.is_some()
            } else {
                row.read_of(&change.id).0.map_or(false, |digest| digest != change.now)
            };
            if enters {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn changed_questions<'a>(
    followed: &'a crate::sweep::Followed<'_>,
    dirty: Option<&'a [usize]>,
) -> impl Iterator<Item = (Name, ContentId)> + 'a {
    let count = dirty.map_or(followed.now.rows.len(), |ids| ids.len());
    (0..count).filter_map(move |i| {
        let at = match dirty {
            Some(ids) => *ids.get(i)?,
            None => i,
        };
        let leaf = followed.now.rows.get(at)?;
        let kind = crate::engine_script_reads::ReadKind::of_leaf(leaf.kind)?;
        followed.changed(at).then(|| (crate::engine_script_reads::cell_name(kind, followed.now.path(leaf)), leaf.id))
    })
}

fn moved_given(stored: &Stored<'_>, file: Name, answer: ContentId, moved: &mut SVec<'_, Moved>) -> Result<(), CliError> {
    let now = [(crate::engine_tasks::WHOLE, answer)];
    if let Some(row) = row_for(stored, file)? {
        moved_cells(file, row.defines(), &now, moved);
    } else {
        moved_cells(file, core::iter::empty(), &now, moved);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn sparse_feed_visits_only_supplied_questions_and_retains_always_followed_facts() -> Result<(), CliError> {
    use crate::sweep::{Followed, LeafKind, Rows};
    let frame = bstd::mem::Frame::new(bstd::mem::Tag::Query)
        .map_err(|_| CliError::Text { what: "could not reserve the sparse feed test frame" })?;
    let alloc = blaze_own::testing::heap().shared();
    let mut now = Rows::new_in(&frame);
    let mut was = blaze_build_script::guarded::GuardedVec::new_in(frame.arena().alloc());
    let old = ContentId([1; 32]);
    let new = ContentId([2; 32]);
    for path in ["/blaze/facts/pins", "a", "b", "c"] {
        now.push(LeafKind::ScriptFile, 0, path, None, if path == "a" { old } else { new });
        was.push((0, old));
    }
    let followed = Followed { now, was, layout_moved: false, looks: Default::default() };
    let (moved, ids) = dirty_rows(&followed, Some(&[false, true, true, true]), &frame)?;
    assert!(moved);
    let ids = ids.ok_or_else(|| CliError::Text { what: "expected journal row IDs for a marked feed" })?;
    assert_eq!(ids.as_slice(), &[0, 2, 3]);
    assert_eq!(changed_at(&followed, ids.iter().copied(), alloc), changed_leaves(&followed, alloc));
    // An index selecting only b must not observe either of the other differences.
    let wanted = crate::engine_script_reads::cell_name(crate::engine_script_reads::ReadKind::File, "b");
    assert!(changed_questions(&followed, Some(&[2])).eq([(wanted, new)]));
    assert_eq!(changed_questions(&followed, Some(&[])).count(), 0);
    assert_eq!(changed_questions(&followed, None).count(), 3);
    assert_eq!(changed_at(&followed, [2], alloc).len(), 1);
    Ok(())
}

/// The edit's scope on `Ready`: exactly the names the forward wake entered ([`forward`]'s
/// `entering`, sorted and each once), and nothing else. A task outside it keeps its stored row:
/// the precondition ([`choose_driver`]) admitted only edits whose every other row the stored answer
/// certifies, so nothing outside is owed by leaving it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Entering<'e> {
    names: &'e [Name],
}

/// The entering names were not sorted and unique: a caller's bug, refused (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct EnteringUnsorted {
    pub(crate) at: usize,
}

impl<'e> Entering<'e> {
    pub(crate) fn new(names: &'e [Name]) -> Result<Entering<'e>, EnteringUnsorted> {
        match names.windows(2).position(|pair| pair[0] >= pair[1]) {
            Some(at) => Err(EnteringUnsorted { at }),
            None => Ok(Entering { names }),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.names.len()
    }
}

impl blaze_engine::Scope for Entering<'_> {
    fn runs(&self, task: &blaze_engine::Planned) -> bool {
        self.names.binary_search(&task.name).is_ok()
    }
}

/// Why a task is in the woken set. `Keyed` orders first, so after a sort by name the one entry
/// a name keeps is its strongest reason.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Woken {
    /// Its part's source moved: entered by its key.
    Keyed,
    /// It read a moved cell.
    Reader,
}

/// A cell the edit moved: its digest in the stored answer and today ([`ABSENT`] for none),
/// plus an optional 128-bit `ModBloom` change mask (`None`: unmasked full wake).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Moved {
    pub(crate) id: CellId,
    pub(crate) was: ContentId,
    pub(crate) now: ContentId,
    pub(crate) mask: Option<u128>,
}

impl Moved {
    #[inline]
    pub(crate) fn delta(&self) -> blaze_engine::CellDelta {
        match self.mask {
            Some(bits) => blaze_engine::CellDelta::masked(self.id, bits),
            None => blaze_engine::CellDelta::all(self.id),
        }
    }
}

/// The page that holds `name`'s row, cells and reader lists, read in place (never a header
/// shard).
pub(crate) fn page<'s, 'a>(stored: &'s Stored<'a>, name: Name) -> Result<Option<&'s VerifiedPage<'a>>, CliError> {
    page_for(stored, name, blaze_engine::Ask::Unsaid)
}

/// [`page`] asked for `ask`'s purpose (engine_answer.rs `AskedByKind` tells asks by it).
pub(crate) fn page_for<'s, 'a>(stored: &'s Stored<'a>, name: Name, ask: blaze_engine::Ask) -> Result<Option<&'s VerifiedPage<'a>>, CliError> {
    stored.named_page(name, ask).map_err(crate::engine_answer::page_error)
}

/// `name`'s stored row from its content page, routing compact `BEP7` pages through `TaskTable`.
pub(crate) fn row_for<'a>(stored: &Stored<'a>, name: Name) -> Result<Option<blaze_engine::pages::StoredRow<'a>>, CliError> {
    let Some(page) = page_for(stored, name, blaze_engine::Ask::Row)? else {
        return Ok(None);
    };
    stored.row_on(page, name).map_err(crate::engine_answer::page_error)
}

/// Step 1: `file`'s cells that moved, `stored` its stored row's defines and `today` the ones its
/// outline defines now, both sorted by cell. Appended to `into` sorted by cell id (one definer),
/// so [`forward`] can binary-search them.
pub(crate) fn moved_cells(file: Name, stored: impl Iterator<Item = (Cell, ContentId)>, today: &[(Cell, ContentId)], into: &mut SVec<'_, Moved>) {
    moved_cells_masked(file, stored, today, &[], into);
}

/// Like [`moved_cells`], attaching an optional 128-bit Bloom wake mask from sorted `masks`
/// (`(Cell, u128)`) to each moved cell whose diff is non-structural (Goldilocks 3-grain wake).
pub(crate) fn moved_cells_masked(
    file: Name,
    stored: impl Iterator<Item = (Cell, ContentId)>,
    today: &[(Cell, ContentId)],
    masks: &[(Cell, u128)],
    into: &mut SVec<'_, Moved>,
) {
    let mut stored = stored.peekable();
    let mut today = today.iter().copied().peekable();
    loop {
        let (cell, was, now) = match (stored.peek().copied(), today.peek().copied()) {
            (None, None) => break,
            (Some(old), Some(new)) if old.0 == new.0 => {
                stored.next();
                today.next();
                (old.0, old.1, new.1)
            }
            (Some(old), Some(new)) if old.0 < new.0 => {
                stored.next();
                (old.0, old.1, ABSENT)
            }
            (Some(old), None) => {
                stored.next();
                (old.0, old.1, ABSENT)
            }
            (_, Some(new)) => {
                today.next();
                (new.0, ABSENT, new.1)
            }
        };
        if was != now {
            let mask = if masks.is_empty() {
                None
            } else {
                masks.binary_search_by_key(&cell, |&(c, _)| c).ok().map(|at| masks[at].1)
            };
            into.push(Moved { id: CellId { of: file, cell }, was, now, mask });
        }
    }
}

/// Step 2: the parts of a file's outline whose source moved between its stored record (`old`)
/// and today's (`new`), each once, appended as [`Woken::Keyed`]. A part only in one of them
/// moved (a body added or removed). Linear merge when both slices are sorted by name (always true
/// for outline records), falling back to a scan otherwise.
pub(crate) fn keyed(old: &[Part], new: &[Part], into: &mut SVec<'_, (Name, Woken)>) {
    let sorted = |parts: &[Part]| parts.windows(2).all(|w| matches!(w, [a, b] if a.name <= b.name));
    if sorted(old) && sorted(new) {
        let mut old_it = old.iter().peekable();
        let mut new_it = new.iter().peekable();
        while let (Some(&o), Some(&n)) = (old_it.peek(), new_it.peek()) {
            match o.name.cmp(&n.name) {
                core::cmp::Ordering::Less => {
                    if matches!(o.locate, Locate::Source(_)) {
                        into.push((o.name, Woken::Keyed));
                    }
                    let _ = old_it.next();
                }
                core::cmp::Ordering::Greater => {
                    if matches!(n.locate, Locate::Source(_)) {
                        into.push((n.name, Woken::Keyed));
                    }
                    let _ = new_it.next();
                }
                core::cmp::Ordering::Equal => {
                    if (matches!(o.locate, Locate::Source(_)) || matches!(n.locate, Locate::Source(_))) && o.locate != n.locate {
                        into.push((n.name, Woken::Keyed));
                    }
                    let _ = old_it.next();
                    let _ = new_it.next();
                }
            }
        }
        for o in old_it {
            if matches!(o.locate, Locate::Source(_)) {
                into.push((o.name, Woken::Keyed));
            }
        }
        for n in new_it {
            if matches!(n.locate, Locate::Source(_)) {
                into.push((n.name, Woken::Keyed));
            }
        }
        return;
    }
    let source_of = |parts: &[Part], name: Name| parts.iter().find(|part| part.name == name).map(|part| part.locate);
    for part in new.iter().chain(old.iter().filter(|part| new.iter().all(|now| now.name != part.name))) {
        if matches!(part.locate, Locate::Source(_)) && source_of(new, part.name) != source_of(old, part.name) {
            into.push((part.name, Woken::Keyed));
        }
    }
}

/// What [`readers`] read: the reader entries in all, and the longest list with its cell.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct ReaderCount {
    pub(crate) entries: usize,
    pub(crate) largest: usize,
    pub(crate) largest_at: Option<CellId>,
}

/// Step 3: every reader of each `moved` cell, from the readers section of the cell's own page
/// (blaze-engine pages.rs `readers_slot`), appended to `woken` as [`Woken::Reader`]; then
/// `woken` sorted by name, each name once (its keyed entry kept).
pub(crate) fn readers(stored: &Stored<'_>, moved: &[Moved], woken: &mut SVec<'_, (Name, Woken)>) -> Result<ReaderCount, CliError> {
    let mut count = ReaderCount::default();
    for moved in moved {
        let entries = visit_readers(stored, moved, |name| woken.push((name, Woken::Reader)))?;
        count.entries += entries;
        if entries > count.largest {
            count.largest = entries;
            count.largest_at = Some(moved.id);
        }
    }
    woken.sort_unstable();
    woken.dedup_by_key(|(name, _)| *name);
    Ok(count)
}

fn visit_readers(stored: &Stored<'_>, moved: &Moved, visit: impl FnMut(Name)) -> Result<usize, CliError> {
    let Some(page) = page_for(stored, blaze_engine::pages::readers_slot(&moved.id), blaze_engine::Ask::Readers)? else {
        return Ok(0);
    };
    stored.for_each_woken_reader_on(page, moved.delta(), visit).map_err(crate::engine_answer::page_error)
}

/// What [`wake`] did, for the profile's `wake:` line.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Woke {
    /// Edited files outlined against their stored rows.
    pub(crate) files: usize,
    /// Cells the edit moved, over every edited file.
    pub(crate) moved: usize,
    /// Tasks woken: each edited file's outline, its keyed parts and the moved cells' readers.
    pub(crate) woken: usize,
    pub(crate) readers: ReaderCount,
    pub(crate) forward: Forward,
    pub(crate) zir_cutoff: blaze_zir::fingerprint::EarlyCutoffStats,
}

impl core::fmt::Display for Woke {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "wake: {} edited file(s), {} cell(s) moved, {} task(s) woken, {} reader entries (largest list {}), {} read-list entries scanned ({} on moved cells), {} woken with no row, zir cutoff: {}",
            self.files, self.moved, self.woken, self.readers.entries, self.readers.largest, self.forward.scanned, self.forward.on_moved, self.forward.no_row,
            self.zir_cutoff,
        )
    }
}

/// The files an outline's `parts` name, in order: the module tree the phase path's walk follows.
fn files_of(parts: &[Part]) -> impl Iterator<Item = (Name, Locate)> + '_ {
    parts.iter().filter(|part| matches!(part.locate, Locate::File { .. })).map(|part| (part.name, part.locate))
}

/// THE FORWARD WAKE of `check --driver=ready` (steps 1 to 4 above, the dry run's, rule 30) over
/// the edit's files (`files`: each edited file with today's plan of it, engine_check.rs
/// `checking`'s edit list) and today's outlines (`outlined`, sorted by name): each file's
/// outline row today (`Tasks::outline`, the `FileItems` kind's own code) against its stored row,
/// its parts against its stored outline record's, the moved cells' readers, and each woken
/// task's read list. The entering names, sorted, each once: every edited file's outline (its
/// source moved: it enters by its key, as the phase path enters it) and what the wake entered.
/// Reads the stored answer's pages in place (`page`), never a header shard, and one outline
/// record a file from the store.
pub(crate) fn wake<'a>(
    cx: &bstd::Cx,
    store: &mut dyn crate::store::Store<'_>,
    stored: &Stored<'_>,
    tools: &blaze_engine::Tools,
    outlined: &[crate::engine_tasks::Outlined<'_>],
    given: &[(Name, ContentId)],
    files: &[(Name, &[blaze_engine::Planned])],
    uncovered: &[Name],
    alloc: blaze_own::SharedAlloc<'a>,
) -> Result<(SVec<'a, Name>, Woke), CliError> {
    let mut woke = Woke::default();
    let mut moved: SVec<'a, Moved> = SVec::new_in(alloc);
    let mut woken: SVec<'a, (Name, Woken)> = SVec::new_in(alloc);
    for &(file, group) in files.iter() {
        // A moved checkout read (`Kind::Given`): its `WHOLE` cell moves to today's answer digest,
        // waking its stored readers (bodies reading an `include_str!` data file stay on `ready`;
        // any woken `Script` task is refused by `admit` with `PhasesWhy::ScriptRead`).
        if file.kind == blaze_drive::Kind::Given {
            if group.is_empty() {
                if let Some(row) = row_for(stored, file)? {
                    moved_cells(file, row.defines(), &[], &mut moved);
                }
                continue;
            }
            let answer = given
                .binary_search_by_key(&file, |(name, _)| *name)
                .ok()
                .and_then(|at| given.get(at))
                .map(|&(_, answer)| answer)
                .ok_or_else(|| EngineCheckError::ReadyHost {
                    task: file,
                    what: "a moved `Given` task with no planned checkout read answer (engine_ready_edit.rs `wake`)",
                })?;
            moved_given(stored, file, answer, &mut moved)?;
            woken.push((file, Woken::Keyed));
            continue;
        }
        // An entry of the edit that is no source file's or checkout read's: its own task enters by
        // its key, and `admit` names it when its kind is not the ready path's.
        if file.kind != blaze_drive::Kind::FileItems {
            woken.push((file, Woken::Keyed));
            continue;
        }
        let planned = group.iter().find(|one| one.name == file).ok_or(EngineCheckError::ReadyHost { task: file, what: "an edited file with no outline task in today's plan (engine_ready_edit.rs `wake`)" })?;
        let at = outlined.binary_search_by(|one| one.name.cmp(&file)).map_err(|_| EngineCheckError::ReadyHost { task: file, what: "an edited file none of today's outlines holds (engine_ready_edit.rs `wake`)" })?;
        // 1. Today's row of the file, by the `FileItems` kind's own code.
        let task = blaze_engine::Task { planned: *planned, key: tools.key(file, &planned.source) };
        let today = crate::engine_tasks::Tasks { outlined }.outline(&task, alloc);
        let row_page = page_for(stored, file, blaze_engine::Ask::Row)?.ok_or(EngineCheckError::ReadyHost { task: file, what: "an edited file whose outline row's page the stored answer does not hold (engine_ready_edit.rs `wake`)" })?;
        let row = stored.row_on(row_page, file).map_err(crate::engine_answer::page_error)?.ok_or(EngineCheckError::ReadyHost { task: file, what: "an edited file with no outline row in the stored answer (engine_ready_edit.rs `wake`)" })?;
        // 2. Its cells and its parts against the stored row's and record's.
        moved_cells(file, row.defines(), &today.defines, &mut moved);
        let record_key = stored.record_on(row_page, file).map_err(crate::engine_answer::page_error)?.ok_or(EngineCheckError::ReadyHost { task: file, what: "an edited file whose stored outline row names no record (engine_ready_edit.rs `wake`)" })?;
        let held = store.get(cx, record_key)?.ok_or(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: file, key: record_key }))?;
        let old = crate::engine_store::outline_from(file, record_key, held.bytes, alloc).map_err(EngineCheckError::OutlineBack)?;
        if let Ok(new_record) = &outlined[at].made {
            if let (Ok(old_bytes), Ok(new_bytes)) = (old.payload_bytes(), new_record.payload_bytes()) {
                if !old_bytes.is_empty() && !new_bytes.is_empty() {
                    if let (Ok(old_view), Ok(new_view)) = (
                        blaze_surface::FileItemsView::read(old_bytes),
                        blaze_surface::FileItemsView::read(new_bytes),
                    ) {
                        let cutoff = with alloc = alloc.local() {
                            blaze_zir::fingerprint::verify_file_items_cutoff(old_view, new_view)
                        };
                        woke.zir_cutoff.merge(cutoff);
                    }
                }
            }
        }
        let new_parts: &[Part] = match &outlined[at].made {
            Ok(record) => &record.parts,
            Err(_) => &[],
        };
        // The files this outline names, as the stored one named them: the module tree the
        // phase path's walk follows. Moved, the ready path cannot serve the edit (it walks no
        // tree: a file reached now or no longer would have no plan, or keep its rows).
        if !files_of(&old.parts).eq(files_of(new_parts)) {
            return Err(EngineCheckError::ReadyRefused(ReadyRefused::ModuleTree { file }).into());
        }
        keyed(&old.parts, new_parts, &mut woken);
        // The file's own outline: its source moved, so it enters by its key.
        woken.push((file, Woken::Keyed));
        woke.files += 1;
    }
    // A new view has no stored read edges. Enter it and any repairs by key
    // before deduplication, forward checking, and the owed-task guard.
    woken.extend(uncovered.iter().map(|&name| (name, Woken::Keyed)));
    // One definer a file: sorted by cell id over all of them for `forward`'s search.
    moved.sort_unstable_by_key(|one| one.id);
    woke.moved = moved.len();
    // 3. The moved cells' readers (sorts `woken` by name, each once, its keyed entry kept).
    woke.readers = readers(stored, &moved, &mut woken)?;
    woke.woken = woken.len();
    // 4. Each woken task's read list, forward.
    let mut entering: SVec<'a, (Name, Woken)> = SVec::new_in(alloc);
    woke.forward = forward(stored, &moved, &woken, &mut entering, |_| {})?;
    let mut names: SVec<'a, Name> = SVec::with_capacity_in(entering.len(), alloc);
    names.extend(entering.iter().map(|(name, _)| *name));
    names.sort_unstable();
    names.dedup();
    if !stored.root.owed_tasks.is_empty()
        && stored.root.owed_tasks.iter().any(|(&owed_name, planned)| {
            files.iter().any(|&(file, _)| file == planned.file)
                || names.binary_search(&owed_name).is_ok()
        })
    {
        return Err(EngineCheckError::ReadyRefused(ReadyRefused::Root(PhasesWhy::Owed {
            tasks: stored.root.owed_tasks.len(),
            cells: stored.root.owed_cells.len(),
        }))
        .into());
    }
    Ok((names, woke))
}

/// Each entering name's task (`names`: [`wake`]'s, sorted, each once), with the key the engine
/// gives it, sorted by name: from the wake alone, never a scan of the checkout's plan (D187 step
/// 1 (a)). A name of an edited file is planned as today's plan of that file plans it (`files`,
/// [`file_tasks`]); any other name as its stored row was planned, read on the page [`forward`]
/// already read for it. That row's plan is today's: its file is in no entry of the edit, so the
/// file's plan digest in the stored root is today's (engine_check.rs `checking`'s edit list), and
/// the digest covers each task's name, phase and source (pages.rs `plan_digest`). A name with
/// neither is no task, as the phase path's plan holds none of it: an inline row (no file's plan
/// lists it), or a row of an edited file whose plan today no longer lists it (its row goes).
pub(crate) fn entering_tasks<'a>(
    stored: &Stored<'_>,
    tools: &blaze_engine::Tools,
    files: &[(Name, &[blaze_engine::Planned])],
    names: &[Name],
    alloc: blaze_own::SharedAlloc<'a>,
) -> Result<SVec<'a, blaze_engine::Task>, CliError> {
    let task_of = |planned: blaze_engine::Planned| blaze_engine::Task { planned, key: tools.key(planned.name, &planned.source) };
    let mut tasks: SVec<'a, blaze_engine::Task> = SVec::with_capacity_in(names.len(), alloc);
    let mut edited_files = blaze_hash::HashSet::new_in(alloc);
    for &(file, group) in files.iter() {
        edited_files.insert(file);
        tasks.extend(group.iter().filter(|one| names.binary_search(&one.name).is_ok()).map(|one| task_of(*one)));
    }
    tasks.sort_unstable_by_key(|task| task.planned.name);
    let edited = tasks.len();
    for &name in names.iter() {
        if tasks[..edited].binary_search_by_key(&name, |task| task.planned.name).is_ok() {
            continue;
        }
        let Some(row) = row_for(stored, name)? else { continue };
        let facts = row.facts;
        if facts.inline || edited_files.contains(&facts.file) {
            continue;
        }
        tasks.push(task_of(blaze_engine::Planned { name, phase: facts.phase, source: facts.source, file: facts.file }));
    }
    tasks.sort_unstable_by_key(|task| task.planned.name);
    Ok(tasks)
}

/// What [`forward`] read.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Forward {
    /// Read-list entries scanned, over every woken task's row.
    pub(crate) scanned: usize,
    /// Of them, reads of a moved cell (each compared with today's digest).
    pub(crate) on_moved: usize,
    /// Woken tasks with no stored row: a keyed part new today (entered), or a reader the readers
    /// section names with no row (a fault of the stored answer, counted, not entered).
    pub(crate) no_row: usize,
}

/// Step 4: of `woken` (sorted, each name once), the tasks that enter, appended to `entering`:
/// a keyed one always; a reader when one of its reads of a `moved` cell (sorted by id) saw
/// another digest than today's. `each_read` sees every read scanned (the dry run's grain count).
pub(crate) fn forward(stored: &Stored<'_>, moved: &[Moved], woken: &[(Name, Woken)], entering: &mut SVec<'_, (Name, Woken)>, mut each_read: impl FnMut(CellId)) -> Result<Forward, CliError> {
    let mut count = Forward::default();
    for &(name, why) in woken {
        let Some(row) = row_for(stored, name)? else {
            count.no_row += 1;
            if why == Woken::Keyed {
                entering.push((name, why));
            }
            continue;
        };
        let mut enters = why == Woken::Keyed;
        if row.is_gen_reads() {
            if let Some(tasks) = stored.task_table().map_err(crate::engine_answer::page_error)? {
                for read in row.gen_reads_with_tasks(tasks) {
                    count.scanned += 1;
                    each_read(read);
                    if moved.binary_search_by(|moved| moved.id.cmp(&read)).is_ok() {
                        count.on_moved += 1;
                        enters = true;
                    }
                }
            }
        } else {
            for (read, digest) in row.reads() {
                count.scanned += 1;
                each_read(read);
                if let Ok(at) = moved.binary_search_by(|moved| moved.id.cmp(&read)) {
                    count.on_moved += 1;
                    enters |= moved[at].now != digest;
                }
            }
        }
        if enters {
            entering.push((name, why));
        }
    }
    Ok(count)
}

/// Second-wave forward wake from cells moved by freshly executed `Signature` / `ImplBucket`
/// tasks: collects readers of `moved` (sorted by `CellId`), filters by each reader's stored read
/// list ([`forward`]), and returns the deduplicated sorted entering reader names.
pub(crate) fn wake_from_moved<'a>(
    stored: &Stored<'_>,
    moved: &[Moved],
    alloc: blaze_own::SharedAlloc<'a>,
) -> Result<SVec<'a, Name>, CliError> {
    if moved.is_empty() {
        return Ok(SVec::new_in(alloc));
    }
    let mut woken: SVec<'a, (Name, Woken)> = SVec::new_in(alloc);
    let _ = readers(stored, moved, &mut woken)?;
    if woken.is_empty() {
        return Ok(SVec::new_in(alloc));
    }
    let mut entering: SVec<'a, (Name, Woken)> = SVec::new_in(alloc);
    let _ = forward(stored, moved, &woken, &mut entering, |_| {})?;
    let mut names: SVec<'a, Name> = SVec::with_capacity_in(entering.len(), alloc);
    names.extend(entering.iter().map(|(name, _)| *name));
    names.sort_unstable();
    names.dedup();
    Ok(names)
}
