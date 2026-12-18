//! An edit's names, by group (end-state.md D158, the incremental half): after an edit, a
//! crate's names are brought up to date by re-solving ONLY the groups whose inputs moved, every
//! other group kept as its record, the result byte-equal to a fresh whole-crate solve of the
//! edited text (tests/names_groups_edit.rs is the proof).
//!
//! The driver reads the records alone (groups.rs `NameGroup`): each group's members with their
//! own-text digests, the cells it `defines` and the cells it read (`cells_read`, each with the
//! digest it saw). It enters:
//!
//! - each group a member of which has another own text now (or is gone), and each module that is
//!   in no group (a `mod` line added);
//! - each group that read a cell that moved: a cell an entered group defines with another digest
//!   now (or no longer), or a cell outside the crate's groups the caller says moved (a
//!   dependency's names, a call's expansion: [`Edit::moved`]); a reader whose recorded digest
//!   equals the cell's value now is not entered.
//!
//! It stops where a re-solved group defines what its old record did (equal bytes write equal
//! defines). A group is asked of the [`GroupSolver`] (the one-group solve), which may answer
//! with several groups (a split) or with a group holding modules outside the ones asked (a
//! merge: an import that closed a cycle); the old groups those modules were in are replaced. A
//! cycle the records show between a new group and the groups it reads (a read added that closes
//! one, which a solve of one side alone cannot see) is a merge the driver finds itself and asks
//! as one group. A solver that cannot solve a group alone refuses by type, and the driver
//! sorts the refusal once ([`MemberRefusalOf`]): a construct the one-group solve does not read
//! from a record yet is [`EditError::NotIncremental`] naming the construct and the module
//! ([`NotIncremental`]); every other refusal is [`EditError::Solve`], a failure of the crate.
//! The driver never chooses a whole solve: a caller that solves the crate whole on
//! `NotIncremental` decides so itself and reports the reason with the run (rule 3).

#![blaze::sans_io]

use blaze_id::{ContentId, ItemKey};
use crate::guarded::GuardedVec;
use blaze_own::{ABTreeMap, ABTreeSet, Alloc, blaze_int::idx};

use super::groups::{ABSENT, NameGroup, RecordError, globs_cell, scope_in};

/// The one-group solve the driver asks: `members`' scopes from their text and, for every other
/// module of the crate, the record of the group that holds it now (`records`).
pub trait GroupSolver<'a> {
    /// Why a group could not be solved alone; the [`MemberRefusal`] it carries, if any, says
    /// whether that is a construct not solved incrementally yet or a failure.
    type Refusal: core::fmt::Debug + MemberRefusalOf;

    /// The groups `members` are in now, each with its record: together they hold every one of
    /// `members` (a split answers with several), and may hold others (a merge).
    fn solve(&mut self, members: &[ItemKey], records: &dyn GroupRecords) -> Result<GuardedVec<'a, NameGroup<'a>>, Self::Refusal>;
}

/// The crate's group records as they stand now, by module: what a one-group solve answers a
/// module outside its group by.
pub trait GroupRecords {
    /// The record of the group that holds `module` now; `None` for a module in no group (one
    /// just added) or of another crate.
    fn group_of(&self, module: ItemKey) -> Option<GroupRef<'_>>;
}

/// A group record, borrowed ([`NameGroup`]'s fields a one-group solve reads).
#[derive(Clone, Copy, Debug)]
pub struct GroupRef<'r> {
    pub members: &'r [ItemKey],
    pub cells_read: &'r [(ItemKey, [u8; 16], ContentId)],
    pub defines: &'r [([u8; 16], ContentId)],
    pub bytes: &'r [u8],
}

impl<'r> GroupRef<'r> {
    pub fn of(g: &'r NameGroup<'_>) -> GroupRef<'r> {
        GroupRef { members: &g.members, cells_read: &g.cells_read, defines: &g.defines, bytes: &g.bytes }
    }

    /// `member`'s finished scope (`ModuleScope` bytes) in the record.
    pub fn scope_of(&self, member: ItemKey) -> Result<&'r [u8], RecordError> {
        scope_in(self.members, self.bytes, member)
    }

    /// The digest of `member`'s globs cell as the record defines it.
    pub fn globs_of(&self, member: ItemKey) -> Option<ContentId> {
        let cell = globs_cell(member);
        self.defines.binary_search_by_key(&cell, |d| d.0).ok().map(|i| self.defines[i].1)
    }

    /// The digest of `member`'s textual cell as the record defines it.
    pub fn textual_of(&self, member: ItemKey) -> Option<ContentId> {
        let cell = super::groups::textual_cell(member);
        self.defines.binary_search_by_key(&cell, |d| d.0).ok().map(|i| self.defines[i].1)
    }
}

/// What a crate solve is asked to solve alone ([`crate::task::Par::names_members`]): the
/// members, sorted, and the records every other module is answered from.
#[derive(Clone, Copy)]
pub struct Members<'r> {
    pub members: &'r [ItemKey],
    pub records: &'r dyn GroupRecords,
    /// The crate's module tree record ([`crate::tree_record`]) as the records were written
    /// with: the solve then reads, outlines and lowers the members' files alone. `None`: the
    /// caller holds none, and the solve walks and lowers every file to make the tree.
    pub tree: Option<&'r [u8]>,
}

impl Members<'_> {
    pub fn holds(&self, module: ItemKey) -> bool {
        self.members.binary_search(&module).is_ok()
    }
}

/// Why a crate solve could not solve its members alone, naming the module (rule 19). Some are
/// constructs the one-group solve does not read from a record yet
/// ([`MemberRefusal::not_incremental`]); the rest are records that did not read or a solve
/// asked wrongly, failures (rule 3: never a reason to solve the crate whole).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MemberRefusal {
    /// A `macro_rules!` lookup walked into the text of `module`, outside the group (its
    /// record's `textual` and `marks` are not read yet).
    Textual { module: ItemKey },
    /// A member read `module`, outside the group and in no record.
    NoRecord { module: ItemKey },
    /// `module`'s record did not give its scope.
    Record { module: ItemKey, error: RecordError },
    /// `module`'s scope in its record did not read.
    Scope { module: ItemKey, error: blaze_format::FormatError },
    /// The scope needs more local indices than the solver can represent.
    IndexLimit { module: ItemKey },
    /// `module`'s record defines no globs cell of it.
    NoGlobsCell { module: ItemKey },
    /// `module`'s scope holds `#[macro_export]` macros an expansion wrote (published to the
    /// root's scope, not read from a record yet).
    MacroExports { module: ItemKey },
    /// `module`'s scope holds an ambiguous binding of its own.
    Ambiguous { module: ItemKey },
    /// A glob edge of `module` (filled from its record) names `source`, which is no module or
    /// enum held here. A module of the crate is always held (the tree record has every one;
    /// one with no record yet is then read as [`MemberRefusal::NoRecord`], a demand), and an
    /// enum its text declares is the tree record's (`TreeRecord::enums`); what is left is an
    /// enum an expansion wrote in a module outside the members, or a dependency's module or
    /// enum its names do not hold: a typed refusal (rule 3).
    GlobSource { module: ItemKey, source: ItemKey },
    /// D116's check re-decides the whole crate: never asked with members.
    DecideCheck,
    /// The module tree record handed in did not read.
    TreeRecord { error: crate::tree_record::TreeRecordError },
    /// The tree record's crate root did not read.
    TreeCrateRoot(blaze_format::FormatError),
}

impl MemberRefusal {
    /// The module the refusal names (its path is printed with it: rule 19).
    pub fn module(&self) -> Option<ItemKey> {
        match *self {
            MemberRefusal::Textual { module }
            | MemberRefusal::NoRecord { module }
            | MemberRefusal::Record { module, .. }
            | MemberRefusal::Scope { module, .. }
            | MemberRefusal::IndexLimit { module }
            | MemberRefusal::NoGlobsCell { module }
            | MemberRefusal::MacroExports { module }
            | MemberRefusal::Ambiguous { module }
            | MemberRefusal::GlobSource { module, .. } => Some(module),
            MemberRefusal::DecideCheck | MemberRefusal::TreeRecord { .. } | MemberRefusal::TreeCrateRoot(_) => None,
        }
    }

    /// The construct this refusal names when it is one the one-group solve does not solve
    /// incrementally yet; `None` for a failure (a record that did not read, a check asked with
    /// members). The one place the two are told apart; every arm is named, none defaulted.
    pub fn not_incremental(&self) -> Option<NotIncremental> {
        match *self {
            MemberRefusal::Textual { module } => Some(NotIncremental::TextualOutside { module }),
            MemberRefusal::NoRecord { module } => Some(NotIncremental::NoRecord { module }),
            MemberRefusal::MacroExports { module } => Some(NotIncremental::MacroExports { module }),
            MemberRefusal::Ambiguous { module } => Some(NotIncremental::Ambiguous { module }),
            MemberRefusal::GlobSource { module, source } => Some(NotIncremental::GlobSource { module, source }),
            MemberRefusal::Record { .. }
            | MemberRefusal::Scope { .. }
            | MemberRefusal::IndexLimit { .. }
            | MemberRefusal::NoGlobsCell { .. }
            | MemberRefusal::DecideCheck
            | MemberRefusal::TreeRecord { .. }
            | MemberRefusal::TreeCrateRoot(_) => None,
        }
    }
}

/// A construct the one-group solve does not solve from records yet, naming the module (and
/// for a glob, its source): what [`EditError::NotIncremental`] carries. Each is a gap of the
/// cell core to close (D158), not a failure of the crate; a caller that answers one with a
/// whole solve chooses so and reports this value with the run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotIncremental {
    /// A `macro_rules!` lookup walked out of the members into `module`'s text, which its
    /// record does not give the sequence of ([`MemberRefusal::Textual`]).
    TextualOutside { module: ItemKey },
    /// A member read `module`, which has no record yet (a module just added that the edit
    /// driver did not solve first; the demand driver, lazy.rs, solves it first).
    NoRecord { module: ItemKey },
    /// `module`'s scope holds `#[macro_export]` macros an expansion wrote, published to the
    /// root's scope and not read from a record yet.
    MacroExports { module: ItemKey },
    /// `module`'s record holds an ambiguous binding of its own.
    Ambiguous { module: ItemKey },
    /// A glob of `module` names `source`, an enum or module no record here holds.
    GlobSource { module: ItemKey, source: ItemKey },
}

/// A solver's refusal that may carry a [`MemberRefusal`]: how [`re_solve`] tells a construct
/// not solved incrementally yet from a failure, and how [`super::lazy::demand`] finds the
/// module read with no record. A refusal with none is a failure of the solve.
pub trait MemberRefusalOf {
    fn member_refusal(&self) -> Option<MemberRefusal>;

    /// The module read with no record, when that is the refusal: the demand lazy.rs answers.
    fn no_record(&self) -> Option<ItemKey> {
        match self.member_refusal() {
            Some(MemberRefusal::NoRecord { module }) => Some(module),
            Some(MemberRefusal::Textual { .. } | MemberRefusal::Record { .. } | MemberRefusal::Scope { .. }
                | MemberRefusal::NoGlobsCell { .. } | MemberRefusal::MacroExports { .. } | MemberRefusal::Ambiguous { .. }
                | MemberRefusal::GlobSource { .. } | MemberRefusal::DecideCheck | MemberRefusal::TreeRecord { .. }
                | MemberRefusal::IndexLimit { .. } | MemberRefusal::TreeCrateRoot(_)) | None => None,
        }
    }
}

impl MemberRefusalOf for MemberRefusal {
    fn member_refusal(&self) -> Option<MemberRefusal> {
        Some(self.clone())
    }
}

/// What a crate solve asked with [`Members`] answers: the members' groups, and the module tree
/// record the solve ended with: the one handed in when the members matched their rows, or the
/// one it made when the record's inputs moved and it walked the tree again (tree_record.rs).
#[derive(Debug)]
pub struct Solved<'a> {
    pub groups: GuardedVec<'a, NameGroup<'a>>,
    pub tree: &'a [u8],
}

/// The one-group solve over a crate solve: `solve_crate` solves the members it is given from
/// their text, every other module from `records` ([`Members`]), and answers with the members'
/// groups. A member that reads a module outside whose group reads back into the members (an
/// import that closed a cycle) makes a group with it: the members are widened by those groups
/// and solved again, until no read leaves the members and comes back. `alloc` holds the
/// widened members.
pub struct OneGroup<'a, F> {
    pub solve_crate: F,
    pub alloc: Alloc<'a>,
    /// The crate's module tree record, handed to each crate solve ([`Members::tree`]); after
    /// each solve, the record it ended with ([`Solved::tree`]). So a solve that walked again
    /// (a member gave a module its first `macro_rules!`, or a `mod` line) hands the new record
    /// to every later solve of the same edit, never the stale one; after the driver returns it
    /// is the crate's newest record, the one the caller keeps.
    pub tree: Option<&'a [u8]>,
}

/// Why [`OneGroup`] did not solve a group alone.
#[derive(Debug)]
pub enum OneGroupRefusal<R> {
    /// The crate solve's refusal ([`MemberRefusal`] among them).
    Crate(R),
    /// The members kept widening past `most` rounds (rule 18).
    Widened { most: usize },
}

impl<R: MemberRefusalOf> MemberRefusalOf for OneGroupRefusal<R> {
    fn member_refusal(&self) -> Option<MemberRefusal> {
        match self {
            OneGroupRefusal::Crate(r) => r.member_refusal(),
            // A bound passed (rule 18): a failure, never a construct to solve whole.
            OneGroupRefusal::Widened { .. } => None,
        }
    }
}

/// The most widenings one [`OneGroup::solve`] takes.
pub const MOST_WIDENINGS: usize = 64;

impl<'a, R: core::fmt::Debug + MemberRefusalOf, F:FnMut(Members<'_>) -> Result<Solved<'a>, R>> GroupSolver<'a> for OneGroup<'a, F> {
    type Refusal = OneGroupRefusal<R>;

    fn solve(&mut self, members: &[ItemKey], records: &dyn GroupRecords) -> Result<GuardedVec<'a, NameGroup<'a>>, Self::Refusal> {
        let mut asked: GuardedVec<'a, ItemKey> = GuardedVec::from_slice_in(members, self.alloc);
        asked.sort_unstable();
        asked.dedup();
        for _ in 0..MOST_WIDENINGS {
            let Solved { groups: got, tree } = (self.solve_crate)(Members { members: &asked, records, tree: self.tree }).map_err(OneGroupRefusal::Crate)?;
            // The newest record goes on: the texts of one edit are fixed, so the record a solve
            // ended with is the tree of those texts.
            self.tree = Some(tree);
            let more = with alloc = self.alloc { closing(&asked, &got, records) };
            if more.is_empty() {
                return Ok(got);
            }
            asked.extend(more.iter().copied());
            asked.sort_unstable();
            asked.dedup();
        }
        Err(OneGroupRefusal::Widened { most: MOST_WIDENINGS })
    }
}

/// Follow reverse reads from the seeds in both `seen` and `todo`, visiting each reader once.
fn include_readers<'a, K: Copy + Ord>(
    reverse: &ABTreeMap<'a, K, GuardedVec<'a, K>>,
    seen: &mut ABTreeSet<'a, K>,
    todo: &mut GuardedVec<'a, K>,
) {
    while let Some(target) = todo.pop() {
        if let Some(readers) = reverse.get(&target) {
            for &reader in readers.iter() {
                if seen.insert(reader) {
                    todo.push(reader);
                }
            }
        }
    }
}

/// The modules outside `asked` on a cycle of reads with it: of the groups `got`'s reads reach
/// through the records, those that read back into `asked`. Each group visited once.
fn closing<'a>(asked: &[ItemKey], got: &[NameGroup<'a>], records: &dyn GroupRecords) -> GuardedVec<'a, ItemKey> using alloc: Alloc<'a> {
    let inside = |k: ItemKey| asked.binary_search(&k).is_ok();
    // Forward: each group outside reached, by its first member.
    let mut reached: ABTreeMap<'a, ItemKey, GroupRef<'_>> = ABTreeMap::new_in(alloc);
    let mut todo: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
    let mut on: ABTreeSet<'a, ItemKey> = ABTreeSet::new_in(alloc);
    for g in got.iter() {
        todo.extend(g.cells_read.iter().map(|r| r.0).filter(|&t| !inside(t)));
    }
    while let Some(t) = todo.pop() {
        let Some(r) = records.group_of(t) else { continue };
        let Some(&first) = r.members.first() else { continue };
        if reached.contains_key(&first) || r.members.iter().any(|&m| inside(m)) {
            continue;
        }
        reached.insert(first, r);
        let mut previous = None;
        for &(table, _, _) in r.cells_read {
            // Adjacent cells of one table lead to the same group.
            if previous == Some(table) {
                continue;
            }
            previous = Some(table);
            if inside(table) {
                on.insert(first);
            } else {
                todo.push(table);
            }
        }
    }
    let mut out: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
    // No path can return without a direct read of `asked`.
    if on.is_empty() {
        return out;
    }
    let mut reverse: ABTreeMap<'a, ItemKey, GuardedVec<'a, ItemKey>> = ABTreeMap::new_in(alloc);
    for (&first, r) in reached.iter() {
        if on.contains(&first) {
            todo.push(first);
            continue;
        }
        for &(table, _, _) in r.cells_read {
            if let Some(&target) = records.group_of(table).and_then(|q| q.members.first()) {
                let readers = reverse.entry(target).or_insert_with(|| GuardedVec::new_in(alloc));
                if readers.last() != Some(&first) {
                    readers.push(first);
                }
            }
        }
    }
    include_readers(&reverse, &mut on, &mut todo);
    for first in on.iter() {
        if let Some(r) = reached.get(first) {
            out.extend(r.members.iter().copied());
        }
    }
    out
}

/// An edit of one crate, as the records and the outlines show it.
#[derive(Clone, Copy, Debug)]
pub struct Edit<'r, 'a> {
    /// The crate's groups before the edit.
    pub old: &'r [NameGroup<'a>],
    /// Every module of the crate now with its own-text digest (groups.rs `own_digest`), sorted
    /// by key, each once.
    pub own: &'r [(ItemKey, ContentId)],
    /// Cells no group of this crate defines that moved, with their value now ([`ABSENT`] for
    /// none): a dependency's names, a call's expansion. Sorted by cell.
    pub moved: &'r [([u8; 16], ContentId)],
}

/// The crate's names after an edit.
#[derive(Debug)]
pub struct Edited<'a> {
    /// Every group now, sorted by first member.
    pub groups: GuardedVec<'a, NameGroup<'a>>,
    /// The modules asked of each solve, in the order asked: one entry per group entered.
    pub entered: GuardedVec<'a, GuardedVec<'a, ItemKey>>,
    /// The groups of before that a result replaced (a re-cut replaces more than were asked).
    pub replaced: u32,
}

/// Why an edit's names were not brought up to date by group, naming the modules (rule 19).
#[derive(Debug)]
pub enum EditError<'a, R> {
    /// `members` hold a construct the one-group solve does not solve from records yet, named
    /// with its module. The driver solves nothing whole: a caller that does chooses so and
    /// reports `why` with the run.
    NotIncremental { members: GuardedVec<'a, ItemKey>, why: NotIncremental },
    /// The solve of `members` failed (a record that did not read, a bound passed, the crate's
    /// own failure): an error of the crate, never a reason to solve it whole.
    Solve { members: GuardedVec<'a, ItemKey>, error: R },
    /// The solver's answer left out `member`, one of those asked.
    Lost { member: ItemKey },
    /// `own` is not sorted by key, each once.
    OwnNotSorted { at: ItemKey },
    /// More groups were entered than [`most_entries`] allows (rule 18): a solver whose
    /// answers do not settle.
    TooManyEntries { most: usize },
}

/// The most groups one edit enters: each group and module of the crate a few times over (a
/// group is entered again only when a cell it read moved since, and cells settle).
pub fn most_entries(groups: usize, modules: usize) -> usize {
    groups.saturating_add(modules).saturating_mul(4).saturating_add(16)
}

/// A planted bug of the tests: the control the oracle must catch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EditPlant {
    None,
    /// The first reader a moved cell would enter is skipped.
    SkipOneReader,
}

/// Brings a crate's names up to date after `edit`, entering only the groups whose inputs moved.
/// `alloc` holds the result and the walk's state.
pub fn re_solve<'a, S: GroupSolver<'a>>(edit: Edit<'_, 'a>, solver: &mut S, alloc: Alloc<'a>) -> Result<Edited<'a>, EditError<'a, S::Refusal>> {
    re_solve_planted(edit, solver, EditPlant::None, alloc)
}

/// The driver's state: the groups now, by slot (a replaced one is `None`).
struct Now<'a> {
    slots: GuardedVec<'a, Option<NameGroup<'a>>>,
    /// Each module's slot.
    at: ABTreeMap<'a, ItemKey, usize>,
    /// The readers of each cell: a member of each group whose record read it (checked against
    /// the group's record when used: a group replaced since may read it no more).
    readers: ABTreeMap<'a, [u8; 16], GuardedVec<'a, ItemKey>>,
    /// Each cell that moved, with its value now.
    latest: ABTreeMap<'a, [u8; 16], ContentId>,
    alloc: Alloc<'a>,
}

impl<'a> Now<'a> {
    fn add(&mut self, g: NameGroup<'a>) -> usize {
        let slot = self.slots.len();
        for &m in g.members.iter() {
            self.at.insert(m, slot);
        }
        let Some(&first) = g.members.first() else {
            // An empty group has no module through which it can be reached.
            self.slots.push(None);
            return slot;
        };
        for &(_, cell, _) in g.cells_read.iter() {
            let alloc = self.alloc;
            let list = self.readers.entry(cell).or_insert_with(|| GuardedVec::new_in(alloc));
            if list.last() != Some(&first) {
                list.push(first);
            }
        }
        self.slots.push(Some(g));
        slot
    }

    /// Whether the group at `slot` must be entered: a member's own text moved or is gone, or a
    /// cell it read holds another value now.
    fn stale(&self, slot: usize, own: &[(ItemKey, ContentId)]) -> bool {
        let Some(g) = self.slots[slot].as_ref() else { return false };
        let own_moved = g.members.iter().zip(g.own.iter()).any(|(m, o)| own_of(own, *m) != Some(*o));
        own_moved || g.cells_read.iter().any(|(_, cell, seen)| self.latest.get(cell).map_or(false, |now| now != seen))
    }

    /// The slots reachable from `from` by reads (a read of a cell of a module in another slot).
    fn reads_of(&self, from: usize, out: &mut GuardedVec<'a, usize>) {
        out.clear();
        let Some(g) = self.slots[from].as_ref() else { return };
        for &(table, _, _) in g.cells_read.iter() {
            if let Some(s) = self.at.get(&table).copied().filter(|&s| s != from) {
                out.push(s);
            }
        }
        out.sort_unstable();
        out.dedup();
    }

    /// The slots on a cycle of reads through `slot` (itself first when there is one, else
    /// empty): the strongly connected component of the read graph that holds it, found from the
    /// records. Bounded by the slot count.
    fn cycle_through(&self, slot: usize) -> GuardedVec<'a, usize> {
        let alloc = self.alloc;
        // Forward: every slot `slot` reaches.
        let mut reach: ABTreeSet<'a, usize> = ABTreeSet::new_in(alloc);
        let mut todo: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
        let mut edges: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
        todo.push(slot);
        while let Some(s) = todo.pop() {
            self.reads_of(s, &mut edges);
            for &t in edges.iter() {
                if reach.insert(t) && t != slot {
                    todo.push(t);
                }
            }
        }
        let mut out: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
        if !reach.contains(&slot) {
            return out;
        }
        // Only cyclic walks need reverse edges. Expand each predecessor once,
        // even when the slot order runs against the direction of the cycle.
        let mut reverse: ABTreeMap<'a, usize, GuardedVec<'a, usize>> = ABTreeMap::new_in(alloc);
        for &s in reach.iter() {
            if s != slot {
                self.reads_of(s, &mut edges);
                for &t in edges.iter() {
                    reverse.entry(t).or_insert_with(|| GuardedVec::new_in(alloc)).push(s);
                }
            }
        }
        let mut back: ABTreeSet<'a, usize> = ABTreeSet::new_in(alloc);
        back.insert(slot);
        todo.push(slot);
        include_readers(&reverse, &mut back, &mut todo);
        out.push(slot);
        out.extend(back.iter().copied().filter(|&s| s != slot));
        out
    }
}

impl GroupRecords for Now<'_> {
    fn group_of(&self, module: ItemKey) -> Option<GroupRef<'_>> {
        let &s = self.at.get(&module)?;
        self.slots[s].as_ref().map(GroupRef::of)
    }
}

fn own_of(own: &[(ItemKey, ContentId)], m: ItemKey) -> Option<ContentId> {
    own.binary_search_by_key(&m, |(k, _)| *k).ok().map(|i| own[i].1)
}

/// [`re_solve`] with a planted bug (the tests' control).
pub(crate) fn re_solve_planted<'a, S: GroupSolver<'a>>(edit: Edit<'_, 'a>, solver: &mut S, plant: EditPlant, alloc: Alloc<'a>) -> Result<Edited<'a>, EditError<'a, S::Refusal>> {
    if let Some(w) = edit.own.windows(2).find(|w| w[0].0 >= w[1].0) {
        return Err(EditError::OwnNotSorted { at: w[1].0 });
    }
    let mut now = Now { slots: GuardedVec::new_in(alloc), at: ABTreeMap::new_in(alloc), readers: ABTreeMap::new_in(alloc), latest: ABTreeMap::new_in(alloc), alloc };
    for g in edit.old.iter() {
        now.add(g.clone());
    }
    let old_slots = now.slots.len();
    let mut queue: ABTreeSet<'a, ItemKey> = ABTreeSet::new_in(alloc);
    // The seeds: members whose own text moved or is gone, modules in no group, readers of the
    // cells the caller says moved.
    for g in edit.old.iter() {
        if g.members.iter().zip(g.own.iter()).any(|(m, o)| own_of(edit.own, *m) != Some(*o)) {
            if let Some(&first) = g.members.first() {
                queue.insert(first);
            }
        }
    }
    for &(m, _) in edit.own.iter() {
        if !now.at.contains_key(&m) {
            queue.insert(m);
        }
    }
    let mut skipped = Skipping { armed: plant == EditPlant::SkipOneReader, member: None };
    for &(cell, value) in edit.moved.iter() {
        now.latest.insert(cell, value);
        if let Some(list) = now.readers.get(&cell) {
            for &m in list.iter() {
                if skipped.lets(m) {
                    queue.insert(m);
                }
            }
        }
    }
    let most = most_entries(edit.old.len(), edit.own.len());
    let mut entered: GuardedVec<'a, GuardedVec<'a, ItemKey>> = GuardedVec::new_in(alloc);
    let mut replaced_old: ABTreeSet<'a, usize> = ABTreeSet::new_in(alloc);
    while let Some(k) = queue.pop_first() {
        // What to ask: the group `k` is in, without its modules gone; or `k` alone, a new module.
        let mut asked: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        match now.at.get(&k).copied() {
            Some(slot) => {
                if !now.stale(slot, edit.own) {
                    continue;
                }
                let Some(g) = now.slots[slot].as_ref() else { continue };
                asked.extend(g.members.iter().copied().filter(|&m| own_of(edit.own, m).is_some()));
                if asked.is_empty() {
                    // Every member is gone: what it defined is absent now.
                    let moved = replace(&mut now, &[slot], GuardedVec::new_in(alloc), &mut replaced_old, old_slots);
                    enter_readers(&mut now, &moved, &mut queue, &mut skipped);
                    continue;
                }
            }
            None if own_of(edit.own, k).is_some() => asked.push(k),
            None => continue,
        }
        // Solve; a cycle the records show through a result is asked again as one group.
        loop {
            if entered.len() >= most {
                return Err(EditError::TooManyEntries { most });
            }
            entered.push(asked.clone());
            let got = match solver.solve(&asked, &now) {
                Ok(got) => got,
                Err(error) => {
                    return Err(match error.member_refusal().and_then(|r| r.not_incremental()) {
                        Some(why) => EditError::NotIncremental { members: asked, why },
                        None => EditError::Solve { members: asked, error },
                    });
                }
            };
            for &m in asked.iter() {
                if !got.iter().any(|g| g.members.binary_search(&m).is_ok()) {
                    return Err(EditError::Lost { member: m });
                }
            }
            // The slots the answer replaces: every slot of a module it holds.
            let mut gone: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
            for g in got.iter() {
                gone.extend(g.members.iter().filter_map(|m| now.at.get(m).copied()));
            }
            gone.sort_unstable();
            gone.dedup();
            // Modules of a replaced group the answer does not hold are asked again on their own.
            for &s in gone.iter() {
                if let Some(g) = now.slots[s].as_ref() {
                    for &m in g.members.iter() {
                        if !got.iter().any(|n| n.members.binary_search(&m).is_ok()) {
                            queue.insert(m);
                        }
                    }
                }
            }
            let first = got.len();
            let moved = replace(&mut now, &gone, got, &mut replaced_old, old_slots);
            let new_slots = now.slots.len() - first..now.slots.len();
            enter_readers(&mut now, &moved, &mut queue, &mut skipped);
            // A merge the records show: a new group on a cycle of reads.
            let mut merged: Option<GuardedVec<'a, ItemKey>> = None;
            for s in new_slots {
                let cycle = now.cycle_through(s);
                if cycle.len() > 1 {
                    let mut members: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
                    for &c in cycle.iter() {
                        if let Some(g) = now.slots[c].as_ref() {
                            members.extend(g.members.iter().copied());
                        }
                    }
                    members.sort_unstable();
                    merged = Some(members);
                    break;
                }
            }
            match merged {
                Some(m) => asked = m,
                None => break,
            }
        }
    }
    let mut groups: GuardedVec<'a, NameGroup<'a>> = GuardedVec::new_in(alloc);
    groups.extend(now.slots.into_iter().flatten());
    groups.sort_unstable_by_key(|g| g.members.first().copied());
    let replaced = u32::try_from(replaced_old.len()).map_err(|_| EditError::TooManyEntries { most: idx(u32::MAX) })?;
    Ok(Edited { groups, entered, replaced })
}

/// Replaces the groups at `gone` by `got`: the cells whose value moved, each with its value now
/// (recorded in `latest`).
fn replace<'a>(now: &mut Now<'a>, gone: &[usize], got: GuardedVec<'a, NameGroup<'a>>, replaced_old: &mut ABTreeSet<'a, usize>, old_slots: usize) -> GuardedVec<'a, [u8; 16]> {
    let alloc = now.alloc;
    let mut before: ABTreeMap<'a, [u8; 16], ContentId> = ABTreeMap::new_in(alloc);
    for &s in gone.iter() {
        if s < old_slots {
            replaced_old.insert(s);
        }
        if let Some(g) = now.slots[s].take() {
            for &m in g.members.iter() {
                now.at.remove(&m);
            }
            for &(cell, d) in g.defines.iter() {
                before.insert(cell, d);
            }
        }
    }
    let mut after: ABTreeMap<'a, [u8; 16], ContentId> = ABTreeMap::new_in(alloc);
    for g in got {
        for &(cell, d) in g.defines.iter() {
            after.insert(cell, d);
        }
        now.add(g);
    }
    let mut moved: GuardedVec<'a, [u8; 16]> = GuardedVec::new_in(alloc);
    for (&cell, &d) in before.iter() {
        let value = after.get(&cell).copied().unwrap_or(ABSENT);
        if value != d {
            moved.push(cell);
            now.latest.insert(cell, value);
        }
    }
    for (&cell, &d) in after.iter() {
        if !before.contains_key(&cell) {
            moved.push(cell);
            now.latest.insert(cell, d);
        }
    }
    moved.sort_unstable();
    moved
}

/// Queues the readers of each moved cell (a reader whose record saw the value now is passed
/// over when popped: [`Now::stale`]).
fn enter_readers<'a>(now: &mut Now<'a>, moved: &[[u8; 16]], queue: &mut ABTreeSet<'a, ItemKey>, skip: &mut Skipping) {
    for cell in moved.iter() {
        let Some(list) = now.readers.get(cell) else { continue };
        for &m in list.iter() {
            let reads = now.at.get(&m).and_then(|&s| now.slots[s].as_ref()).map_or(false, |g| g.cells_read.iter().any(|(_, c, _)| c == cell));
            if reads && skip.lets(m) {
                queue.insert(m);
            }
        }
    }
}

/// [`EditPlant::SkipOneReader`]: the first reader met is never entered by a read.
struct Skipping {
    armed: bool,
    member: Option<ItemKey>,
}

impl Skipping {
    fn lets(&mut self, m: ItemKey) -> bool {
        if self.member == Some(m) {
            return false;
        }
        if self.armed {
            self.armed = false;
            self.member = Some(m);
            return false;
        }
        true
    }
}
