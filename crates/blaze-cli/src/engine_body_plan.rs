//! Which unit of a crate checks each body: decided from the units' records alone (lane RP1).
//!
//! A package's units are crates of their own (the crate list's rows: the lib, each bin, the lib's
//! test harness, each integration test), each with its cfg set (blaze-unit-graph resolve.rs
//! `unit_cfg`: `test` on a test harness, `feature = ".."` for each feature on). Which files and
//! items a unit holds is its names task's decision, recorded in its items record (its file rows,
//! and its items under the unit's cfg). The planner outlines files forward from text, cfg-blind
//! (engine_check.rs `plan`): `#[cfg(test)] mod tests;` names `src/tests.rs` for every unit of the
//! crate. Which units REACH a file, and which hold a ROW of a body, is read against what plan time
//! knows of each unit's cfg (engine_plan_cfg.rs, D191's cfg-aware holders: a unit's `test`, in
//! three values): the lib unit with no build script does not reach `src/tests.rs`
//! ([`reached_under`]), and has no row of a `#[cfg(test)]` entry; a test build has none of a
//! `#[cfg(not(test))]` one. What plan time cannot decide keeps every reacher's row, counted.
//!
//! THE RULE (D191: every unit that holds a body checks it). A body's rows are planned from text,
//! one for each member unit whose module tree reaches its file ([`Reach`]) and whose `test` does
//! not cut the body's entry (engine_plan_cfg.rs [`Cut`]), in rank
//! (non-test units first, then the crate list's order): the first keeps the body's plain name
//! (the BASE row, the name a body one unit reaches has always had), each other's row is the name
//! at its view (blaze-drive view.rs `at_view`, the one spelling; [`ViewPlan`] the strategy). Each
//! row is its own unit's alone ([`Holders::decide`]): checked in that unit's world when its
//! records hold the body, else said the way that unit's records say it. A unit's refusal (its
//! records could not be read) refuses its own row; another unit's row of the body is checked.
//! What no unit holds is no unit's body, never a refusal:
//! - a file no unit's items record lists (a `cfg` on its `mod` cut it in every unit): its rows
//!   are no unit's, each with no finding; ONE note for the file, a block of the lines record
//!   under the file's own name with no engine row (so a certificate replays it and no finding
//!   stops one), counted ([`Outside::lines`]);
//! - an entry of a held file no holding unit's records hold (a `cfg` inside the file, or a macro
//!   that replaced it): no unit's body; counted in the plan's line, no note each.
//!
//! A row whose unit does not hold the body (its file's `mod` cut by the unit's cfg, its entry
//! left out: `#[cfg(test)] fn only_in_tests` in the lib's row) is done with no finding and no
//! check: nothing of it is called checked.
//!
//! WHAT A ROW READS (rule 21). A row that is not its unit's body reads its unit's items section's
//! cell (`NameCell::Whole { section: Items }`, which moves when its file rows or items move: a
//! `#[cfg(test)]` taken off `mod tests;` adds the file to the lib unit's rows), or its names
//! record whole when its crate has no cell table ([`Holders::cells`]): the unit that comes to hold
//! the body enters its row again. A checked row reads its own unit's records through the checker,
//! so its unit's losing the body moves those reads. Which units reach a file is the plan's (each
//! row's NAME): a `mod` that moves a reach moves the reached file's plan.

use bstd::int::idx;
use core::fmt;

use blaze_drive::cells::Cell;
use blaze_drive::key::ABSENT;
use blaze_drive::view::{MemberView, ViewKey, ViewPlan, at_view};
use blaze_drive::{Kind, Locate, Name};
use blaze_engine::{CellId, Task, View};
use blaze_hash::HashSet;
use blaze_ids::ContentId;
use std::vec::Vec;
use blaze_run::guarded::GuardedVec;
use blaze_scope::names_cells::{NameCell, Section};
use blaze_world::crate_list::{CrateGraph, CrateList};
use bstd::mem::Frame;
use std::alloc::Global;

use crate::engine_plan_cfg::{Cut, PlanCuts, file_cuts, part_cut};
use crate::engine_tasks::{CELLS, Outlined, WHOLE};
use crate::guarded::{Scratch, dedup_sorted};
use blaze_expand::Tri;

/// Planner slices are sorted. A report over a reordered subset still resolves by name.
pub(crate) fn outline_for<'o, 'h>(outlined: &'o [Outlined<'h>], file: Name) -> Option<&'o Outlined<'h>> {
    match outlined.binary_search_by_key(&file, |one| one.name) {
        Ok(at) => outlined.get(at),
        Err(_) => outlined.iter().find(|one| one.name == file),
    }
}

/// Profile and test reports cannot return placement errors. Keep the identity and the
/// failure in the report when the final outline or its checkout path is unavailable.
pub(crate) fn reported_path<'o>(outlined: &'o [Outlined<'_>], name: Name) -> std::borrow::Cow<'o, str> {
    let Some(file) = outline_for(outlined, name) else {
        return std::borrow::Cow::Owned(std::format!("<missing outline for {name:?}>"));
    };
    match core::str::from_utf8(&file.path) {
        Ok(path) => std::borrow::Cow::Borrowed(path),
        Err(error) => std::borrow::Cow::Owned(std::format!("<invalid UTF-8 path for {name:?}: {error}, bytes {:?}>", file.path.as_slice())),
    }
}

/// Where the rule is (rule 19).
const RULE: &str = "engine_body_plan.rs";

/// The words of an entry a unit holds the file of, but whose records hold no body at the entry
/// (engine_bodies.rs `groups`): not that unit's body ([`BodyIs::Absent`]), never a refusal.
pub(crate) const ENTRY_ABSENT: &str = "no body of its crate's records is at this entry (a `cfg` left it out, or a macro replaced it)";

/// The refusal of a planned body whose file a unit holds, but whose records' walk of the file
/// listed no entry at its name: a fault of the plan or the records, named (rule 3).
pub(crate) const NO_ENTRY: &str = "its crate's records list no entry with a body at this name, though they hold its file (engine_body_plan.rs `decide`)";

/// The refusal of a row whose unit the plan's reach gives the file, and which made no claim on
/// it while others did: the setup did not visit the unit whose row was entered (engine_bodies.rs
/// `groups`), a fault named (rule 3), read nothing, so owed and entered again.
pub(crate) const NO_CLAIM: &str = "its unit made no claim on its file though the plan's reach gives the unit this file (engine_bodies.rs `groups` did not visit the unit whose row was entered)";

/// The domain of the out of a body no unit holds.
const OUTSIDE_DOMAIN: &str = "blaze-cli engine bodies no unit's 1";

/// The domain of a plan note's block name ([`note_name`]).
const NOTE_DOMAIN: &str = "blaze-cli engine body plan file note 1";

/// The domain of a shared body's row source ([`source_at_views`]).
const VIEWS_DOMAIN: &str = "blaze-cli engine body rows at views 1";

/// The domain of a body's row source folded with its cumulative cfg-attribute chain
/// ([`source_with_cfg`]).
const CFG_SOURCE_DOMAIN: &str = "blaze-cli engine body row cfg 1";

/// Folds the cumulative cfg-attribute chain hash (file `#![cfg]`s + enclosing ancestors' `#[cfg]`s
/// + entry's own `#[cfg]`s) into a body's `source` so editing any enclosing `#[cfg]` moves the
/// body's task key directly without needing `Decision::Absent` to read `Section::Items` (rule 21).
pub(crate) fn source_with_cfg(source: ContentId, cfg: ContentId) -> ContentId {
    let mut h = blaze_ids::Hasher::new(CFG_SOURCE_DOMAIN);
    h.update(&source.0);
    h.update(&cfg.0);
    h.finish()
}

/// The source of each row of a body two units or more reach (D191): its text's source and every
/// such unit's view, in rank. A row's block names the units its body's rows are at
/// (engine_lines.rs `VIEW`, how a finding only some rows hold is printed), so they are inputs of
/// its key (rule 21): a unit that comes to reach the file, or leaves it, enters every row of its
/// bodies again, and a standing row's block never names a stale set. A body one unit reaches
/// keeps its text's source: its row and its output are as before D191.
pub(crate) fn source_at_views(source: ContentId, views: &[ViewKey]) -> ContentId {
    let mut h = blaze_ids::Hasher::new(VIEWS_DOMAIN);
    h.update(&source.0);
    for view in views.iter() {
        h.update(&view.0.0);
    }
    h.finish()
}

pub(crate) use blaze_cli_records::unit::Unit;

/// What one unit's records say of one file its module tree reaches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FileIs {
    /// Its items record lists the file, and the file's entries were read through its records.
    Held,
    /// Its items record lists no file at the path: a `cfg` on the `mod` cut it in this unit.
    NotHeld,
    /// The unit's records could not say (they did not open, its scope was cut, its file's text
    /// did not read): refused by name.
    Refused(&'static str),
}

/// One unit's word on one file, by the file's name: a claim is made without the file's outline
/// (a standing member's claims are its members record's, engine_members_record.rs), and a
/// decision asks the claims of its task's file by name ([`Holders::decide`]).
#[derive(Clone, Copy, Debug)]
pub(crate) struct FileClaim<'f> {
    /// The file's `FileItems` name.
    pub(crate) file: Name,
    pub(crate) unit: u32,
    pub(crate) is: FileIs,
    /// The cells its refusal is a function of (plan row A8), or, for a held file, those a body
    /// the records do not list is refused on.
    pub(crate) reads: &'f [CellId],
}

/// What one unit's records say of one body (an outline entry) of a file it holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum BodyIs {
    /// The records hold it: the unit can check it.
    Held,
    /// The records hold no body at the entry ([`ENTRY_ABSENT`]): not this unit's body.
    Absent,
    /// The records hold it but cannot give it a check, and why.
    Refused(&'static str),
}

impl BodyIs {
    /// A body's word from a refusal's words: [`ENTRY_ABSENT`] is no refusal.
    pub(crate) fn of_refusal(why: &'static str) -> BodyIs {
        if why == ENTRY_ABSENT { BodyIs::Absent } else { BodyIs::Refused(why) }
    }
}

/// One unit's word on one body; `took` is the caller's index of what it found for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct BodyClaim {
    pub(crate) name: Name,
    pub(crate) unit: u32,
    pub(crate) is: BodyIs,
    pub(crate) took: u32,
}

/// What one unit's row of one body is ([`Holders::decide`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Decision {
    /// No member unit claimed its file (no unit's module tree reaches it).
    Unreached,
    /// The unit's records hold it: the unit checks it (`took`: its claim's index).
    Taken { took: u32, unit: u32 },
    /// The unit's records refused it, or refused its file.
    Refused { why: &'static str, took: Option<u32> },
    /// The unit holds its file, not the entry (a `cfg` in the file, or a macro replaced it).
    Absent { took: Option<u32> },
    /// The unit does not hold its file.
    NotHeld,
}

/// Every member unit's word on the files and bodies it reaches: what each body's
/// decision is made from. Built once a Bodies phase (engine_bodies.rs `groups`).
pub(crate) struct Holders<'f> {
    units: Vec<Unit>,
    by_name: Vec<(Name, usize)>,
    /// Sorted by (file, unit), one a (file, unit).
    files: Vec<FileClaim<'f>>,
    /// Sorted by (name, unit), one a (name, unit).
    bodies: Vec<BodyClaim>,
}

/// The two not-held proof cells for one unit: `files` (`NameCell::Files`, moving only when the
/// unit's held file list changes: `Decision::NotHeld`) and `cfg_atoms` (`NameCell::CfgAtoms`,
/// moving only when the unit's cfg atoms change: `Decision::Absent`, alongside `files` and the
/// body's own task key which folds the entry's enclosing cfg chain). Neither moves when an
/// unrelated private item is added to any file in the crate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct UnitCells {
    pub(crate) files: CellId,
    pub(crate) cfg_atoms: CellId,
}

fn unit_index(names: impl ExactSizeIterator<Item = Name>) -> impl ExactSizeIterator<Item = (Name, usize)> {
    names.enumerate().map(|(at, name)| (name, at))
}

fn unit_at(index: &[(Name, usize)], name: Name) -> Option<u32> {
    let at = index.partition_point(|one| one.0 < name);
    u32::try_from(index.get(at).filter(|one| one.0 == name)?.1).ok()
}

impl<'f> Holders<'f> {
    /// Reach ranks rows. Claims are queried by unit index, independent of rank.
    pub(crate) fn new(units: Vec<Unit>, mut files: Vec<FileClaim<'f>>, bodies: impl Iterator<Item = BodyClaim>) -> Holders<'f> {
        let mut by_name = Vec::with_capacity(units.len());
        by_name.extend(unit_index(units.iter().map(|one| one.name)));
        by_name.sort_unstable();
        files.sort_by_key(|one| (one.file, one.unit));
        files.dedup_by_key(|one| (one.file, one.unit));
        let mut claims: Vec<BodyClaim> = bodies.collect();
        claims.sort_by_key(|one| (one.name, one.unit));
        claims.dedup_by_key(|one| (one.name, one.unit));
        Holders { units, by_name, files, bodies: claims }
    }

    /// Every unit's claim on file `file` (its `FileItems` name), in unit order.
    fn file_claims(&self, file: Name) -> &[FileClaim<'f>] {
        let from = self.files.partition_point(|one| one.file < file);
        let rest = &self.files[from..];
        &rest[..rest.partition_point(|one| one.file == file)]
    }

    fn body_claim(&self, name: Name, unit: u32) -> Option<&BodyClaim> {
        let Ok(at) = self.bodies.binary_search_by_key(&(name, unit), |one| (one.name, one.unit)) else { return None };
        Some(&self.bodies[at])
    }

    /// The index of the unit whose `CrateScope` task is `name`: what a row's unit (the plan's,
    /// by name: [`Reacher::unit`]) is among these units. Asked once a unit a phase.
    pub(crate) fn unit_named(&self, name: Name) -> Option<u32> {
        unit_at(&self.by_name, name)
    }

    /// UNIT `unit`'S ROW of body `name` (its base name) of file `file` (D191), from that unit's
    /// claims alone: no other unit's word decides it. `passed` gets the unit when the row is not
    /// its body (its not-held cell, [`Holders::cells`], is what the row reads: the unit that
    /// comes to hold it moves it), and `reads` the cells of its refusal.
    pub(crate) fn decide(&self, name: Name, file: Name, unit: u32, passed: &mut Vec<u32>, reads: &mut Vec<CellId>) -> Decision {
        passed.clear();
        reads.clear();
        let claims = self.file_claims(file);
        let Ok(at) = claims.binary_search_by_key(&unit, |one| one.unit) else {
            return match claims.is_empty() {
                true => Decision::Unreached,
                false => Decision::Refused { why: NO_CLAIM, took: None },
            };
        };
        let claim = &claims[at];
        match claim.is {
            FileIs::NotHeld => {
                passed.push(unit);
                Decision::NotHeld
            }
            FileIs::Refused(why) => {
                reads.extend_from_slice(claim.reads);
                Decision::Refused { why, took: None }
            }
            FileIs::Held => match self.body_claim(name, unit) {
                Some(BodyClaim { is: BodyIs::Held, took, .. }) => Decision::Taken { took: *took, unit },
                Some(BodyClaim { is: BodyIs::Absent, took, .. }) => {
                    passed.push(unit);
                    Decision::Absent { took: Some(*took) }
                }
                Some(BodyClaim { is: BodyIs::Refused(why), took, .. }) => {
                    reads.extend_from_slice(claim.reads);
                    Decision::Refused { why: *why, took: Some(*took) }
                }
                None => {
                    reads.extend_from_slice(claim.reads);
                    Decision::Refused { why: NO_ENTRY, took: None }
                }
            },
        }
    }

    /// Whether NO unit holds body `name` of file `file`, and why: the plan's note and count
    /// ([`Outside`]). Said only when each of the `reachers` units that reach the file claimed it:
    /// a unit with no claim was not visited, which a unit that does not hold the file always is
    /// (its claim is the members record's, engine_bodies.rs `groups`), so it holds the file and
    /// may hold the body. `None`: some unit holds it or refused it, or that is not known.
    pub(crate) fn outside(&self, name: Name, file: Name, reachers: usize) -> Option<OutsideIs> {
        let claims = self.file_claims(file);
        if claims.is_empty() || claims.len() < reachers {
            return None;
        }
        let mut held_file = false;
        for claim in claims.iter() {
            match claim.is {
                FileIs::Refused(_) => return None,
                FileIs::NotHeld => {}
                FileIs::Held => {
                    held_file = true;
                    if self.body_claim(name, claim.unit).map(|one| one.is) != Some(BodyIs::Absent) {
                        return None;
                    }
                }
            }
        }
        Some(if held_file { OutsideIs::EntryAbsent } else { OutsideIs::FileNotHeld })
    }

    /// The not-held proofs for each unit, shared by every decision in this phase.
    pub(crate) fn unit_cells(&self, grains: &crate::engine_scope_reads::ReadGrains<'_>, g: blaze_own::Alloc<'static>) -> Scratch<'static, UnitCells> {
        with alloc = g {
            let mut ids = Scratch::with_capacity(self.units.len());
            ids.extend_from_iter(self.units.iter().map(|one| UnitCells {
                files: grains.place(files_cell(one.name, one.prefix), false),
                cfg_atoms: grains.place(cfg_atoms_cell(one.name, one.prefix), false),
            }));
            ids
        }
    }

    /// What a row is a function of: its `passed` unit's not-held cells (`NameCell::Files` when the
    /// file itself is not held; `NameCell::Files` + `NameCell::CfgAtoms` when the file is held but
    /// the entry is cfg'd out, as its enclosing cfg chain is already folded into its task key) and
    /// its refusal's `reads`, sorted and deduplicated in the phase frame.
    pub(crate) fn cells<'a>(unit_cells: &[UnitCells], decided: Decision, passed: &[u32], reads: &[CellId], frame: &'a Frame) -> &'a [CellId] {
        let file_only = matches!(decided, Decision::NotHeld);
        let extra = if file_only { passed.len() } else { passed.len().saturating_mul(2) };
        let mut ids = blaze_own::Vec::with_capacity_in(extra + reads.len(), frame);
        for &unit in passed.iter() {
            if let Some(&pair) = usize::try_from(unit).ok().and_then(|i| unit_cells.get(i)) {
                ids.push(pair.files);
                if !file_only && pair.cfg_atoms != pair.files {
                    ids.push(pair.cfg_atoms);
                }
            }
        }
        ids.extend_from_slice(reads);
        ids.sort_unstable();
        ids.dedup();
        ids.into_bump_slice()
    }
}

/// Which cell says a unit's items record does not list a file: the unit's `Files` cell when its
/// crate's names task (`name`, of crate prefix `prefix`) defines a cell table ([`CELLS`]), else
/// its names record whole ([`WHOLE`]). A `#[cfg(test)]` taken off a `mod` adds the file and moves
/// this cell; adding or editing items within an already held file leaves it unchanged.
pub(crate) fn file_not_held_cell(view: View<'_, '_>, name: Name, prefix: [u8; 8]) -> CellId {
    let table = CellId { of: name, cell: CELLS };
    if view.cell(&table) != ABSENT { files_cell(name, prefix) } else { CellId { of: name, cell: WHOLE } }
}

/// THE ONE HOME of "which cell says a unit's items section changed": the unit's items section's
/// cell when its crate's names task (`name`, of crate prefix `prefix`) defines a cell table
/// ([`CELLS`]), else its names record whole ([`WHOLE`]), which that section is part of.
pub(crate) fn not_held_cell(view: View<'_, '_>, name: Name, prefix: [u8; 8]) -> CellId {
    let table = CellId { of: name, cell: CELLS };
    if view.cell(&table) != ABSENT { items_cell(name, prefix) } else { CellId { of: name, cell: WHOLE } }
}

fn files_cell(of: Name, prefix: [u8; 8]) -> CellId {
    CellId { of, cell: Cell(NameCell::Files { krate: prefix }.key()) }
}

fn cfg_atoms_cell(of: Name, prefix: [u8; 8]) -> CellId {
    CellId { of, cell: Cell(NameCell::CfgAtoms { krate: prefix }.key()) }
}

fn items_cell(of: Name, prefix: [u8; 8]) -> CellId {
    CellId { of, cell: Cell(NameCell::Whole { krate: prefix, section: Section::Items }.key()) }
}

/// A file a crate's module tree reaches that none of the request's outlines holds: the planner
/// outlines the root of every member target and every file part it walks, or stops (engine_check.rs
/// `plan`, `wants`), and the ready setup reads back every file of a member it visits; so a gap is
/// the reader's bug, named, never a file quietly left out of a crate (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Unoutlined {
    /// The file no outline holds (the root itself, or a file part of a reached outline).
    pub(crate) file: Name,
    /// The crate root whose walk reached it.
    pub(crate) root: Name,
}

impl fmt::Display for Unoutlined {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: the module tree of the crate rooted at {:?} reaches this file, and none of the request's outlines holds it ({RULE} `reached`)", self.file, self.root)
    }
}

/// THE OUTLINE A UNIT HOLDS ITS ITEMS RECORD'S FILE AT `path` AS (D191): the file's outlines are
/// one per name it is planned by, and one file can have two: a `mod config;` plans the slot
/// `cli/config.rs`, read at `cli/config/mod.rs` (engine_bodies.rs `slot_names`), and another
/// crate's `#[path = "../../cli/config/mod.rs"] mod config;` plans `cli/config/mod.rs` itself
/// (work.rs `module_file`; turso's tursodb and tursopg, c1814). A unit's bodies' rows are named
/// from the outlines its module tree reaches ([`Reach`]), so the one it holds is the one it
/// reaches (`reach`, sorted: [`reached_under`]). The first outline at `path` held for both, so
/// the unit that reached the other said it held nothing there and its rows went unchecked, noted
/// "not part of this build". A unit that reaches no outline at `path` holds the first (the one
/// there is, but for a file named twice). `None`: no outline is at `path`.
pub(crate) fn outline_at_path(outlined: &[Outlined<'_>], path: &[u8], reach: &[Name]) -> Option<usize> {
    let mut first = None;
    for (at, one) in outlined
        .iter()
        .enumerate()
        .filter(|(_, one)| one.path.as_slice() == path && !crate::data_include::is_data(one.edition))
    {
        if reach.binary_search(&one.name).is_ok() {
            return Some(at);
        }
        first.get_or_insert(at);
    }
    first
}

/// Whether a heads-phase reach walk's `outlined` slice holds every scoped member's complete
/// module tree (the `Phases` path) or only the edited files plus the members loaded on demand
/// for entering tasks (the `Ready` path's `ready_pre_heads`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OutlineReachMode {
    /// Complete workspace outline slice (`Phases`): every scoped member's root and transitive
    /// file parts must be in `outlined`, else [`Unoutlined`].
    Complete,
    /// Partial outline slice (`Ready` pre-heads): a standing sibling member whose root was
    /// intentionally deferred is absent from `outlined` and skipped (`Ok(None)`), while any
    /// loaded member whose root IS present in `outlined` must still have every transitive file
    /// part outlined (`Err(Unoutlined)` on any gap, preserving rule 3).
    PartialReady,
}

/// Walks the module tree rooted at `root` under `mode`:
/// - [`OutlineReachMode::Complete`]: requires `root` and every transitive file part in `outlined`.
/// - [`OutlineReachMode::PartialReady`]: returns `Ok(None)` when `root` itself is not in
///   `outlined` (a deferred standing sibling member on the `Ready` path); when `root` IS in
///   `outlined`, requires every transitive file part to be outlined (returning `Err(Unoutlined)`
///   on any missing child).
pub(crate) fn reached_in_mode(
    outlined: &[Outlined<'_>],
    root: Name,
    mode: OutlineReachMode,
    g: blaze_own::Alloc<'static>,
) -> Result<Option<Scratch<'static, Name>>, Unoutlined> {
    match mode {
        OutlineReachMode::Complete => reached(outlined, root, g).map(Some),
        OutlineReachMode::PartialReady => {
            if outlined.binary_search_by(|one| one.name.cmp(&root)).is_err() {
                return Ok(None);
            }
            reached(outlined, root, g).map(Some)
        }
    }
}

/// The files (by name, sorted) a crate's module tree reaches from its root file `root`: the root
/// and every file a reached outline names as a file part, transitively, as the planner walked
/// them (engine_check.rs `plan`), cfg-blind: a file two crates reach is in both crates' walks, and
/// a unit whose cfg cuts a `mod` still reaches its file (whether it HOLDS it is its items record's
/// word, [`not_held_cell`]). A reached file with no outline in `outlined` is [`Unoutlined`]. In `g`.
pub(crate) fn reached(outlined: &[Outlined<'_>], root: Name, g: blaze_own::Alloc<'static>) -> Result<Scratch<'static, Name>, Unoutlined> {
    reached_with_found(outlined, root, &[], g)
}

/// Walk one unit's root and discovered files together. Overlapping subtrees
/// share the visited set even when every descendant is also a seed.
pub(crate) fn reached_with_found(
    outlined: &[Outlined<'_>],
    root: Name,
    found: &[FoundEdge],
    g: blaze_own::Alloc<'static>,
) -> Result<Scratch<'static, Name>, Unoutlined> {
    walk_files(outlined, None, root, Tri::Unknown, found, None, g)
}

/// The files (by name, sorted) the module tree of a unit whose `test` is `test`
/// (engine_plan_cfg.rs `test_atom`) reaches from its root file `root`, as [`reached`] walks them,
/// but for what plan time knows of the unit's cfg: a file whose own `#![cfg]`s, or a file part
/// whose `mod` entry's chain (engine_plan_cfg.rs [`Cut`]), is `No` under `test` is not entered,
/// so neither it nor what it names is reached. An `Unknown` is entered (the unit's items record
/// says whether it holds it, [`not_held_cell`]). What the Bodies rows and their setup ask
/// ([`Reach::walk`], engine_bodies.rs `groups`); the heads' walk stays cfg-blind (engine_heads.rs).
/// `cuts`: `outlined`'s, made once for every walk over it. A file with no `#[cfg]` is walked as
/// [`reached`] walks it. `found`: the unit's found files ([`FoundEdge`], [`Reach::found_of`]),
/// walked from as the root is (each its own `#![cfg]` read, then its file parts): the files its
/// names read that no `mod` the walk follows names. In `g`.
pub(crate) fn reached_under(outlined: &[Outlined<'_>], cuts: &PlanCuts<'_, '_, '_>, root: Name, test: Tri, found: &[FoundEdge], g: blaze_own::Alloc<'static>) -> Result<Scratch<'static, Name>, Unoutlined> {
    walk_files(outlined, Some(cuts), root, test, found, None, g)
}

/// Like [`reached_under`], also recording into `test_cut` every file (and its transitive file
/// parts) skipped specifically because a `test`-dependent cfg (`Cut::cuts_by_test`, e.g.
/// `#[cfg(test)] mod resolve_tests;` inside an example target compiled only with `test = No`)
/// cut it.
fn walk_files(
    outlined: &[Outlined<'_>],
    cuts: Option<&PlanCuts<'_, '_, '_>>,
    root: Name,
    test: Tri,
    found: &[FoundEdge],
    test_cut: Option<&mut HashSet<Name, blaze_own::Alloc<'static>>>,
    g: blaze_own::Alloc<'static>,
) -> Result<Scratch<'static, Name>, Unoutlined> {
    with alloc = g {
        let mut seen = HashSet::new_in(g);
        let mut reached = Scratch::new();
        let mut next: Scratch<'static, Name> = Scratch::new();
        let mut cut_next: Scratch<'static, Name> = Scratch::new();
        next.push(root);
        next.extend_from_iter(found.iter().map(|edge| edge.file));
        while let Some(name) = next.pop() {
            if !seen.insert(name) { continue; }
            let at = outlined.binary_search_by(|one| one.name.cmp(&name)).map_err(|_| Unoutlined { file: name, root })?;
            let file = cuts.map(|cuts| cuts.file(at)).transpose().map_err(|error| Unoutlined { file: error.file, root })?.flatten();
            if let Some(f) = file {
                if f.own.cuts(test) {
                    if test_cut.is_some() && f.own.cuts_by_test(test) {
                        cut_next.push(name);
                    }
                    continue;
                }
            }
            reached.push(name);
            if let Ok(record) = &outlined[at].made {
                for part in record.parts.iter() {
                    if !matches!(part.locate, Locate::File { edition } if !crate::data_include::is_data(edition)) {
                        continue;
                    }
                    let cut = part_cut(file, part);
                    if cut.cuts(test) {
                        if test_cut.is_some() && cut.cuts_by_test(test) {
                            cut_next.push(part.name);
                        }
                    } else {
                        next.push(part.name);
                    }
                }
            }
        }
        // Expand transitive children of `test`-cut modules so nested submodules under a
        // `#[cfg(test)] mod tests;` in an example target are also recorded as `test`-cut.
        reached.sort_unstable();
        let Some(test_cut) = test_cut else { return Ok(reached) };
        while let Some(name) = cut_next.pop() {
            if !test_cut.insert(name) { continue; }
            let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) else { continue };
            if let Ok(record) = &outlined[at].made {
                for part in record.parts.iter() {
                    if matches!(part.locate, Locate::File { edition } if !crate::data_include::is_data(edition)) {
                        cut_next.push(part.name);
                    }
                }
            }
        }
        Ok(reached)
    }
}

/// The file crate list row `at`'s root is, by its outline's name (its path past the checkout's
/// `/0/`), as the planner outlined it: where a unit's module tree is walked from.
pub(crate) fn root_file(list: &CrateList<'_>, at: usize) -> Name {
    Name::file(list.root(at).strip_prefix("/0/").unwrap_or(list.root(at)).as_bytes())
}

fn member_view_of<'b>(list: &CrateList<'b>, at: usize) -> MemberView<'b> {
    let env = list.env_facts(at);
    MemberView {
        root: list.root(at).as_bytes(),
        name: CrateGraph::name(list, at).as_bytes(),
        test: list.test(at),
        macro_side: CrateGraph::side(list, at) == blaze_world::Side::Macro,
        proc_macro: CrateGraph::proc_macro(list, at),
        test_or_bench: env.test_or_bench,
        bin: env.bin.map(str::as_bytes),
        package: list.package(at).as_bytes(),
    }
}

/// The view of crate list row `at`, a member unit (blaze-drive view.rs `ViewKey::of_member`):
/// its root, crate name, `test` flag, build side (`Side::Target` vs `Side::Macro`), target-kind
/// flags, binary name, and package name — never its crate key (which holds its dependencies'
/// keys: a dependency bumped would rename every view row, rule 77), unless another member row in
/// `list` shares every one of those fields (e.g. a lib and an example pointing at the same file
/// with the same crate name), in which case `ViewKey::disambiguate` folds in `list.key(at)` so no
/// two member rows can ever collide on one view key (D191, rule 21). Scanning the full `list`
/// keeps every unit's view key invariant under scope narrowing (`CheckScope`). The one spelling
/// check (here) and run (run_ids.rs `unit_roots_scoped`) both ask rows by.
pub(crate) fn unit_view(list: &CrateList<'_>, at: usize) -> ViewKey {
    let mv = member_view_of(list, at);
    let collides = (0..CrateGraph::len(list)).any(|other| {
        other != at
            && list.member(other)
            && list.root(other).as_bytes() == mv.root
            && list.test(other) == mv.test
            && member_view_of(list, other) == mv
    });
    resolved_view(list, at, mv, collides)
}

fn resolved_view(list: &CrateList<'_>, at: usize, mv: MemberView<'_>, collides: bool) -> ViewKey {
    let base = ViewKey::of_member(mv);
    if collides { ViewKey::disambiguate(base, list.key(at)) } else { base }
}

/// Index every member, including those outside the requested scope. Keep full
/// identity equality for collisions without scanning the crate list per owner.
pub(crate) struct UnitViews<'a> {
    list: CrateList<'a>,
    members: Scratch<'static, usize>,
}

fn identity<'a>(view: MemberView<'a>) -> impl Ord + 'a {
    let MemberView { root, name, test, macro_side, proc_macro, test_or_bench, bin, package } = view;
    (root, name, test, macro_side, proc_macro, test_or_bench, bin, package)
}

impl<'a> UnitViews<'a> {
    pub(crate) fn new(list: &CrateList<'a>, g: blaze_own::Alloc<'static>) -> Self {
        with alloc = g {
            let mut members: Scratch<'static, usize> = Scratch::new();
            members.extend_from_iter((0..CrateGraph::len(list)).filter(|&at| list.member(at)));
            members.sort_unstable_by_key(|&at| identity(member_view_of(list, at)));
            Self { list: *list, members }
        }
    }

    pub(crate) fn view(&self, at: usize) -> ViewKey {
        let mv = member_view_of(&self.list, at);
        let first = self.members.partition_point(|&i| identity(member_view_of(&self.list, i)) < identity(mv));
        // Of the first two equal members, at most one can be the queried row itself.
        let collides = self.members[first..].iter().take(2).any(|&i| i != at && member_view_of(&self.list, i) == mv);
        resolved_view(&self.list, at, mv, collides)
    }
}

/// One member unit as the plan ranks it (D191): its `CrateScope` task's name ([`Unit::name`])
/// and its view ([`unit_view`]: the one under which run and test ask its rows: run_ids.rs
/// `views_of`).
/// `test` and `name` (its crate's name, as [`Reach`] keeps it): how a printed finding names the
/// unit (engine_lines.rs `ViewUnit`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Reacher {
    pub(crate) unit: Name,
    /// This unit's crate root file (`root_file(list, at)`), used by `ready_pre_heads` to load
    /// reaching members' module trees via `read_needed` without scanning `CrateList`.
    pub(crate) root: Name,
    pub(crate) view: ViewKey,
    pub(crate) test: bool,
    /// What plan time knows of its cfg's `test` (engine_plan_cfg.rs `test_atom`): what a body's
    /// entry's cut is read under.
    pub(crate) test_atom: Tri,
    /// Its crate's name in [`Reach`]'s names: (from, past).
    name: (usize, usize),
}

/// A member unit the members record does not hold, or holds as another unit: its reach is not
/// known without its module tree ([`Reach::of_members_shared`]); named, never guessed (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ReachUnknown {
    pub(crate) unit: Name,
}

impl fmt::Display for ReachUnknown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: the members record holds no entry of this member unit, so which files its module tree reaches is not known without its outlines ({RULE} `Reach::of_members_shared`)", self.unit)
    }
}

/// A FOUND FILE OF A MEMBER UNIT (D161): `unit`'s names (its `CrateScope` task) read `file`, and
/// no `mod` the walk follows names it: a module a macro wrote from a computed name
/// (`macro_rules! m { ($n:ident) => { mod $n; } }`), a data file of a computed path. The unit's
/// tree holds it because its resolution read it, every cfg on the way decided under the unit's
/// own cfg: a `#[cfg(test)] mod outer { m!(inner); }` gives the test unit the edge and the lib
/// unit none, as the plan's cut gives a literal `mod inner;` there. Kept in the answer as the
/// found flags of the file's place (engine_check.rs [`crate::engine_check::PLACE_FOUND_LIB`]),
/// read back by [`found_edges`]; sorted by (unit, file), so [`Reach::found_of`] is a slice.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct FoundEdge {
    pub(crate) unit: Name,
    pub(crate) file: Name,
}

/// Every member unit of `list` with its `(root, test, unit)`, sorted and deduplicated: what a
/// found flag of a place whose `unit` is that root resolves to ([`found_edges`]). Multiple member
/// units may share `(root, test)` — for example a workspace library compiled for both
/// `Side::Target` and `Side::Macro` (used by a member proc-macro) or under distinct feature sets.
/// In `g`.
pub(crate) fn found_units(list: &CrateList<'_>, scoped: Option<&crate::engine_check::ScopedUnits>, g: blaze_own::Alloc<'static>) -> Scratch<'static, (Name, bool, Name)> {
    with alloc = g {
        let mut units = Scratch::new();
        for at in (0..CrateGraph::len(list)).filter(|at| list.member(*at) && scoped.map_or(true, |s| s.allows(*at))) {
            units.push((root_file(list, at), list.test(at), blaze_drive::key::crate_scope_name(&list.key(at))));
        }
        units.sort_unstable();
        dedup_sorted(&mut units);
        units
    }
}

/// The edges of `unit` in `sorted` (sorted by unit, then file).
fn edges_of(sorted: &[FoundEdge], unit: Name) -> &[FoundEdge] {
    let from = sorted.partition_point(|one| one.unit < unit);
    let rest = &sorted[from..];
    &rest[..rest.partition_point(|one| one.unit == unit)]
}

/// The found edges `places` keep (engine_check.rs [`crate::engine_check::PLACE_FOUND`]): each
/// found flag of a place names every member unit of its root and kind ([`found_units`]); when
/// multiple units share `(root, test)` (e.g. target and macro side of one library), each receives
/// the edge so its reach includes the file, and any unit whose own cfg/items record does not hold
/// it settles to `FileIs::NotHeld` (`Decision::NotHeld`). A flag whose `(root, test)` `list` no
/// longer has is no edge (its file goes when no names row reads it). Sorted. In `g`.
pub(crate) fn found_edges(units: &[(Name, bool, Name)], places: &[(Name, blaze_engine::pages::FilePlace)], g: blaze_own::Alloc<'static>) -> Scratch<'static, FoundEdge> {
    with alloc = g {
        let mut edges = Scratch::new();
        for (file, place) in places.iter() {
            for test in [false, true] {
                if place.flags & crate::engine_check::found_bit(test) == 0 {
                    continue;
                }
                let from = units.partition_point(|one| (one.0, one.1) < (place.unit, test));
                for &(_, _, unit) in units.iter().skip(from).take_while(|one| (one.0, one.1) == (place.unit, test)) {
                    edges.push(FoundEdge { unit, file: *file });
                }
            }
        }
        edges.sort_unstable();
        dedup_sorted(&mut edges);
        edges
    }
}

/// Number of distinct file queries before [`LazyReach`] materializes the full sorted
/// `(file, rank)` table so multi-file edits stay O(N log N) while 1-file `Ready` edits
/// avoid copying and sorting every unchanged submodule.
const LAZY_REACH_MATERIALIZE_AT: usize = 16;

/// Backing storage for [`Reach::ranks`]: a flat sorted table (from [`Reach::walk`]) or an
/// on-demand view over the cached members record (from [`Reach::of_members_shared`]).
enum ReachFiles {
    /// (file, rank), sorted, each once.
    Flat {
        files: Scratch<'static, (Name, u32)>,
        /// Indices into `files`, in (rank, file) order for per-unit validation.
        by_rank: Scratch<'static, usize>,
    },
    /// Queried on demand from the cached `BLZMEMB` view without copying/sorting all files upfront.
    Lazy(LazyReach<'static>),
}

impl ReachFiles {
    fn flat(mut files: Scratch<'static, (Name, u32)>, g: blaze_own::Alloc<'static>) -> Self {
        with alloc = g {
            files.sort_unstable();
            dedup_sorted(&mut files);
            let mut by_rank: Scratch<'static, usize> = Scratch::with_capacity(files.len());
            by_rank.extend_from_iter(0..files.len());
            by_rank.sort_unstable_by_key(|&i| (files[i].1, i));
            Self::Flat { files, by_rank }
        }
    }
}

struct LazyReach<'r> {
    members: blaze_own::Rc<crate::engine_members_record::View<'r>, blaze_own::Alloc<'static>>,
    /// Crate-list index (`at: u32`) for each ranked unit `0..units.len()`, in rank order.
    member_at: Scratch<'static, u32>,
    cache: core::cell::RefCell<blaze_hash::Map<Name, usize, blaze_hash::BuildKeyHasher, blaze_own::Alloc<'static>>>,
    // Stable slots let earlier borrowers keep their slices across later queries and
    // materialization. Their guards release all per-file allocations with the reach.
    matches: [core::cell::OnceCell<Scratch<'static, (Name, u32)>>; LAZY_REACH_MATERIALIZE_AT],
    flat: core::cell::OnceCell<Scratch<'static, (Name, u32)>>,
    alloc: blaze_own::Alloc<'static>,
}

/// The files a recorded unit reached, whether or not its cfg held them.
pub(crate) fn member_files<'a>(member: &'a crate::engine_members_record::Member<'_>) -> impl Iterator<Item = Name> + 'a {
    use crate::engine_members_record::MemberState;
    let held = match &member.state {
        MemberState::Held(held) => held.held.as_slice(),
        MemberState::CutScope(cut) => cut.held.as_slice(),
        MemberState::Refused(_) => &[],
    };
    held.iter().map(|h| h.slot).chain(member.not_held.iter().copied())
}

impl<'r> LazyReach<'r> {
    fn new(
        members: blaze_own::Rc<crate::engine_members_record::View<'r>, blaze_own::Alloc<'static>>,
        member_at: Scratch<'static, u32>,
        alloc: blaze_own::Alloc<'static>,
    ) -> Self {
        Self {
            members,
            member_at,
            cache: core::cell::RefCell::new(blaze_hash::Map::new_in(alloc)),
            matches: [const { core::cell::OnceCell::new() }; LAZY_REACH_MATERIALIZE_AT],
            flat: core::cell::OnceCell::new(),
            alloc,
        }
    }

    fn build_flat(&self) -> Scratch<'static, (Name, u32)> {
        with alloc = self.alloc {
            let mut files = Scratch::new();
            for (rank_idx, &at) in self.member_at.iter().enumerate() {
                let rank = u32::try_from(rank_idx).unwrap_or(u32::MAX);
                // of_members_shared admitted only members in this immutable view.
                if let Some(kept) = self.members.member(at) {
                    files.extend_from_iter(member_files(kept).map(|file| (file, rank)));
                }
            }
            files.sort_unstable();
            dedup_sorted(&mut files);
            files
        }
    }

    fn ranks(&self, file: Name) -> &[(Name, u32)] {
        if let Some(flat) = self.flat.get() {
            return slice_ranks(flat.as_slice(), file);
        }
        if let Some(cached) = self.cache.borrow().get(&file).and_then(|&at| self.matches.get(at)).and_then(|slot| slot.get()) {
            return cached.as_slice();
        }
        let slot = self.cache.borrow().len();
        if slot >= LAZY_REACH_MATERIALIZE_AT {
            let flat = self.flat.get_or_init(|| self.build_flat());
            return slice_ranks(flat.as_slice(), file);
        }
        with alloc = self.alloc {
            let mut matched: Scratch<'static, (Name, u32)> = Scratch::new();
            for (rank_idx, &at) in self.member_at.iter().enumerate() {
                if self.members.member(at).is_some_and(|kept| member_files(kept).any(|slot| slot == file)) {
                    matched.push((file, u32::try_from(rank_idx).unwrap_or(u32::MAX)));
                }
            }
            let slice = self.matches[slot].get_or_init(|| matched);
            self.cache.borrow_mut().insert(file, slot);
            slice.as_slice()
        }
    }
}

fn slice_ranks(files: &[(Name, u32)], file: Name) -> &[(Name, u32)] {
    let from = files.partition_point(|one| one.0 < file);
    let rest = &files[from..];
    &rest[..rest.partition_point(|one| one.0 == file)]
}

/// WHICH MEMBER UNITS REACH EACH FILE, in rank (D191): what each body's rows are planned from
/// (engine_bodies.rs `plan_views`, [`task_rows`]) and what the Bodies setup checks each unit it
/// visits against (engine_bodies.rs `groups`). Made once a request and handed to both (rule 30):
/// the phase path walks every member's tree over its outlines ([`Reach::walk`]); the ready path,
/// which outlines only the edited files, reads each member's held and reached files from the
/// last members record ([`Reach::of_members_shared`]), the same files the walk gave it then.
pub(crate) struct Reach {
    /// The member units in rank: non-test units first, then the crate list's order (rule 25:
    /// the graph's record fixes it; no map order).
    units: Scratch<'static, Reacher>,
    by_name: Scratch<'static, (Name, usize)>,
    /// File-to-rank index (flat or lazy over the cached members record).
    files: ReachFiles,
    /// The units' crates' names, end to end ([`Reacher`]'s spans).
    names: Scratch<'static, u8>,
    /// The member units' found files ([`FoundEdge`]), sorted: what the walk took them from, and
    /// what the Bodies setup's walk of a unit takes ([`Reach::found_of`], engine_bodies.rs `groups`).
    found: Scratch<'static, FoundEdge>,
    /// Files skipped in `Reach::walk` specifically by a `test`-dependent cfg (`#[cfg(test)]` in a
    /// non-test target like an example, `Cut::cuts_by_test`), sorted.
    test_cut: Scratch<'static, Name>,
}

impl Reach {
    /// The member units of `list` in rank, each with its list row; their crates' names into
    /// `names`.
    fn ranked(list: &CrateList<'_>, scoped: Option<&crate::engine_check::ScopedUnits>, names: &mut Scratch<'static, u8>, g: blaze_own::Alloc<'static>) -> Scratch<'static, (usize, Reacher)> {
        with alloc = g {
            let mut units: Scratch<'static, (usize, Reacher)> = Scratch::new();
            let views = UnitViews::new(list, g);
            for at in (0..CrateGraph::len(list)).filter(|at| list.member(*at) && scoped.map_or(true, |s| s.allows(*at))) {
                let key = list.key(at);
                let from = names.len();
                names.extend_from_slice(CrateGraph::name(list, at).as_bytes());
                let name = (from, names.len());
                units.push((at, Reacher { unit: blaze_drive::key::crate_scope_name(&key), root: root_file(list, at), view: views.view(at), test: list.test(at), test_atom: crate::engine_plan_cfg::test_atom(list, at), name }));
            }
            units.sort_by_key(|(at, _)| (list.test(*at), *at));
            units
        }
    }

    fn of(ranked: &[(usize, Reacher)], files: ReachFiles, names: Scratch<'static, u8>, found: Scratch<'static, FoundEdge>, test_cut: Scratch<'static, Name>, g: blaze_own::Alloc<'static>) -> Reach {
        with alloc = g {
            let mut units: Scratch<'static, Reacher> = Scratch::with_capacity(ranked.len());
            units.extend_from_iter(ranked.iter().map(|(_, one)| *one));
            let mut by_name = Scratch::with_capacity(units.len());
            by_name.extend_from_iter(unit_index(units.iter().map(|one| one.unit)));
            by_name.sort_unstable();
            Reach { units, by_name, files, names, found, test_cut }
        }
    }

    fn sorted_found(found: &[FoundEdge], g: blaze_own::Alloc<'static>) -> Scratch<'static, FoundEdge> {
        with alloc = g {
            let mut kept: Scratch<'static, FoundEdge> = Scratch::with_capacity(found.len());
            kept.extend_from_slice(found);
            kept.sort_unstable();
            dedup_sorted(&mut kept);
            kept
        }
    }

    /// Whether `file` was skipped during `Reach::walk` specifically by a `test`-dependent cfg
    /// (`#[cfg(test)]` in a non-test target like an example).
    pub(crate) fn is_test_cut(&self, file: Name) -> bool {
        self.test_cut.binary_search(&file).is_ok()
    }

    /// The found files of the member unit whose `CrateScope` task is `unit` ([`FoundEdge`]): what
    /// its walk takes beside its root ([`reached_under`]).
    pub(crate) fn found_of(&self, unit: Name) -> &[FoundEdge] {
        edges_of(&self.found, unit)
    }

    /// How a printed finding names the unit at `rank` (engine_lines.rs `ViewUnit`).
    pub(crate) fn label(&self, rank: u32) -> Option<crate::engine_lines::ViewUnit<'_>> {
        let one = self.units.get(usize::try_from(rank).ok()?)?;
        let (start, end) = one.name;
        let name = core::str::from_utf8(self.names.get(start..end)?).ok()?;
        Some(crate::engine_lines::ViewUnit { test: one.test, name })
    }

    /// The phase path's: each member's module tree walked from its root over `outlined` under
    /// what plan time knows of its `test` ([`reached_under`]), each (root, `test`) once (a lib
    /// with no build script and its test build walk one root twice, unless their found files
    /// differ: [`FoundEdge`]). `found`: every member unit's found files. In `g`.
    pub(crate) fn walk(list: &CrateList<'_>, scoped: Option<&crate::engine_check::ScopedUnits>, outlined: &[Outlined<'_>], found: &[FoundEdge], g: blaze_own::Alloc<'static>) -> Result<Reach, Unoutlined> {
        with alloc = g {
            let mut names: Scratch<'static, u8> = Scratch::new();
            let ranked = Reach::ranked(list, scoped, &mut names, g);
            let sorted = Self::sorted_found(found, g);
            let mut by_root: Scratch<'static, (Name, u8, u32)> = Scratch::with_capacity(ranked.len());
            for (rank, (_, one)) in ranked.iter().enumerate() {
                by_root.push((one.root, match one.test_atom { Tri::No => 0, Tri::Yes => 1, Tri::Unknown => 2 }, u32::try_from(rank).map_err(|_| Unoutlined { file: one.root, root: one.root })?));
            }
            by_root.sort_unstable();
            let mut files: Scratch<'static, (Name, u32)> = Scratch::new();
            let mut test_cut = HashSet::new_in(g);
            let cuts = PlanCuts::of(outlined, g);
            for group in crate::adjacent_runs(&by_root, |a, b| (a.0, a.1) == (b.0, b.1)) {
                let Some(&(root, _, rank)) = group.first() else { break };
                let unit = |rank: u32| ranked.get(idx(rank)).map(|row| row.1).ok_or(Unoutlined { file: root, root });
                let leader = unit(rank)?;
                let test = leader.test_atom;
                // One walk for the group while its units' found files are the same; else one each.
                let first = edges_of(&sorted, leader.unit);
                let mut same = true;
                for &(_, _, rank) in group.iter().skip(1) {
                    let own = edges_of(&sorted, unit(rank)?.unit);
                    if own.len() != first.len() || own.iter().zip(first.iter()).any(|(a, b)| a.file != b.file) {
                        same = false;
                        break;
                    }
                }
                if same {
                    let tree = walk_files(outlined, Some(&cuts), root, test, first, Some(&mut test_cut), g)?;
                    for (_, _, rank) in group.iter() {
                        files.extend_from_iter(tree.iter().map(|file| (*file, *rank)));
                    }
                    continue;
                }
                for (_, _, rank) in group.iter() {
                    let found = edges_of(&sorted, unit(*rank)?.unit);
                    let tree = walk_files(outlined, Some(&cuts), root, test, found, Some(&mut test_cut), g)?;
                    files.extend_from_iter(tree.iter().map(|file| (*file, *rank)));
                }
            }
            let mut skipped = Scratch::with_capacity(test_cut.len());
            skipped.extend_from_iter(test_cut.iter().copied());
            skipped.sort_unstable();
            Ok(Reach::of(&ranked, ReachFiles::flat(files, g), names, sorted, skipped, g))
        }
    }

    /// The ready path's: each member's held and reached-not-held files as the last members
    /// record keeps them (engine_members_record.rs `Member`: the walk of its visit, its claims).
    /// A member the record does not hold is [`ReachUnknown`]. The record is the caller's, read
    /// over today's graph; a `mod` the edit moved is caught where the setup walks the unit
    /// (engine_bodies.rs `groups`, [`Reach::disagrees`]). `found`: every member unit's found
    /// files, kept for the setup's walk ([`Reach::found_of`]); the record's files hold them already
    /// (the walk of its visit took them). In `g`.
    /// Share the already-opened `BLZMEMB` view:
    /// validates every member exists in `members` in O(N_units log N_units) without copying or
    /// sorting all `N_units * N_files` `(file, rank)` pairs upfront on 1-file `Ready` edits.
    pub(crate) fn of_members_shared(
        list: &CrateList<'_>,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        members: blaze_own::Rc<crate::engine_members_record::View<'static>, blaze_own::Alloc<'static>>,
        found: &[FoundEdge],
        g: blaze_own::Alloc<'static>,
    ) -> Result<Reach, ReachUnknown> {
        with alloc = g {
            let mut names: Scratch<'static, u8> = Scratch::new();
            let ranked = Reach::ranked(list, scoped, &mut names, g);
            let mut member_at = Scratch::with_capacity(ranked.len());
            for (at, one) in ranked.iter() {
                let at_u32 = u32::try_from(*at).map_err(|_| ReachUnknown { unit: one.unit })?;
                members.member(at_u32).filter(|kept| kept.unit.name == one.unit).ok_or(ReachUnknown { unit: one.unit })?;
                member_at.push(at_u32);
            }
            let files = ReachFiles::Lazy(LazyReach::new(members, member_at, g));
            Ok(Self::of(&ranked, files, names, Self::sorted_found(found, g), Scratch::new(), g))
        }
    }

    /// The units that reach `file`: (file, rank) in rank order.
    pub(crate) fn ranks(&self, file: Name) -> &[(Name, u32)] {
        match &self.files {
            ReachFiles::Flat { files, .. } => slice_ranks(files, file),
            ReachFiles::Lazy(lazy) => lazy.ranks(file),
        }
    }

    /// How many member units are ranked.
    pub(crate) fn len(&self) -> u32 {
        u32::try_from(self.units.len()).unwrap_or(u32::MAX)
    }

    /// The unit at `rank`.
    pub(crate) fn unit(&self, rank: u32) -> Option<Reacher> {
        usize::try_from(rank).ok().and_then(|i| self.units.get(i)).copied()
    }

    /// The rank of the unit whose `CrateScope` task is `unit`.
    pub(crate) fn rank_of(&self, unit: Name) -> Option<u32> {
        unit_at(&self.by_name, unit)
    }

    /// Collects the root files (plus any found files) of every member unit in `self` that reaches
    /// any file in `files`, sorted and deduplicated: passed as `closed` to `read_needed` in
    /// `ready_pre_heads` so every member reaching an entering `Signature` task has its complete
    /// module tree outlined before `HeadsStage::run_phase` runs.
    pub(crate) fn roots_reaching(&self, files: &[Name], out: &mut blaze_own::cap::Vec<Name>) using alloc: blaze_own::Alloc<'_> {
        let mut visited = HashSet::new_in(alloc);
        for &file in files {
            for &(_, rank) in self.ranks(file) {
                if visited.insert(rank) {
                    if let Some(reacher) = self.unit(rank) {
                        out.push(reacher.root);
                        for edge in self.found_of(reacher.unit) {
                            out.push(edge.file);
                        }
                    }
                }
            }
        }
        out.sort_unstable();
        out.dedup();
    }

    /// THE ROWS OF A BODY (D191, cfg-aware holders): the units that reach `file` and whose `test`
    /// does not cut the body's entry (`cut`, engine_plan_cfg.rs [`Cut`]), in rank, by their
    /// units. The one filter every reader of a body's rows asks (rule 30): the plan's names
    /// (engine_bodies.rs `plan_views`), the setup's ([`task_rows`], engine_bodies.rs `groups`)
    /// and the printed view of a shared body's block.
    pub(crate) fn body_ranks(&self, file: Name, cut: Cut) -> impl Iterator<Item = u32> + '_ {
        self.ranks(file).iter().map(|one| one.1).filter(move |rank| usize::try_from(*rank).ok().and_then(|i| self.units.get(i)).map_or(false, |unit| !cut.cuts(unit.test_atom)))
    }

    /// The views of the units with a row of the body of `file` whose cut is `cut`, in rank,
    /// into `views` (cleared first): what [`ViewPlan::view_of`] is asked over.
    pub(crate) fn views_into(&self, file: Name, cut: Cut, views: &mut blaze_own::cap::Vec<ViewKey>) using alloc: blaze_own::Alloc<'_> {
        views.clear();
        views.extend_from_iter(self.body_ranks(file, cut).filter_map(|rank| self.units.get(idx(rank))).map(|one| one.view));
    }

    /// Whether the unit at `rank` keeps its row of a body whose cut is `cut` only because plan
    /// time cannot decide it: "undecided at plan time" ([`Outside::profile`]).
    pub(crate) fn undecided(&self, rank: u32, cut: Cut) -> bool {
        usize::try_from(rank).ok().and_then(|i| self.units.get(i)).map_or(false, |unit| cut.under(unit.test_atom) == Tri::Unknown)
    }

    /// The first file (by name) on which unit `unit`'s module tree as walked today (`walked`,
    /// sorted: [`reached`]) and this reach disagree; `None` when they agree. A unit this reach
    /// does not rank disagrees at its first file.
    pub(crate) fn disagrees(&self, unit: Name, walked: &[Name]) -> Option<Name> {
        let Some(rank) = self.rank_of(unit) else { return walked.first().copied() };
        match &self.files {
            ReachFiles::Flat { files, by_rank } => {
                let from = by_rank.partition_point(|&i| files[i].1 < rank);
                let mine = by_rank[from..].iter().map(|&i| files[i]).take_while(|one| one.1 == rank);
                first_difference(mine.map(|one| one.0), walked)
            }
            ReachFiles::Lazy(lazy) => {
                let Some(kept) = lazy.member_at.get(idx(rank)).and_then(|&at| lazy.members.member(at)) else {
                    return Some(walked.first().copied().unwrap_or(unit));
                };
                with alloc = lazy.alloc {
                    let mut mine: Scratch<'static, Name> = Scratch::new();
                    mine.extend_from_iter(member_files(kept));
                    mine.sort_unstable();
                    dedup_sorted(&mut mine);
                    first_difference(mine.iter().copied(), walked)
                }
            }
        }
    }
}

fn first_difference(mut planned: impl Iterator<Item = Name>, walked: &[Name]) -> Option<Name> {
    for &today in walked {
        let Some(file) = planned.next() else { return Some(today) };
        if file != today {
            return Some(file.min(today));
        }
    }
    planned.next()
}

/// The rank of a row no unit reaches (its file is no member's): the base row alone.
pub(crate) const NO_UNIT: u32 = u32::MAX;

/// A planned body task as the row of one body and one unit (D191): its base name (the body's
/// outline part), its file, its unit's rank in the reach ([`NO_UNIT`]: no unit reaches the file)
/// and its place among the body's rows (0: the base row), its entry's cut (engine_plan_cfg.rs
/// [`Cut`]: which reachers have a row) and how many rows the body has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TaskRow {
    pub(crate) name: Name,
    pub(crate) base: Name,
    pub(crate) file: Name,
    pub(crate) rank: u32,
    pub(crate) at: u32,
    pub(crate) cut: Cut,
    pub(crate) rows: u32,
}

/// Each of `tasks` (Bodies tasks) as a body's row at a unit, sorted by name, each once: named
/// from the tasks' files' outlines, their bodies' cuts (engine_plan_cfg.rs `file_cuts`) and
/// `reach` exactly as the plan named them (engine_bodies.rs `plan_views` under the same `P`). A
/// task that is no row of a body of its file under `reach` is the plan's and the setup's
/// disagreement: `Err` with its name (rule 3). In `g`.
pub(crate) fn task_rows<P: ViewPlan>(tasks: &[Task], outlined: &[Outlined<'_>], reach: &Reach, g: blaze_own::Alloc<'static>) -> Result<Scratch<'static, TaskRow>, Name> {
    with alloc = g {
        let mut files = Scratch::with_capacity(tasks.len());
        files.extend_from_iter(tasks.iter().map(|task| task.planned.file));
        files.sort_unstable();
        dedup_sorted(&mut files);
        let mut all = Scratch::new();
        let mut views: Scratch<'static, ViewKey> = Scratch::new();
        let mut ranks = Scratch::new();
        for file in files.iter().copied() {
            let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&file)) else { continue };
            let Ok(record) = &outlined[at].made else { continue };
            let reached = !reach.ranks(file).is_empty();
            let cuts = file_cuts(&outlined[at], g).map_err(|error| error.file)?;
            for part in record.parts.iter().filter(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)))) {
                let cut = part_cut(cuts.as_ref(), part);
                ranks.clear();
                views.clear();
                for rank in reach.body_ranks(file, cut) {
                    ranks.push(rank);
                    views.push(reach.unit(rank).ok_or(file)?.view);
                }
                let rows = u32::try_from(ranks.len()).unwrap_or(u32::MAX);
                if !reached {
                    all.push(TaskRow { name: part.name, base: part.name, file, rank: NO_UNIT, at: 0, cut, rows: 1 });
                }
                for (i, rank) in ranks.iter().enumerate() {
                    all.push(TaskRow { name: at_view(part.name, P::view_of(&views, i)), base: part.name, file, rank: *rank, at: u32::try_from(i).unwrap_or(u32::MAX), cut, rows });
                }
            }
        }
        all.sort_unstable_by_key(|row| row.name);
        let mut rows = Scratch::with_capacity(tasks.len());
        for task in tasks.iter() {
            rows.push(*row_named(&all, task.planned.name).ok_or(task.planned.name)?);
        }
        rows.sort_unstable_by_key(|row| row.name);
        dedup_sorted(&mut rows);
        Ok(rows)
    }
}

/// The row named `name` among `rows` (sorted by name: [`task_rows`]).
pub(crate) fn row_named(rows: &[TaskRow], name: Name) -> Option<&TaskRow> {
    rows.binary_search_by_key(&name, |row| row.name).ok().map(|at| &rows[at])
}

/// The out of a body no unit holds: a function of its name alone (its reads say why).
pub(crate) fn outside_out(name: Name) -> ContentId {
    ContentId::of(OUTSIDE_DOMAIN, &name.subject.0)
}

/// Why a body is no unit's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OutsideIs {
    /// No unit holds its file.
    FileNotHeld,
    /// Units hold its file, none holds its entry.
    EntryAbsent,
}

/// The bodies of this request no unit holds, by name: said once a file, counted.
pub(crate) struct Outside {
    /// (name, file name, why), sorted by name after [`Outside::finish`].
    bodies: Vec<(Name, Name, OutsideIs)>,
    /// The entered rows whose unit keeps them only because plan time could not decide their
    /// entry's cfg under its `test` ([`Reach::undecided`]): the profile's "undecided at plan
    /// time: N".
    pub(crate) undecided: u32,
}

/// The body rows a request entered, by view (D191): base rows (a body's first unit, and every
/// body one unit reaches) and view rows (each other unit's), each checked (its check ran to a
/// verdict) or not (refused, no unit's, not held by its unit, failed): the plan's line.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct RowsByView {
    pub(crate) base_checked: u32,
    pub(crate) base_not: u32,
    pub(crate) view_checked: u32,
    pub(crate) view_not: u32,
}

impl Outside {
    pub(crate) fn new() -> Outside {
        Outside { bodies: Vec::new(), undecided: 0 }
    }

    pub(crate) fn push(&mut self, name: Name, file: Name, is: OutsideIs) {
        self.bodies.push((name, file, is));
    }

    /// Sorted by name, each once: after the phase.
    pub(crate) fn finish(&mut self) {
        self.bodies.sort_unstable_by_key(|one| one.0);
        self.bodies.dedup_by_key(|one| one.0);
    }

    /// How many bodies are no unit's.
    pub(crate) fn len(&self) -> u32 {
        u32::try_from(self.bodies.len()).unwrap_or(u32::MAX)
    }

    /// The outlines no unit holds this request, by stable file name, sorted, each once.
    fn not_held<'f>(&self, frame: &'f Frame) -> GuardedVec<'f, Name> {
        let mut files: GuardedVec<'f, Name> = GuardedVec::new_in(frame.arena().alloc());
        files.extend(self.bodies.iter().filter(|one| one.2 == OutsideIs::FileNotHeld).map(|one| one.1));
        files.sort_unstable();
        files.dedup();
        files
    }

    /// The FILES no unit holds, each by its first outline with bodies, sorted: a file is no
    /// unit's when every outline of it ([`by_file`]: one a name it is planned by,
    /// [`outline_at_path`]) is. A file one crate holds by one name and another crate cuts by
    /// another is checked, by the first, and never noted (D191). In `frame`.
    fn files<'f>(&self, outlined: &[Outlined<'_>], frame: &'f Frame) -> GuardedVec<'f, u32> {
        let not_held = self.not_held(frame);
        let mut files: GuardedVec<'f, u32> = GuardedVec::new_in(frame.arena().alloc());
        for file in crate::adjacent_runs(&by_file(outlined, frame), |a, b| a.0 == b.0) {
            let outside = file.iter().all(|one| outlined.get(idx(one.1)).is_some_and(|row| not_held.binary_search(&row.name).is_ok()));
            if let Some(first) = file.first().filter(|_| outside) {
                files.push(first.1);
            }
        }
        files.sort_unstable();
        files
    }

    /// The plan's notes into the request's lines: for each FILE with bodies, one block under
    /// [`note_name`] of its path, decided at its first outline ([`by_file`]: a file named twice
    /// has two outlines and one note). A file a body of which was `entered` this request is
    /// decided now (its note when no unit holds it, [`Outside::files`], else none); a file with
    /// none entered keeps the last request's block, if any: its bodies' rows stand, so nothing
    /// they read (each unit's items cell, [`Holders::cells`]) moved, and the fact is the same. A
    /// file named twice whose entered outlines no unit holds and whose others were not entered
    /// keeps its last block too: the others' rows stand, so the last request's word on the whole
    /// file is today's. No engine row and no finding carries it, so a request with nothing
    /// changed is certified and replays it from the lines record (engine_check.rs: the
    /// certificate prints that record's blocks alone).
    /// `unread`: the notes ([`note_name`]) of the files the request did not read back (the ready
    /// setup's: their outlines stand and no body of them was entered), each its last block, as a
    /// read-back outline with none entered keeps it.
    /// Its scratch is `frame`'s.
    pub(crate) fn lines<'a>(&self, entered: impl Iterator<Item = Name>, outlined: &[Outlined<'_>], unread: &[Name], last: Option<&crate::engine_lines::Last<'a, '_>>, lines: &mut crate::engine_lines::Lines<'a>, frame: &Frame) {
        for name in unread.iter() {
            if let Some(block) = last.and_then(|last| last.block(*name)) {
                lines.keep(*name, block);
            }
        }
        let mut entered_files: GuardedVec<'_, Name> = GuardedVec::new_in(frame.arena().alloc());
        entered_files.extend(entered);
        entered_files.sort_unstable();
        entered_files.dedup();
        let not_held = self.not_held(frame);
        // One pass per path. A held entered outline clears the note. If no
        // entered outline holds it, keep the previous block unless all are known.
        let mut decided: GuardedVec<'_, (u32, bool)> = GuardedVec::new_in(frame.arena().alloc());
        for file in crate::adjacent_runs(&by_file(outlined, frame), |a, b| a.0 == b.0) {
            let mut any = false;
            let mut all_outside = true;
            let mut held = false;
            for &(_, at) in file {
                let name = outlined[idx(at)].name;
                let entered = entered_files.binary_search(&name).is_ok();
                let outside = not_held.binary_search(&name).is_ok();
                any |= entered;
                all_outside &= outside;
                held |= entered && !outside;
            }
            if let Some(first) = file.first().filter(|_| !held) {
                decided.push((first.1, any && all_outside));
            }
        }
        decided.sort_unstable_by_key(|one| one.0);
        let parents = core::cell::OnceCell::new();
        for (at, emit) in decided.iter().copied() {
            let name = note_name(&outlined[idx(at)].path);
            if emit {
                let parents = parents.get_or_init(|| parent_paths(outlined, frame));
                lines.note(name, crate::engine_lines::Class::Outside, std::format!("{}", FileWords { outlined, file: at, parents }).as_bytes());
            } else if let Some(block) = last.and_then(|last| last.block(name)) {
                lines.keep(name, block);
            }
        }
    }

    /// Every file's note, in outline order: what the command's tests read. Its scratch is
    /// `frame`'s.
    pub(crate) fn notes(&self, outlined: &[Outlined<'_>], frame: &Frame) -> std::vec::Vec<std::string::String, Global> {
        let mut notes = std::vec::Vec::new_in(Global);
        let parents = core::cell::OnceCell::new();
        for file in self.files(outlined, frame).iter() {
            let parents = parents.get_or_init(|| parent_paths(outlined, frame));
            notes.push(std::format!("{}", FileWords { outlined, file: *file, parents }));
        }
        notes
    }

    /// The plan's line of the profile: the body rows entered, by view ([`RowsByView`]), the
    /// entries no unit's records hold, the files no unit holds and their bodies, and the first
    /// files' paths (8 at most). Its scratch is `frame`'s.
    pub(crate) fn profile(&self, entered: usize, rows: RowsByView, outlined: &[Outlined<'_>], into: &mut blaze_own::String<&Frame>, frame: &Frame) -> fmt::Result {
        use core::fmt::Write as _;
        let absent = self.bodies.iter().filter(|one| one.2 == OutsideIs::EntryAbsent).count();
        let mut files = self.files(outlined, frame);
        files.sort_unstable_by_key(|at| outlined[idx(*at)].name);
        // A file's bodies once: by its first outline (a file named twice has two).
        let in_files = self.bodies.iter().filter(|one| one.2 == OutsideIs::FileNotHeld && files.binary_search_by_key(&one.1, |at| outlined[idx(*at)].name).is_ok()).count();
        writeln!(
            into,
            "bodies: {entered} rows entered; {absent} entries of outlines not in their unit's records (cfg or macro); {} file(s) no unit holds (cfg or macro) ({in_files} bodies); base rows {} checked, {} not; view rows {} checked, {} not; undecided at plan time: {}",
            files.len(),
            rows.base_checked,
            rows.base_not,
            rows.view_checked,
            rows.view_not,
            self.undecided,
        )?;
        for file in files.iter().take(8) {
            let one = &outlined[idx(*file)];
            let path = reported_path(core::slice::from_ref(one), one.name);
            writeln!(into, "bodies: no unit holds: {path}")?;
        }
        Ok(())
    }
}

/// The name of the lines block that holds the plan's note of the file at `path`: no task's (its
/// domain is no task name's), stable across requests so a later one keeps it.
pub(crate) fn note_name(path: &[u8]) -> Name {
    Name::new(Kind::BodyCheck, ContentId::of(NOTE_DOMAIN, path))
}

/// How many body parts outline `file` has.
fn bodies_of(outlined: &[Outlined<'_>], file: u32) -> usize {
    usize::try_from(file).ok().and_then(|i| outlined.get(i)).and_then(|one| one.made.as_ref().ok()).map_or(0, |record| record.parts.iter().filter(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)))).count())
}

/// The outlines with bodies, each with its path, sorted by (path, index): a run of one path is
/// one file's outlines, one a name it is planned by ([`outline_at_path`]).
fn by_file<'o, 'f>(outlined: &'o [Outlined<'_>], frame: &'f Frame) -> GuardedVec<'f, (&'o [u8], u32)> {
    let mut files: GuardedVec<'f, (&'o [u8], u32)> = GuardedVec::with_capacity_in(outlined.len(), frame.arena().alloc());
    for (at, one) in outlined.iter().enumerate() {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        if bodies_of(outlined, at) > 0 {
            files.push((one.path.as_slice(), at));
        }
    }
    files.sort_unstable();
    files
}

/// For each child path, the first outline of each parent path that names it.
/// Multiple editions can name a path, so deduplicate by path, not file name.
fn parent_paths<'o, 'f>(outlined: &'o [Outlined<'_>], frame: &'f Frame) -> GuardedVec<'f, (&'o [u8], usize)> {
    let mut parents = GuardedVec::new_in(frame.arena().alloc());
    let mut seen = HashSet::new_in(frame);
    for (at, one) in outlined.iter().enumerate() {
        let Ok(record) = &one.made else { continue };
        for part in record.parts.iter() {
            if matches!(part.locate, Locate::File { edition } if !crate::data_include::is_data(edition)) {
                if let Ok(child) = outlined.binary_search_by_key(&part.name, |o| o.name) {
                    let path = outlined[child].path.as_slice();
                    if seen.insert((path, one.path.as_slice())) {
                        parents.push((path, at));
                    }
                }
            }
        }
    }
    parents.sort_unstable();
    parents
}

/// The note of a file no unit holds. It says what the plan knows: no unit whose module tree
/// reaches the file has it in its items record (engine_bodies.rs `groups`, the not-held claim),
/// and the ways that is so, never one of them as the cause (a `#[cfg]` is not known to be it:
/// a macro call whose expansion did not write its `mod` is the same claim). Each `mod` that
/// names the file is named, of every outline of it (a file named twice, [`by_file`]).
struct FileWords<'o, 'h> {
    outlined: &'o [Outlined<'h>],
    file: u32,
    parents: &'o [(&'o [u8], usize)],
}

impl fmt::Display for FileWords<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(one) = self.outlined.get(idx(self.file)) else { return f.write_str("missing file outline") };
        let path = one.path.as_slice();
        let count = bodies_of(self.outlined, self.file);
        let text = reported_path(core::slice::from_ref(one), one.name);
        f.write_fmt(format_args!("`{text}`: no unit checks this file: no unit whose module tree reaches it ("))?;
        let from = self.parents.partition_point(|one| one.0 < path);
        let rest = &self.parents[from..];
        let parents = &rest[..rest.partition_point(|one| one.0 == path)];
        for (said, &(_, at)) in parents.iter().enumerate() {
            let Some(one) = self.outlined.get(at) else { return f.write_str("missing parent outline") };
            let parent = reported_path(core::slice::from_ref(one), one.name);
            f.write_fmt(format_args!("{}the `mod` in `{parent}`", if said == 0 { "by " } else { ", or " }))?;
        }
        if parents.is_empty() {
            f.write_str("by the `mod` that names it")?;
        }
        write!(
            f,
            ") has it in its items record, which is so when a `#[cfg]` on that `mod` or in the file is false in the unit (a feature off, `test`, another target), or when the `mod` is in a macro call whose expansion did not write it; its {count} body(ies) are no unit's: not checked, and not counted among the items blaze could not check"
        )
    }
}

/// A body as a note names it (rule 19): its item's name as written, or, when it was not found
/// in any records, its place in its file as the outline gave it.
pub(crate) struct Named<'l> {
    label: &'l str,
    place: Option<u32>,
}

impl<'l> Named<'l> {
    /// Body `name` of outline `file`, labelled `label` ("" when no records named it).
    pub(crate) fn of(label: &'l str, file: &Outlined<'_>, name: Name) -> Named<'l> {
        let place = match label.is_empty() {
            true => file.made.as_ref().ok().and_then(|record| record.parts.iter().find(|part| part.name == name)).map(|part| part.place),
            false => None,
        };
        Named { label, place }
    }
}

impl fmt::Display for Named<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.label.is_empty(), self.place) {
            (false, _) => f.write_str(self.label),
            (true, Some(place)) => write!(f, "{{the item at byte {place} of its file}}"),
            (true, None) => f.write_str("{an item its file's outline no longer lists}"),
        }
    }
}

/// References retained in the checked columns, including uses as values,
/// constant patterns and the enclosing bodies of closures and coroutines.
/// Walk the interned nodes once, even if many expressions share a type.
pub(crate) fn checked_references(checked: &blaze_typeck::Checked<'_>, mut emit: impl FnMut(blaze_typeck::ItemKey)) {
    use blaze_typeck::{Def, PNode, Question, UsingPassMode};

    for &key in checked.callees.column::<1>().iter().chain(checked.default_fields.column::<2>()) {
        emit(key);
    }
    for arg in &checked.call_using_args {
        match arg.pass {
            UsingPassMode::Convert { fn_key, .. } => emit(fn_key),
            UsingPassMode::CopyLocal | UsingPassMode::Borrow { .. } | UsingPassMode::Reborrow { .. }
            | UsingPassMode::CanonicalDefault { .. } | UsingPassMode::Unsize { .. } => {}
        }
    }
    for &def in checked.expr_defs.column::<1>().iter().chain(checked.pat_defs.column::<1>()) {
        match def {
            Def::Fn(key) | Def::Const(key) | Def::Static(key, _) => emit(key),
            Def::Ctor { .. } | Def::Adt(_) | Def::Trait(_) | Def::TyParam(_)
            | Def::Prim(_) | Def::SelfTy | Def::Alias(_) => {}
        }
    }
    // A successful check can consume another body's facts without retaining a
    // path or type for it, e.g. a ground `where const` condition. Only follow
    // questions that carry body keys. A candidate's signature is not a call,
    // and an opaque key names a projection whose owner lives in front2.
    for &question in &checked.needs.questions {
        match question {
            Question::Const(key) | Question::ConstHolds(key, _)
            | Question::Closure(key, _) | Question::Coroutine(key, _) => emit(key),
            Question::FnSig(_) | Question::Predicates(_) | Question::Adt(_)
            | Question::ImplsOf(..) | Question::ImplHeader(_) | Question::Inherent(..)
            | Question::AssocItem(..) | Question::TraitsInScope(_) | Question::Path(..)
            | Question::Lang(_) | Question::LangPath(_) | Question::Opaque(_)
            | Question::Attrs(_) | Question::TraitDef(_) | Question::AssocParent(_)
            | Question::ConstParams(_) | Question::AssocGenerics(..) | Question::TypeAlias(_)
            | Question::FieldDefaults(_) | Question::MemberVisible(..) | Question::MemberUnstable(..)
            | Question::AdtHeader(_) | Question::ConstCall(_) | Question::SameCrate(_) => {}
        }
    }
    for &node in checked.types.view().nodes() {
        match node {
            PNode::FnDef(key, _) | PNode::Closure { owner: key, .. }
            | PNode::Coroutine { owner: key, .. } => emit(key),
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
            | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
            | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnPtr(..)
            | PNode::Future(..) | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
}

/// D189 CAS sidecar keys carried on a `CrateScope` drive record's `WholeView::parts()`:
/// `HeldBodiesRecord` (`BZHB` v2), `TreeRecord` (`BZMT` v5), and optional `MacroEffect`-enriched
/// `ItemsRecord` v21.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct CrateD189Parts {
    pub(crate) held_bodies: blaze_drive::Key,
    pub(crate) held_count: u32,
    pub(crate) tree_record: blaze_drive::Key,
    pub(crate) effect_items: Option<blaze_drive::Key>,
}

/// Extracts D189 sidecar CAS keys from a `CrateScope` drive record's `WholeView::parts()`.
/// Returns `None` when the crate was not resolved with D189 `BlockScopes::Bodies` sidecars.
pub(crate) fn d189_parts_of(crate_scope: Name, whole: &blaze_drive::record::WholeView<'_>) -> Option<CrateD189Parts> {
    let hb_name = crate::engine_names::held_bodies_part_name(crate_scope);
    let tree_name = crate::engine_names::tree_record_part_name(crate_scope);
    let fx_name = crate::engine_names::effect_items_part_name(crate_scope);
    let mut held_bodies: Option<(blaze_drive::Key, u32)> = None;
    let mut tree_record: Option<blaze_drive::Key> = None;
    let mut effect_items: Option<blaze_drive::Key> = None;
    for part in whole.parts() {
        let Locate::Source(id) = part.locate else { continue };
        if part.name == hb_name {
            held_bodies = Some((blaze_drive::Key(id), part.place));
        } else if part.name == tree_name {
            tree_record = Some(blaze_drive::Key(id));
        } else if part.name == fx_name {
            effect_items = Some(blaze_drive::Key(id));
        }
    }
    let (held_bodies, held_count) = held_bodies?;
    let tree_record = tree_record?;
    Some(CrateD189Parts { held_bodies, held_count, tree_record, effect_items })
}

/// Why a crate's D189 `BZHB` v2 + `BZMT` v5 sidecars could not be opened from the store snapshot.
#[derive(Debug)]
pub(crate) enum HeldBodiesLoadError {
    /// Reading a sidecar key from the committed/in-arena store snapshot failed.
    Snapshot { key: blaze_drive::Key, error: blaze_cas::plain::SnapshotError },
    /// The `HeldBodiesRecord` (`BZHB` v2) key named by `held_bodies_part_name` is missing.
    MissingHeldBodies(blaze_drive::Key),
    /// The `TreeRecord` (`BZMT` v5) key named by `tree_record_part_name` is missing.
    MissingTreeRecord(blaze_drive::Key),
    /// The `BZHB` v2 bytes failed header/alignment/bounds verification.
    InvalidHeldBodies(blaze_scope::held_bodies_record::HeldBodiesError),
    /// The verified header disagrees with the owning CrateScope part.
    HeldCount { key: blaze_drive::Key, listed: u32, actual: usize },
}

impl fmt::Display for HeldBodiesLoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HeldBodiesLoadError::Snapshot { key, error } => {
                write!(f, "D189 sidecar {key:?} could not be read from store snapshot: {error} ({RULE})")
            }
            HeldBodiesLoadError::MissingHeldBodies(key) => {
                write!(f, "D189 HeldBodiesRecord (BZHB v2) {key:?} is missing from store snapshot ({RULE})")
            }
            HeldBodiesLoadError::MissingTreeRecord(key) => {
                write!(f, "D189 TreeRecord (BZMT v5) {key:?} is missing from store snapshot ({RULE})")
            }
            HeldBodiesLoadError::InvalidHeldBodies(error) => {
                write!(f, "D189 HeldBodiesRecord (BZHB v2) verification failed: {error:?} ({RULE})")
            }
            HeldBodiesLoadError::HeldCount { key, listed, actual } => {
                write!(f, "D189 HeldBodiesRecord {key:?} has {actual} rows but CrateScope lists {listed} ({RULE})")
            }
        }
    }
}

/// Verified zero-copy view of one crate's D189 `HeldBodiesRecord` (`BZHB` v2) and `TreeRecord`
/// (`BZMT` v5) sidecar bytes, ready for O(log H) body-scope lookup and record-backed solving via
/// [`blaze_scope::body_scope::body_scope_from_records`].
#[derive(Clone, Copy)]
pub(crate) struct OpenedHeldBodies<'a> {
    parts: CrateD189Parts,
    held_bodies: blaze_scope::held_bodies_record::HeldBodiesRecord<'a>,
    tree_bytes: &'a [u8],
}

impl<'a> OpenedHeldBodies<'a> {
    pub(crate) fn clone_view(&self) -> Self {
        Self { parts: self.parts(), held_bodies: self.held_bodies, tree_bytes: self.tree_bytes() }
    }
    /// Opens a verified [`OpenedHeldBodies`] directly from `parts` and `snapshot` in O(1)
    /// (Rule 74: checks `BZHB` v2 header/alignment/bounds once without faulting row pages).
    pub(crate) fn open_from_parts(
        parts: CrateD189Parts,
        snapshot: &'a crate::store::StoreSnapshot,
        bump: blaze_own::Bump<'a>,
    ) -> Result<OpenedHeldBodies<'a>, HeldBodiesLoadError> {
        let hb_raw = snapshot
            .get(parts.held_bodies)
            .map_err(|error| HeldBodiesLoadError::Snapshot { key: parts.held_bodies, error })?
            .ok_or_else(|| HeldBodiesLoadError::MissingHeldBodies(parts.held_bodies))?;
        let tree_raw = snapshot
            .get(parts.tree_record)
            .map_err(|error| HeldBodiesLoadError::Snapshot { key: parts.tree_record, error })?
            .ok_or_else(|| HeldBodiesLoadError::MissingTreeRecord(parts.tree_record))?;
        Self::open_bytes(parts, hb_raw, tree_raw, bump)
    }

    /// Align both sidecars and check the held-bodies header once, on the final bytes.
    pub(crate) fn open_bytes(
        parts: CrateD189Parts,
        held_bodies_bytes: &'a [u8],
        tree_bytes: &'a [u8],
        bump: blaze_own::Bump<'a>,
    ) -> Result<OpenedHeldBodies<'a>, HeldBodiesLoadError> {
        let aligned = |bytes: &'a [u8]| {
            if bytes.as_ptr().align_offset(16) == 0 { bytes } else { blaze_scope::resolve::aligned(bytes, bump) }
        };
        let verified = blaze_scope::held_bodies_record::VerifiedHeldBodies::check_header(aligned(held_bodies_bytes))
            .map_err(HeldBodiesLoadError::InvalidHeldBodies)?;
        let held_bodies = blaze_scope::held_bodies_record::HeldBodiesRecord::open(verified);
        if usize::try_from(parts.held_count) != Ok(held_bodies.len()) {
            return Err(HeldBodiesLoadError::HeldCount { key: parts.held_bodies, listed: parts.held_count, actual: held_bodies.len() });
        }
        Ok(OpenedHeldBodies { parts, held_bodies, tree_bytes: aligned(tree_bytes) })
    }

    pub(crate) fn parts(&self) -> CrateD189Parts {
        self.parts
    }

    pub(crate) fn tree_bytes(&self) -> &'a [u8] {
        self.tree_bytes
    }

    /// O(log H) lookup of a held body row in `BZHB` v2.
    pub(crate) fn held_body(&self, body: blaze_id::ItemKey) -> Option<blaze_scope::held_bodies_record::HeldBodyRow<'a>> {
        self.held_bodies.get(body)
    }

    /// Solves one held body's `BodyScope` directly from persisted records (`RecordHost` +
    /// `HeldBodiesRecord`) via [`blaze_scope::body_scope::body_scope_from_records`].
    /// Returns `Ok(None)` when `body` is not a held body of this crate.
    #[expect(clippy::too_many_arguments, reason = "record-backed BodyScope inputs, each named")]
    pub(crate) fn solve_body_scope<S: blaze_scope::resolve::SourceTexts<'a>>(
        &self,
        host: &blaze_scope::resolve::RecordHost<'a>,
        body: blaze_id::ItemKey,
        deps: &blaze_scope::resolve::BodyDeps<'_, 'a>,
        input: blaze_scope::resolve::RecordBodyInput<'a>,
        source: usize,
        sources: &S,
        prepares: &'a blaze_scope::prepares::Prepares<'a>,
        hook: blaze_scope::task::ScratchHook<'_>,
        bump: blaze_own::Bump<'a>,
    ) -> Result<Option<blaze_scope::body_scope::BodyScope<'a>>, blaze_scope::body_scope::BodyScopeRefusal<'a>> {
        let Some(row) = self.held_bodies.get(body) else {
            return Ok(None);
        };
        let scope = blaze_scope::body_scope::body_scope_from_records(
            host, row, deps, input, source, sources, prepares, hook, bump,
        )?;
        Ok(Some(scope))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ContentId, CrateD189Parts, FoundEdge, GuardedVec, HeldBodiesLoadError, Kind, LazyReach, Locate,
        Name, OpenedHeldBodies, OutlineReachMode, Outlined, Reach, ReachFiles, Reacher, Scratch, Tri, Unit,
        Unoutlined, ViewKey, checked_references, d189_parts_of, found_edges, reached_in_mode,
        reached_with_found, slice_ranks,
    };
    use blaze_engine::pages::FilePlace;
    use crate::engine_members_record as rec;

    #[test]
    fn body_fact_reads_survive_encoding_without_promoting_candidate_signatures() {
        use blaze_typeck::checked_record::{CHECKED_RECORD_MAGIC, COLS, HEADER_LEN, decode, encode};
        use blaze_typeck::{ItemKey, Question};

        let alloc = blaze_own::testing::heap().alloc();
        let mut empty = [0u8; HEADER_LEN];
        let offset = CHECKED_RECORD_MAGIC.len();
        empty[..offset].copy_from_slice(&CHECKED_RECORD_MAGIC);
        empty[offset..offset + 4].copy_from_slice(&u32::try_from(COLS.len()).unwrap_or_else(|e| panic!("column count: {e:?}")).to_le_bytes());
        let mut checked = decode(&empty, alloc).unwrap_or_else(|e| panic!("empty checked record: {e:?}"));
        checked.needs.questions.extend_from_slice(&[
            Question::FnSig(ItemKey(1)),
            Question::Const(ItemKey(2)),
            Question::ConstHolds(ItemKey(3), 0),
            Question::Closure(ItemKey(4), 0),
            Question::Coroutine(ItemKey(5), 0),
        ]);
        let raw = encode(&checked, alloc).unwrap_or_else(|e| panic!("encode body facts: {e:?}"));
        let reopened = decode(&raw, alloc).unwrap_or_else(|e| panic!("decode body facts: {e:?}"));
        let mut found = with alloc = alloc { Scratch::new() };
        checked_references(&reopened, |key| with alloc = alloc { found.push(key) });
        assert_eq!(found.as_slice(), &[ItemKey(2), ItemKey(3), ItemKey(4), ItemKey(5)]);
    }

    #[test]
    fn found_edges_fans_out_to_all_units_sharing_root_and_kind() {
        let heap = blaze_own::testing::heap();
        let root_a = Name::file(b"crates/shared/src/lib.rs");
        let root_b = Name::file(b"crates/other/src/lib.rs");
        let found_a = Name::file(b"crates/shared/src/generated.rs");
        let found_b = Name::file(b"crates/other/src/generated.rs");
        let unit_a_target = Name::new(Kind::CrateScope, ContentId([1; 32]));
        let unit_a_macro = Name::new(Kind::CrateScope, ContentId([2; 32]));
        let unit_a_test = Name::new(Kind::CrateScope, ContentId([3; 32]));
        let unit_b_lib = Name::new(Kind::CrateScope, ContentId([4; 32]));

        let mut units = [
            (root_a, false, unit_a_target),
            (root_a, false, unit_a_macro),
            (root_a, true, unit_a_test),
            (root_b, false, unit_b_lib),
        ];
        units.sort_unstable();

        // 1. A found file on root_a (non-test) fans out to BOTH non-test units sharing root_a,
        //    never to the test unit on root_a or to root_b.
        let places = [(found_a, FilePlace { unit: root_a, edition: 0, flags: crate::engine_check::PLACE_FOUND_LIB })];
        let edges = found_edges(&units, &places, heap.alloc());
        let mut expected = [
            FoundEdge { unit: unit_a_target, file: found_a },
            FoundEdge { unit: unit_a_macro, file: found_a },
        ];
        expected.sort_unstable();
        assert_eq!(edges.as_slice(), expected.as_slice(), "both non-test units sharing root_a receive the edge");

        // 2. A found file on root_b alone is unaffected by root_a having two non-test units.
        let places_b = [(found_b, FilePlace { unit: root_b, edition: 0, flags: crate::engine_check::PLACE_FOUND_LIB })];
        let edges_b = found_edges(&units, &places_b, heap.alloc());
        assert_eq!(edges_b.as_slice(), &[FoundEdge { unit: unit_b_lib, file: found_b }]);

        // 3. Both flags set on root_a emit edges for both non-test units and the test unit.
        let places_both = [(found_a, FilePlace { unit: root_a, edition: 0, flags: crate::engine_check::PLACE_FOUND })];
        let edges_both = found_edges(&units, &places_both, heap.alloc());
        let mut expected_both = [
            FoundEdge { unit: unit_a_target, file: found_a },
            FoundEdge { unit: unit_a_macro, file: found_a },
            FoundEdge { unit: unit_a_test, file: found_a },
        ];
        expected_both.sort_unstable();
        assert_eq!(edges_both.as_slice(), expected_both.as_slice());
    }

    #[test]
    fn lazy_reach_matches_flat_across_single_and_multi_file_queries() {
        let g = blaze_own::testing::heap().alloc();
        let u0 = Name::new(Kind::CrateScope, ContentId([1; 32]));
        let u1 = Name::new(Kind::CrateScope, ContentId([2; 32]));
        with alloc = g {
            use blaze_ladder::Covariant;
            use blaze_own::cap::Vec as CapVec;
            let mut h0 = Covariant::new(CapVec::new(), g);
            let mut h1 = Covariant::new(CapVec::new(), g);
            let mut all_files = Scratch::new();
            for i in 0u32..24 {
                let path = std::format!("crate/src/m{i:02}.rs");
                let slot = Name::file(path.as_bytes());
                all_files.push(slot);
                if i % 2 == 0 {
                    h0.push(rec::Held { file: i, slot, path: b"crate/src/lib.rs", entries: ContentId([u8::try_from(i).unwrap_or_else(|e| panic!("test file fits u8: {e:?}")); 32]) });
                }
                h1.push(rec::Held { file: i, slot, path: b"crate/src/lib.rs", entries: ContentId([u8::try_from(i).unwrap_or_else(|e| panic!("test file fits u8: {e:?}")); 32]) });
            }
            let extra = Name::file(b"crate/src/only_u0_not_held.rs");
            all_files.push(extra);
            let mut nh0 = Scratch::new();
            nh0.push(extra);
            let mut writer = rec::Writer::new(&rec::Header { graph_out: ContentId([9; 32]), tool: blaze_drive::Tool(ContentId([8; 32])), made_at: 0 }, g);
            writer.member(&rec::Member {
                at: 0,
                unit: Unit { name: u0, prefix: [1; 8], test: false },
                state: rec::MemberState::Held(rec::HeldMember { names: u0, names_out: ContentId([3; 32]), row: blaze_drive::Key(ContentId([4; 32])), uncovered: 0, named: Covariant::new(CapVec::new(), g), held: h0 }),
                not_held: nh0,
            });
            writer.member(&rec::Member {
                at: 1,
                unit: Unit { name: u1, prefix: [2; 8], test: true },
                state: rec::MemberState::Held(rec::HeldMember { names: u1, names_out: ContentId([5; 32]), row: blaze_drive::Key(ContentId([6; 32])), uncovered: 0, named: Covariant::new(CapVec::new(), g), held: h1 }),
                not_held: Scratch::new(),
            });
            let bytes = writer.finish();
            let view = rec::View::open(&bytes, g).unwrap_or_else(|e| panic!("open members: {e:?}"));
            let rc = blaze_own::Rc::new_in(view, g);
            let mut member_at = Scratch::with_capacity(2);
            member_at.extend_from_slice(&[0, 1]);
            let lazy = LazyReach::new(rc, member_at, g);
            let flat = lazy.build_flat();
            // First query does NOT materialize `flat`.
            let first = lazy.ranks(all_files[0]);
            assert_eq!(first, slice_ranks(flat.as_slice(), all_files[0]));
            assert!(core::ptr::eq(first, lazy.ranks(all_files[0])));
            assert!(lazy.flat.get().is_none(), "1-file query must stay lazy without sorting all files");
            // Querying across `LAZY_REACH_MATERIALIZE_AT` triggers materialization and keeps exact parity.
            for &file in all_files.iter() {
                assert_eq!(lazy.ranks(file), slice_ranks(flat.as_slice(), file), "lazy matches flat for {file:?}");
            }
            assert!(lazy.flat.get().is_some(), "multi-file queries materialize flat table");
            assert_eq!(first, lazy.ranks(all_files[0]));
            assert_eq!(lazy.ranks(Name::file(b"crate/src/absent.rs")), &[]);
        }
    }

    #[test]
    fn d189_parts_and_solve_body_scope_from_records() -> Result<(), blaze_drive::record::EncodeError> {
        use blaze_drive::record::{Listed, Stored, open, write_listed_head, write_plain_head};
        use blaze_drive::{Key, Locate, Part};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::held_bodies_record::write as write_held_bodies;
        use blaze_scope::names_record::{NamesRecord, Verified as VerifiedNames, encode as encode_names};
        use blaze_scope::prepares::Prepares;
        use blaze_scope::resolve::{BodyDeps, CrateInput, RecordHost, SourceTexts, aligned, resolve_crates};
        use crate::engine_names::BodiesPar;

        struct MemTexts(&'static str);
        impl<'a> SourceTexts<'a> for MemTexts {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let src = "#![no_core]\npub fn outer() { struct Local; let _ = Local; }\n";
        let frame = bstd::mem::Frame::with_reserve(16 << 20, bstd::mem::Tag::Nameres).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let krate_key = blaze_id::CrateItemKey(ContentId::of("d189-plan-test", b"demo"));
        let input = CrateInput {
            key: krate_key,
            name: "demo",
            root: "/0/src/lib.rs",
            shown_from: "/0/",
            edition: blaze_surface::Edition::E2021,
            features: &[],
            deps: &[],
            cfg: &[],
            implicit: blaze_unit_graph::Implicit {
                std: blaze_unit_graph::StdIs::Rust,
                prelude: blaze_unit_graph::Prelude::Rust(edition::Edition::Edition2021),
                proc_macro: false,
                entry: false,
            },
            script: None,
        };
        let texts = MemTexts(src);
        let names = resolve_crates(&[input], Sysroot::default(), &texts, &BodiesPar, bump).unwrap_or_else(|e| panic!("resolve_crates: {e:?}"));
        let c = names.krate(0);
        assert!(!c.bodies.is_empty(), "outer() must be held under BlockScopes::Bodies");

        let hb_bytes = write_held_bodies(c, alloc).unwrap_or_else(|e| panic!("write BZHB v2: {e:?}"));
        let hb_key = ContentId::of("d189-test-hb", &hb_bytes);
        let tree_key = ContentId::of("d189-test-tree", c.tree_record);
        let fx_key = ContentId::of("d189-test-fx", b"fx");
        let task = Name::new(Kind::CrateScope, krate_key.0);
        let held_count = u32::try_from(c.bodies.len()).unwrap_or_else(|e| panic!("held count fits u32: {e:?}"));

        // Plain record without parts yields None.
        let plain = write_plain_head(task, ContentId([1; 32]), ContentId([2; 32]), &[], 0, alloc);
        let Ok(Stored::Whole(plain_whole)) = open(plain.try_as_slice()?) else {
            panic!("expected a whole plain record");
        };
        assert!(d189_parts_of(task, &plain_whole).is_none());

        // Listed record carries all three D189 part keys and held_count.
        let parts = [
            Part { name: crate::engine_names::held_bodies_part_name(task), locate: Locate::Source(hb_key), place: held_count },
            Part { name: crate::engine_names::tree_record_part_name(task), locate: Locate::Source(tree_key), place: 0 },
            Part { name: crate::engine_names::effect_items_part_name(task), locate: Locate::Source(fx_key), place: 0 },
        ];
        let listed = Listed { parts: &parts, paths: &[], findings: &[] };
        let head = write_listed_head(task, ContentId([1; 32]), ContentId([2; 32]), &[], &listed, 0, alloc);
        let Ok(Stored::Whole(whole)) = open(head.try_as_slice()?) else {
            panic!("expected a whole listed record");
        };
        let parsed = d189_parts_of(task, &whole).unwrap_or_else(|| panic!("d189_parts_of extracts D189 parts"));
        assert_eq!(parsed.held_bodies, Key(hb_key));
        assert_eq!(parsed.held_count, held_count);
        assert_eq!(parsed.tree_record, Key(tree_key));
        assert_eq!(parsed.effect_items, Some(Key(fx_key)));

        // OpenedHeldBodies::open_bytes + solve_body_scope solves via body_scope_from_records.
        let wrong_count = CrateD189Parts { held_count: 0, ..parsed };
        match OpenedHeldBodies::open_bytes(wrong_count, &hb_bytes, c.tree_record, bump) {
            Err(HeldBodiesLoadError::HeldCount { listed, actual, .. }) => assert_eq!((listed, actual), (0, c.bodies.len())),
            Err(error) => panic!("unexpected held bodies failure: {error}"),
            Ok(_) => panic!("accepted an incorrect held count"),
        }
        let opened = OpenedHeldBodies::open_bytes(parsed, &hb_bytes, c.tree_record, bump).unwrap_or_else(|e| panic!("open_bytes: {e:?}"));
        let names_bytes = encode_names(blaze_own::Arena::of(bump), c).unwrap_or_else(|e| panic!("encode NamesRecord: {e:?}"));
        let names_rec = NamesRecord::open(VerifiedNames::check(aligned(&names_bytes, bump)).unwrap_or_else(|e| panic!("check NamesRecord: {e:?}")));
        let items_bytes = blaze_scope::items_record::encode(c, alloc).unwrap_or_else(|e| panic!("encode ItemsRecord: {e:?}"));
        let items_rec = blaze_scope::items_record::ItemsRecord::open_with_files(
            aligned(&items_bytes, bump),
            alloc,
            move |index, _, _, edition, blaze| {
                (index == 0)
                    .then(|| blaze_scope::items_record::CurrentFile::from_text_with_edition(index, src, edition, blaze, bump))
                    .transpose()
            },
        )
        .unwrap_or_else(|e| panic!("open ItemsRecord: {e:?}"));
        let files_slice = bump.alloc_slice_copy(c.files.as_slice());
        let host = RecordHost::new(names_rec, items_rec, opened.tree_bytes(), c, files_slice, bump).unwrap_or_else(|e| panic!("RecordHost::new: {e:?}"));
        let deps = BodyDeps::of_names(&names, 0, alloc);
        let prepares = Prepares::new_in(bump);

        let held_key = c.bodies[0].src.key;
        assert!(opened.held_body(held_key).is_some());
        let solved = opened
            .solve_body_scope(&host, held_key, &deps, input.into(), 0, &texts, prepares, &blaze_scope::task::Scratch::kept, bump)
            .unwrap_or_else(|e| panic!("solve_body_scope: {e:?}"))
            .unwrap_or_else(|| panic!("held body solved"));
        assert!(!solved.blocks.is_empty(), "block scope must be solved from BZHB + BZMT records");
        let absent = blaze_id::ItemKey(ContentId([0xEE; 32]));
        assert!(
            opened
                .solve_body_scope(&host, absent, &deps, input.into(), 0, &texts, prepares, &blaze_scope::task::Scratch::kept, bump)
                .unwrap_or_else(|e| panic!("absent returns Ok(None): {e:?}"))
                .is_none()
        );
        Ok(())
    }

    /// Causal regression test (rule 23) for `Unoutlined` in `ready_pre_heads` on incremental
    /// reruns after fixing a syntax error / signature edit in a multi-bin package (`scripts`):
    ///
    /// - Run #1 fails in `scripts/src/bin/swarm/ui.rs` (or `rules.rs`).
    /// - Run #2 fixes `ui.rs` and takes the `Ready` driver: `ready_setup` defers every untouched
    ///   sibling bin root (`scripts/src/bin/docs.rs`) and `read_needed` loads only the reaching
    ///   member's tree (`scripts/src/bin/swarm/main.rs` -> `ui.rs`).
    /// - `OutlineReachMode::PartialReady` skips the deferred standing sibling root (`Ok(None)`)
    ///   and succeeds on the loaded tree, whereas `OutlineReachMode::Complete` (control) still
    ///   refuses the missing root with `Unoutlined`, and `PartialReady` STILL refuses a loaded
    ///   root whose child submodule `ui.rs` is missing (preserving rule 3).
    #[test]
    fn reached_in_mode_handles_deferred_ready_siblings_and_still_catches_missing_children() {
        let heap = blaze_own::testing::heap();
        let g = heap.alloc();
        let shared = heap.shared();
        let edition = blaze_surface::Edition::E2021.byte();

        let swarm_root = Name::file(b"scripts/src/bin/swarm/main.rs");
        let swarm_ui = Name::file(b"scripts/src/bin/swarm/ui.rs");
        let docs_root = Name::file(b"scripts/src/bin/docs.rs");

        let make_outlined = |name: Name, path: &[u8], parts: &[Name]| -> Outlined<'static> {
            let mut rec = crate::work::Record::new_in(name, shared);
            for &child in parts {
                rec.parts.push(blaze_drive::Part {
                    name: child,
                    locate: Locate::File { edition },
                    place: 0,
                });
            }
            let mut p = blaze_engine::SVec::with_capacity_in(path.len(), shared);
            p.extend_from_slice(path);
            Outlined {
                name,
                path: p,
                source: ContentId([1; 32]),
                outline_source: ContentId([2; 32]),
                edition,
                made: Ok(rec),
            }
        };

        // 1. Ready partial outline: `swarm/main.rs` + `swarm/ui.rs` are loaded; standing sibling
        //    `docs.rs` was intentionally deferred and is absent from `outlined`.
        let mut partial: GuardedVec<'static, Outlined<'static>> = GuardedVec::new_in(g);
        partial.push(make_outlined(swarm_root, b"scripts/src/bin/swarm/main.rs", &[swarm_ui]));
        partial.push(make_outlined(swarm_ui, b"scripts/src/bin/swarm/ui.rs", &[]));
        partial.sort_unstable_by(|a, b| a.name.cmp(&b.name));

        // Control: `Complete` (Phases path) MUST refuse missing `docs.rs` with `Unoutlined`.
        assert_eq!(
            reached_in_mode(&partial, docs_root, OutlineReachMode::Complete, g),
            Err(Unoutlined { file: docs_root, root: docs_root }),
            "Complete mode control must refuse an absent member root"
        );

        // Fix: `PartialReady` skips the deferred standing sibling root (`Ok(None)`) while walking
        // the loaded `swarm` tree completely.
        assert_eq!(
            reached_in_mode(&partial, docs_root, OutlineReachMode::PartialReady, g),
            Ok(None),
            "PartialReady must skip a deferred standing sibling root instead of failing Unoutlined"
        );
        let walked = reached_in_mode(&partial, swarm_root, OutlineReachMode::PartialReady, g)
            .unwrap_or_else(|e| panic!("PartialReady walks loaded swarm root: {e:?}"))
            .unwrap_or_else(|| panic!("swarm root is present in partial outlines"));
        let mut expected_walked = [swarm_root, swarm_ui];
        expected_walked.sort_unstable();
        assert_eq!(walked.as_slice(), expected_walked.as_slice());

        // Rule-3 control: if `swarm/main.rs` IS in `outlined` (edited root) but its child `ui.rs`
        // was NOT loaded, `PartialReady` MUST still fail with `Unoutlined { file: swarm_ui, root: swarm_root }`.
        let mut incomplete_child: GuardedVec<'static, Outlined<'static>> = GuardedVec::new_in(g);
        incomplete_child.push(make_outlined(swarm_root, b"scripts/src/bin/swarm/main.rs", &[swarm_ui]));
        assert_eq!(
            reached_in_mode(&incomplete_child, swarm_root, OutlineReachMode::PartialReady, g),
            Err(Unoutlined { file: swarm_ui, root: swarm_root }),
            "PartialReady must still catch a missing child of an outlined root"
        );

        // 2. `Reach::roots_reaching` resolves `swarm/ui.rs` directly to `swarm/main.rs` (plus any
        //    found files of `swarm`) without pulling in unrelated sibling `docs.rs`.
        let swarm_unit = Name::new(Kind::CrateScope, ContentId([10; 32]));
        let docs_unit = Name::new(Kind::CrateScope, ContentId([20; 32]));
        let swarm_found = Name::file(b"scripts/src/bin/swarm/gen.rs");
        let seeds = [FoundEdge { unit: swarm_unit, file: swarm_found }];
        assert_eq!(
            reached_with_found(&partial, swarm_root, &seeds, g),
            Err(Unoutlined { file: swarm_found, root: swarm_root }),
        );
        partial.push(make_outlined(swarm_found, b"scripts/src/bin/swarm/gen.rs", &[swarm_ui]));
        partial.sort_unstable_by_key(|one| one.name);
        let mut union = [swarm_root, swarm_found, swarm_ui];
        union.sort_unstable();
        assert_eq!(reached_with_found(&partial, swarm_root, &seeds, g).unwrap_or_else(|e| panic!("complete walk: {e:?}")).as_slice(), union.as_slice());
        let swarm_reacher = Reacher {
            unit: swarm_unit,
            root: swarm_root,
            view: ViewKey(ContentId([11; 32])),
            test: false,
            test_atom: Tri::No,
            name: (0, 0),
        };
        let docs_reacher = Reacher {
            unit: docs_unit,
            root: docs_root,
            view: ViewKey(ContentId([21; 32])),
            test: false,
            test_atom: Tri::No,
            name: (0, 0),
        };
        let reach = with alloc = g {
            let mut files: Scratch<'static, (Name, u32)> = Scratch::new();
            files.push((swarm_root, 0));
            files.push((swarm_ui, 0));
            files.push((docs_root, 1));
            Reach::of(
                &[(0, swarm_reacher), (1, docs_reacher)],
                ReachFiles::flat(files, g),
                Scratch::new(),
                Reach::sorted_found(&seeds, g),
                Scratch::new(),
                g,
            )
        };
        assert_eq!(reach.disagrees(swarm_unit, &expected_walked), None);
        assert_eq!(reach.disagrees(swarm_unit, &[swarm_root]), Some(swarm_ui));
        assert_eq!(reach.disagrees(docs_unit, &[]), Some(docs_root));
        let roots = with alloc = g {
            let mut roots = crate::guarded::Scratch::new();
            reach.roots_reaching(&[swarm_ui], &mut roots);
            roots
        };
        let mut expected_roots = [swarm_root, swarm_found];
        expected_roots.sort_unstable();
        assert_eq!(
            roots.as_slice(),
            expected_roots.as_slice(),
            "roots_reaching must return only the reaching member's root and found files, never docs.rs"
        );
    }
}
