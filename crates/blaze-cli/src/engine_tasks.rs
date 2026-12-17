//! The engine's tasks for `blaze engine-check` (end-state.md D157): what one entered task does, by its
//! stage, writing its result into its worker's buffer.
//!
//! Outlines: the planner outlines every file before the first phase (invariant 1 of engine.rs:
//! an edit holds every planned task of each changed file, and those come from the outline), so
//! the `Outlines` task publishes the outline the planner made, including the separately
//! addressable text of each item and the source of each planned signature and body.
//!
//! A panic in a task fails that task alone (rule 20): a failed result, which defines nothing and
//! prints as a failure, and the phase goes on.

use blaze_drive::cells::Cell;
use blaze_drive::{Name, Why};
use blaze_engine::{Buffer, CellId, Done, SVec, Stage, Task, View};
use blaze_ids::ContentId;
use blaze_own::SharedAlloc;
use bstd::cx::Cx;

use crate::work::{self, Record};

/// The cell of a record read whole.
pub(crate) const WHOLE: Cell = Cell([0; 16]);

/// An outline's second cell: its file's surface (blaze-zir `Outline::surface`, the
/// outline record's `Surface` part), what name resolution reads of the file. Comments and
/// ordinary body statements leave this cell unchanged.
pub(crate) const SURFACE: Cell = Cell([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

/// An outline's third cell: its file's heads, every `Signature` part of its record (signature.rs:
/// each entry's head bytes and the file's surface) hashed in the record's order. INTERIM, until a
/// Heads stage defines one cell per head: a body's read of a head (a `Signature` cell no task
/// defines) is widened to this cell of each file of the head's crate (engine_bodies.rs `widen`),
/// so a signature edit enters every body that read a head of that crate's edited file. Coarse and
/// sound: a comment or a statement in a body moves no head, so it moves nothing here.
pub(crate) const HEADS: Cell = Cell([2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

/// A part's source in its file's outline. The name, including the part kind, is stable when
/// an unrelated edit moves the entry. No placement goes into this cell or its digest.
pub(crate) fn part_cell(part: Name) -> Cell {
    named_cell("blaze-cli outline part source cell 1", part)
}

pub(crate) fn definition_cell(entry: Name) -> Cell {
    named_cell("blaze-cli outline full item text cell 1", entry)
}

pub(crate) fn signature_cell(entry: Name) -> Cell {
    named_cell("blaze-cli outline signature text cell 1", entry)
}

fn named_cell(domain: &'static str, name: Name) -> Cell {
    let digest = blaze_ids::Hasher::new(domain).update(&[name.kind.wire_byte()]).id(&name.subject).finish();
    Cell(digest.fingerprint().0.to_le_bytes())
}

/// A named associated item can have only a member row, which has no grain chain. Its
/// owner's chain, member kind and name identify the group of cfg alternatives for that
/// member. The ordered tokens of that group are published alongside the per-entry cells.
pub(crate) fn member_entry(owner: Name, kind: blaze_surface::ItemKind, name: &str) -> Name {
    let digest = blaze_ids::Hasher::new("blaze-cli outline member text group 1").id(&owner.subject).update(&[kind.byte()]).part(name.as_bytes()).finish();
    Name::new(blaze_drive::Kind::Signature, digest)
}

#[cfg(test)]
fn item_cells<'a, A: core::alloc::Allocator + Copy>(
    file: crate::signature::SignatureFile,
    view: blaze_surface::FileItemsView<'_>,
    defines: &mut SVec<'a, (Cell, ContentId)>,
    scratch: A,
) {
    item_cells_in(file, view, defines, 0, scratch).expect("item index fits in an outline");
}

fn member_owner(view: blaze_surface::FileItemsView<'_>, entry: &blaze_surface::FileItem<'_>) -> Option<blaze_surface::ItemIndex> {
    use blaze_surface::ItemKind;
    let up = entry.item.parent?;
    (!entry.name.is_empty() && matches!(view.item(up)?.kind(), ItemKind::Trait | ItemKind::Impl)).then_some(up)
}

fn item_cells_in<'a, A: core::alloc::Allocator + Copy>(
    file: crate::signature::SignatureFile,
    view: blaze_surface::FileItemsView<'_>,
    defines: &mut SVec<'a, (Cell, ContentId)>,
    member_hint: usize,
    scratch: A,
) -> Result<(), core::num::TryFromIntError> {
    use blaze_surface::ItemIndex;
    let erased = blaze_own::Erased::new(scratch);
    let mut groups = with alloc = erased.handle() { crate::guarded::Scratch::with_capacity(member_hint) };
    let mut last_owner: Option<(ItemIndex, Name)> = None;
    for (index, entry) in view.items().enumerate() {
        let at = ItemIndex(u32::try_from(index)?);
        let item = &entry.item;
        let name = file.entry_from_chain(crate::signature::stored_chain(view, at));
        let signature = crate::signature::stored_signature(view, at, item);
        defines.push((definition_cell(name), item.hash));
        defines.push((signature_cell(name), signature));
        if let Some(up) = member_owner(view, &entry) {
            let owner = match last_owner {
                Some((cached_up, cached_name)) if cached_up == up => cached_name,
                Some(_) | None => {
                    let computed = file.entry_from_chain(crate::signature::stored_chain(view, up));
                    last_owner = Some((up, computed));
                    computed
                }
            };
            let group = member_entry(owner, item.kind(), blaze_scope::task::unraw(entry.name));
            with alloc = erased.handle() { groups.push((group, at.0, item.hash, signature)); }
        }
    }
    if !groups.is_empty() {
        groups.sort_unstable_by_key(|row| (row.0, row.1));
        for rows in crate::adjacent_runs(&groups, |a, b| a.0 == b.0) {
            let Some(first) = rows.first() else { continue };
            let mut full = blaze_ids::Hasher::new("blaze-cli member definition alternatives 1");
            let mut head = blaze_ids::Hasher::new("blaze-cli member signature alternatives 1");
            for (_, _, text, sig) in rows {
                full.id(text);
                head.id(sig);
            }
            defines.push((definition_cell(first.0), full.finish()));
            defines.push((signature_cell(first.0), head.finish()));
        }
    }
    Ok(())
}

const HEADS_DOMAIN: &str = "blaze-cli engine outline heads 1";

/// The digest of every `Signature` part of an outline record, in order ([`HEADS`]).
pub(crate) fn heads_of<A: core::alloc::Allocator + Copy>(record: &Record<A>) -> ContentId {
    let mut h = blaze_ids::Hasher::new(HEADS_DOMAIN);
    for part in record.parts.iter() {
        if let (blaze_drive::Kind::Signature, blaze_drive::Locate::Source(source)) = (part.name.kind, part.locate) {
            h.update(&part.name.subject.0).update(&source.0);
        }
    }
    h.finish()
}

/// A `CrateScope` task's mark that it defines every cell of its record's cell table
/// (blaze-scope names_cells.rs, the payload's `cells` section) beside its [`WHOLE`] cell: what
/// lets a body keep a names read as its cell (engine_bodies.rs `widen`). A crate that defines
/// it holds each cell of its table and nothing else, so a cell it does not define is ABSENT by
/// the table's contract (every cell a walk can name that holds something is a row), and adding
/// the name later defines it, which moves it for every reader that saw it absent (rule 21). A
/// crate without the mark (a dependency: no file of the checkout feeds its names, so no edit
/// moves them) defines [`WHOLE`] alone and its readers read it whole. Its digest is the cell
/// table's own, so a reader never needs it as a read. (A cell of a `CrateScope` name, never of an
/// outline's: its byte is not [`HEADS`]'s so the two are not read as one.)
pub(crate) const CELLS: Cell = Cell([3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

/// A `CrateScope` task's exports section digest (`names/sections.rs` `Sections::exports`): what
/// downstream `CrateScope` tasks read from a dependency. An edit inside a crate that leaves its
/// exports unchanged (e.g. adding a private function) moves [`WHOLE`] without moving [`EXPORTS`],
/// so no downstream `Names` task re-enters.
pub(crate) const EXPORTS: Cell = Cell([4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

/// An outline's raw-bytes cell (`data_include::data_out(bytes)`, from `FileItemsView::file`):
/// what position-aware macros and data includes read when their target is a Rust source file.
pub(crate) const DATA: Cell = Cell([5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

/// The surface digest an outline record lists (its `Surface` part's source), or `None` for a
/// record with no surface (a data file).
pub(crate) fn surface_of<A: core::alloc::Allocator + Copy>(record: &Record<A>) -> Option<ContentId> {
    record.parts.iter().find_map(|part| {
        if let (blaze_drive::Kind::Surface, blaze_drive::Locate::Source(source)) = (part.name.kind, part.locate) {
            Some(source)
        } else {
            None
        }
    })
}

/// The raw-bytes digest of a Rust outline record (`FileItemsView::file`, equal to
/// `data_include::data_out`), or `None` for a non-Rust record (such as a pure `DATA_FILE`, whose
/// [`WHOLE`] cell already holds `data_out` or `absent_out`). A record whose payload was already
/// released, or a Rust outline whose payload is no `FileItems` outline, is the caller's error
/// ([`DataDigestError`], plain and `Send`, so a pool worker carries it to the command thread):
/// read as `None`, its reader would key the wrong cell.
pub(crate) fn data_digest_of<A: core::alloc::Allocator + Copy>(record: &Record<A>) -> Result<Option<ContentId>, DataDigestError> {
    if surface_of(record).is_none() {
        return Ok(None);
    }
    Ok(Some(outline_items(record)?.file()))
}

/// Once a surface is present, its item dependencies must be readable too.
pub(crate) fn outline_items<A: core::alloc::Allocator + Copy>(record: &Record<A>) -> Result<blaze_surface::FileItemsView<'_>, DataDigestError> {
    record.file_items().map_err(DataDigestError::Released)?
        .map_err(|why| DataDigestError::Outline { name: record.name, why })
}

/// Why [`data_digest_of`] could not read a Rust outline record's raw-bytes digest: plain data
/// (a record's name, a length, a format error), so it is `Send`; it becomes [`crate::CliError`]
/// where it is reported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DataDigestError {
    /// The record's payload was already released ([`work::Record::release_handed`]).
    Released(work::PayloadReleased),
    /// The record lists a surface but its payload is not a `FileItems` outline.
    Outline { name: Name, why: bstd::record::FormatError },
}

impl From<DataDigestError> for crate::CliError {
    fn from(error: DataDigestError) -> crate::CliError {
        match error {
            DataDigestError::Released(released) => released.into(),
            DataDigestError::Outline { name, why } => crate::CliError::Input { name, why: work::InputWhy::Outline(why) },
        }
    }
}

const EDITION_DOMAIN: &str = "blaze-cli engine source with edition 1";

/// A text's digest under the edition that parses it. The lint worker verifies the file
/// bytes with this digest. Item tasks apply the same rule to their own source.
pub(crate) fn edition_source(text: ContentId, edition: u8) -> ContentId {
    let mut h = blaze_ids::Hasher::new(EDITION_DOMAIN);
    h.update(&text.0).update(&[edition]);
    h.finish()
}

const OUTLINE_SOURCE_DOMAIN: &str = "blaze-cli engine outline source 3";

/// A slot, its module-form flags, and whether it belongs to an external non-member path package
/// (`external: true` suppresses per-file `Lint` parts in `outline_one_extra`) determine both the
/// physical file that names its signature parts, the directory in which its child modules are
/// resolved, and the exact serialized `FileItems` parts (rule 21: member and external outlines of
/// the same file must never share a CAS key).
pub(crate) fn outline_source(source_with_edition: ContentId, flags: u8, external: bool) -> ContentId {
    let mut h = blaze_ids::Hasher::new(OUTLINE_SOURCE_DOMAIN);
    h.update(&source_with_edition.0).update(&[
        flags & (crate::sweep::MODULE | crate::sweep::AT_MOD_RS | crate::sweep::BOTH | crate::sweep::AT_BL),
        u8::from(external),
    ]);
    h.finish()
}

/// One file the planner outlined, by its `FileItems` name.
pub(crate) struct Outlined<'h> {
    pub(crate) name: Name,
    /// Its path in the checkout, as read (`sweep::real_path`).
    pub(crate) path: SVec<'h, u8>,
    /// The digest used when the lint worker verifies these bytes ([`edition_source`]).
    pub(crate) source: ContentId,
    /// The `Outlines` task source, including the sweep's module-form flags
    /// ([`outline_source`]).
    pub(crate) outline_source: ContentId,
    /// The edition byte its crate's part gave it: the outline and every body parse by it.
    pub(crate) edition: u8,
    /// Its outline, or why it could not be made.
    pub(crate) made: Result<Record<SharedAlloc<'h>>, Why>,
}

impl<'h> Outlined<'h> {
    /// Allocate the physical path directly in the shared record, without a frame copy.
    pub(crate) fn path_in(slot: &str, flags: u8, alloc: SharedAlloc<'h>) -> SVec<'h, u8> {
        let (stem, suffix) = crate::sweep::real_path_parts(slot, flags);
        let mut path = SVec::with_capacity_in(stem.len() + suffix.len(), alloc);
        path.extend_from_slice(stem.as_bytes());
        path.extend_from_slice(suffix.as_bytes());
        path
    }
}

/// What every task reads besides the tables: the planner's outlines, sorted by name.
pub(crate) struct Tasks<'p, 'h> {
    pub(crate) outlined: &'p [Outlined<'h>],
}

impl Tasks<'_, '_> {
    /// Runs `task` into `buffer`, its result's lists in `alloc`; a panic is the task's failure.
    pub(crate) fn work<'a>(&self, cx: &Cx, _view: View<'_, 'a>, task: &Task, buffer: &mut Buffer<'a>, alloc: SharedAlloc<'a>) {
        let ran = work::unwinding(|| match task.planned.phase.stage {
            Stage::Outlines => self.outline_in(task, alloc, cx.frame()),
            // Not planned yet (engine_check.rs `plan`): a task entered in a stage with no runner
            // here is a failure row, named, never skipped.
            // The units, scripts and names stages run on the coordinator (engine_units.rs,
            // engine_scripts.rs, engine_names.rs), never through this runner.
            Stage::Units | Stage::Scripts | Stage::Names | Stage::Heads | Stage::Bodies | Stage::Lints => failed(task, alloc),
        });
        buffer.done.push(match ran {
            Ok(done) => done,
            Err(work::Panicked) => failed(task, alloc),
        });
    }

    /// The `Outlines` task: the planner's outline of the task's file, published. One code for
    /// both drivers: the phase path's [`Tasks::work`] and the `Ready` kind (engine_ready_check.rs).
    pub(crate) fn outline<'a>(&self, task: &Task, alloc: SharedAlloc<'a>) -> Done<'a> {
        self.outline_in(task, alloc, alloc)
    }

    fn outline_in<'a, S: core::alloc::Allocator + Copy>(&self, task: &Task, alloc: SharedAlloc<'a>, scratch: S) -> Done<'a> {
        let Ok(at) = self.outlined.binary_search_by(|one| one.name.cmp(&task.planned.name)) else {
            return failed(task, alloc);
        };
        let Some(outlined) = self.outlined.get(at) else {
            return failed(task, alloc);
        };
        let Ok(record) = &outlined.made else {
            return failed(task, alloc);
        };
        let part_cells = record
            .parts
            .iter()
            .filter(|part| matches!(part.name.kind, blaze_drive::Kind::Signature | blaze_drive::Kind::BodyCheck))
            .count();
        let mut defines = if let Some(surface) = surface_of(record) {
            let Ok(view) = outline_items(record) else { return failed(task, alloc) };
            let member_count = view.items().filter(|entry| member_owner(view, entry).is_some()).count();
            let Some(cap) = view.len().checked_add(member_count)
                .and_then(|count| count.checked_mul(2))
                .and_then(|count| count.checked_add(4))
                .and_then(|count| count.checked_add(part_cells))
            else {
                return failed(task, alloc);
            };
            let mut defines = SVec::with_capacity_in(cap, alloc);
            defines.push((WHOLE, record.out));
            defines.push((SURFACE, surface));
            defines.push((DATA, view.file()));
            let file = crate::signature::SignatureFile::new(&outlined.path);
            if item_cells_in(file, view, &mut defines, member_count, scratch).is_err() {
                return failed(task, alloc);
            }
            defines
        } else {
            let Some(cap) = part_cells.checked_add(2) else { return failed(task, alloc) };
            let mut defines = SVec::with_capacity_in(cap, alloc);
            defines.push((WHOLE, record.out));
            defines
        };
        let mut heads_hasher = blaze_ids::Hasher::new(HEADS_DOMAIN);
        for part in &record.parts {
            if matches!(part.name.kind, blaze_drive::Kind::Signature | blaze_drive::Kind::BodyCheck) {
                let blaze_drive::Locate::Source(digest) = part.locate else {
                    return failed(task, alloc);
                };
                if part.name.kind == blaze_drive::Kind::Signature {
                    heads_hasher.update(&part.name.subject.0).update(&digest.0);
                }
                defines.push((part_cell(part.name), digest));
            }
        }
        defines.push((HEADS, heads_hasher.finish()));
        if defines.len() > 1 {
            defines.sort_unstable_by_key(|(cell, _)| *cell);
        }
        if defines.windows(2).any(|pair| matches!(pair, [a, b] if a.0 == b.0)) {
            return failed(task, alloc);
        }
        let Ok(findings) = u32::try_from(record.findings.len()) else { return failed(task, alloc) };
        Done {
            name: task.planned.name,
            key: task.key,
            out: record.out,
            defines,
            reads: SVec::new_in(alloc),
            findings,
            failed: false,
        }
    }
}

/// A failed result: no cell, one finding (the failure itself), the failure's out. It reads
/// nothing, so it is owed: entered again by every request (a panic, a machine fault, a task with
/// no runner); a refusal that is a function of cells is [`failed_with`]'s (plan row A8).
pub(crate) fn failed<'a>(task: &Task, alloc: SharedAlloc<'a>) -> Done<'a> {
    failed_with(task, SVec::new_in(alloc), alloc)
}

/// A failed result that stands on what its failure saw (plan row A8): `reads`, each cell with
/// the digest the view held when the task refused (an absent cell read as ABSENT). They are
/// sorted by cell id and kept once each here, whatever order the caller gathered them in, so a
/// read list names each cell once (rules 21, 25). The row stands until one of them moves, and is
/// then entered again once (invariant 7); with no read it is [`failed`]'s, owed. No cell, one
/// finding (the failure itself), the failure's out.
pub(crate) fn failed_with<'a>(task: &Task, reads: SVec<'a, (CellId, ContentId)>, alloc: SharedAlloc<'a>) -> Done<'a> {
    let mut reads = reads;
    if reads.len() > 1 {
        reads.sort_unstable_by_key(|(id, _)| *id);
        reads.dedup_by_key(|(id, _)| *id);
    }
    Done {
        name: task.planned.name,
        key: task.key,
        out: work::failed_out(),
        defines: SVec::new_in(alloc),
        reads,
        findings: 1,
        failed: true,
    }
}

#[cfg(test)]
mod item_text_tests {
    use super::{
        ContentId, SVec, definition_cell, edition_source, item_cells, member_entry, outline_source,
        signature_cell,
    };
    use blaze_surface::{Edition, FileItemsView, ItemIndex};

    #[test]
    fn restored_outline_names_the_same_text_as_the_item_record() {
        let heap = blaze_own::testing::heap();
        let file = crate::signature::SignatureFile::new(b"src/order/mod.rs");
        let cells = |body: &str, padding: &str| {
            let text = format!("{padding}struct A; impl A {{ const fn r#width() -> usize {{ {body} }} }} impl From<A> for u8 {{ fn from(_: A) -> u8 {{ 0 }} }}");
            let outline = blaze_zir::file_items::outline(&text, Edition::E2021, heap.alloc());
            let bytes = outline.to_file_items(&text, ContentId::of("test file", text.as_bytes()), heap.alloc()).expect("outline serializes");
            let view = FileItemsView::read(&bytes).expect("outline opens");
            let mut defines = SVec::new_in(heap.shared());
            item_cells(file, view, &mut defines, heap.shared());
            let mut width = None;
            for (i, item) in outline.items().iter().enumerate() {
                let chain = blaze_zir::item_chain(&outline, item, &text);
                assert_eq!(crate::signature::stored_chain(view, ItemIndex(u32::try_from(i).expect("fixture item index fits u32"))), chain, "stored and live item identity at {i}");
                if item.name.is_some_and(|name| item.text(&text, name) == "r#width") {
                    let entry = file.entry_from_chain(chain);
                    let owner = file.entry(&outline, outline.item(item.parent.unwrap()), &text);
                    let member = member_entry(owner, item.kind(), "width");
                    let get = |cell| defines.iter().find(|(id, _)| *id == cell).expect("the file publishes this facet").1;
                    width = Some((entry, get(signature_cell(entry)), get(definition_cell(entry)), get(signature_cell(member)), get(definition_cell(member))));
                }
            }
            width.expect("the raw identifier names the associated const fn")
        };
        let before = cells("3", "");
        assert_eq!(before, cells("3", "// move the declarations\n"));
        let after = cells("4", "");
        assert_eq!((before.0, before.1, before.3), (after.0, after.1, after.3));
        assert_ne!(before.2, after.2, "a call evaluates the edited definition");
        assert_ne!(before.4, after.4, "a call through the member row evaluates that same edit");
    }

    #[test]
    fn outline_source_distinguishes_external_and_member_outlines() {
        let src = edition_source(ContentId::of("outline external test", b"pub fn f() {}"), Edition::E2024.byte());
        for flags in [0u8, crate::sweep::MODULE, crate::sweep::AT_MOD_RS, crate::sweep::BOTH] {
            let member = outline_source(src, flags, false);
            let external = outline_source(src, flags, true);
            assert_ne!(
                member, external,
                "Rule 21: member vs external FileItems outline_source must differ (flags={flags:#x})"
            );
        }
    }
}
