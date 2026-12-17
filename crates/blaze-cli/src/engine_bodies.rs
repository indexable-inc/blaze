//! The `Bodies` stage of `blaze engine-check` (end-state.md D157): every body of
//! the workspace's files type-checked and borrow-checked as ITS OWN engine task, entered once, on
//! the pool, by `check_body_reads` (front2 tables/task.rs) over the read-only view.
//!
//! THE PLAN, from text: one `BodyCheck` task per body part of each file's outline (work.rs
//! `outline_file`: one part per entry with a body of its own, and per entry a macro takes), its
//! name and source the outline's (`body_name`, `body_source`: the item's text), so the task's
//! key is known before any phase runs ([`plan`]).
//!
//! THE PHASE, on the coordinator first (a constant per member crate, never a step per body):
//! the crate list (the `UnitGraph` record), its trees, and for each member crate its check scope
//! (blaze-world check_scope.rs: the one rule of which crates a body sees), each scope crate's
//! names and items records read from the store as the Names stage put them, and the member's
//! files (its items record's file rows) matched to the planner's outlines. Each body of an owed
//! file is then matched to its item key through that file's listing (front2 project_records.rs
//! `list_files_with`, `index_by_chain`): the item key is what `check_body` finds a body by. What
//! the rest of a member's listing was for (the bodies a macro wrote, of blocks, and the note of
//! those no entry covers) is the member's listing row (engine_member_rows.rs), read by key; a
//! member none of whose files is owed is not opened.
//!
//! THE RUNS: entered bodies are scheduled as LPT (largest-first) work-stealing items across long-
//! lived pool workers; each worker keeps its current member's stretch frame (`BODIES_FRAME`) and
//! `Records` alive across consecutive stolen items of the same member group (`Records` opens lazily
//! through `RefCell`s: never shared between threads, view.rs), resetting its per-body scratch frame
//! (`BODY_SCRATCH`, trimmed to `SCRATCH_KEEP`) between bodies. The stretch memoizes the IDs of
//! distinct questions over those tables. A panic fails its body alone (rule 20). Results are
//! reassembled in exact original order before merging (rule 25).
//!
//! WHAT A BODY READS, as the engine keys its readers: the view records names, lang, head and
//! impl-bucket cells. A crate's `ImplBucket` cell is read as read: the Heads stage defines it
//! (engine_heads.rs), or states its absence (no impl of the crate in that bucket). Until the
//! Names stage defines cells finer than its record's one whole cell (E4's wiring), the other
//! reads are WIDENED to a cell some phase defines ([`widen`]): a `CrateScope` cell to that
//! record's whole cell, the whole graph's bucket fact (made from the names records) to every
//! scope crate's. A `Signature` read of a member's head is the cell of the head task of the
//! entry that covers it (engine_heads.rs `Owners::place`; the body still makes the heads it
//! needs in its own store, task.rs), so a signature edit enters exactly the bodies whose head
//! read moved; a dependency's head, or one a macro wrote, is its crate's names record whole.
//! Settled names and impl tables share the graph's cell (engine_scope_reads.rs). Raw read
//! keys stay in the recorder until distinct, and only final row IDs need the engine's digests.

use bstd::safety::IntNarrowExt;
use crate::metric;
use bstd::int::Int;
use core::convert::Infallible;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_drive::cells::Cell;
use blaze_drive::key::ABSENT;
use blaze_drive::{Input, Key, Kind, Locate, Name};
use blaze_core::SharedSet;
use blaze_engine::{Buffer, CellDigests, CellId, Done, Phase, Planned, SVec, Stage, Stands, Task, View};
use blaze_id::ItemKey;
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::front2::buckets::{ImplShelf, ImplShelfOpts, TableSet};
use blaze_ladder::front2::heads::NeedsMet;
use blaze_ladder::front2::project_records::{BodySource, index_outlined_by_chain, index_view_by_chain};
use blaze_ladder::front2::source::NamesSource;
use blaze_ladder::front2::tables::cost::{Cost, Gauge};
use blaze_ladder::front2::heads::Want;
use blaze_ladder::front2::tables::head::{CellFailure, ConstValues, FreezeError, FreezeFailure, NotTheirs, SeededHeads, SeededHeadsOpts, cell_id as head_cell_id};
use blaze_ladder::front2::tables::recorder::{BodyReadScratch, CoarseRead, PlacedCell, Recorder, RecorderOpts, SharedBindingKeys, TableRead};
use blaze_ladder::front2::tables::seeds::{HeadSeed, SeedError};
use blaze_ladder::front2::tables::task::{BodyFrame, ReadIds, ReadKeyer, Said as Line, SaidWhat, StretchStore, StretchStoreOpts, TaskError, WorkBytes, check_body_item};
use blaze_ladder::front2::tables::view::{Tables, TablesOpts};
use blaze_ladder::Covariant;
use blaze_own::{SharedAlloc, Vec};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::Scratch;
use blaze_scope::crate_env::EnvLent;
use blaze_scope::expansion_records::StretchBump;
use blaze_scope::items_record::ItemsRecord;
use blaze_world::crate_list::CrateGraph;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::Frame;
use bstd::sync::CachePadded;
use bstd::task::Class;
use std::alloc::Global;

use crate::CliError;
use crate::body_types::Kept;
pub(crate) use crate::engine_body_plan::{outline_for, reported_path};
use crate::engine_body_plan::{BodyClaim, BodyIs, Decision, FileClaim, FileIs, NO_CLAIM, NO_UNIT, Reach, TaskRow};
use blaze_drive::view::{Production, ViewKey, ViewPlan, at_view};
use crate::engine_check::EngineCheckError;
use crate::engine_head_consts::PreparedStretch;
use crate::engine_head_notes::{Cause, RootKind, Step, leak, root_cause};
use crate::engine_memory::InStretch;
use crate::engine_members_record::{EveryMember, SetupInputs, StandingMembers};
use crate::engine_names::NamesInputs;
use crate::engine_records::EngineRecords;
use crate::engine_scope_reads::ReadGrains;
use crate::engine_tasks::{Outlined, WHOLE};
use crate::fetch::FetchEnv;
use crate::front_load::with_scratch_bump;
use crate::run_names::Crate;
use crate::store::StoreSnapshot;
use crate::work;

/// Why engine_bodies.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A failed standing probe leaves the scope to the path that reports its refusal.
    ScopeStandingProbe,
    /// A speculative lang pre-open caches the refusal for the requesting reader.
    LangPreopen,
    /// The error's words are written into the refusal said or returned for it.
    SaidInRefusal,
    /// The snapshot's error whose words a member group's shared front state holds.
    GroupFrontWords,
    /// A live names record can precede its optional sidecars in the worker snapshot.
    PendingSidecar,
    /// Cost prediction never decides whether the body can be checked.
    CostProbe,
    /// A damaged members record cannot provide prefetch seeds; groups counts it and visits all members.
    MembersSeed,
    /// A refused member cannot use its damaged listing row.
    RefusedListing,
    /// The optional group index reads every linked crate before the checker asks for one.
    AnyFilterProbe,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ScopeStandingProbe => "scope-standing-probe: a failed scope probe prevents standing; scope construction reports the refusal",
            Ignore::LangPreopen => "lang-preopen: the first reader that needs this crate sees its cached refusal",
            Ignore::SaidInRefusal => "said-in-refusal: the scope's cause is written into the member's refusal, a notes record of words by design (`refuse_all`: each body's stored refusal text); the member is refused, never checked as if it had read",
            Ignore::GroupFrontWords => "group-front-words: a member group's front state is made once and shared by each of its bodies, which surface it (`GroupFrontState::Error`, words by design); the snapshot's refusal is in them and no body is checked without the front",
            Ignore::PendingSidecar => "pending-sidecar: the optional sidecar is absent from this snapshot, so parse the body from source",
            Ignore::CostProbe => "cost-probe: only the scheduling estimate is unavailable, the checker reads and reports the row itself",
            Ignore::MembersSeed => "members-seed: groups counts the cached refusal and revisits every member",
            Ignore::RefusedListing => "refused-listing: the row is counted as damaged, its member is already refused",
            Ignore::AnyFilterProbe => "any-filter-probe: TableSet::ensure_any_cache reads the records and propagates errors when a body needs the index",
        }
    }
}

/// Where the rule that refuses a body on this path is.
const RULE: &str = "engine_bodies.rs";

/// Threshold in predicted bytes above which a body is always scheduled as its own single-body
/// work item in the dynamic LPT work-stealing queue (so no two medium/heavy bodies can ever
/// serialize on one core).
const SINGLE_BODY_BYTES: u64 = 1024;

/// Maximum number of consecutive tiny bodies (`< SINGLE_BODY_BYTES`) of the same member group
/// grouped into one tiny work-stealing batch, and the predicted byte cap on such a batch.
const TINY_BATCH_MAX: usize = 4;
const TINY_BATCH_BYTES: u64 = 1024;

/// The most predicted cost one macro-expansion slice checks, in bytes of its bodies' text (D167
/// (a): work at item grain, sized by predicted cost and capped, never grouped by origin). An entry
/// of multiple macro-written bodies predicted past this (e.g. one `storable_nested_arrays!()`
/// call: 704 bodies) is cut into slices of at most this, each its own work-stealing item joined
/// back into the entry's one result after the phase ([`join_slices`]); a body predicted past it
/// alone is a slice alone. Sized to 4 KiB so dense macro expansions scale across 18–128 cores
/// without creating a tail straggler.
const SLICE_BYTES: u64 = 4 << 10;

/// A body's least predicted cost: what checking any body costs beside its text (its stretch's
/// questions, its row), so a slice of many tiny bodies is still cut.
const MIN_BODY_BYTES: u32 = 256;

/// A body's predicted cost (D167 (a)): its text's length in bytes, from its crate's items record
/// alone (no text read): an item a macro wrote by its row's span, an item of `file` by its
/// outline entry's range, a member (an impl's or trait's that a macro wrote) by its member row's
/// span ([`member_lens`], made once a member crate when first asked). Never less than
/// [`MIN_BODY_BYTES`]; a body no row places costs that least.
fn text_bytes(
    items: &ItemsRecord<'_>,
    members: &mut Option<Scratch<'static, (ItemKey, u32)>>,
    item_len: impl Fn(blaze_surface::ItemIndex) -> u32,
    file: u32,
    key: ItemKey,
    g: blaze_own::Alloc<'static>,
) -> u32 {
    use blaze_scope::resolve::At;
    let len = match items.identity(key) {
        Ok(Some(id)) => match id.at {
            Some(At::File(at)) if at == file => item_len(id.outline),
            Some(At::Expansion(_) | At::File(_)) => match items.item(key) {
                Ok(row) => row.and_then(|row| row.text).map_or(0, |span| span.len),
                Err(why) => {
                    bstd::error::ignored(why, Ignore::CostProbe);
                    0
                }
            },
            None => 0,
        },
        Err(why) => {
            bstd::error::ignored(why, Ignore::CostProbe);
            0
        }
        Ok(None) => {
            let lens = members.get_or_insert_with(|| member_lens(items, g));
            lens.binary_search_by_key(&key, |member| member.0).map_or(0, |at| lens[at].1)
        }
    };
    len.max(MIN_BODY_BYTES)
}

/// Bodies `from..to` of an entry predicted, summed ([`text_bytes`]); a body with no cost listed
/// (none should be: `groups` makes one a key) is predicted at the least.
fn predicted(costs: &[u32], from: usize, to: usize) -> u64 {
    (from..to).map(|at| u64::from(costs.get(at).copied().unwrap_or(MIN_BODY_BYTES))).sum()
}

/// Each member of an impl or trait a macro wrote, by key, with its text's length (its member
/// row's span), sorted by key: rows alone, no text read. A row that does not read is left out
/// (its body then costs [`MIN_BODY_BYTES`]; its check reads the row again and says why).
fn member_lens(items: &ItemsRecord<'_>, g: blaze_own::Alloc<'static>) -> Scratch<'static, (ItemKey, u32)> {
    use blaze_scope::resolve::At;
    let mut lens = with alloc = g { Scratch::new() };
    for i in 0..items.items() {
        let Ok(Some(id)) = items.identity_at(i) else { continue };
        if !matches!(id.kind, blaze_surface::ItemKind::Impl | blaze_surface::ItemKind::Trait) || !matches!(id.at, Some(At::Expansion(_))) {
            continue;
        }
        let Ok(Some(members)) = items.members(id.key) else { continue };
        for member in members.iter().flatten() {
            with alloc = g { lens.push((member.key, member.text.map_or(0, |span| span.len))); }
        }
    }
    lens.sort_unstable_by_key(|member| member.0);
    lens
}

/// A run's frame: its records' decoded parts and its bodies' lowerings (reserved, not touched).
const BODIES_FRAME: usize = 1 << 30;

/// Committed cap kept in a worker's reusable stretch frame between stretches after reset/trim:
/// avoids per-stretch `mmap`/`munmap` (`mmap_lock`) churn while returning peak pages above this
/// cap to the kernel.
const STRETCH_KEEP: usize = 16 << 20;

/// Virtual reservation for a member-setup worker's reusable frame during parallel `groups`
/// execution (reset and trimmed back to [`STRETCH_KEEP`] between members; rule 18).
const SETUP_MEMBER_FRAME: usize = 256 << 20;

/// Direct single-pass listing of a member crate's owed files' file-entry bodies from `items`,
/// sorted by `(file, body)`: identical to filtering `list_files_with(records,
/// Listing::FnsAndInitializers, owed_files, alloc)` to `entry.is_some()` and sorting by file,
/// without redundant `place_of` binary searches or a second copy/sort (`owed_files` must be
/// sorted ascending).
fn list_owed_files<'n, 'a>(
    records: &'n blaze_ladder::front2::source::Records<'n>,
    items: &ItemsRecord<'_>,
    owed_files: &[u32],
) -> Covariant<'a, CapVec<blaze_ladder::front2::project_records::Listed<'n>>> using alloc: blaze_own::Alloc<'a> {
    use blaze_ladder::front2::keys::MemberKind;
    use blaze_ladder::front2::project::{BodyAt, BodyRef};
    use blaze_ladder::front2::project_records::Listed;
    use blaze_scope::resolve::At;
    use blaze_surface::ItemKind;

    let mut cur_file: Option<(u32, Option<&'n str>)> = None;
    let mut start_in = |file: u32, text: &str| -> Option<u32> {
        let base = match cur_file {
            Some((f, base)) if f == file => base,
            Some(_) | None => {
                let base = BodySource::own_file(records, file);
                cur_file = Some((file, base));
                base
            }
        }?;
        let base_start = base.as_ptr().addr();
        let base_end = base_start.checked_add(base.len())?;
        let text_start = text.as_ptr().addr();
        let text_end = text_start.checked_add(text.len())?;
        if text_start >= base_start && text_end <= base_end {
            u32::try_from(text_start - base_start).ok()
        } else {
            None
        }
    };

    let mut out = Covariant::new(CapVec::new(), alloc);
    let mut members = Scratch::new();
    let mut prev_file: Option<u32> = None;
    for &wanted_file in owed_files.iter() {
        if prev_file == Some(wanted_file) {
            continue;
        }
        prev_file = Some(wanted_file);
        let Ok(indices) = items.file_item_indices(wanted_file) else { continue };
        for idx in indices {
            let Ok(Some(id)) = items.identity_at(idx) else { continue };
            let Some(At::File(file)) = id.at else { continue };
            if file != wanted_file {
                continue;
            }
            let key = id.key;
            match id.kind {
                ItemKind::Function | ItemKind::Const | ItemKind::Static => {
                    let value = matches!(id.kind, ItemKind::Const | ItemKind::Static);
                    let Some(it) = NamesSource::text_of(records, key) else { continue };
                    if !value && it.text.trim_end().ends_with(';') {
                        continue;
                    }
                    let Some(start) = start_in(file, it.text) else { continue };
                    out.push(Listed { body: BodyRef::Free(key), at: Some(BodyAt { file, start }), entry: Some((file, it.item)) });
                }
                ItemKind::Impl | ItemKind::Trait => {
                    let is_trait = id.kind == ItemKind::Trait;
                    NamesSource::each_member(records, key, &mut |m| {
                        with alloc = alloc { members.push(m.key); }
                        if m.written_by.is_some() {
                            return;
                        }
                        let Some(name) = m.name else { return };
                        let kind = if m.kind == ItemKind::Function {
                            MemberKind::Fn
                        } else if m.kind == ItemKind::Const {
                            MemberKind::Const
                        } else {
                            return;
                        };
                        if is_trait && kind == MemberKind::Fn && m.text.trim_end().ends_with(';') {
                            return;
                        }
                        let Some(start) = start_in(file, m.text) else { return };
                        with alloc = alloc {
                            out.push(Listed {
                                body: BodyRef::Member { container: key, is_trait, kind, name },
                                at: Some(BodyAt { file, start }),
                                entry: Some((file, m.item)),
                            });
                        }
                    });
                }
                ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::TypeAlias
                | ItemKind::Module | ItemKind::MacroRules | ItemKind::Use | ItemKind::ExternCrate
                | ItemKind::Variant | ItemKind::Field | ItemKind::Macro2 | ItemKind::TraitAlias
                | ItemKind::ExternBlock | ItemKind::MacroCall | ItemKind::Error | ItemKind::Unhandled => {}
            }
        }
    }
    members.sort_unstable();
    let mut kept = 0;
    for i in 0..out.len() {
        if !matches!(out[i].body, BodyRef::Free(k) if members.binary_search(&k).is_ok()) {
            if i != kept {
                out.copy_within(i..i + 1, kept);
            }
            kept += 1;
        }
    }
    out.truncate(kept);
    out.sort_unstable_by(|a, b| a.entry.map(|(f, _)| f).cmp(&b.entry.map(|(f, _)| f)).then_with(|| a.body.cmp(&b.body)));
    out
}

/// The domain of the out of a body no crate of the graph holds.
const OWNERLESS_DOMAIN: &str = "blaze-cli engine bodies ownerless 1";

/// The domain of the verdict of an entry whose expansion wrote several bodies (or none).
const ENTRY_DOMAIN: &str = "blaze-cli engine bodies expansion entry 1";

/// The domain of the CAS key for a member group's persisted `BSF1` [`StretchFront`] record.
const STRETCH_FRONT_KEY_DOMAIN: &str = "blaze-cli engine stretch front 1";

/// Domain folding [`crate::names::UnsafePolicy`] into a `BodyCheck` task's source key (Rule 21).
const BODY_UNSAFE_POLICY_DOMAIN: &str = "blaze-cli engine bodies unsafe policy 1";

/// Rule 21: folds [`crate::names::UnsafePolicy`] into a `BodyCheck` task's source digest so
/// toggling `--allow-unsafe` never reuses a cached body verdict from the opposite policy, while
/// leaving [`crate::names::UnsafePolicy::Allow`] completely unchanged.
#[inline]
pub(crate) fn source_with_unsafe_policy(source: ContentId, policy: crate::names::UnsafePolicy) -> ContentId {
    if policy.forbids_non_blessed() {
        let mut h = Hasher::new(BODY_UNSAFE_POLICY_DOMAIN);
        h.update(&source.0).update(&[policy.tag()]);
        h.finish()
    } else {
        source
    }
}

/// Scans `text` via `blaze_lex` for Stage-2 disallowed constructs in non-blessed crates under
/// [`crate::names::UnsafePolicy::ForbidNonBlessed`]: `unsafe {`, `unsafe fn`, `unsafe impl`,
/// `unsafe trait`, and `asm!` / `global_asm!` / `naked_asm!`.
fn scan_stage2_unsafe_tokens(text: &str) -> Option<(usize, usize, &'static str)> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    let mut offset = 0usize;
    let mut prev: Option<(TokenKind, usize, usize, &str)> = None;

    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = bstd::int::idx(token.len);
        let start = offset;
        let end = offset.saturating_add(len);
        let slice = text.get(start..end).unwrap_or("");
        offset = end;

        if matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } | TokenKind::Frontmatter { .. }) {
            continue;
        }
        if token.kind == TokenKind::Eof { break; }
        if let Some((TokenKind::Ident, p_start, _, "unsafe")) = prev {
            if token.kind == TokenKind::OpenBrace {
                return Some((p_start, end, "`unsafe` block"));
            }
            if token.kind == TokenKind::Ident {
                if slice == "fn" {
                    return Some((p_start, end, "`unsafe fn`"));
                } else if slice == "impl" {
                    return Some((p_start, end, "`unsafe impl`"));
                } else if slice == "trait" {
                    return Some((p_start, end, "`unsafe trait`"));
                }
            }
        }

        if token.kind == TokenKind::Bang {
            if let Some((TokenKind::Ident, p_start, _, name)) = prev {
                if matches!(name, "asm" | "global_asm" | "naked_asm") {
                    return Some((p_start, end, "inline assembly (`asm!`)"));
                }
            }
        }

        prev = Some((token.kind, start, end, slice));
    }
    None
}

// The most bodies a macro wrote that no entry covers named by label in the request's note
// (the rest counted in it): a cap on the note, never on what is counted (rule 18). Its one
// home is the member row's form, which keeps a member's first ones (engine_member_rows.rs).
use crate::engine_member_rows::MOST_UNCOVERED_NAMED;

/// The lines block of the note of bodies a macro wrote that no entry covers: no task's (its
/// domain is no task name's), stable across requests.
pub(crate) const UNCOVERED_NOTE: &[u8] = b"{bodies a macro wrote that no entry covers}";

/// The label of the root's `fn main` that D104's launcher replaced (body_types/covered.rs
/// `Root::label`): its findings are at the entry's start, said so (`WRITTEN_UNPLACED`).
const REPLACED_MAIN: &str = "{the expansion that took `main`}";

/// The largest refusal classes shown in the profile. The rest are counted on one line so a
/// profile remains bounded even when every body has a distinct diagnostic.
const REFUSED_CAUSES_SHOWN: usize = 16;


/// THE PLAN OF A FILE'S BODIES (D191): one `BodyCheck` task a body part of each outlined file AT
/// EACH MEMBER UNIT WHOSE MODULE TREE REACHES THE FILE (engine_body_plan.rs [`Reach`]), sorted by
/// name, one a name. The first unit in rank keeps the part's plain name (the BASE row: a body
/// one unit reaches is named as it always was); each other unit's row is the name at its view
/// under `P` (blaze-drive view.rs `at_view`, the one spelling; run and test ask exactly that
/// name for the unit, run_ids.rs `views_of`). Every row has the body's text as its source, so an
/// edit of a body N units reach enters N rows and of a body one unit reaches, one. A file no
/// unit reaches, or `reach` none (no crate list), plans the base row alone.
///
/// CFG-AWARE HOLDERS (D191; engine_plan_cfg.rs): a unit whose `test` cuts a body's entry (its
/// `#[cfg]`s and its enclosing entries' and file's, `No` under every completion of the atoms
/// plan time does not know) has no row of it: a `#[cfg(test)]` body is the test build's alone,
/// at its plain name when the test build is its first holder; a body a unit reaching its file
/// cuts everywhere has no row at all. What plan time cannot decide keeps every reacher's row.
pub(crate) fn plan_views<'h, P: ViewPlan>(outlined: &[Outlined<'_>], skipped: &[Name], external: &[Name], reach: Option<&Reach>, alloc: SharedAlloc<'h>) -> Result<SVec<'h, Planned>, EngineCheckError> {
    let mut planned: SVec<'h, Planned> = SVec::new_in(alloc);
    // The holders' views of the body at hand, in rank: what `P` is asked over.
    let mut views = with alloc = alloc.local() { Scratch::new() };
    for one in outlined.iter() {
        // Outlines are retained for the module closure and its note, but a file exclusive to a
        // skipped target or an external checkout path package has no Bodies task.
        if skipped.binary_search(&one.name).is_ok() || external.binary_search(&one.name).is_ok() {
            continue;
        }
        let Ok(record) = &one.made else { continue };
        // Its bodies' cuts are read only where a unit reaches it (no crate list: none).
        let reached = reach.map_or(false, |reach| !reach.ranks(one.name).is_empty());
        let cuts = match reached {
            true => crate::engine_plan_cfg::file_cuts(one, alloc.local())?,
            false => None,
        };
        for part in record.parts.iter() {
            if let (Kind::BodyCheck, Locate::Source(source)) = (part.name.kind, part.locate) {
                let cut = crate::engine_plan_cfg::part_cut(cuts.as_ref(), part);
                match reach {
                    Some(reach) => with alloc = alloc.local() { reach.views_into(one.name, cut, &mut views); },
                    None => views.clear(),
                }
                let source = crate::engine_tasks::edition_source(source, one.edition);
                // Fold any enclosing/file/own `#[cfg]` / `#[cfg_attr]` attributes into the row's
                // key so editing an enclosing `#[cfg]` enters the row directly without needing
                // `Decision::Absent` to read `Section::Items` (rule 21).
                let source = match crate::engine_plan_cfg::part_cfg(cuts.as_ref(), part) {
                    Some(cfg) => crate::engine_body_plan::source_with_cfg(source, cfg),
                    None => source,
                };
                // Each row's key covers ONLY its own unit's view (rule 21: distinguishes two units
                // taking the base slot under different scopes) without folding sibling units, so
                // narrowing from whole-workspace to scoped checks preserves every standing unit's
                // body key; standing findings refresh their `VIEW` header from today's reach.
                if !reached {
                    planned.push(Planned { name: part.name, phase: Phase::new(Stage::Bodies, 0), source, file: one.name });
                }
                for (at, &view) in views.iter().enumerate() {
                    let row_source = crate::engine_body_plan::source_at_views(source, &[view]);
                    planned.push(Planned { name: at_view(part.name, P::view_of(&views, at)), phase: Phase::new(Stage::Bodies, 0), source: row_source, file: one.name });
                }
            }
        }
    }
    planned.sort_unstable_by_key(|one| one.name);
    planned.dedup_by_key(|one| one.name);
    Ok(planned)
}

/// Why a body gave no verdict: each named, printed as a note (rule 3: never a quiet pass).
#[derive(Debug)]
pub(crate) enum Said<E> {
    /// `check_body` refused the task (a fault of the plan or the view, task.rs `TaskError`).
    Task(E),
    /// The body's check panicked: this body alone failed (rule 20).
    Panicked,
    /// A frame refused an allocation for this body. Capture its use before unwinding drops
    /// the body's lists. The operation and read count identify the work that exhausted it.
    FrameUsedUp { used: u64, reserve: u64, what: &'static str, offers: u64, kept: u64, kinds: TopKept, stands: Stands },
    /// This stage could not give the body a check, and why.
    Refused(&'static str),
    /// The plan refused the body before any check (engine_body_plan.rs `Decision::Refused`):
    /// the words of its file's, its member's or its unit's records (its scope cut at a crate
    /// with no names record, its items record not open, ..), the same words for every body
    /// they refuse. A cause many bodies share, so the printer groups the bodies by it, one
    /// line a cause key, as a refused call's (blaze_report::query `groups`); `--each` prints
    /// each. Otherwise a [`Said::Refused`] in every respect.
    RefusedAtPlan(&'static str),
    /// The checker gave a verdict that refused the body or left a gap in it (task.rs `Done`
    /// with `failed`): the body was not checked whole. Its verdict's words why (task.rs
    /// `BodyOut::said`'s `NotChecked` and `BorrowsNotChecked` lines, said.rs's words), each
    /// line "<cause>: <words>", joined by "; " ("" when the verdict said none), are `why`.
    /// `calls` are the failures of the refused macro calls the body is not checked under
    /// (front2 path_miss_shown.rs `refused_call`), each once, in the order the body met them, in
    /// the request's heap; empty (no allocation) for a body under none. The calls are what many
    /// bodies share (one refused `make!` leaves every reader of its names unchecked), so the
    /// default view groups them by call (blaze_report::query `groups`, a `Cause::RefusedCall`
    /// each) and `why` is the body's own `Cause::NotWhole`. Both "" and empty: the verdict
    /// failed and said no cause (`Cause::Silent`).
    Unchecked { why: &'static str, calls: &'static [&'static str] },
    /// Types checked whole; the move and borrow check refused: its verdict's words why, as
    /// [`Said::Unchecked`]'s (a `Cause::BorrowsRefused` noted finding, never a failure).
    BorrowsUnchecked(&'static str),
}

/// Allocated in the request frame only when the body has a note. A task error has already
/// been rendered here, so none of its owned data needs a destructor in the frame.
struct BodyNote<'f> {
    said: Said<&'f str>,
    head_failed: Option<crate::engine_seeds::FirstFailure>,
}

impl<E> Said<E> {
    fn map_task<T>(self, map: impl FnOnce(E) -> T) -> Said<T> {
        match self {
            Said::Task(error) => Said::Task(map(error)),
            Said::Panicked => Said::Panicked,
            Said::FrameUsedUp { used, reserve, what, offers, kept, kinds, stands } => Said::FrameUsedUp { used, reserve, what, offers, kept, kinds, stands },
            Said::Refused(why) => Said::Refused(why),
            Said::RefusedAtPlan(why) => Said::RefusedAtPlan(why),
            Said::Unchecked { why, calls } => Said::Unchecked { why, calls },
            Said::BorrowsUnchecked(why) => Said::BorrowsUnchecked(why),
        }
    }
}

impl<'w> Said<&'w str> {
    /// The typed causes this says (D164: a body's note is a finding of each, its rule the
    /// cause's, its words the table's): one for every variant but [`Said::Unchecked`], which
    /// says its own causes `why` when there are any, then one a refused call it is under (a
    /// body whose name a refused call may have made is not checked under it, never an error of
    /// its own, never left out in silence), and [`Cause::Silent`] when it says neither.
    ///
    /// [`Cause::Silent`]: blaze_report::finding::Cause::Silent
    pub(crate) fn causes(&self, each: &mut dyn FnMut(blaze_report::finding::Cause<'w>)) {
        use blaze_report::finding::Cause;
        match *self {
            Said::Task(error) => each(Cause::Task { error }),
            Said::Panicked => each(Cause::Panicked),
            Said::FrameUsedUp { reserve, stands: Stands::OwedNextRequest, .. } => each(Cause::StretchFilled { reserve }),
            Said::FrameUsedUp { reserve, what, .. } => each(Cause::FrameUsedUp { what, reserve }),
            Said::Refused(why) => each(Cause::Refused { why }),
            Said::RefusedAtPlan(why) => each(Cause::PlanRefused { why }),
            Said::Unchecked { why: "", calls: [] } => each(Cause::Silent),
            Said::Unchecked { why, calls } => {
                if !why.is_empty() {
                    each(Cause::NotWhole { why });
                }
                for &call in calls {
                    each(Cause::RefusedCall { call });
                }
            }
            Said::BorrowsUnchecked(why) => each(Cause::BorrowsRefused { why }),
        }
    }
}

/// One body as the phase took it: what the printer and the profile read.
pub(crate) struct Ran<'f> {
    pub(crate) name: Name,
    /// Its item's name as written ("" when it was not found).
    pub(crate) label: &'f str,
    /// Its check's time on its worker, ns (0 when it was not checked).
    pub(crate) ns: u64,
    /// How many bytes its check grew its stretch's frame by (0 when it was not checked): what
    /// the profile's largest-frame line reads.
    pub(crate) bytes: u64,
    /// The chain and syntax edition belong to the checking member's outline.
    /// The same file name can also serve members of other editions.
    origin: Option<(u64, blaze_surface::Edition)>,
    note: Option<&'f BodyNote<'f>>,
    /// Offset and length in the stage's findings, stable across row sorts and phases.
    found: FindingRange,
    /// Found-file reconciliation can change the outline order before printing.
    pub(crate) file: Name,
    /// Where its check stood in its stretch (engine_memory.rs `BodyFrames`).
    pub(crate) stretch: InStretch,
}

impl<'f> Ran<'f> {
    fn without_check(name: Name, label: &'f str, file: Name) -> Self {
        Self { name, label, ns: 0, bytes: 0, origin: None, note: None, found: FindingRange::default(), file, stretch: InStretch::No }
    }

    fn said(&self) -> Option<&Said<&'f str>> {
        self.note.map(|note| &note.said)
    }

    fn not_checked(&self) -> bool {
        matches!(self.said(), Some(Said::Refused(_) | Said::RefusedAtPlan(_) | Said::Unchecked { .. } | Said::Panicked | Said::FrameUsedUp { .. }))
    }
}

#[derive(Default)]
struct FindingRange {
    start: u32,
    len: u32,
}

/// A body found in its crate's records: its name and its item's name as written.
struct Took<'f> {
    name: Name,
    label: &'f str,
    /// Its member crate (an index of [`Group`]s) and the item keys it checks (its own body's,
    /// or each body an expansion at its entry wrote), or why it has none.
    item: Result<(u32, &'f [ItemKey]), &'static str>,
    /// Its entry's place: the entry's chain (work.rs `item_chain`) and, for an entry whose
    /// bodies a macro wrote, each one's label beside its key ([`Place`]).
    place: Place<'f>,
    /// The unit whose records found it (an index of `Found::holders`' units).
    unit: u32,
    /// Each body's predicted cost, one a key of `item` in its order ([`text_bytes`]).
    costs: &'f [u32],
    /// Each body's checker key as a program calls it, one a key of `item` in its order
    /// ([`asked_keys`]): what the task's run facts list as its covers. Empty when `item` is a
    /// refusal.
    asked: &'f [blaze_typeck::ItemKey],
}

/// The checker key each of `keys` is called by in a program (front2 keys.rs `asked_key`: a fn
/// of an impl or a trait is filed by its container's head under its MEMBER key, made from the
/// container's checker key, its kind and its name; any other item under its library key's first
/// 16 bytes), over `records`, the names records the keys were found in. A body's run facts list
/// these as its covers (engine_body_facts.rs), and run and test ask a called fn's row by the
/// key the program calls it by (run_ids.rs `RunIds::runnable`): before, the covers were every
/// key's first 16 bytes, so no method of the workspace was ever found (`<impl S>::name`: "the
/// body ids hold nothing for" it, base row and view row alike).
fn asked_keys<'n>(records: &'n blaze_ladder::front2::source::Records<'n>, keys: &[ItemKey], into: &mut CapVec<blaze_typeck::ItemKey>) using alloc: blaze_own::Alloc<'_> {
    into.extend_from_iter(keys.iter().map(|key| blaze_ladder::front2::keys::asked_key(records, *key)));
}

/// A facts record has one typed slot. `decode_body_source` bypasses that
/// slot for INNER keys, so only these can share a root's verdict safely.
fn typed_owner(asked: &[blaze_typeck::ItemKey], locals: &[ItemKey]) -> Option<blaze_typeck::ItemKey> {
    use blaze_ladder::front2::program::lazy::typed::is_local;
    let (&item, aliases) = asked.split_first()?;
    (!is_local(item) && aliases.iter().copied().all(is_local)
        && locals.iter().all(|key| is_local(blaze_ladder::front2::keys::checker_of(*key))))
        .then_some(item)
}

/// Where a body task's findings are printed: in the entry's item, found by its chain in its
/// file's outline as it is when printed (engine_lines.rs, a placed finding; rule 71).
#[derive(Clone, Copy)]
struct Place<'f> {
    chain: u64,
    /// The entry's file, as its crate's records number it (front2 `Records::file_now`), and the
    /// entry's range in that text: where a stretch reads the item's text to say its findings'
    /// ranges as token places ([`found_of`]).
    file: u32,
    item: blaze_surface::Range,
    /// One a body the task checks, in the order of its keys: `None` for the entry's own body
    /// (its findings' ranges are from the item's start); else a body whose text's place in the
    /// file is not known, by its label, so each finding is at the item's start, said so: a body
    /// an expansion at the entry wrote (body_types/covered.rs `written_label`,
    /// `WRITTEN_UNPLACED`), or a body of a block's module (covered.rs `in_blocks`,
    /// `BLOCK_UNPLACED`). Shorter than the keys: the rest are `None`.
    written: &'f [Option<Unplaced<'f>>],
}

/// A body of a task whose text's place in its file is not known: its label and the words that
/// say so (body_types/covered.rs `WRITTEN_UNPLACED` or `BLOCK_UNPLACED`).
#[derive(Clone, Copy)]
struct Unplaced<'f> {
    label: &'f str,
    words: &'static str,
}

/// A body of a block's module as a reader names it: the entry whose task checks it, then its
/// own name, `{a block of `_`}::serialize` (a member's: its own name in its impl).
struct BlockLabel<'r> {
    entry: &'r str,
    /// The body's name as its member row keeps it (engine_member_rows.rs `Block::name`).
    name: &'r str,
}

impl BlockLabel<'_> {
    fn append(self, text: &mut blaze_own::String<SharedAlloc<'static>>) {
        text.push_str("{a block of `");
        text.push_str(self.entry);
        text.push_str("`}::");
        text.push_str(self.name);
    }
}

/// One finding of a body task, as `check` files it (body_types.rs, where a body's findings are
/// filed): its rule, where it is in its item ([`FoundAt`]), and its message's pieces joined.
#[derive(Clone, Copy)]
struct BodyFinding<'f> {
    rule: u16,
    at: FoundAt,
    message: &'f [u8],
}

/// Still private to the body. Its findings borrow its scratch until the run appends them.
struct BodyResult<'a, 'b, 's> {
    done: Done<'a>,
    note: Option<(Said<blaze_own::Box<TaskError, SharedAlloc<'b>>>, Option<crate::engine_seeds::FirstFailure>)>,
    found: Vec<BodyFinding<'s>, &'s Frame>,
    /// The fns declared in the entry's bodies that its check reached (front2 tables/task.rs
    /// `BodyReads::locals`): in its scratch until the run appends them to [`RunOut::locals`].
    locals: Vec<ItemKey, &'s Frame>,
    /// Each clean body's typed record (blaze-typeck checked_record.rs; front2 tables/task.rs
    /// `BodyReads::typed`), copied out of the checker's work
    /// into the body's scratch. A single unambiguous owner may persist its record.
    typed: Vec<&'s [u8], &'s Frame>,
    /// Pillar #4 per-body `ModBloom` filters accumulated from `Recorder::mod_blooms()` for
    /// `InterfaceCell::ModNames` and `InterfaceCell::ModExports` cells, sorted and unioned.
    mod_blooms: Vec<(CellId, blaze_engine::ModBloom), &'s Frame>,
    /// Sorted, deduplicated 8-byte `CrateItemKey` prefixes of foreign crates semantically read
    /// during this body's check (written as a `BSD1` CAS record for `unused_deps`).
    semantic_deps: Vec<[u8; 8], &'s Frame>,
    /// Bodies whose verdict was clean (types and borrows) with no typed record: each one a body
    /// `blaze run` cannot build without a second check (floor 0).
    untyped_clean: u32,
    /// Number of body items in this entry matched against D189 `BZHB` v2 `HeldBodiesRecord`.
    d189_held_bodies: u32,
    checked: bool,
    stands: Stands,
}

/// What a stretch's setup took before its first body began ([`run_stretch_with`]'s opening), in
/// wall ns, by part, summed over the stretches: the profile's `bodies: stretch setup` line.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct StretchSetup {
    stretches: u64,
    ns: u64,
    /// The impl shelf lent, the environment copied in, the scope's names records opened
    /// (run_names.rs `names_records_with_snapshot`).
    records_ns: u64,
    /// `Tables`, the read ids' memo and the request's head table placed for the stretch
    /// (engine_seeds.rs `StretchHeads::new`).
    heads_ns: u64,
    /// The lang index and the seed freezer: lang items, the constants' evaluator, receiver
    /// pointers (engine_head_consts.rs `lang_index`, `HeadConsts`, front2 receiver.rs).
    lang_ns: u64,
    /// Each scope crate's listing placed (engine_heads.rs `Owners::new`).
    owners_ns: u64,
}

impl StretchSetup {
    fn add(&mut self, other: StretchSetup) {
        self.stretches = self.stretches.saturating_add(other.stretches);
        self.ns = self.ns.saturating_add(other.ns);
        self.records_ns = self.records_ns.saturating_add(other.records_ns);
        self.heads_ns = self.heads_ns.saturating_add(other.heads_ns);
        self.lang_ns = self.lang_ns.saturating_add(other.lang_ns);
        self.owners_ns = self.owners_ns.saturating_add(other.owners_ns);
    }

    /// Its three largest parts, largest first, named.
    fn largest(&self) -> [(&'static str, u64); 3] {
        let mut parts = [("records opened", self.records_ns), ("heads placed", self.heads_ns), ("lang index and seed freezer", self.lang_ns), ("listings placed", self.owners_ns)];
        parts.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        [parts[0], parts[1], parts[2]]
    }
}

/// The wall ns from `from` to `to` (0 when the clock went back).
fn ns_between(from: bstd::clock::Instant, to: bstd::clock::Instant) -> u64 {
    to.since(from).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX))
}

/// One clean body's typed record in the phase's arena, hashed and CRC-32C'd on its Bodies worker
/// (`engine_body_record::typed_key(bytes)`) and batch-put by [`BodiesStage::join_runs`], its key
/// named by the view's run facts only for an unambiguous single-item entry.
struct TypedPut<'a> {
    check: Name,
    key: Key,
    crc: u32,
    bytes: SVec<'a, u8>,
}

/// One checked body task's content-addressed `BSD1` semantic dependency-prefix record, keyed and
/// CRC-32C'd on its Bodies worker and batch-put in [`BodiesStage::join_runs`].
struct SemanticDepsPut<'a> {
    check: Name,
    key: Key,
    crc: u32,
    bytes: std::vec::Vec<u8, SharedAlloc<'a>>,
}

/// Keep the first record failure in each run. The coordinator visits runs in
/// their original order, independent of worker arrival and dispatch order.
#[derive(Clone, Copy)]
enum RecordFailure {
    Columns(blaze_typeck::checked_record::CheckedRecordError),
    Encoding(crate::store::record_codec::RecordCodecError),
    Facts(crate::engine_body_facts::BodyFactsError),
}

/// What a run hands on beside its `Done`s, filled as each body's task ends: each finding as
/// (the body's index in the run's `Ran`s, rule, place, its message's end in `messages`), in
/// the body's sorted order. The phase's arena, never the process heap; copied once into the
/// request's frame at the merge ([`BodiesStage::run_phase`]).
pub(crate) struct RunOut<'a> {
    found: SVec<'a, (usize, u16, FoundAt, usize)>,
    messages: SVec<'a, u8>,
    /// Indexed by row within this run. Only a body with a note occupies a slot.
    notes: SVec<'a, (usize, Said<blaze_own::Box<TaskError, SharedAlloc<'a>>>, Option<crate::engine_seeds::FirstFailure>)>,
    /// Each fn declared in a body a checked entry reached, as (the body's index in the run's
    /// `Ran`s, its library key): its entry's covers beside `task.items` (work.rs `covered`: "the
    /// entry's own fn and each fn declared in a body it reached"), so a call of it finds its row
    /// (run_ids.rs `workspace_of`). Phase arena only: dropped once `MadeFacts` is written, never
    /// on the stage's `Ran` row.
    locals: SVec<'a, (usize, ItemKey)>,
    clean: u32,
    items: u64,
    item_tasks: u64,
    /// A slice's bodies' verdict digests in item order ([`Part`]): what [`join_slices`] digests
    /// into its entry's out. Empty for a whole entry.
    outs: SVec<'a, ContentId>,
    /// The most a body's scratch frame held when its body ended ([`BODY_SCRATCH`]): one body's
    /// alone when the scratch is reset per body, all the run's when it is not (the plant).
    scratch_most: u64,
    /// What the run's scratch and stretch frames held committed ([`FramesHeld`]).
    frames: FramesHeld,
    /// Typed records with a corresponding facts slot ([`BodyResult::typed`]).
    typed: SVec<'a, TypedPut<'a>>,
    /// Pillar #4 `ModBloom` filters recorded from `Recorder::mod_blooms()` per body read of
    /// `InterfaceCell::ModNames`/`ModExports`.
    mod_blooms: std::vec::Vec<(CellId, Name, blaze_engine::ModBloom), SharedAlloc<'a>>,
    /// Checked bodies' `BSD1` semantic dependency-prefix records (whole entries and joined slices).
    semantic_deps: SVec<'a, SemanticDepsPut<'a>>,
    /// Per-slice foreign crate prefixes merged into one `BSD1` record in [`join_slices`].
    slice_semantic_deps: SVec<'a, [u8; 8]>,
    /// Clean bodies with no typed record ([`BodyResult::untyped_clean`]).
    untyped_clean: u32,
    /// Bodies matched against D189 `BZHB` v2 `HeldBodiesRecord` during this run.
    d189_held_bodies: u64,
    /// The run's stretches' setup ([`StretchSetup`]).
    setup: StretchSetup,
    /// Per-part internal body-check time breakdown (`cost::Part`: setup, lower, heads, rounds,
    /// impls, borrows, reads) accumulated across this run's bodies.
    cost: blaze_ladder::front2::tables::cost::Spent,
    /// Each checkout file a body of the run read as data through its `Given` cell ([`data_read`],
    /// `DataCell::Followed`), its path and the answer the body saw: the leaf rows the request
    /// saves so the sweep follows them ([`BodiesStage::data_files`]).
    data_files: SVec<'a, (blaze_own::String<SharedAlloc<'a>>, ContentId)>,
    /// Pre-encoded run-facts payloads (`engine_body_facts::write`) built on Bodies workers for
    /// whole (unsliced) entries so coordinator merge skips per-body cover sorting and encoding.
    facts_bytes: SVec<'a, u8>,
    /// `(row_index, from, to)` slices in `facts_bytes`, in ascending `row_index` order.
    facts_index: SVec<'a, (usize, usize, usize)>,
    record_failure: Option<(Name, RecordFailure)>,
}

impl<'a> RunOut<'a> {
    fn new(alloc: SharedAlloc<'a>) -> RunOut<'a> {
        RunOut {
            found: SVec::new_in(alloc),
            messages: SVec::new_in(alloc),
            notes: SVec::new_in(alloc),
            locals: SVec::new_in(alloc),
            clean: 0,
            items: 0,
            item_tasks: 0,
            outs: SVec::new_in(alloc),
            scratch_most: 0,
            frames: FramesHeld::default(),
            typed: SVec::new_in(alloc),
            mod_blooms: std::vec::Vec::new_in(alloc),
            semantic_deps: SVec::new_in(alloc),
            slice_semantic_deps: SVec::new_in(alloc),
            untyped_clean: 0,
            d189_held_bodies: 0,
            setup: StretchSetup::default(),
            cost: blaze_ladder::front2::tables::cost::Spent::default(),
            data_files: SVec::new_in(alloc),
            facts_bytes: SVec::new_in(alloc),
            facts_index: SVec::new_in(alloc),
            record_failure: None,
        }
    }

    fn check_records(&self, g: blaze_own::Alloc<'static>) -> Result<(), EngineCheckError> {
        let Some((body, failure)) = self.record_failure else { return Ok(()) };
        Err(match failure {
            RecordFailure::Columns(why) => EngineCheckError::BodyColumns { body, why },
            RecordFailure::Encoding(why) => EngineCheckError::BodyEncoding { body, what: leak(g, format_args!("{why}")) },
            RecordFailure::Facts(why) => EngineCheckError::BodyFacts { body, why: crate::engine_body_facts::MakeError::Bytes(why) },
        })
    }
}

// The stretch path's types, bounded where they are declared (rule 76).
const _: () = assert!(core::mem::size_of::<RunOut<'static>>() <= 4 << 10);

/// A body's scratch frame, reset when the body ends (rule 11): reserved once per worker, nothing
/// committed until used. It holds every list of a body that is only a step toward its row
/// (lane BD3): the per-body checker arenas (`Store`, `InferCtx`, `Solver`, `Buckets`), the
/// recorder's list and `seen` set, the cells before and after widening, the verdict's words and
/// bytes, its findings and their messages. A cap, not a size: the recorder's own cap (front2
/// tables/recorder.rs `MOST_READS`, 2^20 reads) fills about 150 MB of it with its cells, so 1 GiB
/// leaves a body several times that and fits per-body checker arenas comfortably; trimmed to
/// [`SCRATCH_KEEP`] between bodies; a body past it panics in its own job (rule 20: the
/// alloc-error hook) and is said as such.
const BODY_SCRATCH: usize = 1 << 30;

/// What a run's scratch keeps committed between two bodies: a reset keeps every block a body
/// grew it to (blaze-mem `Frame::reset`), so a run's scratch held its largest body's high-water
/// until the run's last body ended, once a worker. Past this the blocks ahead of the cursor go
/// back to the kernel as the next body begins (`Frame::trim`): a worker holds at most this
/// between bodies, and a large body pays its own page faults. 8 MiB holds the scratch of typical
/// bodies without pinning 576 MiB across 18 workers.
const SCRATCH_KEEP: usize = 8 << 20;

/// Virtual address-space reservation for a stretch's reusable heads store (`StretchStore`).
/// Reserved once per stretch and committed only as frozen heads are imported; rolled over past
/// [`HEADS_STRETCH_CAP`] and trimmed back to [`HEADS_STRETCH_KEEP`].
const HEADS_STRETCH_FRAME: usize = 512 << 20;
const HEADS_STRETCH_CAP: usize = 64 << 20;
const HEADS_STRETCH_KEEP: usize = 8 << 20;

/// Virtual address-space reservation for a Bodies worker's reusable dependency-head freeze
/// scratch frame ([`LazyBodySeed`]'s `SeededHeads`), reset and trimmed back to
/// [`WorkerFrameCaps::freeze_scratch_keep`] after every freeze call so cold dependency head freezes
/// never churn the `Global` heap.
const FREEZE_SCRATCH: usize = 256 << 20;
const FREEZE_SCRATCH_KEEP: usize = 4 << 20;

/// Baseline worker count where per-worker frame retention caps remain at full Mac working-set
/// sizes (`18` cores = M3/M4 Max); past this count, per-worker caps scale inversely so 64–128 core
/// machines stay within a fixed aggregate frame budget instead of pinning gigabytes of idle frames.
const FRAME_CAP_BASE_WORKERS: usize = 18;
const SCRATCH_KEEP_MIN: usize = 1 << 20;
const STRETCH_KEEP_MIN: usize = 2 << 20;
const HEADS_STRETCH_CAP_MIN: usize = 8 << 20;
const HEADS_STRETCH_KEEP_MIN: usize = 1 << 20;
const FREEZE_SCRATCH_KEEP_MIN: usize = 512 << 10;

/// Scales a per-worker byte cap inversely with `workers`, preserving `base` up to
/// [`FRAME_CAP_BASE_WORKERS`] cores and clamping at `min_cap` on very large core counts.
const fn scaled_worker_cap(base: usize, min_cap: usize, workers: usize) -> usize {
    let w = if workers == 0 { 1 } else { workers };
    if w <= FRAME_CAP_BASE_WORKERS {
        return base;
    }
    let scaled = base.saturating_mul(FRAME_CAP_BASE_WORKERS) / w;
    if scaled < min_cap { min_cap } else { scaled }
}

/// Worker-count-scaled frame retention caps for Bodies stretches and scratch frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WorkerFrameCaps {
    scratch_keep: usize,
    stretch_keep: usize,
    heads_stretch_cap: usize,
    heads_stretch_keep: usize,
    freeze_scratch_keep: usize,
}

impl WorkerFrameCaps {
    const fn for_workers(workers: usize) -> Self {
        Self {
            scratch_keep: scaled_worker_cap(SCRATCH_KEEP, SCRATCH_KEEP_MIN, workers),
            stretch_keep: scaled_worker_cap(STRETCH_KEEP, STRETCH_KEEP_MIN, workers),
            heads_stretch_cap: scaled_worker_cap(HEADS_STRETCH_CAP, HEADS_STRETCH_CAP_MIN, workers),
            heads_stretch_keep: scaled_worker_cap(HEADS_STRETCH_KEEP, HEADS_STRETCH_KEEP_MIN, workers),
            freeze_scratch_keep: scaled_worker_cap(FREEZE_SCRATCH_KEEP, FREEZE_SCRATCH_KEEP_MIN, workers),
        }
    }
}

/// What the runs' frames held committed (rule 16): the scratch's most at a body's end, the
/// stretch frame's most at a stretch's end, the stretch heads frame's most, and how many times a
/// scratch was trimmed back to [`SCRATCH_KEEP`]. The floor a worker: one body's scratch and one
/// stretch's records, together.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct FramesHeld {
    scratch_committed_most: u64,
    stretch_committed_most: u64,
    heads_committed_most: u64,
    scratch_trims: u64,
}

impl FramesHeld {
    fn fold(&mut self, other: FramesHeld) {
        self.scratch_committed_most = self.scratch_committed_most.max(other.scratch_committed_most);
        self.stretch_committed_most = self.stretch_committed_most.max(other.stretch_committed_most);
        self.heads_committed_most = self.heads_committed_most.max(other.heads_committed_most);
        self.scratch_trims = self.scratch_trims.saturating_add(other.scratch_trims);
    }
}

#[derive(Default)]
struct ScratchUse {
    peak: usize,
    committed: usize,
    trims: u64,
    refusal: Option<(usize, usize)>,
}

/// Sample the item before its guard clears the cursor and typed refusal, including on unwind.
struct BodyScratch<'a> {
    frame: Result<blaze_mem::frame::ResetGuard<'a>, &'a Frame>,
    usage: &'a mut ScratchUse,
}

impl<'a> BodyScratch<'a> {
    fn new(frame: &'a mut Frame, keep: usize, planted: bool, usage: &'a mut ScratchUse) -> Self {
        let frame = if planted { Err(&*frame) } else { Ok(frame.reset_guard(keep)) };
        Self { frame, usage }
    }

    fn frame(&self) -> &Frame {
        match &self.frame {
            Ok(guard) => guard.frame(),
            Err(frame) => frame,
        }
    }

    fn will_trim(&self, committed: usize) -> bool {
        self.frame.as_ref().is_ok_and(|guard| committed > guard.keep_committed())
    }
}

impl Drop for BodyScratch<'_> {
    fn drop(&mut self) {
        let frame = self.frame();
        let (peak, committed) = (frame.peak(), frame.committed());
        let refusal = frame.take_refusal().map(|full| (full.used, frame.reserved()));
        let trimmed = self.will_trim(committed);
        self.usage.peak = self.usage.peak.max(peak);
        self.usage.committed = self.usage.committed.max(committed);
        self.usage.trims += u64::from(trimmed);
        self.usage.refusal = refusal;
    }
}

/// One body's memory as its task ends (lane BD3; rule 16): what it leaves in the request's
/// arena (its row, to the request's end) and what its check took in its scratch (freed as it
/// ends), each counted from a list's length or capacity as it stood: adds only, no walk.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct BodyMem {
    /// The operation using the frame, retained across unwind for the refusal note.
    allocating: &'static str,
    #[cfg(test)]
    fault: Option<BodyFault>,
    /// The row's bytes in the request's arena: `Done` and its lists' capacities.
    pub(crate) row: u64,
    /// The row's floor: `Done` and its lists' lengths (a list of exactly what it keeps).
    pub(crate) row_floor: u64,
    /// Distinct recorder cells across all of this entry's items, before row widening.
    pub(crate) recorded: u64,
    kinds: KeptKinds,
    body_offers: u64,
    /// Distinct placed IDs, including the plan and data files, up to the last successful insert.
    distinct: u64,
    placed_all: bool,
    /// The body could not account for every individual read and filed its scope instead.
    coarse_refusal: bool,
    ids_made: u64,
    memo_hits: u64,
    /// Includes the stretch evaluator's offers for comparison with its shared ID memo.
    offered: u64,
    /// The body's recorders' memo, filter, coverage and by-question counts (front2
    /// tables/recorder.rs `ReadTally`; its `offered` and `kept` are the fields above's).
    asks: blaze_ladder::front2::tables::recorder::ReadTally,
    /// The cells handed to the widening (the evaluator's and the own crate's added).
    pub(crate) before: u64,
    /// The cells of its row, by kind: whole records, names cells, head cells, bucket cells, other.
    pub(crate) after: u64,
    pub(crate) whole: u64,
    pub(crate) names: u64,
    pub(crate) heads: u64,
    pub(crate) buckets: u64,
    pub(crate) other: u64,
    /// The crates of its check scope.
    pub(crate) scope: u64,
    /// The shared recorder and encoding at their peak, and the per-item lists summed.
    pub(crate) work: WorkBytes,
    /// Its scratch frame's use as it ended.
    pub(crate) scratch: u64,
}

/// The parts of [`BodyMem`] a line says, in its order.
const MEM_PARTS: usize = 23;

/// The first representative of each retained recorder cell, before row placement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct KeptKinds([u32; 26]);

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct TopKept {
    kind: [u8; 5],
    count: [u32; 5],
}

impl KeptKinds {
    const NAMES: [&'static str; 26] = [
        "Binding", "Module", "Root", "Variants", "Item", "Members", "Expansion", "MemberOf",
        "VariantOf", "Beginning", "Lang", "Incoherent", "InternalSymbols", "Links", "ImplRows", "Files", "Extensions", "CfgAtoms", "Exports", "Textual", "Whole", "Signature", "Text", "Head", "Impls", "File",
    ];

    fn add(&mut self, key: TableRead) {
        use blaze_scope::names_cells::NameCell::{
            Beginning, Binding, CfgAtoms, Expansion, Exports, Extensions, Files, ImplRows,
            Incoherent, InternalSymbols, Item, Lang, Links, MemberOf, Members, Module, Root,
            Textual, VariantOf, Variants, Whole,
        };
        let at = match key {
            TableRead::Names(name) => match name {
                Binding { .. } => 0, Module { .. } => 1, Root { .. } => 2, Variants { .. } => 3,
                Item { .. } => 4, Members { .. } => 5, Expansion { .. } => 6, MemberOf { .. } => 7,
                VariantOf { .. } => 8, Beginning { .. } => 9, Lang { .. } => 10, Incoherent { .. } => 11,
                InternalSymbols { .. } => 12, Links { .. } => 13, ImplRows { .. } => 14, Files { .. } => 15,
                Extensions { .. } => 16, CfgAtoms { .. } => 17, Exports { .. } => 18, Textual { .. } => 19, Whole { .. } => 20,
            },
            TableRead::Signature { .. } => 21,
            TableRead::Text { .. } => 22,
            TableRead::Head { .. } => 23,
            TableRead::Impls { .. } => 24,
            TableRead::File { .. } => 25,
        };
        self.0[at] += 1;
    }

    fn top(&self) -> TopKept {
        let mut counts = self.0;
        let mut top = TopKept::default();
        for rank in 0..5 {
            let Some((at, count)) = (0u8..).zip(counts.iter().copied())
                .max_by_key(|&(at, count)| (count, core::cmp::Reverse(at))) else { break };
            if count == 0 { break; }
            top.kind[rank] = at;
            top.count[rank] = count;
            counts[usize::from(at)] = 0;
        }
        top
    }
}

impl core::fmt::Display for TopKept {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if self.count[0] == 0 { return f.write_str("none"); }
        for (rank, &count) in self.count.iter().take_while(|&&count| count != 0).enumerate() {
            if rank > 0 { f.write_str(", ")?; }
            write!(f, "{} {count}", KeptKinds::NAMES[usize::from(self.kind[rank])])?;
        }
        Ok(())
    }
}

impl BodyMem {
    fn place(&mut self, wide: &mut DistinctIds<'_>, id: CellId) {
        wide.insert(id);
        self.distinct = wide.len().widen_to::<u64>();
    }

    /// A checker that stopped before returning its BodyReads still owns its recorder.
    fn unfinished_reads(&mut self, recorder: &Recorder<'_>) {
        let read = recorder.tally();
        self.recorded += read.kept;
        self.offered += read.offered;
        self.body_offers += read.offered;
        self.asks.add(read);
        self.work.recorder = self.work.recorder.max(recorder.table_bytes());
        self.work.recorder_floor += read.kept * core::mem::size_of::<TableRead>().widen_to::<u64>();
        // Count the retained prefix even after ReadsFull. Filing a precise row separately
        // requires keys() to certify that the recorder kept every offer.
        for &key in recorder.recorded_prefix().iter() {
            self.kinds.add(key);
        }
    }

    fn parts(&self) -> [u64; MEM_PARTS] {
        let w = &self.work;
        [
            self.row,
            self.row_floor,
            self.recorded,
            self.before,
            self.after,
            self.whole,
            self.names,
            self.heads,
            self.buckets,
            self.other,
            self.scope,
            w.recorder,
            w.recorder_floor,
            w.cells,
            w.held,
            w.said,
            w.verdict,
            w.goal_hits,
            self.scratch,
            self.ids_made,
            self.memo_hits,
            self.offered,
            u64::from(self.coarse_refusal),
        ]
    }

    /// The row's read list counted by kind (`reads`: the row's, sorted, each once).
    fn count_row(&mut self, reads: &[(CellId, ContentId)]) {
        self.after = reads.len().widen_to::<u64>();
        for (id, _) in reads.iter() {
            let n = match (id.cell == WHOLE, id.of.kind) {
                (true, _) => &mut self.whole,
                (false, Kind::CrateScope) => &mut self.names,
                (false, Kind::Signature) => &mut self.heads,
                (false, Kind::ImplBucket) => &mut self.buckets,
                (false, _) => &mut self.other,
            };
            *n += 1;
        }
    }

    fn count_scope(&mut self, done: &Done<'_>) {
        self.coarse_refusal = true;
        self.distinct = done.reads.len().widen_to::<u64>();
        self.placed_all = true;
        self.count_row(&done.reads);
    }

    /// The row's bytes and its floor, from `done`'s capacities and lengths.
    fn count_done(&mut self, done: &Done<'_>) {
        let read = core::mem::size_of::<(CellId, ContentId)>().widen_to::<u64>();
        let define = core::mem::size_of::<(Cell, ContentId)>().widen_to::<u64>();
        let fixed = core::mem::size_of::<Done<'_>>().widen_to::<u64>();
        self.row = fixed + done.reads.capacity().widen_to::<u64>() * read + done.defines.capacity().widen_to::<u64>() * define;
        self.row_floor = fixed + done.reads.len().widen_to::<u64>() * read + done.defines.len().widen_to::<u64>() * define;
    }
}

/// How many largest bodies by recorded reads are tracked for the profile's `bodies memory:` line.
const LARGEST_BODIES: usize = 3;

/// Total deterministic ordering for ranking a body among the [`LARGEST_BODIES`] largest (rule 25):
/// higher `recorded` first, ties broken by stable `Name`; for equal `(recorded, name)` (e.g.
/// multiple slices of one macro entry or a second phase entering the same task), higher
/// `(scratch, distinct, body_offers, row)` wins so worker merges are associative and commutative
/// regardless of scheduling order.
fn largest_better(mem: &BodyMem, name: Name, old_mem: &BodyMem, old_name: Name) -> bool {
    match (core::cmp::Reverse(mem.recorded), name).cmp(&(core::cmp::Reverse(old_mem.recorded), old_name)) {
        core::cmp::Ordering::Less => true,
        core::cmp::Ordering::Greater => false,
        core::cmp::Ordering::Equal => {
            (mem.scratch, mem.distinct, mem.body_offers, mem.row)
                > (old_mem.scratch, old_mem.distinct, old_mem.body_offers, old_mem.row)
        }
    }
}

/// One worker-local candidate among the [`LARGEST_BODIES`] largest bodies by recorded reads.
/// Borrows `path` and `item` from the phase's outlines and entries so recording a body allocates
/// nothing and takes no lock.
#[derive(Clone, Copy)]
struct LocalLargest<'p, 'i> {
    name: Option<Name>,
    path: &'p [u8],
    item: &'i str,
    mem: BodyMem,
}

impl Default for LocalLargest<'_, '_> {
    fn default() -> Self {
        Self { name: None, path: &[], item: "", mem: BodyMem::default() }
    }
}

/// Per-worker accumulator for [`BodyMemLive`]: tracks count, sums, maxima, and the top
/// [`LARGEST_BODIES`] largest bodies purely on the worker's stack with zero locking and zero
/// shared atomic RMWs during the body loop, merged once into [`BodyMemLive`] when the worker exits.
struct LocalBodyMem<'p, 'i> {
    bodies: u64,
    sums: [u64; MEM_PARTS],
    most: [u64; MEM_PARTS],
    largest: [LocalLargest<'p, 'i>; LARGEST_BODIES],
}

impl Default for LocalBodyMem<'_, '_> {
    fn default() -> Self {
        Self {
            bodies: 0,
            sums: [0; MEM_PARTS],
            most: [0; MEM_PARTS],
            largest: core::array::from_fn(|_| LocalLargest::default()),
        }
    }
}

impl<'p, 'i> LocalBodyMem<'p, 'i> {
    /// Records one completed body into this worker's local totals and top-K table (zero locks).
    fn record(&mut self, mem: &BodyMem, name: Name, path: &'p [u8], item: &'i str) {
        self.bodies = self.bodies.saturating_add(1);
        let parts = mem.parts();
        for ((&part, sum), most) in parts.iter().zip(self.sums.iter_mut()).zip(self.most.iter_mut()) {
            *sum = sum.saturating_add(part);
            *most = (*most).max(part);
        }
        let end = self.largest.iter().position(|slot| slot.name == Some(name)).unwrap_or(LARGEST_BODIES - 1);
        let Some(prefix) = self.largest.get_mut(..=end) else { return };
        if let Some(at) = prefix.iter().position(|slot| {
            slot.name.map_or(true, |old| largest_better(mem, name, &slot.mem, old))
        }) {
            if let Some(window) = prefix.get_mut(at..) {
                window.rotate_right(1);
                if let Some(slot) = window.first_mut() {
                    slot.name = Some(name);
                    slot.path = path;
                    slot.item = item;
                    slot.mem = *mem;
                }
            }
        }
    }
}

/// RAII guard that flushes a worker's [`LocalBodyMem`] into [`BodyMemLive`] exactly once on exit
/// (normal completion or early stop).
struct MergeBodyMem<'p, 'i, 'b> {
    board: &'b BodyMemLive,
    local: LocalBodyMem<'p, 'i>,
}

impl<'p, 'i, 'b> MergeBodyMem<'p, 'i, 'b> {
    fn new(board: &'b BodyMemLive) -> Self {
        Self { board, local: LocalBodyMem::default() }
    }
}

impl Drop for MergeBodyMem<'_, '_, '_> {
    fn drop(&mut self) {
        self.board.merge(&self.local);
    }
}

/// One of the three largest bodies by recorded reads. The coordinator reserves the label
/// buffers before any worker runs. Publishing a body and reporting a refusal allocate nothing.
/// 128-byte aligned so `BodyMemLive::largest` sits on its own cache line (rule 86).
#[repr(align(128))]
struct LargestBody {
    name: Option<Name>,
    path: SVec<'static, u8>,
    item: blaze_own::String<SharedAlloc<'static>>,
    mem: BodyMem,
}

/// Every body's [`BodyMem`] summed and at its most, merged once per worker exit from each
/// worker's lock-free [`LocalBodyMem`]. Held on the status board (engine_status.rs
/// `Board::bodies_mem`), so the status, the stop's profile and the end's profile each say it
/// ([`BodyMemLive::line`]).
pub(crate) struct BodyMemLive {
    bodies: CachePadded<core::sync::atomic::AtomicU64>,
    sums: [core::sync::atomic::AtomicU64; MEM_PARTS],
    most: [core::sync::atomic::AtomicU64; MEM_PARTS],
    largest: blaze_core::lock::Lock<Option<[LargestBody; LARGEST_BODIES]>>,
}

impl BodyMemLive {
    pub(crate) const fn new() -> BodyMemLive {
        BodyMemLive {
            bodies: CachePadded::new(core::sync::atomic::AtomicU64::new(0)),
            sums: [const { core::sync::atomic::AtomicU64::new(0) }; MEM_PARTS],
            most: [const { core::sync::atomic::AtomicU64::new(0) }; MEM_PARTS],
            largest: blaze_core::lock::Lock::new("engine.bodies.largest", None),
        }
    }

    fn prepare_with_caps(&self, path: usize, item: usize, alloc: SharedAlloc<'static>) -> Result<(), EngineCheckError> {
        let mut largest = self.largest.lock();
        let slots = largest.get_or_insert_with(|| core::array::from_fn(|_| LargestBody {
            name: None,
            path: SVec::new_in(alloc),
            item: blaze_own::String::new_in(alloc),
            mem: BodyMem::default(),
        }));
        for slot in slots {
            slot.path.try_reserve_exact(path.saturating_sub(slot.path.len()))
                .map_err(|_| EngineCheckError::Grow { what: "the body memory profile's file path", had: slot.path.capacity() })?;
            slot.item.try_reserve(item.saturating_sub(slot.item.len()))
                .map_err(|_| EngineCheckError::Grow { what: "the body memory profile's item label", had: slot.item.capacity() })?;
        }
        Ok(())
    }

    fn prepare(&self, ones: &[One<'_>], outlined: &[Outlined<'_>], alloc: SharedAlloc<'static>) -> Result<(), EngineCheckError> {
        if ones.is_empty() {
            return Ok(());
        }
        let path = ones.iter().map(|one| one.path(outlined).len()).max().unwrap_or(0);
        let item = ones.iter().map(|one| one.label.len()).max().unwrap_or(0);
        self.prepare_with_caps(path, item, alloc)
    }

    fn insert_largest(slots: &mut [LargestBody; LARGEST_BODIES], mem: &BodyMem, name: Name, path: &[u8], item: &str) {
        // Equal counts are ordered by stable task name, independent of worker scheduling.
        // A second phase or macro slice entering the same task can improve its rank but never lists it twice.
        let end = slots.iter().position(|slot| slot.name == Some(name)).unwrap_or(LARGEST_BODIES - 1);
        let Some(prefix) = slots.get_mut(..=end) else { return };
        if let Some(at) = prefix.iter().position(|slot| {
            slot.name.map_or(true, |old| largest_better(mem, name, &slot.mem, old))
        }) {
            if let Some(window) = prefix.get_mut(at..) {
                window.rotate_right(1);
                if let Some(slot) = window.first_mut() {
                    slot.name = Some(name);
                    slot.mem = *mem;
                    slot.path.clear();
                    slot.path.extend_from_slice(path);
                    slot.item.clear();
                    slot.item.push_str(item);
                }
            }
        }
    }

    /// Merges one worker's accumulated [`LocalBodyMem`] into the shared totals and top-K slots
    /// once on worker exit (zero locking during the body loop).
    fn merge(&self, local: &LocalBodyMem<'_, '_>) {
        if local.bodies == 0 {
            return;
        }
        use core::sync::atomic::Ordering::Relaxed;
        self.bodies.fetch_add(local.bodies, Relaxed);
        for ((&sum, &most), (dst_sum, dst_most)) in local.sums.iter().zip(local.most.iter()).zip(self.sums.iter().zip(self.most.iter())) {
            if sum != 0 {
                dst_sum.fetch_add(sum, Relaxed);
            }
            if most != 0 {
                dst_most.fetch_max(most, Relaxed);
            }
        }
        let mut largest = self.largest.lock();
        let Some(slots) = largest.as_mut() else {
            return;
        };
        for candidate in local.largest.iter() {
            let Some(name) = candidate.name else { break };
            Self::insert_largest(slots, &candidate.mem, name, candidate.path, candidate.item);
        }
    }

    /// The bodies counted so far.
    pub(crate) fn bodies(&self) -> u64 {
        self.bodies.load(core::sync::atomic::Ordering::Relaxed)
    }

    /// The line, a sibling of the profile's `bodies: held per body` line (nothing before the
    /// first body ends): `bodies memory: <n> bodies · row kept to the request's end <mean>
    /// bytes a body (most <m>; floor <f>, <r>x) · read cells a body: recorded <mean>/<most>,
    /// before widening .., after .. (whole records .., names cells .., head cells .., bucket
    /// cells .., other ..; scope crates ..) · freed as it ends, in its scratch: recorder <mean>
    /// bytes (most ..; floor .., <r>x), cells .., held .., said .., verdict .., goal hits ..;
    /// scratch at its end <mean> (most ..)`. Means rounded down; a ratio in tenths.
    pub(crate) fn line(&self, into: &mut impl core::fmt::Write) -> core::fmt::Result {
        use core::sync::atomic::Ordering::Relaxed;
        let n = self.bodies();
        if n == 0 {
            return Ok(());
        }
        let sum = |at: usize| self.sums[at].load(Relaxed);
        let mean = |at: usize| sum(at) / n;
        let most = |at: usize| self.most[at].load(Relaxed);
        let ratio = |of: usize, floor: usize| Tenths(sum(of).saturating_mul(10).checked_div(sum(floor)).unwrap_or(0));
        write!(
            into,
            "bodies memory: {n} bodies · row kept to the request's end {} bytes a body (most {}; floor {}, {}x) · read cells a body: recorded {}/{}, before widening {}/{}, after {}/{} (whole records {}, names cells {}, head cells {}, bucket cells {}, other {}; scope crates {}) · ids made {} against {} reads recorded, memo hits {} · freed as it ends, in its scratch: recorder {} bytes (most {}; floor {}, {}x), cells {} (most {}), held {}, said {}, verdict {}, goal hits {}; scratch at its end {} (most {})",
            mean(0),
            most(0),
            mean(1),
            ratio(0, 1),
            mean(2),
            most(2),
            mean(3),
            most(3),
            mean(4),
            most(4),
            mean(5),
            mean(6),
            mean(7),
            mean(8),
            mean(9),
            mean(10),
            sum(19),
            sum(21),
            sum(20),
            mean(11),
            most(11),
            mean(12),
            ratio(11, 12),
            mean(13),
            most(13),
            mean(14),
            mean(15),
            mean(16),
            mean(17),
            mean(18),
            most(18),
        )?;
        if sum(22) != 0 {
            write!(into, " · {} refusal(s) stand on the whole crate scope", sum(22))?;
        }
        let largest = self.largest.lock();
        if let Some(slots) = largest.as_ref() {
            for (at, slot) in slots.iter().take_while(|slot| slot.name.is_some()).enumerate() {
                let m = &slot.mem;
                write!(into, " · #{} `", at + 1)?;
                match core::str::from_utf8(&slot.path) {
                    Ok(path) => write!(into, "{path}")?,
                    Err(_) => write!(into, "{}", slot.path.escape_ascii())?,
                }
                write!(into, "` item `{}`: {} reads recorded, ", slot.item, m.recorded)?;
                write!(into, "{} distinct ids", m.distinct)?;
                if !m.placed_all {
                    write!(into, " so far (widening incomplete)")?;
                }
                write!(into, ", {} scratch bytes", m.scratch)?;
                write!(into, ", offers {}, kept {} distinct, top kept [{}]", m.body_offers, m.recorded, m.kinds.top())?;
                if at == 0 {
                    write!(into, " (recorded names {}, heads {}, impl buckets {}; row whole records {}, names cells {}, head cells {}, bucket cells {}, other {})",
                        m.kinds.0[..16].iter().sum::<u32>(), m.kinds.0[16], m.kinds.0[17], m.whole, m.names, m.heads, m.buckets, m.other)?;
                }
            }
        }
        writeln!(into)
    }
}

/// A ratio in tenths, said `12.3`.
struct Tenths(u64);

impl core::fmt::Display for Tenths {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}.{}", self.0 / 10, self.0 % 10)
    }
}

/// The floor of what the stage holds a body after its task ends (rule 67): its task's name (the
/// key it is found by), its record's key (the verdict's digest) and a status byte.
pub(crate) const HELD_FLOOR: usize = core::mem::size_of::<Name>() + core::mem::size_of::<ContentId>() + 1;

/// What the stage holds past the bodies' tasks ([`BodiesStage::held`]): every body's row, its
/// label, findings and note words, summed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Held {
    pub(crate) bodies: u64,
    labels: u64,
    findings: u64,
    words: u64,
}

struct RefusedCause {
    count: usize,
    file: Name,
}

/// The stable class of one body's note. The first failed head carries its reason, which has no
/// item path, so bodies that read different failed heads remain in one class when their reason
/// is the same.
pub(crate) fn refused_cause<'f>(said: &Said<&str>, head_failed: Option<crate::engine_seeds::FirstFailure>, frame: &'f Frame) -> blaze_own::String<&'f Frame> {
    let mut cause = blaze_own::String::new_in(frame);
    let words = if let Some(first) = head_failed {
        cause.push_str("head failed: ");
        Some(first.why.split(": ").next().unwrap_or(first.why))
    } else {
        match said {
            Said::Task(words) => {
                cause.push_str("task: ");
                Some(*words)
            }
            Said::Panicked => {
                cause.push_str("Panicked");
                None
            }
            Said::FrameUsedUp { .. } => {
                cause.push_str("FrameUsedUp");
                None
            }
            Said::Refused(words) | Said::RefusedAtPlan(words) => {
                cause.push_str("Refused: ");
                Some(first_refusal_class(words))
            }
            Said::Unchecked { why, calls } => {
                cause.push_str("Unchecked: ");
                // The own causes' first class; a body under refused calls alone is classed by
                // the first call it is not checked under.
                Some(if why.is_empty() { calls.first().copied().unwrap_or("") } else { first_refusal_class(why) })
            }
            Said::BorrowsUnchecked(words) => {
                cause.push_str("BorrowsUnchecked: ");
                Some(first_refusal_class(words))
            }
        }
    };
    if let Some(words) = words {
        normalize_refused_words(words.trim(), &mut cause);
    }
    if let Some((at, _)) = cause.as_str().char_indices().nth(100) {
        cause.truncate(at);
    }
    cause
}

/// `words` (a verdict's not-checked words, front2 said.rs `refused_words`, which print the
/// refusal's `Debug`) onto `into`, each `ItemKey(<hex>)` said as `ItemKey(_)`. An item key is
/// its unit's (a library's and its test build's keys of one item differ: D191), so a note that
/// held it differed between the rows of one body and was printed once a holder (D191's fold
/// says a note once by its bytes, engine_lines.rs); and a key alone names nothing to a reader
/// (rule 19: the note already names the file and the body).
fn push_keyless(into: &mut blaze_own::String<&Frame>, words: &str) {
    const KEY: &str = "ItemKey(";
    let mut rest = words;
    while let Some(at) = rest.find(KEY) {
        let (before, from) = rest.split_at(at + KEY.len());
        into.push_str(before);
        let hex = from.bytes().take_while(u8::is_ascii_hexdigit).count();
        match from.as_bytes().get(hex) {
            Some(b')') if hex != 0 => {
                into.push('_');
                rest = &from[hex..];
            }
            Some(_) | None => rest = from,
        }
    }
    into.push_str(rest);
}

fn first_refusal_class(words: &str) -> &str {
    // BorrowRefused prints its stable reason first. Its text availability may contain
    // "; ", and the detail after the bracket names a particular callee or source range.
    if words.starts_with("borrows not checked: [") {
        if let Some(end) = words.find("] ") {
            return &words[..=end];
        }
    }
    words.split("; ").next().unwrap_or(words)
}

fn normalize_refused_words(words: &str, into: &mut blaze_own::String<&Frame>) {
    let mut chars = words.chars().peekable();
    let mut previous = '\0';
    while let Some(ch) = chars.next() {
        if ch == '`' {
            into.push('_');
            while let Some(next) = chars.next() {
                if next == '`' {
                    break;
                }
            }
            previous = '_';
            continue;
        }
        if ch == '#' && chars.peek().map_or(false, |next| next.is_ascii_digit()) {
            while chars.peek().map_or(false, |next| next.is_ascii_digit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        let boundary = !previous.is_ascii_alphanumeric() && previous != '_';
        if ch == '0' && chars.peek() == Some(&'x') && boundary {
            chars.next();
            while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        let item_key = into.as_str().ends_with("ItemKey(");
        if item_key && ch.is_ascii_hexdigit() && boundary {
            while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        if ch.is_ascii_hexdigit() && boundary {
            let mut look = chars.clone();
            let mut has_digit = ch.is_ascii_digit();
            let mut has_hex_letter = ch.is_ascii_hexdigit() && ch.is_ascii_alphabetic();
            while let Some(next) = look.next() {
                if !next.is_ascii_hexdigit() {
                    break;
                }
                has_digit |= next.is_ascii_digit();
                has_hex_letter |= next.is_ascii_alphabetic();
            }
            if has_digit && has_hex_letter {
                while chars.peek().map_or(false, |next| next.is_ascii_hexdigit()) {
                    chars.next();
                }
                into.push('#');
                previous = '#';
                continue;
            }
        }
        if ch.is_ascii_digit() {
            while chars.peek().map_or(false, |next| next.is_ascii_digit()) {
                chars.next();
            }
            into.push('#');
            previous = '#';
            continue;
        }
        into.push(ch);
        previous = ch;
    }
}

impl Held {
    const ROW: u64 = bstd::int::Cast::<usize, u64>::widen(core::mem::size_of::<Ran<'_>>());

    fn mean(self, bytes: u64) -> u64 {
        bytes.checked_div(self.bodies).unwrap_or(0)
    }

    /// Bytes held a body, rounded down (0 with no body).
    pub(crate) fn per_body(self) -> u64 {
        let rows = self.bodies.saturating_mul(Self::ROW);
        self.mean(rows.saturating_add(self.labels).saturating_add(self.findings).saturating_add(self.words))
    }
}

/// PLANTED BUG, tests only (rule 23): a body's scratch is never reset between bodies, so a run's
/// scratch holds every body's findings at once; the answers must not change. Read on the
/// coordinator's thread when a phase begins ([`BodiesStage::run_phase`]).
#[cfg(test)]
thread_local! {
    pub(crate) static PLANT_KEEP_SCRATCH: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// PLANTED BUG, tests only (rule 23): the old arm of `groups`, every body entry the records
    /// list no body at taken as no unit's (`ENTRY_ABSENT`), silent: the control of the coverage
    /// tests. Read on the coordinator's thread ([`absent_entry`]).
    pub(crate) static PLANT_SILENT_ABSENT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// PLANTED BUG, tests only (rule 23; lane BD3): the old row, its read list in the request's
    /// arena at the capacity of the list before widening (`widen` made it with the recorded
    /// count), so the memory line's row bytes are what the stage kept before. Read on the
    /// coordinator's thread when a phase begins.
    pub(crate) static PLANT_ROW_AT_RECORDED: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// PLANTED BUG, tests only (rule 23; lane BD3): the coarse step off, a dependency's bucket
    /// reads kept one a bucket (as before) instead of its tables' `WHOLE`. Read on the
    /// coordinator's thread when a phase begins.
    pub(crate) static PLANT_FINE_BUCKETS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    pub(crate) static PLANT_ALL_DEPENDENCIES_SETTLED: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    pub(crate) static PLANT_BODY_FAULT: core::cell::Cell<Option<(&'static str, BodyFault)>> = const { core::cell::Cell::new(None) };
    pub(crate) static PLANT_CHECK_ONLY_GUARD: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    pub(crate) static PLANT_CHECKED_ON_PANIC: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// THE ORACLE ARM, tests only (D168 (2), rule 78): `groups` opens every member's world whole
    /// ([`Whole`]) instead of by need ([`ByNeed`]); every answer must be equal. Read on the
    /// coordinator's thread when a phase begins.
    pub(crate) static PLANT_OPEN_WHOLE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    /// PLANTED CONTROL, tests only: the read grains are made whole every command, never taken
    /// from the stored record (engine_scope_reads.rs `GrainsIn::rebuilt`): the edit's answer
    /// reads then grow with the crates.
    pub(crate) static PLANT_GRAINS_REBUILT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BodyFault {
    RowFrame,
    WidenPanic,
    MissingFact,
    OweMissingFact,
    DropMissingFactRead,
    /// The control of a computed data include: its read's leaf row is not kept, so no task
    /// defines its `Given` cell.
    DropDataLeaf,
}

/// The memory plants of lane BD3 as the coordinator read them ([`PLANT_ROW_AT_RECORDED`],
/// [`PLANT_FINE_BUCKETS`]); both false outside tests.
#[derive(Clone, Copy, Default)]
struct RowPlants {
    row_at_recorded: bool,
    fine_buckets: bool,
    #[cfg(test)]
    all_dependencies_settled: bool,
    #[cfg(test)]
    fault: Option<(&'static str, BodyFault)>,
    #[cfg(test)]
    check_only_guard: bool,
    #[cfg(test)]
    checked_on_panic: bool,
    /// The oracle's arm of the open seam ([`OpenWorld`]): every member's world opened whole.
    #[cfg(test)]
    open_whole: bool,
    /// The planted control of the stored read grains ([`PLANT_GRAINS_REBUILT`]).
    #[cfg(test)]
    grains_rebuilt: bool,
}

/// D168 (2), "a world is opened by need": how [`BodiesStage::groups`] opens a member's world,
/// the one seam (rule 78), both arms through the one generic `groups`. A member's check scope
/// (each scope crate's names record read in place, engine_records.rs) and its listing row are
/// what the member's bodies are checked and its uncovered bodies counted from; [`ByNeed`] opens
/// the scope only for a member that holds an owed file (its bodies run), whose listing row is
/// not stored or does not open (it is made from the whole listing, which needs the scope), or
/// whose scope is cut at an input (its refusal names the cut, which `scope_of` words); every
/// other member is read from its own names record alone (its items record: its files, their
/// head subjects, its row's key) and its stored row. [`Whole`] opens every member's scope at the
/// phase's start, as before D168: the oracle the engine tests run against. Equal answers: a
/// member that is not opened has no owed file, so no body of it runs and no decision reads a
/// claim of it beyond the ones both arms make from its items record (`FileIs::NotHeld`); its
/// row is the stored one both arms read; its environment is made in both (a refused one drops
/// its row in both). The cold path costs nothing more: every member's row is missing, so every
/// member is opened, once, as before.
pub(crate) trait OpenWorld {
    const BY_NEED: bool;
}

/// Every member's world opened at the phase's start (the oracle arm).
pub(crate) struct Whole;

/// A member's world opened at its first need (the command's arm).
pub(crate) struct ByNeed;

impl OpenWorld for Whole {
    const BY_NEED: bool = false;
}

impl OpenWorld for ByNeed {
    const BY_NEED: bool = true;
}

/// Whether every crate of member `at`'s check scope has a names input this command, read from
/// the names stage alone (no record is opened): `false` when the scope would be cut at an input,
/// or cannot be made, so the caller opens it whole and `scope_of` words the refusal.
fn scope_inputs_whole(
    ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, '_, '_>,
    scopes: &WorkspaceScopeSetup<'_>,
    at: usize,
    no_core: bool,
) -> bool {
    let checked = match scopes.checked(ctx, at, no_core) {
        Ok(checked) => checked,
        Err(cause) => {
            bstd::error::ignored(cause, Ignore::ScopeStandingProbe);
            return false;
        }
    };
    checked.crates().all(|one| scopes.input_of(ctx, one).is_some())
}

/// Shared inputs for [`stands`], [`stands_below`], and [`stands_as`], constructed once per
/// [`BodiesStage::groups`] / [`BodiesStage::ready_reads`] call so both paths apply the exact same
/// standing rule (rule 30) with zero per-member scan when every crate's `CrateScope` is present
/// (or on the ready path where zero `Names`/`Scripts` entries ran).
struct StandContext<'a, 'h, 'n> {
    list: &'a blaze_world::crate_list::CrateList<'static>,
    names: NamesInputs<'h, 'n>,
    all_scopes_present: bool,
    alloc: blaze_own::Alloc<'static>,
}

impl<'a, 'h, 'n> StandContext<'a, 'h, 'n> {
    fn new(list: &'a blaze_world::crate_list::CrateList<'static>, names: NamesInputs<'h, 'n>, alloc: blaze_own::Alloc<'static>) -> Self {
        let all_scopes_present = (names.stood_on().is_some() && !names.has_entries())
            || (0..CrateGraph::len(list))
                .all(|at| names.input_of(blaze_drive::key::crate_scope_name(&list.key(at))).is_some());
        Self { list, names, all_scopes_present, alloc }
    }
}

/// THE STANDING DECISION, made one way for the setup that takes it ([`BodiesStage::groups`]
/// under `S::STANDING`) and the ready setup that reads back what the members it does not take
/// need ([`BodiesStage::ready_reads`]): member `member` stands from the members record when the
/// record was made over `today`, no outline it holds or reaches is in `moved` (sorted), and its
/// unit, its names input (name and out), its owner build script, and every crate in its check
/// scope are today's. `None`: it is visited.
///
/// The member's names input today (`unit.name`'s): entered this command, its entry (failed: it
/// visits); not entered, on the phase path none (it visits); not entered on the ready driver,
/// the row the stored answer it stands on holds, which IS the record's own, never read (piece
/// C: no page per member): the record is taken only over that answer (`View::standing` checks
/// `Header::made_at`), and every member in it was written with that answer's names input,
/// entered there or standing there (a member whose names failed is never written).
fn stands<'v, 'r>(
    view: &'v crate::engine_members_record::View<'r>,
    member: usize,
    today: &crate::engine_members_record::Header,
    moved: &[Name],
    unit: &crate::engine_body_plan::Unit,
    ctx: &StandContext<'_, '_, '_>,
) -> Option<&'v crate::engine_members_record::Member<'r>> {
    let place = u32::try_from(member).unwrap_or(u32::MAX);
    view.standing(place, today, moved).filter(|kept| stands_as(kept, member, unit, ctx))
}

/// Whether the member `kept` of a members record is today's `unit` with today's names input,
/// owner build script, and check-scope dependency availability (or refusal state for a standing
/// refused member; the half of [`stands`] past the record's own read list; [`stands_below`]
/// shares it).
fn stands_as(kept: &crate::engine_members_record::Member<'_>, member: usize, unit: &crate::engine_body_plan::Unit, ctx: &StandContext<'_, '_, '_>) -> bool {
    if kept.unit != *unit {
        return false;
    }
    let names = ctx.names;
    match &kept.state {
        crate::engine_members_record::MemberState::Held(held) => {
            let today = match names.entry(unit.name) {
                Some(entered) => entered.map(|own| (own.name, own.out)),
                None => names.stood_on().map(|_| (unit.name, held.names_out)),
            };
            let Some((own_name, own_out)) = today else { return false };
            if held.names != own_name || held.names_out != own_out || own_out == work::failed_out() {
                return false;
            }
            // Owner's build script (`owner_env_by`, `body_types.rs:985`): a missing or failed
            // script refuses the member on a visit, so it must not stand as `Held`.
            match crate::body_types::owner_script(ctx.list, member) {
                Ok(Some(script)) => {
                    let script_ok = match names.entry(script) {
                        Some(entered) => entered.is_some(),
                        None => names.stood_on().is_some(),
                    };
                    if !script_ok {
                        return false;
                    }
                }
                Ok(None) => {}
                Err(_) => return false,
            }
            // Check-scope dependencies (`scope_by_need`, `engine_bodies.rs:3436`): if any crate
            // in the workspace lacks a `CrateScope` input on the phase path, verify every crate
            // in this member's check scope is still present so a newly failed dependency
            // transitions the member cleanly to `CutScope` instead of standing stale `Held`.
            if !ctx.all_scopes_present {
                let Ok(checked) = blaze_world::check_scope::check_scope_in(ctx.list, member, false, ctx.alloc) else {
                    return false;
                };
                if !checked.crates().all(|one| names.input_of(blaze_drive::key::crate_scope_name(&ctx.list.key(one))).is_some()) {
                    return false;
                }
            }
            true
        }
        crate::engine_members_record::MemberState::CutScope(cut) => {
            let own_today = match names.entry(unit.name) {
                Some(entered) => entered.map(|own| (own.name, own.out)),
                None => names.stood_on().map(|_| (unit.name, cut.names_out)),
            };
            let Some((own_name, own_out)) = own_today else { return false };
            if cut.names != own_name || cut.names_out != own_out || own_out == work::failed_out() {
                return false;
            }
            match names.entry(cut.missing) {
                Some(Some(_)) => false,
                Some(None) => cut.missing_failed,
                None => names.stood_on().is_some(),
            }
        }
        crate::engine_members_record::MemberState::Refused(crate::engine_members_record::RefusedWhy::ScopeFailed) => match names.entry(unit.name) {
            Some(None) => true,
            Some(Some(_)) => false,
            None => names.stood_on().is_some(),
        },
        crate::engine_members_record::MemberState::Refused(crate::engine_members_record::RefusedWhy::NoNamesTask) => names.entry(unit.name).is_none(),
        crate::engine_members_record::MemberState::Refused(crate::engine_members_record::RefusedWhy::Unstood) => false,
    }
}

/// PIECE A, THE STAND BELOW THE HEADS: member `member` stands from the members record though a
/// file it holds moved, when each such file's listing facts today (`entries_now`) are the ones
/// the record kept (engine_members_record.rs `View::standing_below_heads`) and its unit, names
/// input, owner build script, and check-scope dependencies are today's ([`stands_as`]).
/// Everything the record keeps of it is then what a visit would make; what a visit adds is its
/// claims on the owed files, which `groups` asks of it only when an entered task is its own row
/// of such a file ([`own_row_entered`]).
fn stands_below<'v, 'r>(
    view: &'v crate::engine_members_record::View<'r>,
    member: usize,
    today: &crate::engine_members_record::Header,
    moved: &[Name],
    unit: &crate::engine_body_plan::Unit,
    ctx: &StandContext<'_, '_, '_>,
    entries_now: impl Fn(Name) -> Option<ContentId>,
) -> Option<&'v crate::engine_members_record::Member<'r>> {
    let place = u32::try_from(member).unwrap_or(u32::MAX);
    view.standing_below_heads(place, today, moved, entries_now).filter(|kept| stands_as(kept, member, unit, ctx))
}

/// How the ready setup takes a member a moved file is in whose listing facts did not move
/// (piece A, `groups`): stood below its heads and visited only at need ([`Deferral::Below`],
/// the command's), or the tests' controls (engine_ready_edit.rs `CommitPlant`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Deferral {
    Below,
    /// `CommitPlant::HoldersKeyedByText`: a moved held file compared by its text, so it never
    /// stands below its heads.
    ByText,
    /// `CommitPlant::DeferredNeverVisited`: stood below its heads, never visited at need.
    NeverVisited,
}

impl Deferral {
    fn for_plant(plant: crate::engine_ready_edit::CommitPlant) -> Self {
        use crate::engine_ready_edit::CommitPlant;
        if matches!(plant, CommitPlant::HoldersKeyedByText) {
            Self::ByText
        } else if matches!(plant, CommitPlant::DeferredNeverVisited) {
            Self::NeverVisited
        } else {
            Self::Below
        }
    }
}

/// What a Bodies phase's setup is asked for ([`BodiesStage::groups`]): the entered tasks, each as
/// a body's row at one unit (`rows`, sorted by name: engine_body_plan.rs `task_rows`), and the
/// plan's reach the rows were named from.
#[derive(Clone, Copy)]
struct Entered<'t> {
    tasks: &'t [Task],
    rows: &'t [TaskRow],
    reach: Option<&'t Reach>,
}

/// Where the plan's reach is read from ([`BodiesStage::plan_reach`]), chosen by the driver's
/// setup: the phase path has every member's outlines, the ready path the edited files alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReachFrom {
    /// Each member's module tree walked over the request's outlines (engine_body_plan.rs
    /// `Reach::walk`).
    Walk,
    /// Each member's held and reached files as the last members record keeps them
    /// (engine_body_plan.rs `Reach::of_members`).
    MembersRecord,
}

/// Pre-grouped index of entered body tasks for `O(log R)` per-`(rank, file)` lookup in
/// [`BodiesStage::groups`], replacing the `O(F * R)` linear scan over `rows` / `tasks`.
///
/// - `by_rank_file`: `(rank, file, base)` sorted and deduplicated (when `plan_reach` is `Some`).
/// - `by_file`: `(file, name)` sorted and deduplicated (when `plan_reach` is `None`).
struct RowsIndex {
    by_rank_file: Vec<(u32, Name, Name), SharedAlloc<'static>>,
    by_file: Vec<(Name, Name), SharedAlloc<'static>>,
}

impl RowsIndex {
    fn build(rows: &[TaskRow], tasks: &[Task], has_reach: bool, alloc: SharedAlloc<'static>) -> Self {
        if has_reach {
            let mut by_rank_file: Vec<(u32, Name, Name), SharedAlloc<'static>> = Vec::with_capacity_in(rows.len(), alloc);
            by_rank_file.extend(rows.iter().map(|r| (r.rank, r.file, r.base)));
            by_rank_file.sort_unstable();
            by_rank_file.dedup();
            Self { by_rank_file, by_file: Vec::new_in(alloc) }
        } else {
            let mut by_file: Vec<(Name, Name), SharedAlloc<'static>> = Vec::with_capacity_in(tasks.len(), alloc);
            by_file.extend(tasks.iter().map(|t| (t.planned.file, t.planned.name)));
            by_file.sort_unstable();
            by_file.dedup();
            Self { by_rank_file: Vec::new_in(alloc), by_file }
        }
    }

    /// Sorted, deduplicated `(rank, file, base)` entries for `(rank, file)` in `O(log R)`.
    fn bases_for_rank_file(&self, rank: u32, file: Name) -> &[(u32, Name, Name)] {
        let from = self.by_rank_file.partition_point(|&(r, f, _)| (r, f) < (rank, file));
        let rest = self.by_rank_file.get(from..).unwrap_or(&[]);
        let len = rest.partition_point(|&(r, f, _)| (r, f) == (rank, file));
        rest.get(..len).unwrap_or(&[])
    }

    /// Sorted, deduplicated `(file, name)` entries for `file` in `O(log T)`.
    fn bases_for_file(&self, file: Name) -> &[(Name, Name)] {
        let from = self.by_file.partition_point(|&(f, _)| f < file);
        let rest = self.by_file.get(from..).unwrap_or(&[]);
        let len = rest.partition_point(|&(f, _)| f == file);
        rest.get(..len).unwrap_or(&[])
    }

    /// True iff any entered row exists for `(rank, file)` (`O(log R)`).
    fn has_rank_file(&self, rank: u32, file: Name) -> bool {
        !self.bases_for_rank_file(rank, file).is_empty()
    }
}

/// Pre-indexed non-data outlines sorted by `(path, outline_index)` for `O(log O)` lookup matching
/// [`crate::engine_body_plan::outline_at_path`], replacing the `O(F_total * O)` linear scan in
/// [`BodiesStage::groups`].
fn build_outlined_by_path<'o>(
    outlined: &'o [Outlined<'_>],
    alloc: blaze_own::Alloc<'static>,
) -> Scratch<'static, (&'o [u8], usize)> {
    let mut index: Scratch<'static, (&'o [u8], usize)> = with alloc = alloc { Scratch::with_capacity(outlined.len()) };
    for (at, one) in outlined.iter().enumerate() {
        if !crate::data_include::is_data(one.edition) {
            with alloc = alloc { index.push((one.path.as_slice(), at)); }
        }
    }
    index.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
    index
}

/// `O(log O)` lookup equivalent to [`crate::engine_body_plan::outline_at_path`] over
/// [`build_outlined_by_path`].
fn outline_at_path_indexed(
    outlined: &[Outlined<'_>],
    by_path: &[(&[u8], usize)],
    path: &[u8],
    reach: &[Name],
) -> Option<usize> {
    let from = by_path.partition_point(|&(p, _)| p < path);
    let mut first = None;
    for &(p, at) in by_path.get(from..).unwrap_or(&[]) {
        if p != path {
            break;
        }
        if outlined.get(at).map_or(false, |one| reach.binary_search(&one.name).is_ok()) {
            return Some(at);
        }
        first.get_or_insert(at);
    }
    first
}

/// Compact `Sync` projection of [`Reach`] for owed files alone, used by parallel member-setup
/// workers on the rare cross-edition fallback path (`records.with_outline`).
struct SyncOwedReach {
    /// `(view, test_atom)` indexed by rank `0..reach.len()`.
    units: Vec<(ViewKey, blaze_expand::Tri), SharedAlloc<'static>>,
    /// `(file, rank)` sorted by `(file, rank)` for the phase's owed files only.
    file_ranks: Vec<(Name, u32), SharedAlloc<'static>>,
}

impl SyncOwedReach {
    fn build(reach: &Reach, outlined: &[Outlined<'_>], owed: &[u32], alloc: SharedAlloc<'static>) -> Self {
        let len = usize::try_from(reach.len()).unwrap_or(0);
        let mut units: Vec<(ViewKey, blaze_expand::Tri), SharedAlloc<'static>> = Vec::with_capacity_in(len, alloc);
        for rank in 0..reach.len() {
            if let Some(u) = reach.unit(rank) {
                units.push((u.view, u.test_atom));
            }
        }
        let mut file_ranks: Vec<(Name, u32), SharedAlloc<'static>> = Vec::new_in(alloc);
        for &outline_at in owed.iter() {
            if let Some(one) = usize::try_from(outline_at).ok().and_then(|at| outlined.get(at)) {
                file_ranks.extend_from_slice(reach.ranks(one.name));
            }
        }
        file_ranks.sort_unstable();
        file_ranks.dedup();
        Self { units, file_ranks }
    }

    fn view_in(
        &self,
        file: Name,
        cut: crate::engine_plan_cfg::Cut,
        rank: u32,
        views: &mut CapVec<ViewKey>,
    ) -> Option<blaze_drive::view::UnitView> using alloc: blaze_own::Alloc<'_> {
        let from = self.file_ranks.partition_point(|&(f, _)| f < file);
        let rest = self.file_ranks.get(from..).unwrap_or(&[]);
        let ranks = &rest[..rest.partition_point(|&(f, _)| f == file)];
        views.clear();
        let mut at = None;
        for &(_, r) in ranks {
            let Some(&(view, test_atom)) = usize::try_from(r).ok().and_then(|i| self.units.get(i)) else {
                continue;
            };
            if cut.cuts(test_atom) {
                continue;
            }
            if r == rank {
                at = Some(views.len());
            }
            views.push(view);
        }
        at.map(|idx| Production::view_of(views, idx))
    }
}

/// Entry label stored as a static literal or byte span inside [`MemberTookBuf::text`].
#[derive(Clone, Copy)]
enum RawLabel {
    Static(&'static str),
    Text { from: usize, to: usize },
}

/// Entry `Unplaced` label slot stored as a static literal or byte span inside [`MemberTookBuf::text`].
#[derive(Clone, Copy)]
enum RawUnplaced {
    None,
    Static { label: &'static str, words: &'static str },
    Text { from: usize, to: usize, words: &'static str },
}

/// Compact `Send`-safe [`Took`] entry produced by a member-setup worker, indexing into its owning
/// [`MemberTookBuf`]'s contiguous buffers (zero per-entry heap allocations, zero `.leak_static()`).
struct RawTook {
    name: Name,
    label: RawLabel,
    item: Result<(u32, usize, usize), &'static str>,
    chain: u64,
    file: u32,
    range: blaze_surface::Range,
    written_from: usize,
    written_to: usize,
    unit: u32,
    costs_from: usize,
    costs_to: usize,
    asked_from: usize,
    asked_to: usize,
}

/// Contiguous per-member scratch buffers for all `Took` entries of one visited member.
/// Materialized into the request `frame: &'f Frame` in one batch per member during deterministic
/// merge, then dropped immediately (0 `.leak_static()` calls).
struct MemberTookBuf {
    text: blaze_own::String<SharedAlloc<'static>>,
    keys: Vec<ItemKey, SharedAlloc<'static>>,
    written: Vec<RawUnplaced, SharedAlloc<'static>>,
    costs: Vec<u32, SharedAlloc<'static>>,
    asked: Vec<blaze_typeck::ItemKey, SharedAlloc<'static>>,
    entries: Vec<RawTook, SharedAlloc<'static>>,
}

impl MemberTookBuf {
    fn new(alloc: SharedAlloc<'static>) -> Self {
        Self {
            text: blaze_own::String::new_in(alloc),
            keys: Vec::new_in(alloc),
            written: Vec::new_in(alloc),
            costs: Vec::new_in(alloc),
            asked: Vec::new_in(alloc),
            entries: Vec::new_in(alloc),
        }
    }

    fn push_str(&mut self, s: &str) -> (usize, usize) {
        let from = self.text.len();
        self.text.push_str(s);
        (from, self.text.len())
    }

    fn materialize_into_frame<'f>(
        &self,
        frame: &'f Frame,
        took: &mut Vec<Took<'f>, blaze_own::Alloc<'static>>,
    ) -> Result<(), EngineCheckError> {
        if self.entries.is_empty() {
            return Ok(());
        }
        let text_bytes: &'f [u8] = if self.text.is_empty() {
            &[]
        } else {
            frame.alloc_slice_copy(self.text.as_bytes())
        };
        let text_str: &'f str = core::str::from_utf8(text_bytes).unwrap_or("");
        let keys_slice: &'f [ItemKey] = if self.keys.is_empty() {
            &[]
        } else {
            frame.alloc_slice_copy(&self.keys)
        };
        let costs_slice: &'f [u32] = if self.costs.is_empty() {
            &[]
        } else {
            frame.alloc_slice_copy(&self.costs)
        };
        let asked_slice: &'f [blaze_typeck::ItemKey] = if self.asked.is_empty() {
            &[]
        } else {
            frame.alloc_slice_copy(&self.asked)
        };
        let written_slice: &'f [Option<Unplaced<'f>>] = if self.written.is_empty() {
            &[]
        } else {
            let mut built: Vec<Option<Unplaced<'f>>, &'f Frame> = Vec::with_capacity_in(self.written.len(), frame);
            for &slot in self.written.iter() {
                built.push(match slot {
                    RawUnplaced::None => None,
                    RawUnplaced::Static { label, words } => Some(Unplaced { label, words }),
                    RawUnplaced::Text { from, to, words } => {
                        let label = text_str.get(from..to).unwrap_or("");
                        Some(Unplaced { label, words })
                    }
                });
            }
            built.into_bump_slice()
        };
        for raw in self.entries.iter() {
            let label: &'f str = match raw.label {
                RawLabel::Static(s) => s,
                RawLabel::Text { from, to } => text_str.get(from..to).unwrap_or(""),
            };
            let item = match raw.item {
                Ok((group_at, from, to)) => Ok((group_at, keys_slice.get(from..to).unwrap_or(&[]))),
                Err(why) => Err(why),
            };
            let written = written_slice.get(raw.written_from..raw.written_to).unwrap_or(&[]);
            let costs = costs_slice.get(raw.costs_from..raw.costs_to).unwrap_or(&[]);
            let asked = asked_slice.get(raw.asked_from..raw.asked_to).unwrap_or(&[]);
            EngineCheckError::push(
                took,
                Took {
                    name: raw.name,
                    label,
                    item,
                    place: Place { chain: raw.chain, file: raw.file, item: raw.range, written },
                    unit: raw.unit,
                    costs,
                    asked,
                },
                "the bodies found in their crates' records (engine_bodies.rs `groups`)",
            )?;
        }
        Ok(())
    }
}

/// Terminal outcome of one parallel member-setup job.
enum MemberJobStatus {
    Ok,
    Stopped,
    RowOpenFailed(crate::engine_member_rows::RowRefused),
    CutFailed(crate::engine_plan_cfg::CutError),
    MissingOutline,
    OutlineFailed(crate::engine_tasks::DataDigestError),
    EnvironmentFailed(blaze_build_script::outputs::RecordError),
    FrameReserveFailed,
    Panicked,
}

/// One owed-file claim produced by a member-setup worker; when `needs_file_cells` is true, the
/// coordinator attaches `cells_of(&[own_name, file])` in `frame` during deterministic merge.
struct WorkerFileClaim<'f> {
    file: Name,
    unit: u32,
    is: FileIs,
    reads: &'f [CellId],
    needs_file_cells: bool,
}

/// Read-only specification of one visited member executed in Stage 2 of [`BodiesStage::groups`].
struct MemberJob<'f, 'r, 'snap> {
    member: usize,
    unit: u32,
    group_at: Option<u32>,
    own_name: Name,
    items_proof: blaze_scope::items_record::VerifiedItems<'r>,
    own_cells: &'f [CellId],
    own_rank: Option<u32>,
    row_key: Key,
    stored_bytes: Option<&'snap [u8]>,
    probed_damaged: bool,
    owed_files: Vec<(u32, u32), SharedAlloc<'static>>,
}

/// Per-member output returned by a Stage 2 worker and merged on the coordinator in ascending
/// member order (rule 25).
struct MemberJobOut<'f> {
    status: MemberJobStatus,
    members_opened: u32,
    files_listed: u32,
    entries_keyed: u64,
    rows: crate::engine_member_rows::RowCounts,
    put_row_bytes: Option<Vec<u8, SharedAlloc<'static>>>,
    kept: bool,
    has_row: bool,
    uncovered: u32,
    named: Vec<blaze_own::String<SharedAlloc<'static>>, SharedAlloc<'static>>,
    file_claims: Vec<WorkerFileClaim<'f>, SharedAlloc<'static>>,
    took_buf: MemberTookBuf,
    opened_ns: u64,
    listing_ns: u64,
    listing_list_ns: u64,
    listing_chains_ns: u64,
}

impl<'f> MemberJobOut<'f> {
    fn empty(status: MemberJobStatus, alloc: SharedAlloc<'static>) -> Self {
        Self {
            status,
            members_opened: 0,
            files_listed: 0,
            entries_keyed: 0,
            rows: crate::engine_member_rows::RowCounts::default(),
            put_row_bytes: None,
            kept: false,
            has_row: false,
            uncovered: 0,
            named: Vec::new_in(alloc),
            file_claims: Vec::new_in(alloc),
            took_buf: MemberTookBuf::new(alloc),
            opened_ns: 0,
            listing_ns: 0,
            listing_list_ns: 0,
            listing_chains_ns: 0,
        }
    }
}

/// Shared read-only context borrowed by all Stage 2 member-setup workers.
struct MemberSetupCtx<'s, 'f, 'r, 'snap> {
    root: &'s Dir<ReadWrite>,
    fs: &'s bstd::fs::Fs,
    packs: &'s crate::body_types::SyncLazyTrees<'f>,
    corrected: &'s [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    list: &'s blaze_world::crate_list::CrateList<'static>,
    groups: &'s [Group<'f, 'r>],
    outlined: &'s [Outlined<'s>],
    has_unread_outlines: bool,
    unread_digests: Option<&'s [(blaze_own::String<SharedAlloc<'static>>, ContentId)]>,
    setup_records: &'s LazyScopeRecords<'snap>,
    setup_dep_files: &'s DependencyFiles,
    snapshot: &'snap StoreSnapshot,
    expansion_keys: &'s SharedSet<Key, SharedAlloc<'static>>,
    board: &'s crate::engine_status::Board<'s>,
    clock: &'s Clock,
    heap: &'static blaze_own::Heap,
    rows_index: &'s RowsIndex,
    entered: &'s [Name],
    owed_reach: Option<&'s SyncOwedReach>,
    silent_absent: bool,
}

/// Executes one visited member's `open_stretch_records`, `MemberRow` open/make, `list_owed_files`,
/// and owed-file entry matching into a worker-local [`MemberJobOut`] using reusable `member_frame`.
fn execute_member_job<'f, 'r, 'snap>(
    cx: &Cx,
    ctx: &MemberSetupCtx<'_, 'f, 'r, 'snap>,
    job: &MemberJob<'f, 'r, 'snap>,
    member_frame: &Frame,
) -> MemberJobOut<'f> {
    let shared = ctx.heap.shared();
    let worker_g = ctx.heap.alloc();
    let mut out = MemberJobOut::empty(MemberJobStatus::Ok, shared);
    let mut member_mark = ctx.clock.now();

    if ctx.board.stopping().is_some() {
        out.status = MemberJobStatus::Stopped;
        return out;
    }

    let group = job.group_at.and_then(|at| usize::try_from(at).ok()).and_then(|at| ctx.groups.get(at));
    let stretch_bump = StretchBump::from_stretch(blaze_own::Bump::of(member_frame));
    let env = match env_in(group.and_then(|group| group.env), stretch_bump) {
        Ok(env) => env,
        Err(why) => {
            out.status = MemberJobStatus::EnvironmentFailed(why);
            return out;
        }
    };
    let opened = group.map(|group| {
        open_stretch_records(
            cx,
            ctx.root,
            group.scope(ctx.setup_records, ctx.heap),
            &group.columns,
            ctx.setup_records.names,
            ctx.list,
            (ctx.packs, ctx.fs).into(),
            ctx.outlined,
            ctx.has_unread_outlines,
            ctx.unread_digests,
            ctx.setup_dep_files,
            ctx.corrected,
            ctx.procs,
            env,
            ctx.snapshot,
            ctx.expansion_keys,
            None,
            ctx.clock,
            member_frame,
            stretch_bump,
            worker_g,
        )
    });
    if opened.is_some() {
        out.members_opened = 1;
    }
    let records = opened.as_ref().map(|o| o.records);
    let expansions = group.and_then(|group| group.crates.own()).map(|own| own.records.expansions);

    let stored_open = match (job.stored_bytes, job.probed_damaged) {
        (Some(_), true) => Some(Err(())),
        (Some(bytes), false) => Some(crate::engine_member_rows::open(bytes, worker_g).map_err(|_| ())),
        (None, _) => None,
    };

    let mut made_row_bytes: Option<Vec<u8, SharedAlloc<'static>>> = None;
    let mut should_put_row = false;
    {
        let row = match (stored_open, records) {
            (Some(Ok(row)), Some(_) | None) => {
                out.rows.read = 1;
                out.kept = true;
                #[cfg(test)]
                if let Some(records) = records {
                    let made = crate::engine_member_rows::make(records, expansions.as_ref(), member_frame, worker_g);
                    let mut fresh = with alloc = worker_g { Scratch::new() };
                    let mut read = with alloc = worker_g { Scratch::new() };
                    crate::engine_member_rows::encode(&made, &mut |chunk| with alloc = worker_g { fresh.extend_from_slice(chunk) });
                    crate::engine_member_rows::encode(&row, &mut |chunk| with alloc = worker_g { read.extend_from_slice(chunk) });
                    if fresh != read {
                        out.rows.unequal = 1;
                    }
                }
                Some(row)
            }
            (stored, Some(records)) => {
                if ctx.board.stopping().is_some() {
                    out.status = MemberJobStatus::Stopped;
                    return out;
                }
                let damaged = matches!(stored, Some(Err(())));
                let made = crate::engine_member_rows::make(records, expansions.as_ref(), member_frame, worker_g);
                let mut bytes: Vec<u8, SharedAlloc<'static>> = Vec::new_in(shared);
                crate::engine_member_rows::encode(&made, &mut |chunk| bytes.extend_from_slice(chunk));
                made_row_bytes = Some(bytes);
                if damaged {
                    out.rows.damaged = 1;
                } else {
                    out.kept = true;
                    should_put_row = true;
                }
                out.rows.made = 1;
                let encoded_slice = made_row_bytes.as_deref().unwrap_or(&[]);
                match crate::engine_member_rows::open(encoded_slice, worker_g) {
                    Ok(row) => Some(row),
                    Err(why) => {
                        out.status = MemberJobStatus::RowOpenFailed(why);
                        return out;
                    }
                }
            }
            (_, None) => None,
        };

        if let Some(row) = row.as_ref() {
            out.has_row = true;
            out.uncovered = row.uncovered;
            out.named.reserve(row.named.len());
            for label in row.named.iter() {
                out.named.push(blaze_own::String::from_str_in(label, shared));
            }
        }
        out.opened_ns = lap(ctx.clock, &mut member_mark);

        if ctx.board.stopping().is_some() {
            out.status = MemberJobStatus::Stopped;
            return out;
        }

        if let (false, Some(records), Some(row)) = (job.owed_files.is_empty(), records, row) {
            let mut list_mark = ctx.clock.now();
            let items = ItemsRecord::from_verified(job.items_proof, worker_g);
            let mut owed_in: Scratch<'static, u32> = with alloc = worker_g { Scratch::with_capacity(job.owed_files.len()) };
            with alloc = worker_g { owed_in.extend_from_iter(job.owed_files.iter().map(|(file, _)| *file)); }
            if owed_in.len() > 1 {
                owed_in.sort_unstable();
                owed_in.dedup();
            }
            let mine = with alloc = worker_g { list_owed_files(records, &items, &owed_in) };
            let cfg_version = NamesSource::has_feature(records, 0, "cfg_version").unwrap_or(false);
            let cfg = NamesSource::cfg_atoms(records, 0).map(|atoms| blaze_scope::task::Cfg::from_atoms(atoms, worker_g).with_cfg_version(cfg_version));
            let written_index = row.written_index(worker_g);
            out.listing_list_ns = lap(ctx.clock, &mut list_mark);

            let root_path = ctx.list.root(job.member).strip_prefix("/0/").unwrap_or(ctx.list.root(job.member));
            let mut member_lens: Option<Scratch<'static, (ItemKey, u32)>> = None;
            let group_at = job.group_at.unwrap_or(u32::MAX);
            let blocks = &row.blocks;
            let block_locals = &row.block_locals;

            // Reusable per-entry scratch buffers (allocated once per member, cleared per entry).
            let mut label_scratch: blaze_own::String<blaze_own::Alloc<'static>> = blaze_own::String::new_in(worker_g);
            let mut entry_keys: Scratch<'static, ItemKey> = with alloc = worker_g { Scratch::new() };
            let mut entry_written: Scratch<'static, RawUnplaced> = with alloc = worker_g { Scratch::new() };
            let mut entry_called: Scratch<'static, blaze_typeck::ItemKey> = with alloc = worker_g { Scratch::new() };
            let mut block_queue: Scratch<'static, ItemKey> = with alloc = worker_g { Scratch::new() };
            let mut own_keys_buf: Scratch<'static, ItemKey> = with alloc = worker_g { Scratch::new() };
            let mut views: Scratch<'static, blaze_drive::view::ViewKey> = with alloc = worker_g { Scratch::new() };
            let mut matched: Scratch<'static, (u32, blaze_surface::Item, bool, Name, ContentId)> = with alloc = worker_g { Scratch::new() };
            let mut wanted_entries: Scratch<'static, u32> = with alloc = worker_g { Scratch::new() };
            out.file_claims.reserve(job.owed_files.len());

            for &(file, outline_at) in job.owed_files.iter() {
                if ctx.board.stopping().is_some() {
                    out.status = MemberJobStatus::Stopped;
                    return out;
                }
                let Some(file_outline) = ctx.outlined.get(bstd::int::idx(outline_at)) else {
                    out.status = MemberJobStatus::MissingOutline;
                    return out;
                };
                let file_name = file_outline.name;
                let root_file = file_outline.path.as_slice() == root_path.as_bytes();
                let file_written = written_index.for_file(file);
                let from = mine.partition_point(|l| l.entry.map(|(f, _)| f) < Some(file));
                let run = &mine[from..];
                let run = &run[..run.partition_point(|l| l.entry.map(|(f, _)| f) == Some(file))];
                out.files_listed = out.files_listed.saturating_add(1);
                out.file_claims.push(WorkerFileClaim {
                    file: file_name,
                    unit: job.unit,
                    is: FileIs::Held,
                    reads: job.own_cells,
                    needs_file_cells: false,
                });

                let took_buf = &mut out.took_buf;
                let (chains_ns, entries_keyed) = (&mut out.listing_chains_ns, &mut out.entries_keyed);
                let mut push_entry = |entry: u32,
                                      item: &blaze_surface::Item,
                                      body: bool,
                                      name: Name,
                                      chain: ContentId,
                                      text: &str,
                                      own_keys: Result<&[ItemKey], &'static str>,
                                      max_steps: usize,
                                      parent_item: &dyn Fn(blaze_surface::ItemIndex) -> Option<blaze_surface::Item>,
                                      item_len: &dyn Fn(blaze_surface::ItemIndex) -> u32,
                                      file_cfg: Option<(u32, bool)>,
                                      eval_attrs: &dyn Fn(&blaze_surface::Item, blaze_own::Alloc<'static>) -> Option<(u32, bool)>| {
                    let at_written = file_written.at_entry(entry);
                    let by = at_written.first().map(|w| w.3.by);
                    let shown = crate::item_name::shown_name(item, text);
                    label_scratch.clear();
                    let raw_label = match (shown.is_empty(), by) {
                        (false, _) => {
                            label_scratch.push_str(shown);
                            let (from, to) = took_buf.push_str(shown);
                            RawLabel::Text { from, to }
                        }
                        (true, Some(by)) => {
                            label_scratch.push_str("{the expansion of `");
                            label_scratch.push_str(by);
                            label_scratch.push_str("!`}");
                            let (from, to) = took_buf.push_str(label_scratch.as_str());
                            RawLabel::Text { from, to }
                        }
                        (true, None) => {
                            label_scratch.push_str("{a macro call}");
                            RawLabel::Static("{a macro call}")
                        }
                    };
                    let entry_label = label_scratch.as_str();

                    entry_keys.clear();
                    entry_written.clear();
                    let own = match own_keys {
                        Err(why) => Err(why),
                        Ok(own_body_keys) => 'own: {
                            for &key in own_body_keys.iter() {
                                with alloc = worker_g { entry_keys.push(key); }
                                with alloc = worker_g { entry_written.push(RawUnplaced::None); }
                            }
                            for &(_, _, _, w) in at_written.iter() {
                                match w.key {
                                    Some(key) => {
                                        with alloc = worker_g { entry_keys.push(key); }
                                        let (from, to) = took_buf.push_str(w.label);
                                        with alloc = worker_g { entry_written.push(RawUnplaced::Text {
                                            from,
                                            to,
                                            words: crate::body_types::covered::WRITTEN_UNPLACED,
                                        }); }
                                    }
                                    None => break 'own Err("a member a macro wrote has no key of its own in its crate's records"),
                                }
                            }
                            let taken_above = body && entry_keys.is_empty() && {
                                let mut up = item.parent;
                                let mut steps = 0usize;
                                let mut taken = false;
                                while let Some(p) = up {
                                    if file_written.has_entry(p.0) {
                                        taken = true;
                                        break;
                                    }
                                    steps += 1;
                                    if steps > max_steps {
                                        break;
                                    }
                                    up = parent_item(p).and_then(|e| e.parent);
                                }
                                taken
                            };
                            if body && entry_keys.is_empty() && !taken_above {
                                match absent_entry_with(records, item, text, root_file, max_steps, parent_item, file_cfg, eval_attrs, ctx.silent_absent, worker_g) {
                                    Ok(key) => {
                                        with alloc = worker_g { entry_keys.push(key); }
                                        with alloc = worker_g { entry_written.push(RawUnplaced::Static {
                                            label: REPLACED_MAIN,
                                            words: crate::body_types::covered::WRITTEN_UNPLACED,
                                        }); }
                                    }
                                    Err(why) => break 'own Err(why),
                                }
                            }
                            Ok(())
                        }
                    };

                    let costs_from = took_buf.costs.len();
                    let found = match (own, blocks) {
                        (Err(why), _) => Err(why),
                        (Ok(()), Err(why)) if !entry_keys.is_empty() => Err(why.words()),
                        (Ok(()), _) => {
                            if let Ok(blocks) = blocks {
                                let owners = entry_keys.len();
                                for at_owner in 0..owners {
                                    let owner = entry_keys[at_owner];
                                    let from = blocks.partition_point(|b| b.owner < owner);
                                    for b in blocks[from..].iter().take_while(|b| b.owner == owner) {
                                        let text_from = took_buf.text.len();
                                        BlockLabel { entry: entry_label, name: b.name }.append(&mut took_buf.text);
                                        let text_to = took_buf.text.len();
                                        with alloc = worker_g { entry_keys.push(b.key); }
                                        with alloc = worker_g { entry_written.push(RawUnplaced::Text {
                                            from: text_from,
                                            to: text_to,
                                            words: crate::body_types::covered::BLOCK_UNPLACED,
                                        }); }
                                    }
                                }
                            }
                            for (k, key) in entry_keys.iter().enumerate() {
                                let own_body = matches!(entry_written.get(k), None | Some(RawUnplaced::None));
                                took_buf.costs.push(if own_body {
                                    item.range.len().max(MIN_BODY_BYTES)
                                } else {
                                    text_bytes(&items, &mut member_lens, item_len, file, *key, worker_g)
                                });
                            }
                            let keys_from = took_buf.keys.len();
                            took_buf.keys.extend_from_slice(&entry_keys);
                            Ok((group_at, keys_from, took_buf.keys.len()))
                        }
                    };
                    let costs_to = took_buf.costs.len();
                    let written_from = took_buf.written.len();
                    took_buf.written.extend_from_slice(&entry_written);
                    let written_to = took_buf.written.len();

                    entry_called.clear();
                    if let Ok((_, keys_from, keys_to)) = found {
                        let keys = took_buf.keys.get(keys_from..keys_to).unwrap_or(&[]);
                        with alloc = worker_g { asked_keys(records, keys, &mut entry_called); }
                        if !block_locals.is_empty() {
                            let krate = items.key();
                            block_queue.clear();
                            with alloc = worker_g { block_queue.extend_from_slice(keys); }
                            let mut alias_indexes = None;
                            let mut head = 0usize;
                            let limit = block_locals.len().saturating_add(keys.len());
                            while head < block_queue.len() && head < limit {
                                let owner = block_queue[head];
                                head += 1;
                                let block = crate::body_types::covered::block_key(krate, owner);
                                let from = block_locals.partition_point(|(exp, _)| *exp < block);
                                for &(_, alias) in block_locals[from..].iter().take_while(|(exp, _)| *exp == block) {
                                    // Most entries never see a block alias. Build the two indexes
                                    // only at the first one and keep the queue's source order.
                                    let (queued_blocks, called_keys) = alias_indexes.get_or_insert_with(|| (
                                        blaze_hash::HashSet::from_iter_in(keys.iter().copied(), worker_g),
                                        blaze_hash::HashSet::from_iter_in(entry_called.iter().copied(), worker_g),
                                    ));
                                    let asked_alias = blaze_ladder::front2::keys::asked_key(records, alias);
                                    if called_keys.insert(asked_alias) {
                                        with alloc = worker_g { entry_called.push(asked_alias); }
                                    }
                                    if let Some((alias_text, atoms)) = NamesSource::text_of(records, alias)
                                        .and_then(|text| NamesSource::cfg_atoms(records, 0).map(|atoms| (text, atoms)))
                                    {
                                        if let Ok(walk) = blaze_ladder::front2::nested_exports::walk_every(
                                            blaze_ladder::front2::nested_exports::Top {
                                                text: alias_text.text,
                                                name: NamesSource::name_of(records, alias).unwrap_or("_"),
                                                library: Some((krate, alias)),
                                            },
                                            None,
                                            blaze_ladder::front2::nested_exports::Reading {
                                                edition: items.edition(),
                                                atoms,
                                                cfg_version,
                                                alloc: worker_g,
                                            },
                                        ) {
                                            for local in walk.locals.iter() {
                                                if let Ok(local_key) = local.key {
                                                    let asked_local = blaze_ladder::front2::keys::checker_of(local_key);
                                                    if called_keys.insert(asked_local) {
                                                        with alloc = worker_g { entry_called.push(asked_local); }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    if queued_blocks.insert(alias) {
                                        with alloc = worker_g { block_queue.push(alias); }
                                    }
                                }
                            }
                        }
                    }
                    let asked_from = took_buf.asked.len();
                    took_buf.asked.extend_from_slice(&entry_called);
                    let asked_to = took_buf.asked.len();

                    took_buf.entries.push(RawTook {
                        name,
                        label: raw_label,
                        item: found,
                        chain: work::item_chain_word(chain),
                        file,
                        range: item.range,
                        written_from,
                        written_to,
                        unit: job.unit,
                        costs_from,
                        costs_to,
                        asked_from,
                        asked_to,
                    });
                };

                let read = match (records.file_now(0, file), NamesSource::edition_of(records, 0)) {
                    (Some(text), Some(edition)) => {
                        let file_edition = work::FileEdition { syntax: edition, blaze: records.blaze_edition(0) };
                        let same_edition = Some(file_outline)
                            .filter(|one| one.edition == file_edition.byte())
                            .and_then(|one| one.made.as_ref().ok());
                        if let Some(outline_record) = same_edition {
                            let view = match crate::engine_tasks::outline_items(outline_record) {
                                Ok(view) => view,
                                Err(why) => {
                                    out.status = MemberJobStatus::OutlineFailed(why);
                                    return out;
                                }
                            };
                            // `RowsIndex` already holds sorted, deduplicated entered bases for
                            // `(rank, file_name)` (derived from `task_rows` over this exact
                            // `outline_record`, `file_cuts`, and `plan_reach`), eliminating both
                            // the `O(F * R)` linear scan and redundant cut and view lookups.
                            matched.clear();
                            let match_base = |base: Name, matched: &mut Scratch<'static, (u32, blaze_surface::Item, bool, Name, ContentId)>| {
                                let Ok(part_at) = outline_record.parts.binary_search_by_key(&base, |part| part.name) else {
                                    return;
                                };
                                let Some(part) = outline_record.parts.get(part_at) else { return };
                                if !matches!(part.locate, Locate::Source(_)) {
                                    return;
                                }
                                let place = part.place;
                                let mut lo = 0usize;
                                let mut hi = view.len();
                                while lo < hi {
                                    let mid = lo + (hi - lo) / 2;
                                    let mid_idx = blaze_surface::ItemIndex(u32::try_from(mid).unwrap_or(u32::MAX));
                                    let start = view.item(mid_idx).map_or(u32::MAX, |e| e.item.range.start);
                                    if start < place {
                                        lo = mid + 1;
                                    } else {
                                        hi = mid;
                                    }
                                }
                                for entry in lo..view.len() {
                                    let entry_u32 = u32::try_from(entry).unwrap_or(u32::MAX);
                                    let idx = blaze_surface::ItemIndex(entry_u32);
                                    let Some(found_item) = view.item(idx) else { break };
                                    if found_item.item.range.start != place {
                                        break;
                                    }
                                    let item = found_item.item;
                                    let body = work::checked_body_view(view, &item).is_some();
                                    if !body && !work::expansion_entry_view(view, &item, text) {
                                        continue;
                                    }
                                    let chain = crate::signature::stored_chain(view, idx);
                                    let name = work::body_name_from_chain(file_name, chain);
                                    if name != base {
                                        continue;
                                    }
                                    with alloc = worker_g { matched.push((entry_u32, item, body, name, chain)); }
                                    break;
                                }
                            };
                            match job.own_rank {
                                Some(rank) => {
                                    for &(_, _, base) in ctx.rows_index.bases_for_rank_file(rank, file_name) {
                                        match_base(base, &mut matched);
                                    }
                                }
                                None => {
                                    for &(_, base) in ctx.rows_index.bases_for_file(file_name) {
                                        match_base(base, &mut matched);
                                    }
                                }
                            }
                            matched.sort_unstable_by_key(|row| row.0);
                            crate::guarded::dedup_sorted_by_key(&mut matched, |row| row.0);
                            wanted_entries.clear();
                            with alloc = worker_g { wanted_entries.extend_from_iter(matched.iter().filter(|row| row.2).map(|row| row.0)); }
                            let mut chain_mark = ctx.clock.now();
                            let chains = index_view_by_chain(file, run, view, Some(&wanted_entries), &crate::signature::stored_chain, worker_g);
                            *chains_ns = chains_ns.saturating_add(lap(ctx.clock, &mut chain_mark));
                            *entries_keyed = entries_keyed.saturating_add(chains.as_ref().map_or(0, |by| u64::try_from(by.rows().len()).unwrap_or(u64::MAX)));
                            let parent_item = |p: blaze_surface::ItemIndex| view.item(p).map(|e| e.item);
                            let item_len = |idx: blaze_surface::ItemIndex| view.item(idx).map_or(0, |e| e.item.range.len());
                            let cfg_ref = cfg.as_ref();
                            let file_cfg = cfg_ref.map(|cfg| {
                                let mut attrs = blaze_scope::task::Attrs::new_in(worker_g);
                                let mut stack = blaze_scope::GuardedVec::new_in(worker_g);
                                for attr in view.file_attrs() {
                                    if attr.kind == blaze_surface::AttrKind::Doc {
                                        continue;
                                    }
                                    if let Some(written) = text.get(attr.range.to_usize()) {
                                        cfg.attr(&mut attrs, blaze_scope::task::strip_attr(written), &mut stack);
                                    }
                                }
                                (attrs.cfg_unread, attrs.cfg_ok)
                            });
                            let eval_attrs = |entry_item: &blaze_surface::Item, alloc: blaze_own::Alloc<'static>| {
                                let cfg = cfg_ref?;
                                let mut attrs = blaze_scope::task::Attrs::new_in(alloc);
                                let mut stack = blaze_scope::GuardedVec::new_in(alloc);
                                for attr in view.attrs(entry_item) {
                                    if attr.kind == blaze_surface::AttrKind::Doc {
                                        continue;
                                    }
                                    cfg.attr(&mut attrs, blaze_scope::task::strip_attr(entry_item.text(text, attr.range)), &mut stack);
                                }
                                Some((attrs.cfg_unread, attrs.cfg_ok))
                            };
                            for &(entry_u32, ref item, body, name, chain) in matched.iter() {
                                own_keys_buf.clear();
                                let own_keys = match &chains {
                                    Err(_) => Err("its file's bodies could not be indexed by their outline entries (front2 project_records.rs `index_outlined_by_chain`)"),
                                    Ok(by) => {
                                        let mut missing = false;
                                        if body {
                                            for listed in by.all(file, chain) {
                                                match crate::body_types::covered::body_key(records, listed) {
                                                    Some(key) => with alloc = worker_g { own_keys_buf.push(key) },
                                                    None => {
                                                        missing = true;
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                        if missing {
                                            Err("a member the records list has no key of its own")
                                        } else {
                                            Ok(own_keys_buf.as_slice())
                                        }
                                    }
                                };
                                push_entry(entry_u32, item, body, name, chain, text, own_keys, view.len(), &parent_item, &item_len, file_cfg, &eval_attrs);
                            }
                            true
                        } else {
                            // Cross-edition shared file (rare): file was planned under a different
                            // edition than crate 0's, so outline in crate 0's edition.
                            let file_cuts = match job.own_rank {
                                Some(_) => match crate::engine_plan_cfg::file_cuts(file_outline, worker_g) {
                                    Ok(cuts) => cuts,
                                    Err(why) => {
                                        out.status = MemberJobStatus::CutFailed(why);
                                        return out;
                                    }
                                },
                                None => None,
                            };
                            records.with_outline(file, worker_g, &mut |text, outline| {
                                let mut chain_mark = ctx.clock.now();
                                let chains = index_outlined_by_chain(file, run, text, outline, &blaze_zir::item_chain, worker_g);
                                *chains_ns = chains_ns.saturating_add(lap(ctx.clock, &mut chain_mark));
                                *entries_keyed = entries_keyed.saturating_add(chains.as_ref().map_or(0, |by| u64::try_from(by.rows().len()).unwrap_or(u64::MAX)));
                                let parent_item = |p: blaze_surface::ItemIndex| usize::try_from(p.0).ok().and_then(|i| outline.items().get(i)).copied();
                                let item_len = |idx: blaze_surface::ItemIndex| usize::try_from(idx.0).ok().and_then(|i| outline.items().get(i)).map_or(0, |e| e.range.len());
                                let cfg_ref = cfg.as_ref();
                                let file_cfg = cfg_ref.map(|cfg| {
                                    let attrs = blaze_scope::task::file_attrs(cfg, outline, text, worker_g);
                                    (attrs.cfg_unread, attrs.cfg_ok)
                                });
                                let eval_attrs = |entry_item: &blaze_surface::Item, alloc: blaze_own::Alloc<'static>| {
                                    let cfg = cfg_ref?;
                                    let attrs = blaze_scope::task::item_attrs(cfg, outline, entry_item, text, alloc);
                                    Some((attrs.cfg_unread, attrs.cfg_ok))
                                };
                                for (entry, item) in outline.items().iter().enumerate() {
                                    let body = work::checked_body(outline, item).is_some();
                                    if !body && !work::expansion_entry(outline, item, text) {
                                        continue;
                                    }
                                    let chain = blaze_zir::item_chain(outline, item, text);
                                    let name = work::body_name_from_chain(file_name, chain);
                                    let own_view = match (ctx.owed_reach, job.own_rank) {
                                        (Some(plan), Some(rank)) => {
                                            let cut = file_cuts.as_ref().map_or(crate::engine_plan_cfg::Cut::HOLDS, |cuts| cuts.of(item.range.start));
                                            let view = with alloc = worker_g { plan.view_in(file_name, cut, rank, &mut views) };
                                            match view {
                                                Some(v) => v,
                                                None => continue,
                                            }
                                        }
                                        (None, _) | (Some(_), None) => blaze_drive::view::UnitView::Base,
                                    };
                                    if ctx.entered.binary_search(&at_view(name, own_view)).is_err() {
                                        continue;
                                    }
                                    own_keys_buf.clear();
                                    let own_keys = match &chains {
                                        Err(_) => Err("its file's bodies could not be indexed by their outline entries (front2 project_records.rs `index_outlined_by_chain`)"),
                                        Ok(by) => {
                                            let mut missing = false;
                                            if body {
                                                for listed in by.all(file, chain) {
                                                    match crate::body_types::covered::body_key(records, listed) {
                                                        Some(key) => with alloc = worker_g { own_keys_buf.push(key) },
                                                        None => {
                                                            missing = true;
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            if missing {
                                                Err("a member the records list has no key of its own")
                                            } else {
                                                Ok(own_keys_buf.as_slice())
                                            }
                                        }
                                    };
                                    push_entry(u32::try_from(entry).unwrap_or(u32::MAX), item, body, name, chain, text, own_keys, outline.items().len(), &parent_item, &item_len, file_cfg, &eval_attrs);
                                }
                            })
                        }
                    }
                    (None, _) | (Some(_), None) => false,
                };
                if let Some(last) = out.file_claims.last_mut().filter(|_| !read) {
                    last.is = FileIs::Refused("its file's text could not be read through its crate's records");
                    last.needs_file_cells = true;
                }
            }
            out.listing_ns = lap(ctx.clock, &mut member_mark);
        }
    }

    if should_put_row {
        out.put_row_bytes = made_row_bytes;
    }
    out
}

/// Dynamic LPT worker loop for Stage 2 parallel member setup: reuses one bounded
/// [`SETUP_MEMBER_FRAME`] across stolen members and isolates any panic per member via
/// [`work::unwinding`] (rules 18, 20).
fn run_member_setup_worker<'f, 'r, 'snap>(
    cx: &Cx,
    ctx: &MemberSetupCtx<'_, 'f, 'r, 'snap>,
    jobs: &[MemberJob<'f, 'r, 'snap>],
    work_order: &[usize],
    cursor: &AtomicUsize,
    worker_out: &mut CachePadded<Vec<(usize, MemberJobOut<'f>), SharedAlloc<'static>>>,
) {
    let shared = ctx.heap.shared();
    let mut member_frame = match Frame::with_reserve(SETUP_MEMBER_FRAME, bstd::mem::Tag::Infer) {
        Ok(frame) => frame,
        Err(_) => {
            loop {
                let pos = cursor.fetch_add(1, Ordering::Relaxed);
                let Some(&job_idx) = work_order.get(pos) else { break };
                worker_out.push((job_idx, MemberJobOut::empty(MemberJobStatus::FrameReserveFailed, shared)));
            }
            return;
        }
    };
    loop {
        let pos = cursor.fetch_add(1, Ordering::Relaxed);
        let Some(&job_idx) = work_order.get(pos) else { break };
        let Some(job) = jobs.get(job_idx) else { break };
        member_frame.reset();
        if member_frame.committed() > STRETCH_KEEP {
            member_frame.trim(STRETCH_KEEP);
        }
        let result = match work::unwinding(|| execute_member_job(cx, ctx, job, &member_frame)) {
            Ok(out) => out,
            Err(work::Panicked) => MemberJobOut::empty(MemberJobStatus::Panicked, shared),
        };
        worker_out.push((job_idx, result));
    }
}

/// Deduplicated cell list covering the unit graph and each crate's `WHOLE` cell through `grains`.
fn scope_cells_of<'f>(
    graph_name: Name,
    grains: &ReadGrains<'_>,
    crates: &[Name],
    frame: &'f Frame,
    g: blaze_own::Alloc<'static>,
) -> &'f [CellId] {
    let mut ids: Scratch<'static, CellId> = with alloc = g { Scratch::new() };
    with alloc = g { ids.push(CellId { of: graph_name, cell: WHOLE }); }
    for one in crates.iter() {
        with alloc = g { ids.push(grains.place(CellId { of: *one, cell: WHOLE }, false)); }
    }
    ids.sort_unstable();
    ids.dedup();
    frame.alloc_slice_copy(&ids)
}

/// A held file's listing facts today, by its outline's name: a file with a head alone
/// (engine_member_rows.rs `FileHead::Head`, the part its row key reads), else none.
fn held_entries_now(outlined: &[Outlined<'_>], deferral: Deferral, slot: Name) -> Option<ContentId> {
    let at = outlined.binary_search_by(|one| one.name.cmp(&slot)).ok()?;
    let one = outlined.get(at)?;
    match deferral {
        Deferral::ByText => Some(one.outline_source),
        Deferral::Below | Deferral::NeverVisited => match crate::engine_member_rows::file_head_of(one) {
            crate::engine_member_rows::FileHead::Head(_) => Some(crate::engine_listing_record::entries_of(one)),
            crate::engine_member_rows::FileHead::Text(_) | crate::engine_member_rows::FileHead::NotOutlined => None,
        },
    }
}

/// Common member metadata shared between `DeferredMemberOut::Ready` and `DeferredMemberOut::FromJob`.
struct DeferredMemberRecord<'h> {
    place: u32,
    unit_val: crate::engine_body_plan::Unit,
    own_input: Input,
    row_key: Key,
    all_outlined: bool,
    whole: bool,
    cut_missing: Option<(Name, bool)>,
    held_kept: Covariant<'static, CapVec<crate::engine_members_record::Held<'h>>>,
    not_held_kept: Scratch<'static, Name>,
    reach: Scratch<'static, Name>,
}

/// Deferred `first_turn` member actions replayed in exact ascending member order after
/// Stage 2 workers finish, guaranteeing byte-identical `BLZMEMB`, `member_rows`, and
/// `uncovered_named` output (rule 25).
enum DeferredMemberOut<'h> {
    Stood {
        place: u32,
    },
    Refused {
        place: u32,
        unit_val: crate::engine_body_plan::Unit,
        why: crate::engine_members_record::RefusedWhy,
        reach: Scratch<'static, Name>,
    },
    Ready {
        record: DeferredMemberRecord<'h>,
        kept: bool,
        has_row: bool,
        uncovered: u32,
        named: Vec<blaze_own::String<SharedAlloc<'static>>, SharedAlloc<'static>>,
    },
    FromJob {
        job_idx: usize,
        record: DeferredMemberRecord<'h>,
    },
}

/// Read-only inputs shared across Stage 1 of [`BodiesStage::groups`].
struct GroupsStage1Ctx<'a, 'h, 'e, 'n, 'o, 'f, 'snap> {
    handles: &'a Handles<'h, 'e, 'n, 'o>,
    graph: Input,
    names: NamesInputs<'h, 'n>,
    list: &'a blaze_world::crate_list::CrateList<'static>,
    scope_closures: &'a crate::body_types::WorkspaceScopeCell,
    grains: &'a ReadGrains<'static>,
    today: crate::engine_members_record::Header,
    stood_view: Option<&'a crate::engine_members_record::View<'static>>,
    moved: &'a [Name],
    stand_ctx: &'a StandContext<'a, 'h, 'n>,
    rows_index: &'a RowsIndex,
    plan_reach: Option<&'a Reach>,
    owed: &'a [u32],
    owed_slots: &'a [(Name, u32)],
    frame: &'f Frame,
    snapshot: &'snap StoreSnapshot,
    heap: &'static blaze_own::Heap,
    g: blaze_own::Alloc<'static>,
    #[cfg(test)]
    all_dependencies_settled: bool,
    deferral: Deferral,
    drop_standing_heads: bool,
    row_key_unit_only: bool,
    planted_unreadable: Option<&'static str>,
    unread: Option<&'a [Name]>,
    grains_entered: &'a [Name],
    pipelined_partial: bool,
    needed_units: &'a [Name],
}

/// Mutable accumulators built by Stage 1 and consumed by Stages 2 and 3 of [`BodiesStage::groups`].
struct GroupsStage1State<'f, 'r, 'h, 'snap> {
    groups: Vec<Group<'f, 'r>, Global>,
    member_files: std::vec::Vec<FileClaim<'f>>,
    units: std::vec::Vec<crate::engine_body_plan::Unit>,
    members: Vec<Name, Global>,
    member_cells: Vec<CellId, Global>,
    heads: SVec<'f, crate::engine_heads::Subject>,
    needed: Scratch<'static, u32>,
    deferred_out: Scratch<'static, DeferredMemberOut<'h>>,
    jobs: Scratch<'static, MemberJob<'f, 'r, 'snap>>,
    tally: OwedListing,
}

/// Lazy caches local to Stage 1's member scan loop.
struct Stage1Scratch<'h, 'o, 'f, 'r> {
    plan_cuts: Option<crate::engine_plan_cfg::PlanCuts<'h, 'o, 'static>>,
    outlined_by_path: Option<Scratch<'static, (&'h [u8], usize)>>,
    scopes: WorkspaceScopeSetup<'f>,
    records: crate::front_load::CrateRecordsCache<'r>,
}

type ScopeInputSlot = core::cell::OnceCell<Option<Input>>;
type ScopeRowSlot<'f> = core::cell::OnceCell<ByNeedScopeRow<'f>>;

/// One coordinator's crate-indexed lookups. A standing pass that visits no scopes
/// never materializes the transitive table or resolves a dependency's Names input.
struct WorkspaceScopeSetup<'f> {
    inputs: Scratch<'static, ScopeInputSlot>,
    rows: Scratch<'static, [ScopeRowSlot<'f>; 2]>,
}

impl<'f> WorkspaceScopeSetup<'f> {
    fn new(count: usize, g: blaze_own::Alloc<'static>) -> Self {
        let mut inputs = with alloc = g { Scratch::with_capacity(count) };
        let mut rows = with alloc = g { Scratch::with_capacity(count) };
        with alloc = g {
            for _ in 0..count {
                inputs.push(core::cell::OnceCell::new());
                rows.push([core::cell::OnceCell::new(), core::cell::OnceCell::new()]);
            }
        }
        Self { inputs, rows }
    }

    fn checked<'a>(
        &self,
        ctx: &GroupsStage1Ctx<'a, '_, '_, '_, '_, '_, '_>,
        at: usize,
        no_core: bool,
    ) -> Result<blaze_world::check_scope::CheckScope<'a>, ScopeRefusal> {
        use blaze_world::check_scope::{ScopeError, WorkspaceScopes};
        let scopes = ctx.scope_closures.get_or_init(|| WorkspaceScopes::new(ctx.list, ctx.g));
        match scopes {
            Ok(scopes) => scopes.get(at, no_core).map_err(|error| ScopeRefusal::CheckScope { error }),
            Err(why) => Err(ScopeRefusal::CheckScope { error: ScopeError::Memory { owner: CrateGraph::name(ctx.list, at), why: *why } }),
        }
    }

    fn input_of(&self, ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, '_, '_>, at: usize) -> Option<Input> {
        *self.inputs.get(at)?.get_or_init(|| ctx.names.input_of(blaze_drive::key::crate_scope_name(&ctx.list.key(at))))
    }
}

/// Copyable identity and timing anchor for one member iteration in Stage 1.
#[derive(Clone, Copy)]
struct Stage1Member<'f> {
    member: usize,
    place: u32,
    unit: u32,
    again: Option<u32>,
    own_name: Name,
    unit_val: crate::engine_body_plan::Unit,
    own_cells: &'f [CellId],
    started: bstd::clock::Instant,
}

/// Output of scanning a visited member's files and probing its cached listing row.
struct ProbedMemberFiles<'snap> {
    files: Scratch<'static, (u32, u32)>,
    file_heads: Scratch<'static, crate::engine_member_rows::FileHead>,
    owed_files: Vec<(u32, u32), SharedAlloc<'static>>,
    row_key: Key,
    probed_raw: Option<&'snap [u8]>,
    probed_open: Option<Result<crate::engine_member_rows::MemberRow<'snap, 'static>, crate::engine_member_rows::RowRefused>>,
    probed_ok: bool,
}

/// Output of building a visited member's [`Group`] from its opened check scope.
struct BuiltMemberGroup<'f, 'r> {
    whole: bool,
    cut_words: Option<&'static str>,
    cut_missing: Option<(Name, bool)>,
    scope_cells: &'f [CellId],
    group: Option<Group<'f, 'r>>,
}

/// Owned per-member results passed from [`visit_stage1_member`] into [`queue_or_complete_stage1_member`].
struct VisitedMember<'f, 'r, 'snap> {
    slot: Stage1Member<'f>,
    own: Input,
    items_proof: blaze_scope::items_record::VerifiedItems<'r>,
    env_refused: Option<&'static str>,
    built: BuiltMemberGroup<'f, 'r>,
    probed: ProbedMemberFiles<'snap>,
    reach: Scratch<'static, Name>,
    member_mark: bstd::clock::Instant,
}

/// Read-only inputs shared across Stage 3 of [`BodiesStage::groups`].
struct GroupsStage3Ctx<'a, 'b, 'f> {
    list: &'a blaze_world::crate_list::CrateList<'static>,
    board: &'a crate::engine_status::Board<'b>,
    frame: &'f Frame,
    graph_name: Name,
    grains: &'a ReadGrains<'static>,
    stood_view: Option<&'a crate::engine_members_record::View<'static>>,
    g: blaze_own::Alloc<'static>,
}

/// Materialized Stage 3 outputs handed back to [`BodiesStage::groups`] for finalization.
struct Stage3Done<'f> {
    took: Vec<Took<'f>, blaze_own::Alloc<'static>>,
    uncovered: u32,
    uncovered_named: Scratch<'static, &'static str>,
}

fn push_refused_member_files<'f>(
    member_files: &mut std::vec::Vec<FileClaim<'f>>,
    unit: u32,
    kept_below: Option<(&crate::engine_members_record::HeldMember<'_>, &[Name])>,
    files: &[Name],
    why: &'static str,
    reads: &'f [CellId],
) {
    if let Some((held, not_held)) = kept_below {
        member_files.extend(held.held.iter().map(|h| FileClaim { file: h.slot, unit, is: FileIs::Refused(why), reads }));
        member_files.extend(not_held.iter().map(|&file| FileClaim { file, unit, is: FileIs::Refused(why), reads }));
    } else {
        member_files.extend(files.iter().map(|file| FileClaim { file: *file, unit, is: FileIs::Refused(why), reads }));
    }
}

/// Attempts to take `slot.member` from the last request's members record (whole or below its heads).
/// Returns `true` if the member stood (or was deferred to `below`) so Stage 1 skips visiting it.
fn try_stand_member<'f, 'h>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, '_, 'f, '_>,
    state: &mut GroupsStage1State<'f, '_, 'h, '_>,
    below: &mut Scratch<'static, (usize, u32)>,
    slot: &Stage1Member<'f>,
) -> bool {
    use crate::engine_members_record as rec;
    let standing = match (slot.again, ctx.stood_view) {
        (None, Some(view)) => match stands(view, slot.member, &ctx.today, ctx.moved, &slot.unit_val, ctx.stand_ctx) {
            Some(kept) => Some((kept, false)),
            None => stands_below(view, slot.member, &ctx.today, ctx.moved, &slot.unit_val, ctx.stand_ctx, |file| {
                held_entries_now(ctx.handles.outlined, ctx.deferral, file)
            })
            .map(|kept| (kept, true)),
        },
        (Some(_), _) | (None, None) => None,
    };
    let Some((kept, below_heads)) = standing else {
        return false;
    };
    let mut member_mark = slot.started;
    let (listed, is) = match &kept.state {
        rec::MemberState::Held(held) => (Some((held.names, held.held.as_slice())), FileIs::NotHeld),
        rec::MemberState::CutScope(cut) => (Some((cut.names, cut.held.as_slice())), FileIs::NotHeld),
        rec::MemberState::Refused(why) => {
            let Some(words) = why.words() else { return false };
            (None, FileIs::Refused(words))
        }
    };
    if below_heads {
        with alloc = ctx.g { below.push((slot.member, slot.unit)); }
    } else {
        state.tally.members_stood = state.tally.members_stood.saturating_add(1);
    }
    if let Some((names, files)) = listed {
        state.members.push(names);
        if !ctx.drop_standing_heads {
            state.heads.extend(files.iter().map(|h| rec::subject_lazy(h, kept.unit.prefix)));
        }
        state.tally.files = state.tally.files.saturating_add(u32::try_from(files.len()).unwrap_or(u32::MAX));
    }
    state.member_files.extend(kept.not_held.iter().map(|file| FileClaim { file: *file, unit: slot.unit, is, reads: slot.own_cells }));
    with alloc = ctx.g { state.deferred_out.push(DeferredMemberOut::Stood { place: slot.place }); }
    state.tally.parts.stood_ns = state.tally.parts.stood_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
    true
}

/// Computes a visited member's reached files (verifying moved files are outlined when `kept_below`
/// reuses the prior members record, else walking `reached_under` and checking against `plan_reach`).
fn resolve_member_reach<'h, 'o>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, 'o, '_, '_>,
    slot: &Stage1Member<'_>,
    kept_below: Option<(&crate::engine_members_record::HeldMember<'_>, &[Name])>,
    found: &[crate::engine_body_plan::FoundEdge],
    plan_cuts: &mut Option<crate::engine_plan_cfg::PlanCuts<'h, 'o, 'static>>,
) -> Result<Scratch<'static, Name>, CliError> {
    if let Some((held, not_held)) = kept_below {
        let root = crate::engine_body_plan::root_file(ctx.list, slot.member);
        for h in held.held.iter() {
            if ctx.moved.binary_search(&h.slot).is_ok()
                && ctx.handles.outlined.binary_search_by(|one| one.name.cmp(&h.slot)).is_err()
            {
                return Err(EngineCheckError::Unoutlined(crate::engine_body_plan::Unoutlined { file: h.slot, root }).into());
            }
        }
        for &file in not_held.iter() {
            if ctx.moved.binary_search(&file).is_ok()
                && ctx.handles.outlined.binary_search_by(|one| one.name.cmp(&file)).is_err()
            {
                return Err(EngineCheckError::Unoutlined(crate::engine_body_plan::Unoutlined { file, root }).into());
            }
        }
        Ok(with alloc = ctx.g { Scratch::new() })
    } else {
        let cuts = plan_cuts.get_or_insert_with(|| crate::engine_plan_cfg::PlanCuts::of(ctx.handles.outlined, ctx.g));
        let reach = crate::engine_body_plan::reached_under(
            ctx.handles.outlined,
            cuts,
            crate::engine_body_plan::root_file(ctx.list, slot.member),
            crate::engine_plan_cfg::test_atom(ctx.list, slot.member),
            found,
            ctx.g,
        )
        .map_err(EngineCheckError::Unoutlined)?;
        if let Some(file) = ctx.plan_reach.and_then(|plan| plan.disagrees(slot.own_name, &reach)) {
            return Err(EngineCheckError::ReadyHost {
                task: file,
                what: "a member's module tree reaches this file, or no longer reaches it, unlike the reach the plan named its body rows from (a `mod` moved since the reach was read: engine_body_plan.rs `Reach`)",
            }
            .into());
        }
        Ok(reach)
    }
}

/// Scans a visited member's files (or reuses `kept_below`), builds its `row_key`, and probes its
/// cached `MemberRow` from `ctx.snapshot`.
fn scan_member_files_and_probe_row<'f, 'h, 'snap, S: SetupInputs>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, '_, 'f, 'snap>,
    slot: &Stage1Member<'f>,
    own: Input,
    items: &ItemsRecord<'_>,
    kept_below: Option<(&crate::engine_members_record::HeldMember<'_>, &[Name])>,
    reach: &[Name],
    scratch: (&mut Option<Scratch<'static, (&'h [u8], usize)>>, &mut SVec<'f, crate::engine_heads::Subject>),
) -> Result<Result<ProbedMemberFiles<'snap>, Stop<'f>>, CliError> {
    let (outlined_by_path, heads) = scratch;
    let g = ctx.g;
    let mut files: Scratch<'static, (u32, u32)> = with alloc = g { Scratch::new() };
    let mut file_heads: Scratch<'static, crate::engine_member_rows::FileHead> = with alloc = g { Scratch::new() };
    let mut owed_files: Vec<(u32, u32), SharedAlloc<'static>> = Vec::new_in(ctx.heap.shared());
    let row_key = if let Some((held, _)) = kept_below {
        for h in held.held.iter() {
            if let Ok(idx) = ctx.owed_slots.binary_search_by_key(&h.slot, |&(slot, _)| slot) {
                if let Some(&(_, outline_at)) = ctx.owed_slots.get(idx) {
                    owed_files.push((h.file, outline_at));
                }
            }
        }
        held.row
    } else {
        let by_path = if ctx.handles.outlined.len() > 16 {
            Some(outlined_by_path.get_or_insert_with(|| build_outlined_by_path(ctx.handles.outlined, g)).as_slice())
        } else {
            None
        };
        let file_count = u32::try_from(items.files())
            .map_err(|_| CliError::Text { what: "member file count exceeds u32" })?;
        with alloc = g {
            file_heads.try_reserve_exact(items.files())
                .map_err(|_| EngineCheckError::Grow { what: "member file heads", had: file_heads.len() })?;
        }
        for file in 0..file_count {
            if (file & 15) == 0 && ctx.handles.board.stopping().is_some() {
                return Ok(Err(("stopped by signal", &[])));
            }
            let head = 'head: {
                let Ok(Some(row)) = items.file_surface(file) else { break 'head crate::engine_member_rows::FileHead::NotOutlined };
                let Some(path) = row.path.in_package(ctx.list.shown_from(slot.member), g) else { break 'head crate::engine_member_rows::FileHead::NotOutlined };
                let Some(path) = path.strip_prefix("/0/") else { break 'head crate::engine_member_rows::FileHead::NotOutlined };
                let found_at = match by_path {
                    Some(index) => outline_at_path_indexed(ctx.handles.outlined, index, path.as_bytes(), reach),
                    None => crate::engine_body_plan::outline_at_path(ctx.handles.outlined, path.as_bytes(), reach),
                };
                let Some(at) = found_at else {
                    if S::STANDING {
                        if let Some(unread) = ctx.unread {
                            if let Some(file) = slot_names(path, g).into_iter().flatten().find(|name| unread.binary_search(name).is_ok()) {
                                let root = Name::file(ctx.list.root(slot.member).strip_prefix("/0/").unwrap_or(ctx.list.root(slot.member)).as_bytes());
                                return Err(EngineCheckError::Unoutlined(crate::engine_body_plan::Unoutlined { file, root }).into());
                            }
                        }
                    }
                    break 'head crate::engine_member_rows::FileHead::NotOutlined
                };
                let outline_at = u32::try_from(at)
                    .map_err(|_| CliError::Text { what: "member outline index exceeds u32" })?;
                with alloc = g {
                    files.try_push((file, outline_at))
                        .map_err(|_| EngineCheckError::Grow { what: "member file outlines", had: files.len() })?;
                }
                if slot.again.is_none() {
                    if let Some(one) = ctx.handles.outlined.get(at) {
                        heads.push(crate::engine_heads::Subject::new(ctx.list.key(slot.member).prefix(), file, one));
                    }
                }
                match ctx.handles.outlined.get(at) {
                    Some(one) => crate::engine_member_rows::file_head_of(one),
                    None => crate::engine_member_rows::FileHead::NotOutlined,
                }
            };
            with alloc = g { file_heads.push(head); }
        }
        owed_files.extend(files.iter().copied().filter(|(_, outline)| ctx.owed.binary_search(outline).is_ok()));
        if ctx.row_key_unit_only {
            crate::engine_member_rows::row_key(&crate::engine_member_rows::RowKey { unit: slot.own_name, names: Input { out: blaze_drive::key::ABSENT, ..own }, files: &[], tool: ctx.handles.tool })
        } else {
            crate::engine_member_rows::row_key(&crate::engine_member_rows::RowKey { unit: slot.own_name, names: own, files: &file_heads, tool: ctx.handles.tool })
        }
    };
    // The committed snapshot's own refusal: a fault of the machine's store, named with the
    // member, never read as absent (rule 3); returned here, before the member's scope is
    // made, so no snapshot error is held past this line (each later exit dropped it).
    let krate = CrateGraph::name(ctx.list, slot.member);
    let probed_raw = match ctx.snapshot.get(row_key) {
        Ok(got) => got,
        Err(why) => {
            return Err(CliError::Store(crate::store::StoreFailure::SnapshotRead {
                reading: "member listing row (engine_member_rows.rs)",
                of: krate,
                key: row_key,
                why,
            }));
        }
    };
    // When `owed_files` is non-empty, `needs_scope` is already true and the Stage 2 worker
    // opens the stored row in parallel; decode here only when `owed_files` is empty so we
    // know whether `needs_scope` / `open_records` can be skipped cleanly.
    let (probed_open, probed_ok) = if owed_files.is_empty() {
        match probed_raw {
            Some(bytes) => match crate::engine_member_rows::open(bytes, g) {
                Ok(row) => (Some(Ok(row)), true),
                Err(err) => (Some(Err(err)), false),
            },
            None => (None, false),
        }
    } else {
        (None, false)
    };
    Ok(Ok(ProbedMemberFiles { files, file_heads, owed_files, row_key, probed_raw, probed_open, probed_ok }))
}

/// Builds the [`Group`] and cut-scope metadata for one visited member from its opened scope.
fn build_member_group<'f, 'r>(
    ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, 'f, '_>,
    slot: &Stage1Member<'f>,
    own: Input,
    env: Option<EnvLent<'f, 'f>>,
    script: Option<Name>,
    whole_scope: Option<MadeScope<'f, 'r>>,
) -> Result<BuiltMemberGroup<'f, 'r>, CliError> {
    let Some(made) = whole_scope else {
        return Ok(BuiltMemberGroup { whole: true, cut_words: None, cut_missing: None, scope_cells: slot.own_cells, group: None });
    };
    let (crates, lang, names, scope_cells, cut_words, cut_missing) = match made {
        MadeScope::ByNeed { own, row } => (GroupCrates::ByNeed { own, rest: row.rest }, row.lang, row.names, row.cells, row.cut_words, row.cut_missing),
        MadeScope::Opened(mut scope) => {
            let mut cut_reads: Vec<Name, Global> = Vec::new_in(Global);
            cut_reads.push(slot.own_name);
            cut_reads.extend(scope.scope.iter().copied());
            cut_reads.extend(scope.cut_name(ctx.list));
            let cells = scope_cells_of(ctx.graph.name, ctx.grains, &cut_reads, ctx.frame, ctx.g);
            for name in &mut scope.scope {
                *name = placed_scope_name(ctx, own.name, *name);
            }
            scope.scope.sort_unstable();
            scope.scope.dedup();
            let (cut_words, cut_missing) = member_scope_cut(ctx, &scope.cut);
            (
                GroupCrates::Opened(scope.crates),
                &*ctx.frame.alloc_slice_copy(&scope.lang),
                &*ctx.frame.alloc_slice_copy(&scope.scope),
                cells,
                cut_words,
                cut_missing,
            )
        }
    };
    let whole = cut_words.is_none();
    let record = match ctx.names.live_record(own.name) {
        Some(bytes) => Ok(Some(bytes)),
        None => ctx.snapshot.get(own.at),
    };
    let d189_parts = match record {
        Ok(Some(bytes)) => match blaze_drive::record::open(bytes) {
            Ok(blaze_drive::record::Stored::Whole(whole)) => crate::engine_body_plan::d189_parts_of(own.name, &whole),
            Ok(blaze_drive::record::Stored::Shape(_)) => None,
            Err(why) => return Err(CliError::Text {
                what: leak(ctx.g, format_args!("invalid CrateScope record at {:?} for `{}`: {why:?} (engine_bodies.rs)", own.at, ctx.list.root(slot.member))),
            }),
        },
        Ok(None) => None,
        Err(why) => return Err(CliError::Store(crate::store::StoreFailure::SnapshotRead {
            reading: "CrateScope sidecar list (engine_bodies.rs)",
            of: CrateGraph::name(ctx.list, slot.member),
            key: own.at,
            why,
        })),
    };
    let columns = ReaderColumns::new(&crates, own.at, |at| {
        let input = ctx.names.input_of(blaze_drive::key::crate_scope_name(&ctx.list.key(at)))
            .ok_or_else(|| CliError::Text {
                what: leak(ctx.g, format_args!("opened scope for {} lost its Names input", ctx.list.root(at))),
            })?;
        Ok(input.at)
    })?;
    let group = Some(Group {
        columns,
        scope_arena: std::sync::OnceLock::new(),
        list: *ctx.list,
        own: own.name,
        tool: ctx.handles.tool,
        crates,
        env,
        script,
        lang,
        scope: names,
        front: bstd::sync::Once::new("bodies group front"),
        bodies: 0,
        goals: bstd::sync::Once::new("bodies group goals"),
        shared_any: bstd::sync::Once::new("bodies group shared any-filter"),
        solver_snapshot: std::sync::OnceLock::new(),
        frozen_scope: std::sync::OnceLock::new(),
        own_module_cache: std::sync::OnceLock::new(),
        d189_parts,
    });
    Ok(BuiltMemberGroup { whole, cut_words, cut_missing, scope_cells, group })
}

fn placed_scope_name(ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, '_, '_>, _own: Name, name: Name) -> Name {
    #[cfg(test)]
    if ctx.all_dependencies_settled && name != _own {
        return ctx.graph.name;
    }
    ctx.grains.place(CellId { of: name, cell: WHOLE }, false).of
}

fn member_scope_cut(
    ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, '_, '_>,
    cut: &Option<(usize, CutWhy)>,
) -> (Option<&'static str>, Option<(Name, bool)>) {
    let Some((at, why)) = cut else { return (None, None) };
    let cause = CutCause { krate: CrateGraph::name(ctx.list, *at), why };
    let words = crate::engine_head_notes::leak(ctx.heap.alloc(), format_args!("its member's {cause}"));
    let missing = match why {
        CutWhy::NoNamesRecord { failed } => Some((blaze_drive::key::crate_scope_name(&ctx.list.key(*at)), *failed)),
        CutWhy::Unreadable(_) => None,
    };
    (Some(words), missing)
}

/// Finalizes one visited member in Stage 1: records `not_held`/`held_kept`, computes refusal
/// state, and either completes serially (cached row / refused) or queues a Stage 2 [`MemberJob`].
fn queue_or_complete_stage1_member<'f, 'r, 'h, 'snap>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, '_, 'f, 'snap>,
    state: &mut GroupsStage1State<'f, 'r, 'h, 'snap>,
    visited: VisitedMember<'f, 'r, 'snap>,
) -> Result<(), CliError> {
    use crate::engine_members_record as rec;
    let g = ctx.g;
    let VisitedMember {
        slot,
        own,
        items_proof,
        env_refused,
        built: BuiltMemberGroup { whole, cut_words, cut_missing, scope_cells, group },
        probed: ProbedMemberFiles { files, file_heads, owed_files, row_key, probed_raw, probed_open, probed_ok },
        reach,
        mut member_mark,
    } = visited;
    let mut held_kept = Covariant::new(CapVec::new(), g);
    let mut not_held_kept = with alloc = g { Scratch::new() };
    if slot.again.is_none() {
        let mut held_slots = blaze_hash::HashSet::new_in(g);
        for &(file, at) in files.iter() {
            let one = ctx.handles.outlined.get(bstd::int::idx(at)).ok_or(CliError::Text { what: "held member outline missing" })?;
            held_slots.insert(one.name);
            with alloc = g { held_kept.push(rec::Held { file, slot: one.name, path: one.path.as_slice(), entries: crate::engine_listing_record::entries_of(one) }); }
        }
        for &file in reach.iter() {
            if !held_slots.contains(&file) {
                state.member_files.push(FileClaim { file, unit: slot.unit, is: FileIs::NotHeld, reads: slot.own_cells });
                with alloc = g { not_held_kept.push(file); }
            }
        }
        state.tally.files = state.tally.files.saturating_add(u32::try_from(files.len()).unwrap_or(u32::MAX));
    }
    state.tally.files_owed = state.tally.files_owed.saturating_add(u32::try_from(owed_files.len()).unwrap_or(u32::MAX));
    state.tally.members_owed = state.tally.members_owed.saturating_add(u32::from(!owed_files.is_empty()));
    let group_at = group.map(|group| {
        let at = u32::try_from(state.groups.len()).unwrap_or(u32::MAX);
        state.groups.push(group);
        at
    });
    let empty: &'f [CellId] = &[];
    let refused = match (whole, env_refused) {
        (false, _) => Some((
            cut_words.unwrap_or("its member's check scope was cut and `scope_of` kept no cut (engine_bodies.rs `scope_of`)"),
            scope_cells,
        )),
        (true, Some(why)) => {
            let mut env_reads: Vec<Name, Global> = Vec::new_in(Global);
            env_reads.push(slot.own_name);
            env_reads.extend(ctx.list.script(slot.member).and_then(crate::native_image::script_name));
            Some((why, scope_cells_of(ctx.graph.name, ctx.grains, &env_reads, ctx.frame, g)))
        }
        (true, None) => None,
    };
    let stored_bytes = match refused {
        Some(_) => None,
        None => probed_raw,
    };
    let all_outlined = !file_heads.iter().any(|head| matches!(head, crate::engine_member_rows::FileHead::NotOutlined));
    let open_records = refused.is_none() && (!owed_files.is_empty() || !probed_ok);
    let record = DeferredMemberRecord {
        place: slot.place,
        unit_val: slot.unit_val,
        own_input: own,
        row_key,
        all_outlined,
        whole,
        cut_missing,
        held_kept,
        not_held_kept,
        reach,
    };
    if !open_records {
        // Fast serial completion: either refused before records, or zero owed files with a
        // valid cached MemberRow already opened above.
        let (kept, has_row, row_uncovered, row_named) = match (refused, probed_open) {
            (None, Some(Ok(row))) => {
                state.tally.rows.read = state.tally.rows.read.saturating_add(1);
                let mut named = Vec::with_capacity_in(row.named.len(), ctx.heap.shared());
                for label in row.named.iter() {
                    named.push(blaze_own::String::from_str_in(label, ctx.heap.shared()));
                }
                (true, true, row.uncovered, named)
            }
            (_, Some(Err(why))) => {
                state.tally.rows.damaged = state.tally.rows.damaged.saturating_add(1);
                bstd::error::ignored(why, Ignore::RefusedListing);
                (false, false, 0, Vec::new_in(ctx.heap.shared()))
            }
            (Some(_), Some(Ok(_))) | (_, None) => (false, false, 0, Vec::new_in(ctx.heap.shared())),
        };
        state.tally.parts.opened_ns = state.tally.parts.opened_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
        if slot.again.is_none() {
            with alloc = g { state.deferred_out.push(DeferredMemberOut::Ready {
                record,
                kept,
                has_row,
                uncovered: row_uncovered,
                named: row_named,
            }); }
        }
        if !owed_files.is_empty() {
            let (why, reads) = refused.unwrap_or((RULE, empty));
            for &(_, outline_at) in owed_files.iter() {
                let file_name = ctx.handles.outlined.get(bstd::int::idx(outline_at)).ok_or(CliError::Text { what: "owed member outline missing" })?.name;
                state.member_files.push(FileClaim { file: file_name, unit: slot.unit, is: FileIs::Refused(why), reads });
            }
        }
        state.tally.parts.listing_ns = state.tally.parts.listing_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
        return Ok(());
    }
    let job_idx = state.jobs.len();
    let own_rank = ctx.plan_reach.and_then(|plan| plan.rank_of(slot.own_name));
    with alloc = g { state.jobs.push(MemberJob {
        member: slot.member,
        unit: slot.unit,
        group_at,
        own_name: slot.own_name,
        items_proof,
        own_cells: slot.own_cells,
        own_rank,
        row_key,
        stored_bytes,
        probed_damaged: matches!(probed_open, Some(Err(_))),
        owed_files,
    }); }
    if slot.again.is_none() {
        with alloc = g { state.deferred_out.push(DeferredMemberOut::FromJob { job_idx, record }); }
    }
    Ok(())
}

/// Visits one non-standing member in Stage 1: resolves reach, opens own records and env, scans
/// files/row probe, opens scope if needed, builds its [`Group`], and queues or completes it.
fn visit_stage1_member<'f, 'r, 'h, 'o, 'snap, O: OpenWorld, S: SetupInputs>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, 'o, 'f, 'snap>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    read: &mut EngineRecords<'r>,
    state: &mut GroupsStage1State<'f, 'r, 'h, 'snap>,
    scratch: &mut Stage1Scratch<'h, 'o, 'f, 'r>,
    slot: Stage1Member<'f>,
) -> Result<Result<(), Stop<'f>>, CliError> {
    use crate::engine_members_record as rec;
    let g = ctx.g;
    let mut member_mark = slot.started;
    // Its found files beside its root (engine_body_plan.rs `FoundEdge`), as the plan's walk took them.
    let found = ctx.plan_reach.map_or(&[][..], |plan| plan.found_of(slot.own_name));
    let kept_below = ctx.stood_view.filter(|_| slot.again.is_some() && !ctx.row_key_unit_only)
        .and_then(|view| view.member(slot.place))
        .and_then(|kept| {
            let rec::MemberState::Held(held) = &kept.state else { return None };
            let mut known = blaze_hash::HashSet::new_in(g);
            if !found.is_empty() {
                for file in crate::engine_body_plan::member_files(kept) {
                    known.insert(file);
                }
            }
            found.iter().all(|edge| known.contains(&edge.file)).then_some((held, kept.not_held.as_slice()))
        });
    let reach = resolve_member_reach(ctx, &slot, kept_below, found, &mut scratch.plan_cuts)?;
    let Some(own) = scratch.scopes.input_of(ctx, slot.member) else {
        let why = if ctx.names.failed(slot.own_name) { rec::RefusedWhy::ScopeFailed } else { rec::RefusedWhy::NoNamesTask };
        push_refused_member_files(
            &mut state.member_files,
            slot.unit,
            kept_below,
            &reach,
            why.words().unwrap_or("its crate has no `Names` task this command (engine_names.rs `plan`)"),
            slot.own_cells,
        );
        if slot.again.is_none() {
            with alloc = g { state.deferred_out.push(DeferredMemberOut::Refused { place: slot.place, unit_val: slot.unit_val, why, reach }); }
        }
        return Ok(Ok(()));
    };
    if slot.again.is_none() {
        state.members.push(own.name);
    }
    let mut whole_scope = None;
    let own_records = if O::BY_NEED {
        match scratch.records.records_of(read, cx, store, ctx.names, ctx.list, slot.member, g) {
            Ok((_, records)) => records,
            Err(cause) => {
                push_refused_member_files(
                    &mut state.member_files,
                    slot.unit,
                    kept_below,
                    &reach,
                    crate::engine_head_notes::leak(ctx.heap.alloc(), format_args!("its crate's check scope was not read: {cause}")),
                    slot.own_cells,
                );
                bstd::error::ignored(cause, Ignore::SaidInRefusal);
                if slot.again.is_none() {
                    with alloc = g { state.deferred_out.push(DeferredMemberOut::Refused { place: slot.place, unit_val: slot.unit_val, why: rec::RefusedWhy::Unstood, reach }); }
                }
                return Ok(Ok(()));
            }
        }
    } else {
        match scope_of_cached(&mut scratch.records, read, cx, store, ctx.names, ctx.list, slot.member, ctx.heap) {
            Ok((scope, _)) => {
                let own_records = scope.own_records;
                whole_scope = Some(MadeScope::Opened(scope));
                own_records
            }
            Err(cause) => {
                push_refused_member_files(
                    &mut state.member_files,
                    slot.unit,
                    kept_below,
                    &reach,
                    crate::engine_head_notes::leak(ctx.heap.alloc(), format_args!("its crate's check scope was not read: {cause}")),
                    slot.own_cells,
                );
                bstd::error::ignored(cause, Ignore::SaidInRefusal);
                if slot.again.is_none() {
                    with alloc = g { state.deferred_out.push(DeferredMemberOut::Refused { place: slot.place, unit_val: slot.unit_val, why: rec::RefusedWhy::Unstood, reach }); }
                }
                return Ok(Ok(()));
            }
        }
    };
    state.tally.parts.own_records_ns = state.tally.parts.own_records_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
    let env = crate::body_types::owner_env_by(cx, store, &|script| ctx.names.input_of(script), ctx.list, slot.member, ctx.handles.env.home_root(), ctx.frame)?;
    let (env, script, env_refused) = match env {
        Ok((env, script)) => (env, script.map(|(name, _)| name), None),
        Err(why) => (None, None, Some(why)),
    };
    state.tally.parts.env_ns = state.tally.parts.env_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
    let heads_at = state.heads.len();
    let items = ItemsRecord::from_verified(own_records.items_proof, g);
    let probed = match scan_member_files_and_probe_row::<S>(
        ctx,
        &slot,
        own,
        &items,
        kept_below,
        &reach,
        (&mut scratch.outlined_by_path, &mut state.heads),
    )? {
        Ok(probed) => probed,
        Err(stop) => return Ok(Err(stop)),
    };
    state.tally.parts.files_ns = state.tally.parts.files_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
    let stood_in_record = slot.again.is_some()
        || ctx.stood_view.and_then(|view| view.member(slot.place)).map_or(false, |m| matches!(m.state, rec::MemberState::Held(_)));
    let defer_scope_inputs = stood_in_record
        && ctx.names.stood_on().is_some()
        && ctx.names.stage().results.is_empty()
        && ctx.grains_entered.iter().all(|name| name.kind != Kind::CrateScope)
        && ctx.planted_unreadable.is_none();
    let no_core = blaze_scope::names_record::NamesRecord::open(own_records.names_proof).crate_root().head().no_core;
    let needs_scope = !O::BY_NEED
        || !probed.owed_files.is_empty()
        || !probed.probed_ok
        || (!defer_scope_inputs && !scope_inputs_whole(ctx, &scratch.scopes, slot.member, no_core));
    state.tally.scopes_needed = state.tally.scopes_needed.saturating_add(u32::from(needs_scope));
    if needs_scope && whole_scope.is_none() {
        match scope_by_need(ctx, &scratch.scopes, slot.member, own_records, no_core, defer_scope_inputs)? {
            Ok(made) => whole_scope = Some(made),
            Err(cause) => {
                state.heads.truncate(heads_at);
                push_refused_member_files(
                    &mut state.member_files,
                    slot.unit,
                    kept_below,
                    &reach,
                    crate::engine_head_notes::leak(ctx.heap.alloc(), format_args!("its crate's check scope was not read: {cause}")),
                    slot.own_cells,
                );
                bstd::error::ignored(cause, Ignore::SaidInRefusal);
                if slot.again.is_none() {
                    with alloc = g { state.deferred_out.push(DeferredMemberOut::Refused { place: slot.place, unit_val: slot.unit_val, why: rec::RefusedWhy::Unstood, reach }); }
                }
                return Ok(Ok(()));
            }
        }
    }
    state.tally.scopes_opened = state.tally.scopes_opened.saturating_add(u32::from(whole_scope.is_some()));
    state.tally.parts.scope_ns = state.tally.parts.scope_ns.saturating_add(lap(ctx.handles.clock, &mut member_mark));
    let built = build_member_group(ctx, &slot, own, env, script, whole_scope)?;
    queue_or_complete_stage1_member(
        ctx,
        state,
        VisitedMember {
            slot,
            own,
            items_proof: own_records.items_proof,
            env_refused,
            built,
            probed,
            reach,
            member_mark,
        },
    )?;
    Ok(Ok(()))
}

/// STAGE 1 (serial): classify standing vs visited members, open each visited member's own
/// names record, environment, file map, and check scope, and queue Stage 2 jobs for members
/// that need `open_stretch_records`, `MemberRow::make`, or owed-file listing.
fn groups_stage1_collect<'f, 'r, 'h, 'o, 'snap, O: OpenWorld, S: SetupInputs>(
    ctx: &GroupsStage1Ctx<'_, 'h, '_, '_, 'o, 'f, 'snap>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    read: &mut EngineRecords<'r>,
    state: &mut GroupsStage1State<'f, 'r, 'h, 'snap>,
) -> Result<Result<(), Stop<'f>>, CliError> {
    let g = ctx.g;
    let world = ctx.names.stage().names.as_ref();
    let is_test = |name: Name| world.map_or(false, |names| names.crate_at(name.subject).map_or(false, |at| names.list().test(at)));
    let pipelined_filter = ctx.pipelined_partial && ctx.plan_reach.is_some();
    let mut first_turn = (0..CrateGraph::len(ctx.list)).filter(|&at| {
        ctx.list.member(at)
            && ctx.handles.scoped.map_or(true, |s| s.allows(at))
            && (!pipelined_filter
                || ctx.needed_units
                    .binary_search(&blaze_drive::key::crate_scope_name(&ctx.list.key(at)))
                    .is_ok())
    });
    let count = CrateGraph::len(ctx.list);
    let mut scratch = Stage1Scratch {
        plan_cuts: None,
        outlined_by_path: None,
        scopes: WorkspaceScopeSetup::new(count, g),
        records: crate::front_load::CrateRecordsCache::new(count, g),
    };
    let mut below: Scratch<'static, (usize, u32)> = with alloc = g { Scratch::new() };
    let mut below_at = 0usize;

    loop {
        if ctx.handles.board.stopping().is_some() {
            return Ok(Err(("stopped by signal", &[])));
        }
        let (member, again) = match first_turn.next() {
            Some(member) => (member, None),
            None => {
                let Some(&(member, unit)) = below.get(below_at) else { break };
                below_at += 1;
                let kept = ctx.stood_view.and_then(|view| view.member(u32::try_from(member).unwrap_or(u32::MAX)));
                let row = state.units.get(bstd::int::idx(unit)).ok_or(CliError::Text { what: "deferred member has no unit" })?;
                let rank = ctx.plan_reach.and_then(|reach| reach.rank_of(row.name));
                let visit = ctx.deferral != Deferral::NeverVisited && kept.map_or(true, |kept| own_row_entered(kept, ctx.rows_index, rank));
                if !visit {
                    state.tally.members_stood = state.tally.members_stood.saturating_add(1);
                    state.tally.members_below = state.tally.members_below.saturating_add(1);
                    continue;
                }
                state.tally.members_needed = state.tally.members_needed.saturating_add(1);
                with alloc = g { state.needed.push(unit); }
                (member, Some(unit))
            }
        };
        let started = ctx.handles.clock.now();
        let own_name = blaze_drive::key::crate_scope_name(&ctx.list.key(member));
        let unit_val = crate::engine_body_plan::Unit { name: own_name, prefix: ctx.list.key(member).prefix(), test: is_test(own_name) };
        let unit = match again {
            Some(unit) => unit,
            None => {
                state.tally.members = state.tally.members.saturating_add(1);
                let unit = u32::try_from(state.units.len()).map_err(|_| CliError::Text { what: "member index exceeds u32" })?;
                state.units.push(unit_val);
                state.member_cells.push(CellId { of: own_name, cell: WHOLE });
                unit
            }
        };
        let own_cells = scope_cells_of(ctx.graph.name, ctx.grains, &[own_name], ctx.frame, g);
        let place = u32::try_from(member).map_err(|_| CliError::Text { what: "member place exceeds u32" })?;
        let slot = Stage1Member { member, place, unit, again, own_name, unit_val, own_cells, started };
        if try_stand_member(ctx, state, &mut below, &slot) {
            continue;
        }
        if let Err(stop) = visit_stage1_member::<O, S>(ctx, cx, store, read, state, &mut scratch, slot)? {
            return Ok(Err(stop));
        }
    }
    Ok(Ok(()))
}

/// STAGE 2 (parallel when `jobs.len() >= 2 && workers > 1`, inline otherwise): open each
/// visited member's stretch records, open/make its `MemberRow`, list its owed files, and
/// match all entered entries into flat per-member scratch buffers (zero `.leak_static()`).
fn run_member_setup_stage2<'f, 'r, 'snap>(
    cx: &Cx,
    ctx: &MemberSetupCtx<'_, 'f, 'r, 'snap>,
    jobs: &[MemberJob<'f, 'r, 'snap>],
    workers: NonZeroU32,
    tally: &mut OwedListing,
) -> Result<Scratch<'static, Option<MemberJobOut<'f>>>, CliError> {
    let g = ctx.heap.alloc();
    let mut results: Scratch<'static, Option<MemberJobOut<'f>>> = with alloc = g { Scratch::with_capacity(jobs.len()) };
    with alloc = g { results.extend_from_iter((0..jobs.len()).map(|_| None)); }
    let workers_usize = usize::try_from(workers.get()).unwrap_or(1).max(1);
    let worker_count = workers_usize.min(jobs.len());
    let mut parallel_mark = ctx.clock.now();
    if worker_count <= 1 {
        let mut member_frame = Frame::with_reserve(SETUP_MEMBER_FRAME, bstd::mem::Tag::Infer)
            .map_err(|_| CliError::Text { what: "the frame of a member's setup could not be reserved (engine_bodies.rs `SETUP_MEMBER_FRAME`)" })?;
        for (slot, job) in results.iter_mut().zip(jobs) {
            member_frame.reset();
            if member_frame.committed() > STRETCH_KEEP {
                member_frame.trim(STRETCH_KEEP);
            }
            let out = match work::unwinding(|| execute_member_job(cx, ctx, job, &member_frame)) {
                Ok(out) => out,
                Err(work::Panicked) => MemberJobOut::empty(MemberJobStatus::Panicked, ctx.heap.shared()),
            };
            *slot = Some(out);
        }
    } else {
        let work_order = crate::engine_heads::ready_order(jobs.iter().map(|job| (job.owed_files.len().widen_to::<u64>(), false)), g)?;
        let cursor = AtomicUsize::new(0);
        let mut worker_outs: Vec<CachePadded<Vec<(usize, MemberJobOut<'f>), SharedAlloc<'static>>>, blaze_own::Alloc<'static>> =
            Vec::with_capacity_in(worker_count, g);
        for _ in 0..worker_count {
            worker_outs.push(CachePadded::new(Vec::new_in(ctx.heap.shared())));
        }
        {
            let work_order_slice = work_order.as_slice();
            let setup_cx = cx.span("engine: parallel members setup");
            let scope = setup_cx.scope();
            let narrow = NonZeroU32::new(u32::try_from(worker_count).unwrap_or(1)).unwrap_or(workers);
            scope.narrow_workers(narrow, Class::Foreground);
            let mut running = Vec::with_capacity_in(worker_count, g);
            let checkout = crate::source_tree::CheckoutBinding::capture();
            for worker_out in worker_outs.iter_mut() {
                let cursor = &cursor;
                let worker_checkout = checkout.clone();
                running.push(scope.may_overlap("engine members setup worker", 4 << 20, move |cx: &Cx| {
                    let _checkout = worker_checkout.enter();
                    run_member_setup_worker(cx, ctx, jobs, work_order_slice, cursor, worker_out);
                    Ok::<(), Infallible>(())
                }));
            }
            let mut failed = None;
            for handle in running.into_iter() {
                if let Err(error) = handle.join(&setup_cx) {
                    failed.get_or_insert(error);
                }
            }
            scope.join(&setup_cx).map_err(CliError::Pool)?;
            if let Some(error) = failed {
                return Err(CliError::Pool(error));
            }
        }
        for worker_out in worker_outs.into_iter() {
            for (job_idx, out) in worker_out.into_inner().into_iter() {
                if let Some(slot) = results.get_mut(job_idx) {
                    *slot = Some(out);
                }
            }
        }
    }
    let parallel_wall_ns = lap(ctx.clock, &mut parallel_mark);
    let mut cpu_opened = 0u64;
    let mut cpu_listing = 0u64;
    let mut cpu_list = 0u64;
    let mut cpu_chains = 0u64;
    for out in results.iter().flatten() {
        cpu_opened = cpu_opened.saturating_add(out.opened_ns);
        cpu_listing = cpu_listing.saturating_add(out.listing_ns);
        cpu_list = cpu_list.saturating_add(out.listing_list_ns);
        cpu_chains = cpu_chains.saturating_add(out.listing_chains_ns);
    }
    if worker_count <= 1 {
        tally.parts.opened_ns = tally.parts.opened_ns.saturating_add(cpu_opened);
        tally.parts.listing_ns = tally.parts.listing_ns.saturating_add(cpu_listing);
        tally.parts.listing_list_ns = tally.parts.listing_list_ns.saturating_add(cpu_list);
        tally.parts.listing_chains_ns = tally.parts.listing_chains_ns.saturating_add(cpu_chains);
    } else {
        let cpu_total = cpu_opened.saturating_add(cpu_listing);
        if cpu_total > 0 {
            let wall_opened = u64::try_from(u128::from(parallel_wall_ns).saturating_mul(u128::from(cpu_opened)) / u128::from(cpu_total)).unwrap_or(parallel_wall_ns);
            let wall_listing = parallel_wall_ns.saturating_sub(wall_opened);
            let wall_list = if cpu_listing > 0 {
                u64::try_from(u128::from(wall_listing).saturating_mul(u128::from(cpu_list)) / u128::from(cpu_listing)).unwrap_or(0)
            } else {
                0
            };
            let wall_chains = if cpu_listing > 0 {
                u64::try_from(u128::from(wall_listing).saturating_mul(u128::from(cpu_chains)) / u128::from(cpu_listing)).unwrap_or(0)
            } else {
                0
            };
            tally.parts.opened_ns = tally.parts.opened_ns.saturating_add(wall_opened);
            tally.parts.listing_ns = tally.parts.listing_ns.saturating_add(wall_listing);
            tally.parts.listing_list_ns = tally.parts.listing_list_ns.saturating_add(wall_list);
            tally.parts.listing_chains_ns = tally.parts.listing_chains_ns.saturating_add(wall_chains);
        } else {
            tally.parts.opened_ns = tally.parts.opened_ns.saturating_add(parallel_wall_ns);
        }
    }
    Ok(results)
}

/// Emits one visited member's `BLZMEMB` entry, pins its row key when kept, and records its
/// uncovered body count and labels (shared by `DeferredMemberOut::Ready` and `FromJob`).
fn emit_deferred_member_record<'h>(
    record: DeferredMemberRecord<'h>,
    row_state: (bool, bool, u32, &[blaze_own::String<SharedAlloc<'static>>]),
    member_rows: &mut Option<Vec<Key, blaze_own::Alloc<'static>>>,
    members_out: &mut MembersOut<'_, '_>,
    uncovered: &mut u32,
    uncovered_named: &mut Scratch<'static, &'static str>,
    g: blaze_own::Alloc<'static>,
) {
    use crate::engine_members_record as rec;
    let (kept, has_row, row_uncovered, row_named) = row_state;
    if kept {
        member_rows.get_or_insert_with(|| Vec::new_in(g)).push(record.row_key);
    }
    if kept && has_row && record.all_outlined {
        let named = with alloc = g {
            let mut named = Covariant::new(CapVec::with_capacity(row_named.len()), g);
            named.extend_from_iter(row_named.iter().map(blaze_own::String::as_str));
            named
        };
        members_out.member(&rec::Member {
            at: record.place,
            unit: record.unit_val,
            state: rec::MemberState::Held(rec::HeldMember {
                names: record.own_input.name,
                names_out: record.own_input.out,
                row: record.row_key,
                uncovered: row_uncovered,
                named,
                held: record.held_kept,
            }),
            not_held: record.not_held_kept,
        });
    } else if let Some((missing, missing_failed)) = record.cut_missing.filter(|_| !record.whole && record.all_outlined)
    {
        members_out.member(&rec::Member {
            at: record.place,
            unit: record.unit_val,
            state: rec::MemberState::CutScope(rec::CutScopeMember {
                names: record.own_input.name,
                names_out: record.own_input.out,
                missing,
                missing_failed,
                held: record.held_kept,
            }),
            not_held: record.not_held_kept,
        });
    } else {
        members_out.member(&rec::Member {
            at: record.place,
            unit: record.unit_val,
            state: rec::MemberState::Refused(rec::RefusedWhy::Unstood),
            not_held: record.reach,
        });
    }
    if has_row {
        *uncovered = uncovered.saturating_add(row_uncovered);
        for label in row_named.iter() {
            if uncovered_named.len() < MOST_UNCOVERED_NAMED {
                with alloc = g { uncovered_named.push(crate::engine_head_notes::leak(g, format_args!("{}", label.as_str()))); }
            }
        }
    }
}

/// STAGE 3 (serial, deterministic ascending order — rule 25): surface any stop/error, put
/// newly made member rows, emit `members_out` & `uncovered_named` in exact `first_turn`
/// order, append `member_files`, and batch-materialize `took` into `frame`.
fn apply_member_setup_stage3<'f, 'r, 'h, 'snap, 'a, 'v>(
    ctx: &GroupsStage3Ctx<'_, '_, 'f>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    member_rows: &mut Option<Vec<Key, blaze_own::Alloc<'static>>>,
    members_out: &mut MembersOut<'a, 'v>,
    stage1: &mut GroupsStage1State<'f, 'r, 'h, 'snap>,
    mut results: Scratch<'static, Option<MemberJobOut<'f>>>,
) -> Result<Result<Stage3Done<'f>, Stop<'f>>, CliError> {
    use crate::engine_members_record as rec;
    let g = ctx.g;
    if ctx.board.stopping().is_some() {
        return Ok(Err(("stopped by signal", &[])));
    }
    for (job, slot) in stage1.jobs.iter().zip(results.iter_mut()) {
        let Some(out) = slot.as_mut() else {
            return Err(CliError::Text { what: "a member setup worker did not return its member result (engine_bodies.rs `groups`)" });
        };
        match core::mem::replace(&mut out.status, MemberJobStatus::Ok) {
            MemberJobStatus::Ok => {}
            MemberJobStatus::Stopped => return Ok(Err(("stopped by signal", &[]))),
            MemberJobStatus::OutlineFailed(why) => return Err(why.into()),
            MemberJobStatus::CutFailed(why) => return Err(EngineCheckError::from(why).into()),
            MemberJobStatus::MissingOutline => return Err(CliError::Text { what: "member setup requested a file outside the outline table" }),
            MemberJobStatus::EnvironmentFailed(why) => {
                return Err(CliError::Text {
                    what: crate::engine_head_notes::leak(g, format_args!("`{}`: failed to copy the member environment during setup: {why:?} (engine_bodies.rs `env_in`)", ctx.list.root(job.member))),
                });
            }
            MemberJobStatus::RowOpenFailed(why) => {
                return Err(CliError::Text {
                    what: crate::engine_head_notes::leak(g, format_args!("`{}`: its member listing row as made does not open: {why} (engine_member_rows.rs)", ctx.list.root(job.member))),
                });
            }
            MemberJobStatus::FrameReserveFailed => {
                return Err(CliError::Text { what: "the frame of a member's setup could not be reserved (engine_bodies.rs `SETUP_MEMBER_FRAME`)" });
            }
            MemberJobStatus::Panicked => {
                return Err(CliError::Text {
                    what: crate::engine_head_notes::leak(g, format_args!("`{}`: its member setup worker panicked (engine_bodies.rs `groups`)", ctx.list.root(job.member))),
                });
            }
        }
        if let Some(bytes) = out.put_row_bytes.take() {
            store.put(cx, job.row_key, &bytes)?;
        }
        stage1.tally.members_opened = stage1.tally.members_opened.saturating_add(out.members_opened);
        stage1.tally.files_listed = stage1.tally.files_listed.saturating_add(out.files_listed);
        stage1.tally.entries_keyed = stage1.tally.entries_keyed.saturating_add(out.entries_keyed);
        stage1.tally.rows.add(out.rows);
    }
    let mut uncovered = 0u32;
    let mut uncovered_named: Scratch<'static, &'static str> = with alloc = g { Scratch::new() };
    let mut took: Vec<Took<'f>, blaze_own::Alloc<'static>> = Vec::new_in(g);
    for action in core::mem::replace(&mut stage1.deferred_out, with alloc = g { Scratch::new() }).into_iter() {
        match action {
            DeferredMemberOut::Stood { place } => {
                if let Some(kept) = ctx.stood_view.and_then(|view| view.member(place)) {
                    if let rec::MemberState::Held(held) = &kept.state {
                        member_rows.get_or_insert_with(|| Vec::new_in(g)).push(held.row);
                        uncovered = uncovered.saturating_add(held.uncovered);
                        for label in held.named.iter() {
                            if uncovered_named.len() < MOST_UNCOVERED_NAMED {
                                with alloc = g { uncovered_named.push(crate::engine_head_notes::leak(g, format_args!("{label}"))); }
                            }
                        }
                    }
                    members_out.stood(kept);
                }
            }
            DeferredMemberOut::Refused { place, unit_val, why, reach } => {
                members_out.member(&rec::Member { at: place, unit: unit_val, state: rec::MemberState::Refused(why), not_held: reach });
            }
            DeferredMemberOut::Ready { record, kept, has_row, uncovered: row_uncovered, named: row_named } => {
                emit_deferred_member_record(
                    record,
                    (kept, has_row, row_uncovered, row_named.as_slice()),
                    member_rows,
                    members_out,
                    &mut uncovered,
                    &mut uncovered_named,
                    g,
                );
            }
            DeferredMemberOut::FromJob { job_idx, record } => {
                if let Some(out) = results.get(job_idx).and_then(Option::as_ref) {
                    emit_deferred_member_record(
                        record,
                        (out.kept, out.has_row, out.uncovered, out.named.as_slice()),
                        member_rows,
                        members_out,
                        &mut uncovered,
                        &mut uncovered_named,
                        g,
                    );
                }
            }
        }
    }
    for (job, slot) in stage1.jobs.iter().zip(results.iter()) {
        if let Some(out) = slot.as_ref() {
            for claim in out.file_claims.iter() {
                let reads = if claim.needs_file_cells {
                    scope_cells_of(ctx.graph_name, ctx.grains, &[job.own_name, claim.file], ctx.frame, g)
                } else {
                    claim.reads
                };
                stage1.member_files.push(FileClaim { file: claim.file, unit: claim.unit, is: claim.is, reads });
            }
            out.took_buf.materialize_into_frame(ctx.frame, &mut took)?;
        }
    }
    // A member visited at need (piece A) was taken from the record first: its records must
    // read as the record says, or the record stood a member they refuse. Its claims would then
    // not be a whole visit's (its entry and head subjects were the record's), so the setup
    // stops, naming the file (rule 3), never a body decided over the mix.
    // Revisited units retain the ascending first-turn order of `below`.
    if let Some(claim) = stage1.member_files.iter().find(|claim| matches!(claim.is, FileIs::Refused(_)) && stage1.needed.binary_search(&claim.unit).is_ok()) {
        return Err(EngineCheckError::ReadyHost {
            task: claim.file,
            what: "a member taken from the members record below its heads was visited for an entered body no unit ranked before it holds, and its records refused this file: the record stood a member its records do not read (engine_bodies.rs `groups`, piece A)",
        }
        .into());
    }
    Ok(Ok(Stage3Done { took, uncovered, uncovered_named }))
}

/// PIECE A under D191: whether a member stood below its heads (`kept`, its members record
/// entry; its unit at `rank` in the plan's reach) must be visited: an entered task is ITS row
/// (`rows`: pre-grouped by `(rank, file)` in [`RowsIndex`]) in a file it holds. Its claims are
/// read by its own rows' decisions alone (engine_body_plan.rs `Holders::decide` decides a row
/// from its unit's claims), so a member none of whose rows is entered keeps what the record
/// holds, unvisited; one whose row is entered is visited, so a body two units hold has both
/// units' claims when both rows are entered (an edit of its text). A unit the reach does not
/// rank (`None`) is visited: its walk is then checked against the reach and the difference
/// named (`groups`).
fn own_row_entered(kept: &crate::engine_members_record::Member<'_>, rows: &RowsIndex, rank: Option<u32>) -> bool {
    let Some(rank) = rank else { return true };
    match &kept.state {
        crate::engine_members_record::MemberState::Held(held) => held.held.iter().any(|h| rows.has_rank_file(rank, h.slot)),
        crate::engine_members_record::MemberState::CutScope(_) | crate::engine_members_record::MemberState::Refused(_) => true,
    }
}

/// The two names a held file's path in a member's items record may be outlined under: its own,
/// and, for `x/mod.rs`, `x.bl`, or `x/mod.bl`, the slot `x.rs` it is found at (sweep.rs `real_path`).
fn slot_names(path: &str, g: blaze_own::Alloc<'static>) -> [Option<Name>; 2] {
    let alt = crate::sweep::module_slot_stem(path).map(|stem| {
        let mut slot: Scratch<'static, u8> = with alloc = g { Scratch::with_capacity(stem.len() + 3) };
        with alloc = g { slot.extend_from_slice(stem.as_bytes()); }
        with alloc = g { slot.extend_from_slice(b".rs"); }
        Name::file(&slot)
    });
    [Some(Name::file(path.as_bytes())), alt]
}

#[cfg(test)]
fn planted_rows() -> RowPlants {
    RowPlants {
        row_at_recorded: PLANT_ROW_AT_RECORDED.with(core::cell::Cell::get),
        fine_buckets: PLANT_FINE_BUCKETS.with(core::cell::Cell::get),
        all_dependencies_settled: PLANT_ALL_DEPENDENCIES_SETTLED.with(core::cell::Cell::get),
        fault: PLANT_BODY_FAULT.with(core::cell::Cell::get),
        check_only_guard: PLANT_CHECK_ONLY_GUARD.with(core::cell::Cell::get),
        checked_on_panic: PLANT_CHECKED_ON_PANIC.with(core::cell::Cell::get),
        open_whole: PLANT_OPEN_WHOLE.with(core::cell::Cell::get),
        grains_rebuilt: PLANT_GRAINS_REBUILT.with(core::cell::Cell::get),
    }
}

#[cfg(not(test))]
fn planted_rows() -> RowPlants {
    RowPlants::default()
}

#[cfg(test)]
fn planted_keep_scratch() -> bool {
    PLANT_KEEP_SCRATCH.with(core::cell::Cell::get)
}

#[cfg(not(test))]
fn planted_keep_scratch() -> bool {
    false
}

#[cfg(test)]
fn planted_silent_absent() -> bool {
    PLANT_SILENT_ABSENT.with(core::cell::Cell::get)
}

#[cfg(not(test))]
fn planted_silent_absent() -> bool {
    false
}

/// Where a body's finding is in its item. By tokens, never bytes (rule 71): the task's key is
/// its item's tokens (blaze-zir, "Identity"), so it stands across a comment or a reformat
/// and its stored lines are printed again unentered; a byte range would then point into the old
/// layout, a token place points at the same tokens in the new (`blaze_zir::place_bytes`,
/// at print time).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum FoundAt {
    /// At the item's start: a body whose text's place in its file is not known ([`Unplaced`]).
    Start,
    /// These tokens of the item's text, counted from its first token.
    Tokens(parser::token_key::TokenPlace),
}

/// Per-group cached [`blaze_ladder::front2::tables::task::StretchFront`] initialized at most
/// once across all stretches and workers of a member group.
enum GroupFrontState {
    /// Loaded from a `BSF1` CAS record or freshly built.
    Ready {
        front: blaze_ladder::front2::tables::task::StretchFront,
        /// CAS key of this `BSF1` record (`Some` when read or queued for `store.put`).
        key: Option<Key>,
        /// Newly encoded `BSF1` payload to persist on coordinator merge (`None` on CAS hit or
        /// when the group's front cannot be keyed from `lang` crates alone).
        put: Option<(Key, blaze_own::Vec<u8, SharedAlloc<'static>>)>,
    },
    /// Fresh `StretchFront::new` refused (e.g. `LangTwice`): bodies surface it per body.
    None,
    /// Snapshot read, `BSF1` decode, or `BSF1` encode failed (rule 3: never silently ignored).
    Error(&'static str),
}

/// Computes the content-addressed CAS key for `group`'s `BSF1` [`StretchFront`] record,
/// covering format magic, `BodyCheck` tool identity, and every lang crate in `group.lang`
/// (reader index, `CrateItemKey`, `CrateScope` name, and `CrateScope::WHOLE` digest).
/// Returns `None` if any lang crate is unresolvable or its `CrateScope` digest is `ABSENT`.
fn stretch_front_key<R: ?Sized + CellDigests>(group: &Group<'_, '_>, reads: &R) -> Option<Key> {
    let mut h = Hasher::new(STRETCH_FRONT_KEY_DOMAIN);
    h.update(blaze_ladder::front2::tables::task::STRETCH_FRONT_MAGIC);
    h.update(&group.tool.0.0);
    let count = u32::try_from(group.lang.len()).ok()?;
    h.update(&count.to_le_bytes());
    for &place in group.lang.iter() {
        let place_u32 = u32::try_from(place).ok()?;
        let world_at = group.crates.world_at(place)?;
        let crate_key = group.list.key(world_at);
        let scope_name = blaze_drive::key::crate_scope_name(&crate_key);
        let scope_out = reads.cell(&CellId { of: scope_name, cell: WHOLE });
        if scope_out == ABSENT {
            return None;
        }
        let kind_u64 = u64::try_from(scope_name.kind.index()).ok()?;
        h.update(&place_u32.to_le_bytes());
        h.update(&crate_key.0.0);
        h.update(&kind_u64.to_le_bytes());
        h.update(&scope_name.subject.0);
        h.update(&scope_out.0);
    }
    Some(Key(h.finish()))
}

/// True iff every read recorded while building `front` is a `Names` cell of a crate in
/// `group.lang`, proving [`stretch_front_key`] covers every input (rule 21).
fn stretch_front_reads_in_lang_crates(
    group: &Group<'_, '_>,
    front: &blaze_ladder::front2::tables::task::StretchFront,
) -> bool {
    front.reads().iter().all(|read| {
        let TableRead::Names(cell) = *read else {
            return false;
        };
        let prefix = cell.crate_prefix();
        group.lang.iter().any(|&place| {
            group.crates.world_at(place).map_or(false, |at| group.list.key(at).prefix() == prefix)
        })
    })
}

/// One member crate's check scope as a run reads it: all read-only, shared by its runs. Its
/// crates' records are borrowed in place from the store's mapping for `'r` (engine_records.rs).
struct Group<'f, 'r> {
    columns: ReaderColumns<'r>,
    scope_arena: std::sync::OnceLock<Result<blaze_own::Box<bstd::mem::SharedBump, Global>, &'static str>>,
    list: blaze_world::crate_list::CrateList<'static>,
    /// The member's own `CrateScope` name.
    own: Name,
    /// The `BodyCheck` tool identity (covered by the `BSF1` [`stretch_front_key`], rule 21).
    tool: blaze_drive::Tool,
    /// Its scope's crates in reader order, the member at 0: opened at the setup, or past the
    /// member each at its first question ([`GroupCrates`]).
    crates: GroupCrates<'f, 'r>,
    /// The member's environment, what its bodies' `env!` read: its crate list facts with its
    /// build script's outputs joined (body_types.rs `owner_env_by`), lent to each run, and the
    /// script run read for it (a `Script` task's WHOLE cell), in every body's read list.
    env: Option<EnvLent<'f, 'f>>,
    script: Option<Name>,
    /// The places of its lang crates among `crates`.
    lang: &'f [usize],
    /// Each scope crate's `CrateScope` name, sorted: the whole graph's bucket fact widens to these.
    scope: &'f [Name],
    /// Group-scoped lang-item index and receiver pointers loaded from `BSF1` CAS or built at most
    /// once per member group across all stretches and workers (zero per-stretch rebuilds, zero
    /// stretch-frame growth).
    front: bstd::sync::Once<GroupFrontState>,
    /// Scheduled body items in this member group for this phase: groups with fewer than 2 bodies
    /// leave `goals` uninitialized so 1-body incremental edits pay zero table overhead.
    bodies: u32,
    /// Group-scoped shared trait goals table allocated lazily in `shared.heap.shared()` when
    /// `bodies >= 2` and dropped when `Bodies` ends (rule 70): never shared across member groups.
    goals: bstd::sync::Once<blaze_ladder::front2::tables::goals::GoalTable<SharedAlloc<'static>>>,
    /// Group-scoped immutable inverted `NoImplsOf` filter shared across all workers and stretches
    /// of this member group (eliminates 32× per-worker `AnyFilterCache` rebuilds).
    shared_any: bstd::sync::Once<Option<blaze_ladder::front2::buckets::SharedAnyFilter>>,
    /// All stretches see this request's same ordered records, proc-macro flags and impl
    /// shelf. A new setup gets a new group even when its BSF1 front survives an edit.
    solver_snapshot: std::sync::OnceLock<Option<ContentId>>,
    /// The group's crate keys, read grains and head subjects are immutable for this setup.
    frozen_scope: std::sync::OnceLock<Result<FrozenScope<'static>, &'static str>>,
    /// Separate module bitmaps for the member's names and exports records.
    own_module_cache: std::sync::OnceLock<(
        blaze_scope::names_record::VerifiedModules<'r, SharedAlloc<'static>>,
        blaze_scope::names_record::VerifiedModules<'r, SharedAlloc<'static>>,
    )>,
    /// D189 CAS sidecar keys (`BZHB` v2 `HeldBodiesRecord`, `BZMT` v5 `TreeRecord`, and optional
    /// `MacroEffect`-enriched `ItemsRecord`) discovered from the member's `CrateScope` record.
    d189_parts: Option<crate::engine_body_plan::CrateD189Parts>,
}

impl<'f, 'r> Group<'f, 'r> {
    /// This group's scope crates as a stretch opens records over them, binding the member's own
    /// lazy `names_proof` to [`Self::own_module_cache`] so each module of the member crate is
    /// verified at most once across all stretches and workers of the group.
    fn scope<'a>(
        &'a self,
        records: &'a dyn crate::front_load::OpenByNeed,
        heap: &'static blaze_own::Heap,
    ) -> crate::run_names::ScopeCrates<'a, 'a> {
        match &self.crates {
            GroupCrates::Opened(crates) => crate::run_names::ScopeCrates::Opened(crates.as_slice()),
            GroupCrates::ByNeed { own, rest } => {
                let (names, exports) = self.own_module_cache.get_or_init(|| (
                    own.records.names_proof.new_module_cache(heap.shared()),
                    own.records.exports_proof.new_module_cache(heap.shared()),
                ));
                let bound_own = crate::run_names::Crate {
                    records: crate::front_load::CrateRecords {
                        names_proof: own.records.names_proof.bind_cache(names),
                        exports_proof: own.records.exports_proof.bind_cache(exports),
                        ..own.records
                    },
                    ..*own
                };
                crate::run_names::ScopeCrates::ByNeed(crate::run_names::ByNeedScope {
                    own: bound_own,
                    rest,
                    records,
                })
            }
        }
    }
}

/// A group's scope crates in reader order, the member at 0: the two arms of piece C (a) (rule
/// 78, the arms of [`OpenWorld`]). [`GroupCrates::Opened`]: every crate's records opened at the
/// setup ([`Whole`], [`scope_of_cached`]); [`GroupCrates::ByNeed`]: the member's alone, every other
/// crate's at the first question a body job asks of it (the request's
/// [`crate::front_load::ScopeRecords`], [`scope_by_need`]). Both answer every question alike: the
/// engine tests' oracle runs [`Whole`] against [`ByNeed`].
enum GroupCrates<'f, 'r> {
    Opened(Vec<Crate<'r>, Global>),
    ByNeed { own: Crate<'r>, rest: &'f [crate::front_load::Unopened] },
}

impl<'r> GroupCrates<'_, 'r> {
    fn len(&self) -> usize {
        match self {
            GroupCrates::Opened(crates) => crates.len(),
            GroupCrates::ByNeed { rest, .. } => rest.len() + 1,
        }
    }

    /// The member's own crate (reader crate 0).
    fn own(&self) -> Option<&Crate<'r>> {
        match self {
            GroupCrates::Opened(crates) => crates.first(),
            GroupCrates::ByNeed { own, .. } => Some(own),
        }
    }

    /// Reader crate `k`'s place in the crate list.
    fn world_at(&self, k: usize) -> Option<usize> {
        match self {
            GroupCrates::Opened(crates) => crates.get(k).map(|one| one.world_at),
            GroupCrates::ByNeed { own, rest } => match k {
                0 => Some(own.world_at),
                k => rest.get(k - 1).map(|one| one.world_at),
            },
        }
    }

    /// Each crate's key in reader order, none opened for it.
    fn keys(&self) -> impl Iterator<Item = blaze_id::CrateItemKey> + '_ {
        let (opened, own, rest) = match self {
            GroupCrates::Opened(crates) => (&crates[..], None, &[][..]),
            GroupCrates::ByNeed { own, rest } => (&[][..], Some(own.records.key), *rest),
        };
        opened.iter().map(|one| one.records.key).chain(own).chain(rest.iter().map(|one| one.key))
    }

    /// The crates as a reader's records are opened over them, by-need ones from `records`.
    fn scope<'a>(&'a self, records: &'a dyn crate::front_load::OpenByNeed) -> crate::run_names::ScopeCrates<'a, 'a> {
        match self {
            GroupCrates::Opened(crates) => crate::run_names::ScopeCrates::Opened(&crates[..]),
            GroupCrates::ByNeed { own, rest } => crate::run_names::ScopeCrates::ByNeed(crate::run_names::ByNeedScope { own: *own, rest, records }),
        }
    }

    /// The crates with their records in reader order, for a refusal's words alone
    /// (engine_head_consts.rs `UnplacedIn`, which names a crate by its reader index): a by-need
    /// crate opened now, the list ending before the first whose record does not open (so every
    /// index kept is its crate's; that crate's job is refused by the load's words when a body
    /// asked it: front_load.rs `StoreLoad::refused`).
    fn opened<'a>(&'a self, records: &'a dyn crate::front_load::OpenByNeed, g: blaze_own::Alloc<'static>) -> Scratch<'static, Crate<'a>> {
        let mut all = with alloc = g { Scratch::with_capacity(self.len()) };
        match self {
            GroupCrates::Opened(crates) => with alloc = g { all.extend_from_slice(crates) },
            GroupCrates::ByNeed { own, rest } => {
                with alloc = g { all.push(*own); }
                for one in rest.iter() {
                    let Ok(opened) = records.open(one) else { break };
                    with alloc = g { all.push(Crate { records: opened, name: one.name, package: one.package, world_at: one.world_at }); }
                }
            }
        }
        all
    }
}

/// One crate's check scope with its records opened: what the Heads stage files a crate's impls
/// over and the Bodies stage checks a member's bodies over ([`scope_of_cached`], the one rule of both).
pub(crate) struct Scope<'r> {
    /// The crate's own records.
    pub(crate) own_records: crate::front_load::CrateRecords<'r>,
    /// Its scope's crates in reader order, the crate at 0 (cut at the first without records).
    pub(crate) crates: Vec<Crate<'r>, Global>,
    /// The places of its lang crates among `crates`.
    pub(crate) lang: Vec<usize, Global>,
    /// Each scope crate's `CrateScope` name, sorted.
    pub(crate) scope: Vec<Name, Global>,
    /// The first scope crate without records, by its world index, when `crates` was cut there,
    /// and why (one value, so a cut never lacks its cause): what a refusal names (rule 19, plan
    /// row A8, [`Scope::cut_cause`]), and, by its `CrateScope` name ([`Scope::cut_name`]), what
    /// a refusal of the cut scope reads beside `scope`.
    pub(crate) cut: Option<(usize, CutWhy)>,
}

impl Scope<'_> {
    /// The `CrateScope` name of the crate the scope was cut at ([`Scope::cut`]), the cell a
    /// refusal of the cut scope reads (as ABSENT where that crate has no `Names` task).
    pub(crate) fn cut_name(&self, list: &blaze_world::crate_list::CrateList<'static>) -> Option<Name> {
        self.cut.as_ref().map(|(one, _)| blaze_drive::key::crate_scope_name(&list.key(*one)))
    }

    /// The crate the scope was cut at and why, by its name: what a refusal of the cut scope
    /// prints (`check scope holds `p`, which ...`).
    pub(crate) fn cut_cause(&self, list: &blaze_world::crate_list::CrateList<'static>) -> Option<CutCause<'_>> {
        self.cut.as_ref().map(|(one, why)| CutCause { krate: CrateGraph::name(list, *one), why })
    }
}

/// Why a check scope was cut at one of its crates ([`Scope::cut`]).
#[derive(Debug)]
pub(crate) enum CutWhy {
    /// The crate's `CrateScope` task defines no names record this command: it failed
    /// (`failed`), or no `Names` task was planned for it.
    NoNamesRecord { failed: bool },
    /// Its names record is defined but could not be read in place (engine_records.rs).
    Unreadable(crate::engine_records::ReadError),
}

/// A cut scope's crate and its [`CutWhy`], printed after "its crate's" or "its member's".
pub(crate) struct CutCause<'s> {
    pub(crate) krate: &'static str,
    pub(crate) why: &'s CutWhy,
}

impl core::fmt::Display for CutCause<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let krate = self.krate;
        match self.why {
            CutWhy::NoNamesRecord { failed: true } => {
                write!(f, "check scope holds `{krate}`, which has no names record this command (its `CrateScope` task failed: that failure is reported at it)")
            }
            CutWhy::NoNamesRecord { failed: false } => {
                write!(f, "check scope holds `{krate}`, which has no names record this command (it has no `Names` task: engine_names.rs `plan`)")
            }
            CutWhy::Unreadable(error) => write!(f, "check scope holds `{krate}`, whose names record could not be read: {error} (engine_bodies.rs `scope_of`)"),
        }
    }
}

/// Why crate `at` has no check scope at all ([`scope_of_cached`]): each drop the read could meet,
/// typed, with the crate named (rule 19).
#[derive(Debug)]
pub(crate) enum ScopeRefusal {
    /// The crate's own `CrateScope` task defines no names record this command: it failed
    /// (`failed`, reported at it), or no `Names` task was planned for it.
    NoNamesRecord { krate: &'static str, at: usize, failed: bool },
    /// Its own names record is defined but could not be read in place.
    Records { krate: &'static str, at: usize, error: crate::engine_records::ReadError },
    /// Its check scope could not be made from the crate graph (blaze-world check_scope.rs).
    CheckScope { error: blaze_world::check_scope::ScopeError<'static> },
}

impl core::fmt::Display for ScopeRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ScopeRefusal::NoNamesRecord { krate, failed: true, .. } => {
                write!(f, "crate `{krate}` has no names record this command (its `CrateScope` task failed: that failure is reported at it)")
            }
            ScopeRefusal::NoNamesRecord { krate, failed: false, .. } => {
                write!(f, "crate `{krate}` has no names record this command (it has no `Names` task: engine_names.rs `plan`)")
            }
            ScopeRefusal::Records { krate, error, .. } => write!(f, "the names record of crate `{krate}` could not be read: {error} (engine_bodies.rs `scope_of`)"),
            ScopeRefusal::CheckScope { error } => write!(f, "its check scope could not be made: {error} (engine_bodies.rs `scope_of`)"),
        }
    }
}

/// Crate `at`'s check scope (blaze-world check_scope.rs `check_scope_in`), reusing `cache` so
/// each crate's records are asked of `read` at most once per phase across all scopes built with
/// `cache`.
#[expect(clippy::too_many_arguments, reason = "a stage's handles, each named")]
pub(crate) fn scope_of_cached<'r>(
    cache: &mut crate::front_load::CrateRecordsCache<'r>,
    read: &mut EngineRecords<'r>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    names: NamesInputs<'_, '_>,
    list: &blaze_world::crate_list::CrateList<'static>,
    at: usize,
    heap: &'static blaze_own::Heap,
) -> Result<(Scope<'r>, bool), ScopeRefusal> {
    let g = heap.alloc();
    let (_, own_records) = cache.records_of(read, cx, store, names, list, at, g)?;
    let no_core = blaze_scope::names_record::NamesRecord::open(own_records.names_proof).crate_root().head().no_core;
    let checked = blaze_world::check_scope::check_scope_in(list, at, no_core, g).map_err(|error| ScopeRefusal::CheckScope { error })?;
    let mut scope = Scope { own_records, crates: Vec::new_in(Global), lang: Vec::new_in(Global), scope: Vec::new_in(Global), cut: None };
    crate::front_load::lang_places_of(&checked, list, |place| scope.lang.push(place));
    let mut whole = true;
    for one in checked.crates() {
        let (input, records) = match cache.records_of(read, cx, store, names, list, one, g) {
            Ok(found) => found,
            Err(ScopeRefusal::NoNamesRecord { failed, .. }) => {
                whole = false;
                scope.cut = Some((one, CutWhy::NoNamesRecord { failed }));
                break;
            }
            Err(ScopeRefusal::Records { error, .. }) => {
                whole = false;
                scope.cut = Some((one, CutWhy::Unreadable(error)));
                break;
            }
            Err(ScopeRefusal::CheckScope { error }) => return Err(ScopeRefusal::CheckScope { error }),
        };
        scope.crates.push(Crate { records, name: CrateGraph::name(list, one), package: list.shown_from(one), world_at: one });
        scope.scope.push(input.name);
    }
    scope.scope.sort_unstable();
    Ok((scope, whole))
}

/// Reuses the crate-indexed closure and projected cells for units with the same owner.
/// Standing units can defer resolving dependency Names inputs until their first record read.
fn scope_by_need<'f, 'r>(
    ctx: &GroupsStage1Ctx<'_, '_, '_, '_, '_, 'f, '_>,
    scopes: &WorkspaceScopeSetup<'f>,
    at: usize,
    own_records: crate::front_load::CrateRecords<'r>,
    no_core: bool,
    defer_inputs: bool,
) -> Result<Result<MadeScope<'f, 'r>, ScopeRefusal>, CliError> {
    let list = ctx.list;
    let own = Crate { records: own_records, name: CrateGraph::name(list, at), package: list.shown_from(at), world_at: at };
    // The no_core bit is part of the shared own records. A deferred input row may differ
    // from a resolved row because a missing Names input cuts the resolved scope.
    let slots = scopes.rows.get(at).ok_or(CliError::Text { what: "member scope row missing" })?;
    let [resolved, deferred] = slots;
    let slot = if defer_inputs { deferred } else { resolved };
    if let Some(&row) = slot.get() {
        return Ok(Ok(MadeScope::ByNeed { own, row }));
    }
    let checked = match scopes.checked(ctx, at, no_core) {
        Ok(checked) => checked,
        Err(cause) => return Ok(Err(cause)),
    };
    let own_name = blaze_drive::key::crate_scope_name(&list.key(at));
    let mut lang = Vec::new_in(ctx.g);
    crate::front_load::lang_places_of(&checked, list, |place| lang.push(place));
    let mut rest = Vec::with_capacity_in(checked.readers().len().saturating_sub(1), ctx.g);
    let mut cut = None;
    for one in checked.crates().skip(1) {
        let key = list.key(one);
        let scope_name = blaze_drive::key::crate_scope_name(&key);
        let name = CrateGraph::name(list, one);
        let input = if defer_inputs {
            Input { name: scope_name, at: Key::default(), out: ABSENT }
        } else if let Some(input) = scopes.input_of(ctx, one) {
            input
        } else {
            cut = Some((one, CutWhy::NoNamesRecord { failed: ctx.names.failed(scope_name) }));
            break;
        };
        let unopened = crate::front_load::Unopened { input, key, world_at: one, name, package: list.shown_from(one) };
        if let Some(planted) = ctx.planted_unreadable {
            let present: Result<(), crate::engine_records::ReadError> = if planted == name {
                Err(crate::front_load::LoadError::NotInStore { name: input.name, at: input.at }.into())
            } else if ctx.names.live_record(input.name).is_some() {
                Ok(())
            } else {
                crate::front_load::present(ctx.snapshot, &unopened).map_err(|why| {
                    CliError::Store(crate::store::StoreFailure::SnapshotRead {
                        reading: "record read for a check scope (front_load.rs `present`)",
                        of: crate::engine_head_notes::leak(ctx.g, format_args!("{} (its check scope's crate {name})", list.root(at))),
                        key: input.at,
                        why,
                    })
                })?
            };
            if let Err(error) = present {
                cut = Some((one, CutWhy::Unreadable(error)));
                break;
            }
        }
        rest.push(unopened);
    }
    let mut names = Vec::with_capacity_in(rest.len() + 1, ctx.g);
    names.push(own_name);
    names.extend(rest.iter().map(|one| one.input.name));
    let cut_name = cut.as_ref().map(|(one, _)| blaze_drive::key::crate_scope_name(&list.key(*one)));
    let mut cells = Vec::with_capacity_in(names.len() + 2, ctx.g);
    cells.push(CellId { of: ctx.graph.name, cell: WHOLE });
    cells.extend(names.iter().copied().chain(cut_name).map(|name| ctx.grains.place(CellId { of: name, cell: WHOLE }, false)));
    cells.sort_unstable();
    cells.dedup();
    for name in &mut names {
        *name = placed_scope_name(ctx, own_name, *name);
    }
    names.sort_unstable();
    names.dedup();
    let (cut_words, cut_missing) = member_scope_cut(ctx, &cut);
    if let Some((_, CutWhy::Unreadable(error))) = cut {
        bstd::error::ignored(error, Ignore::SaidInRefusal);
    }
    let row = *slot.get_or_init(|| ByNeedScopeRow {
        rest: ctx.frame.alloc_slice_copy(&rest),
        lang: ctx.frame.alloc_slice_copy(&lang),
        names: ctx.frame.alloc_slice_copy(&names),
        cells: ctx.frame.alloc_slice_copy(&cells),
        cut_words,
        cut_missing,
    });
    Ok(Ok(MadeScope::ByNeed { own, row }))
}

#[derive(Clone, Copy)]
struct ByNeedScopeRow<'f> {
    rest: &'f [crate::front_load::Unopened],
    lang: &'f [usize],
    names: &'f [Name],
    cells: &'f [CellId],
    cut_words: Option<&'static str>,
    cut_missing: Option<(Name, bool)>,
}

enum MadeScope<'f, 'r> {
    Opened(Scope<'r>),
    ByNeed { own: Crate<'r>, row: ByNeedScopeRow<'f> },
}

/// Each outlined file's bodies by name with their labels (or the words of why its text could
/// not be read again), as [`planned_label`] makes them: in the request's frame.
type Labels<'f> = blaze_own::BTreeMap<u32, Result<blaze_own::BTreeMap<Name, &'f str, &'f Frame>, &'f str>, &'f Frame>;

/// The label body `name` of outline `file` prints when it was refused before any records named
/// it (a member's scope not read, its file claimed by no unit): the label a checked body prints
/// (`groups`: [`crate::item_name::shown_name`] of its outline item, or the macro call it is),
/// made from the file's text outlined again under its part's edition, once a file (`labels`).
/// Only printed, never keyed (rule 71). A file whose text no longer outlines to the body
/// prints "" ([`crate::engine_body_plan::Named`] then names its place); one that cannot be read
/// prints why, in braces as a label that is not a name.
fn planned_label<'f>(labels: &mut Labels<'f>, cx: &Cx, root: &Dir<ReadWrite>, outlined: &[crate::engine_tasks::Outlined<'_>], file: u32, name: Name, frame: &'f Frame) -> &'f str {
    let labels = labels.entry(file).or_insert_with(|| {
        file_labels(cx, root, outlined, file, frame).map_err(|lost| {
            let words = blaze_own::text::format(frame, core::format_args!("{{a body of a file whose text could not be read again to name it: {lost}}}"));
            &*words.into_bump_str()
        })
    });
    match labels {
        Ok(bodies) => bodies.get(&name).copied().unwrap_or(""),
        Err(words) => *words,
    }
}

/// Why a file's text could not be read again for its bodies' labels ([`planned_label`]).
#[derive(Debug)]
enum LabelLost {
    /// No outline of that index ([`crate::engine_tasks::Outlined`]).
    NoOutline { file: u32 },
    Path(bstd::path::PathError),
    Read(bstd::fs::FsError),
    NotText,
    NoEdition { byte: u8 },
}

impl core::fmt::Display for LabelLost {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            LabelLost::NoOutline { file } => write!(f, "outline {file} is not among the planner's"),
            LabelLost::Path(error) => write!(f, "its path: {error}"),
            LabelLost::Read(error) => write!(f, "{error}"),
            LabelLost::NotText => f.write_str("its bytes are not UTF-8"),
            LabelLost::NoEdition { byte } => write!(f, "its edition byte {byte} is no edition"),
        }
    }
}

/// Every body of outline `file` by its name ([`work::body_name`]), each labelled as `groups`
/// labels a checked one.
fn file_labels<'f>(cx: &Cx, root: &Dir<ReadWrite>, outlined: &[crate::engine_tasks::Outlined<'_>], file: u32, frame: &'f Frame) -> Result<blaze_own::BTreeMap<Name, &'f str, &'f Frame>, LabelLost> {
    let one = outlined.get(bstd::int::idx(file)).ok_or(LabelLost::NoOutline { file })?;
    let path = core::str::from_utf8(&one.path).map_err(|_| LabelLost::NotText)?;
    blaze_mem::frame::task(blaze_mem::Tag::Parse, |scratch| {
        let mut bytes = bstd::mem::Bytes::new_in(scratch, "a source file whose refused bodies are named");
        crate::sweep::read_checkout_file(cx, root, path, &mut bytes).map_err(|err| match err {
            crate::work::Unread::Path(error) => LabelLost::Path(error),
            crate::work::Unread::Fs(error) => LabelLost::Read(error),
            crate::work::Unread::Text(_) | crate::work::Unread::Changed => LabelLost::NotText,
        })?;
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| LabelLost::NotText)?;
        let edition = work::FileEdition::from_byte(one.edition).ok_or(LabelLost::NoEdition { byte: one.edition })?;
        let erased = blaze_own::Erased::new(scratch);
        let outline = crate::multi_target::outline(text, edition, erased.handle());
        let mut found = blaze_own::BTreeMap::new_in(frame);
        for item in outline.items().iter() {
            if work::checked_body(&outline, item).is_none() && !work::expansion_entry(&outline, item, text) {
                continue;
            }
            let shown = crate::item_name::shown_name(item, text);
            let label = match shown.is_empty() {
                false => blaze_own::text::format(frame, core::format_args!("{shown}")),
                true => blaze_own::text::format(frame, core::format_args!("{{a macro call}}")),
            };
            let label: &'f str = label.into_bump_str();
            found.entry(work::body_name(one.name, &outline, item, text)).or_insert(label);
        }
        Ok(found)
    })
}

/// Only used within the immutable outline slice of one setup phase.
fn task_outline(outlined: &[Outlined<'_>], task: &Task) -> Result<u32, EngineCheckError> {
    let body = task.planned.name;
    let at = outlined.binary_search_by_key(&task.planned.file, |one| one.name)
        .map_err(|_| EngineCheckError::Unplaced { body, what: "its file is none of the request's outlines (the ready setup reads back every owed file: engine_check.rs `checking`)" })?;
    u32::try_from(at).map_err(|_| EngineCheckError::Unplaced { body, what: "its outline index exceeds u32" })
}

/// Resolve body and lint findings against the outlines supplied to the printer.
pub(crate) fn placement<'o, 'h>(outlined: &'o [Outlined<'h>], file: Name, body: Name) -> Result<(&'o Outlined<'h>, blaze_surface::Edition), EngineCheckError> {
    let file = outline_for(outlined, file).ok_or(EngineCheckError::Unplaced { body, what: "its file is none of the planner's outlines" })?;
    let edition = work::FileEdition::from_byte(file.edition).ok_or_else(|| {
        // Unplaced outlives the request's frames and requires a static reason.
        let path = reported_path(outlined, file.name);
        let what = std::format!("its file's edition byte {:#04X} is no edition (file {:?}, path `{path}`)", file.edition, file.name).leak();
        EngineCheckError::Unplaced { body, what }
    })?;
    Ok((file, edition.syntax))
}

/// Body `one`'s subject (D164, rule 19): its file's checkout path and its item as written, or
/// its place in its file's outline, both in `frame`. A file that is none of the planner's
/// outlines or a path that is not UTF-8 is a typed stop naming the body, never a "?".
/// `base`: the body's base name (its outline part's, D191), which its outline is asked by: a
/// row at a unit's view (`name`) is no part of the outline, and every row of one body names the
/// same item, so the printer's groups count the body once (engine_lines.rs `grouped_lines`).
fn body_subject<'p>(one: &Ran<'_>, name: Name, base: Name, outlined: &[Outlined<'_>], frame: &'p Frame) -> Result<blaze_report::finding::Subject<'p>, EngineCheckError> {
    let (file, _) = placement(outlined, one.file, name)?;
    let path = core::str::from_utf8(&file.path).map_err(|_| EngineCheckError::Unplaced { body: name, what: "its file's checkout path is not UTF-8" })?;
    let item = blaze_own::text::format(frame, core::format_args!("{}", crate::engine_body_plan::Named::of(one.label, file, base)));
    let item: &'p str = item.into_bump_str();
    Ok(blaze_report::finding::Subject::Item { file: work::held_str(path, frame), item })
}

/// The rule a body's note says it was not finished by (`None`: no note, so `checked` decides): an
/// `Unchecked` note is `TYPES_NOT_CHECKED`, a `BorrowsUnchecked` one `BORROWS_NOT_CHECKED`, and
/// every refusal, panic, frame refusal and task fault `work::NOT_RUN` (those notes carry no rule
/// number of their own). A body with no note that did not run is `NOT_RUN` too.
fn note_rule<E>(said: Option<&Said<E>>, checked: bool) -> Option<u16> {
    match said {
        Some(Said::Unchecked { .. }) => Some(crate::body_types::TYPES_NOT_CHECKED),
        Some(Said::BorrowsUnchecked(_)) => Some(crate::body_types::BORROWS_NOT_CHECKED),
        Some(Said::Task(_) | Said::Panicked | Said::FrameUsedUp { .. } | Said::Refused(_) | Said::RefusedAtPlan(_)) => Some(work::NOT_RUN),
        None if !checked => Some(work::NOT_RUN),
        None => None,
    }
}

/// The run facts records' payloads of the bodies that ran in a run (engine_body_facts.rs), made at
/// the merge from the run's `One`s. They live in the PHASE's arena, handed back by
/// [`BodiesStage::run_phase`] to the caller, which drops them after that phase's put: not a field
/// of a body's row (`Ran`) nor of the stage, and nothing of them is in the request's frame.
pub(crate) struct MadeFacts<'p> {
    bytes: SVec<'p, u8>,
    /// (name, from, to) in `bytes`, sorted by name.
    index: SVec<'p, (Name, usize, usize)>,
}

/// One body a run checks.
#[derive(Clone, Copy)]
struct One<'f> {
    task: Task,
    /// The bodies it checks: one, or each an expansion at its entry wrote (none: a clean pass).
    items: &'f [ItemKey],
    group: u32,
    edition: blaze_surface::Edition,
    file: u32,
    label: &'f str,
    place: Place<'f>,
    /// The cells that say the units ranked before its checker do not hold it (engine_body_plan.rs
    /// `Holders::cells`): in its reads, so a unit that comes to hold it enters it again.
    held: &'f [CellId],
    /// `Some`: one slice of an entry predicted past [`SLICE_BYTES`], its `items`, `costs` and
    /// `place.written` that slice's ([`Part`]); `None`: the whole entry.
    part: Option<Part>,
    /// Each body's predicted cost, one an item ([`text_bytes`]): what a run and a slice are cut
    /// by ([`SLICE_BYTES`]).
    costs: &'f [u32],
    /// Each body's checker key as a program calls it, one an item in its order ([`asked_keys`]):
    /// its run facts' covers.
    asked: &'f [blaze_typeck::ItemKey],
}

/// Where a slice's bodies are in its entry's: from item `from`, of `whole` items. A slice's
/// result is joined into its entry's after the join ([`join_slices`]); while it runs, its
/// verdict is never the entry's (an entry of more than one body has the merged digest, even
/// in a slice of one).
#[derive(Clone, Copy)]
struct Part {
    from: u32,
    whole: u32,
}

impl One<'_> {
    fn path<'o>(&self, outlined: &'o [Outlined<'_>]) -> &'o [u8] {
        // Checked when the coordinator creates this run entry.
        outlined.get(bstd::int::idx(self.file)).map_or(&[], |one| one.path.as_slice())
    }
}

/// The phase-independent handles the Bodies phase reads.
pub(crate) struct Handles<'h, 'e, 'n, 'o> {
    pub(crate) root: &'h Dir<ReadWrite>,
    pub(crate) env: &'h FetchEnv<'e>,
    /// The `UnitGraph`'s record as a reader takes it; `None`: the command has no graph.
    pub(crate) graph: Option<Input>,
    /// Each crate's names input, by the one seam (engine_names.rs `NamesInputs`): the stage's
    /// entries on the phase path, and the standing rows beside them on the ready driver's.
    pub(crate) names: Option<NamesInputs<'h, 'n>>,
    pub(crate) outlined: &'h [Outlined<'o>],
    pub(crate) workers: NonZeroU32,
    pub(crate) clock: &'h Clock,
    /// Where each body says it runs (engine_status.rs); a stop refuses the bodies not begun.
    pub(crate) board: &'h crate::engine_status::Board<'h>,
    /// The `BodyCheck` kind's tool (engine_store.rs `tools`): in each member listing row's key
    /// (engine_member_rows.rs `row_key`), as it is in every body task's.
    pub(crate) tool: blaze_drive::Tool,
    /// When the check is scoped to a subset of workspace units (`blaze test <member>` / `blaze run`
    /// / `blaze export`), the transitive closure of active crate indices in the `CrateList`.
    pub(crate) scoped: Option<&'h crate::engine_check::ScopedUnits>,
    /// Sorted task names promoted by the outer engine scheduler, if demand is restricted.
    pub(crate) reachable: Option<&'h [Name]>,
}

impl Handles<'_, '_, '_, '_> {
    pub(crate) fn is_reachable(&self, name: Name) -> bool {
        self.reachable.map_or(false, |names| names.binary_search(&name).is_ok())
    }
}

/// Why the Bodies stage checks no body this command, and the cells that stop is a function of
/// (plan row A8; none: owed), from [`BodiesStage::groups`].
type Stop<'f> = (&'static str, &'f [CellId]);

/// The on-demand packs of the crate list's trees and its corrected files (body_types.rs `Kept::lazy_trees`).
type Trees = crate::body_types::LazyTreesHeld;

/// What [`BodiesStage::groups`] found: each member's group, each body's place, the files of
/// member crates, and the members' names.
struct Found<'f, 'r> {
    grains: ReadGrains<'static>,
    groups: Vec<Group<'f, 'r>, Global>,
    /// One a body a unit's records found: in the request's heap, never the command's fixed
    /// frame; in the units' order, indexed by `holders`' decisions.
    took: Vec<Took<'f>, blaze_own::Alloc<'static>>,
    /// Every member unit's word on the files its module tree reaches and the bodies its records
    /// hold: who checks each body (engine_body_plan.rs).
    holders: crate::engine_body_plan::Holders<'f>,
    members: Vec<Name, Global>,
    /// Every member crate's names cell (`WHOLE`), with a `Names` task or without, sorted.
    member_cells: Vec<CellId, Global>,
    /// Bodies a macro wrote that no entry covers (covered.rs `written_by` gave no file entry, and
    /// `in_blocks` no block), summed over the members' listing rows: checked by no task, said in
    /// the profile.
    uncovered: u32,
    /// Each member crate's outlined files by its key's prefix and its items record's file
    /// index, sorted: where a head read finds its head task (engine_heads.rs `Owners`, [`widen`]).
    heads: SVec<'f, crate::engine_heads::Subject>,
    trees: Trees,
}

/// The stage: the crates' records read once a command, and every body's result.
pub(crate) struct BodiesStage<'f> {
    pub(crate) early_jit: Option<blaze_own::Box<crate::engine_check::EarlyJit, SharedAlloc<'static>>>,
    pub(crate) ready: Option<crate::engine_check::ReadyBodies>,
    /// The records read so far, shared with the Heads stage (engine_heads.rs).
    pub(crate) kept: Kept,
    /// Every crate's impl tables, put by the Heads stage (engine_heads.rs) and read only from
    /// the Bodies phase on: each run lends it (`TableSet::lent`).
    pub(crate) shelf: ImplShelf,
    /// Every body entered, sorted by name after its phase.
    pub(crate) ran: Vec<Ran<'f>, Global>,
    /// All runs append in order. The frame reserves space for a phase's findings in one go.
    findings: Option<Vec<BodyFinding<'f>, &'f Frame>>,
    /// Each checkout file a body read as data through its `Given` cell, with the answer it saw
    /// (`RunOut::data_files`), over every run: [`BodiesStage::data_files`]. `None`: none.
    data_files: Option<Vec<(&'f str, ContentId), &'f Frame>>,
    /// Rows with no note or findings (including rows the plan left outside).
    clean: u32,
    /// Item bodies checked and tasks with at least one item body.
    items: u64,
    item_tasks: u64,
    /// Bodies of files no member crate of the graph holds: checked by no crate, counted.
    pub(crate) ownerless: u32,
    /// Their files, by name, sorted and once each.
    ownerless_files: blaze_own::BTreeSet<Name, Global>,
    /// The phase's wall time, ns, and the runs it was cut into.
    pub(crate) wall_ns: u64,
    pub(crate) runs: u32,
    /// Bodies a macro wrote that no entry covers (`Found::uncovered`), said in the profile.
    uncovered: u32,
    /// Their note's words, the first named by label ([`MOST_UNCOVERED_NAMED`], [`Uncovered`]):
    /// the request's lines say them ([`BodiesStage::plan_lines`]), so none is left out in
    /// silence (rule 3). `None`: every body a macro wrote is covered.
    uncovered_note: Option<&'static str>,
    /// Whether this request's phase found the members' records (`groups` ran whole): else the
    /// uncovered note stands from the last request's lines.
    groups_found: bool,
    /// The most a body's scratch frame held when its body ended, over every run ([`RunOut`]).
    scratch_most: u64,
    /// What every run's scratch and stretch frames held committed ([`FramesHeld`]).
    frames: FramesHeld,
    /// The bodies checked from the request's frozen heads, refused at a seed, and their rounds
    /// (engine_seeds.rs `SeedTally`), summed over every run.
    pub(crate) seeds: crate::engine_seeds::SeedTally,
    /// Every head not frozen, this request's and the standing head tasks' (engine_head_notes.rs),
    /// set before the Bodies phase: a body that reads one names it and quotes why.
    pub(crate) heads_failed: crate::engine_head_notes::Failed,
    /// Bodies no unit holds (engine_body_plan.rs): no unit's, never refused; a file's note once.
    outside: crate::engine_body_plan::Outside,
    /// How a body's names reads are kept (engine_scope_reads.rs), the command's choice.
    scope_reads: crate::engine_scope_reads::ScopeReadsAs,
    /// Expansion-text record demands through this phase's request snapshot.
    pub(crate) expansion_demands: u64,
    /// Distinct expansion-text record keys demanded through this phase's snapshot.
    pub(crate) expansion_keys: u64,
    /// What `groups` opened, listed and keyed against what the phase owed ([`OwedListing`]),
    /// summed over the request's phases: the profile's floor line (rule 67).
    owed_listing: OwedListing,
    /// The key of each member listing row this request read or put (engine_member_rows.rs),
    /// in the request's heap: what the answer's root names so the next command finds them
    /// ([`BodiesStage::member_row_keys`]). `None`: no row yet.
    member_rows: Option<Vec<Key, blaze_own::Alloc<'static>>>,
    /// Profile totals only. The page holding each BodyCheck pins its typed and BSD1 records.
    typed_puts: usize,
    typed_bytes: u64,
    untyped_clean: u32,
    /// Pillar #4 per-body `ModBloom` filters accumulated from `Recorder::mod_blooms()` on
    /// `InterfaceCell::ModNames`/`ModExports` reads, sorted and unioned via [`BodiesStage::reader_blooms`].
    reader_blooms: Option<std::vec::Vec<(CellId, Name, blaze_engine::ModBloom), blaze_own::Alloc<'static>>>,
    /// Bodies matched against D189 `BZHB` v2 `HeldBodiesRecord` across stretches.
    d189_held_bodies: u64,
    /// Every stretch's setup before its first body ([`StretchSetup`]), summed over the phases.
    setup: StretchSetup,
    /// Summed internal body-check `cost::Part` breakdown (`setup`, `lower`, `heads`, `rounds`,
    /// `impls`, `borrows`, `reads`) reported in `.blaze/profile.txt`.
    cost: blaze_ladder::front2::tables::cost::Spent,
    /// Each slice's task as the profile names it ([`Part`], [`BodiesStage::task_label`]): its
    /// time's name (its first body's), its entry's label, and its bodies' place in the entry.
    /// `None`: no entry was sliced.
    slices: Option<blaze_own::BTreeMap<Name, SliceLabel<'f>, &'f Frame>>,
    /// Each run's predicted cost against its thread time ([`SLICE_BYTES`]), for the profile's
    /// `bodies cost:` line.
    cost_fit: CostFit,
    /// What the read grains are taken from (engine_scope_reads.rs `GrainsIn`), set by the
    /// driver before the first Bodies phase ([`BodiesStage::grains_from`]): the last request's
    /// grains record and the serial of the answer this request starts from. `None`: made whole.
    grains_last: Option<(Option<Key>, u64)>,
    /// Every `CrateScope` and `ImplBucket` task this request entered so far, sorted, in the
    /// request's heap ([`BodiesStage::note_entered`]): the crates whose grain facts are read
    /// again. `None`: none entered yet.
    grains_entered: Option<Covariant<'static, CapVec<Name>>>,
    /// The grains record this request put, for the driver to name under the checkout's grains
    /// root ([`BodiesStage::grains_record`]).
    grains_key: Option<Key>,
    /// The profile's `bodies: read grains` line, summed over the phases.
    grains_line: Option<crate::engine_scope_reads::GrainsLine>,
    /// The last request's members record (engine_members_record.rs) and the serial of the
    /// answer this request starts from, set by the driver before the first Bodies phase
    /// ([`BodiesStage::members_from`]). `None`: none named.
    members_last: Option<(Option<Key>, u64)>,
    /// The outlines this request moved (`FileItems` names, sorted, each once), set before its
    /// setup ([`BodiesStage::stand_members`]): its setup then takes a member none of whose files
    /// moved from the record ([`StandingMembers`]). `None`: every member visited ([`EveryMember`]).
    outlines_moved: Option<Scratch<'static, Name>>,
    /// The `FileItems` tasks entered in earlier phases of this request (`note_entered`), sorted.
    outlines_entered: Option<Covariant<'static, CapVec<Name>>>,
    /// The files the request has an outline of (a place in the stored answer's root) and did not
    /// read back (the ready setup's, sorted: [`BodiesStage::unread_outlines`]). A visited
    /// member's held file among them is the setup's typed refusal (`groups`), never a
    /// `NotOutlined` head. `None`: every outline was read (the phase path).
    unread: Option<Vec<Name, blaze_own::Alloc<'static>>>,
    /// Full-file `FILE_DOMAIN` digests from the request's initial sweep for unread `/0/` checkout
    /// files, sorted by path: verifies lazy disk reads stay on the request snapshot.
    unread_digests: Option<blaze_own::Arc<std::vec::Vec<(blaze_own::String<SharedAlloc<'static>>, ContentId), SharedAlloc<'static>>, SharedAlloc<'static>>>,
    /// The members record this request put, for the driver to name under the checkout's
    /// members root ([`BodiesStage::members_record`]).
    members_key: Option<Key>,
    /// The planted control of the standing setup (engine_ready_edit.rs
    /// `CommitPlant::StandingDropsHeads`): a standing member's head subjects are not taken.
    standing_drops_heads: bool,
    /// The planted control of the members' row key (engine_ready_edit.rs
    /// `CommitPlant::RowKeyUnitOnly`): each row keyed by its unit and the tool alone.
    row_key_unit_only: bool,
    /// How the standing setup takes a member whose moved files kept their listing facts (piece
    /// A, [`Deferral`]): set with the moved outlines ([`BodiesStage::stand_members`]).
    deferral: Deferral,
    /// THE PLAN'S REACH (D191, engine_body_plan.rs [`Reach`]): which member units reach each
    /// file, made once a request by [`BodiesStage::plan_reach`] for the plan, and read by every
    /// Bodies phase's setup, which names each task's row from it as the plan did.
    reach: Option<Reach>,
    /// The entered rows of bodies two units or more reach (sorted by name, each once), kept
    /// across the request's Bodies phases for its lines ([`BodiesStage::lines`]). On the
    /// process heap, made by the first phase that has a reach.
    shared_rows: Option<Covariant<'static, CapVec<TaskRow>>>,
    /// The crate (by name) the tests plant unreadable (engine_check.rs `Opts::unreadable`, as
    /// engine_records.rs `plant_unreadable` reads it for [`scope_of_cached`]): a scope made by need
    /// ([`scope_by_need`]) cuts at it as [`scope_of_cached`] does. The command's is `None`.
    unreadable: Option<&'static str>,
    /// What the request's scope records opened by need did, summed over the runs that read
    /// them ([`crate::front_load::ScopeRecords`]): the profile's by-need line.
    by_need: crate::front_load::ByNeedCounts,
    /// Per-file cache of computed `file_cuts` and multi-holder body view rows for
    /// [`BodiesStage::standing_view`], populated lazily on the coordinator thread and cleared
    /// whenever [`BodiesStage::plan_reach`] installs a new reach.
    standing_views: core::cell::RefCell<Option<StandingViewCache>>,
    /// Request-local cache of the opened `BLZMEMB` members record so `plan_reach`, `ready_reads`,
    /// and `groups` share one store read and one decode (rule 77).
    members_cached: Option<CachedMembers>,
    /// Command-scoped singleflight pack `FileItems` outline cache shared across `Heads` and
    /// `Bodies` within one command (zero cross-command state, rule 51).
    pack_outlines: Option<blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>>,
    /// Command-scoped expansion cache shared across `Heads` and `Bodies` within one command
    /// (zero cross-command state, rule 51).
    expansion_cache: Option<blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>>,
    /// True while a pipelined `Stage::Bodies` wave runs alongside in-flight `Scripts`/`Names`/
    /// `Heads` for other crates: `groups` visits only the member units owning `entered` rows and
    /// defers writing whole-workspace `BLZMEMB` / `ReadGrains` / `uncovered_note` until the final
    /// post-upstream wave.
    pipelined_partial: bool,
    /// Policy governing `unsafe` blocks/items and `asm!` in non-blessed crates (Stage 2).
    unsafe_policy: crate::names::UnsafePolicy,
}

/// Request-local cached `BLZMEMB` view (or refusal) keyed by its CAS key.
type CachedMembers = (
    Key,
    Result<blaze_own::Rc<crate::engine_members_record::View<'static>, blaze_own::Alloc<'static>>, crate::engine_members_record::MembersRefused>,
);

/// Lazy `BLZMEMB` writer that skips encoding, BLAKE3 hashing, and `store.put` when every member
/// stands unchanged from an already content-stable stored members record (`CONTENT_STABLE_SERIAL`).
struct MembersOut<'a, 'r> {
    header: crate::engine_members_record::Header,
    prior: Option<(Key, &'a crate::engine_members_record::View<'r>)>,
    pending_stood: Scratch<'static, u32>,
    writer: Option<crate::engine_members_record::Writer<'static>>,
    alloc: blaze_own::Alloc<'static>,
}

impl<'a, 'r> MembersOut<'a, 'r> {
    fn new(
        header: crate::engine_members_record::Header,
        prior: Option<(Key, &'a crate::engine_members_record::View<'r>)>,
        alloc: blaze_own::Alloc<'static>,
    ) -> Self {
        let prior = prior.filter(|(_, view)| view.header == header);
        Self { header, prior, pending_stood: with alloc = alloc { Scratch::new() }, writer: None, alloc }
    }

    fn stood(&mut self, kept: &crate::engine_members_record::Member<'_>) {
        if let Some(writer) = self.writer.as_mut() {
            writer.member(kept);
        } else if self.prior.is_some() {
            with alloc = self.alloc { self.pending_stood.push(kept.at); }
        } else {
            let mut writer = crate::engine_members_record::Writer::new(&self.header, self.alloc);
            writer.member(kept);
            self.writer = Some(writer);
        }
    }

    fn member(&mut self, one: &crate::engine_members_record::Member<'_>) {
        let writer = self.writer.get_or_insert_with(|| {
            let mut w = crate::engine_members_record::Writer::new(&self.header, self.alloc);
            if let Some((_, view)) = self.prior {
                for &place in self.pending_stood.iter() {
                    if let Some(kept) = view.member(place) {
                        w.member(kept);
                    }
                }
            }
            self.pending_stood.clear();
            w
        });
        writer.member(one);
    }

    /// Reuses the prior `BLZMEMB` key with zero encoding/hashing/puts when every member matched
    /// the prior content-stable record; otherwise finishes and puts the new record.
    fn finish_and_put(self, cx: &Cx, store: &mut dyn crate::store::Store<'_>) -> Result<(Key, bool), CliError> {
        if self.writer.is_none() {
            if let Some((prior_key, view)) = self.prior {
                if view.len() == self.pending_stood.len() {
                    return Ok((prior_key, false));
                }
            }
        }
        let writer = match self.writer {
            Some(writer) => writer,
            None => {
                let mut w = crate::engine_members_record::Writer::new(&self.header, self.alloc);
                if let Some((_, view)) = self.prior {
                    for &place in self.pending_stood.iter() {
                        if let Some(kept) = view.member(place) {
                            w.member(kept);
                        }
                    }
                }
                w
            }
        };
        let bytes = writer.finish();
        let key = blaze_drive::key::content_key(&bytes);
        if self.prior.map_or(false, |(prior_key, _)| prior_key == key) {
            return Ok((key, false));
        }
        store.put(cx, key, &bytes)?;
        Ok((key, true))
    }
}

/// One multi-holder body row cached for [`BodiesStage::standing_view`].
#[derive(Clone, Copy)]
struct StandingFileEntry {
    base: Name,
    row_at: u32,
    cut: crate::engine_plan_cfg::Cut,
}

/// Cached standing-view lookup state for one file in [`StandingViewCache`].
enum StandingFileState {
    Missing,
    NoMultiHolder,
    Multi(blaze_hash::Map<Name, StandingFileEntry, blaze_hash::BuildKeyHasher, blaze_own::Alloc<'static>>),
}

/// Coordinator-only lazy per-file cache for [`BodiesStage::standing_view`], turning O(F * N)
/// repeated `file_cuts` re-lexing and part scans into O(N) once per multi-holder file.
struct StandingViewCache {
    alloc: blaze_own::Alloc<'static>,
    outlined_tag: (usize, usize),
    files: blaze_hash::Map<Name, StandingFileState, blaze_hash::BuildKeyHasher, blaze_own::Alloc<'static>>,
}

impl StandingViewCache {
    fn new(alloc: blaze_own::Alloc<'static>) -> StandingViewCache {
        StandingViewCache {
            alloc,
            outlined_tag: (0, 0),
            files: blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::BuildKeyHasher::default(),
                alloc,
                capacity: None,
            }),
        }
    }
}

/// Runs' predicted cost (bytes of their bodies' text) against their thread time: the ms a
/// byte that states [`SLICE_BYTES`] in ms, and the run that strays most from it.
#[derive(Clone, Copy, Default)]
struct CostFit {
    runs: u64,
    bytes: u64,
    ns: u64,
    /// The longest run: its thread time and its predicted bytes.
    longest: (u64, u64),
    /// The run with the most ns a byte: its thread time and bytes.
    densest: (u64, u64),
}

impl CostFit {
    fn add(&mut self, bytes: u64, ns: u64) {
        self.runs += 1;
        self.bytes = self.bytes.saturating_add(bytes);
        self.ns = self.ns.saturating_add(ns);
        if ns > self.longest.0 {
            self.longest = (ns, bytes);
        }
        // ns / bytes compared without dividing: a / b > c / d is a * d > c * b.
        if u128::from(ns) * u128::from(self.densest.1.max(1)) > u128::from(self.densest.0) * u128::from(bytes.max(1)) {
            self.densest = (ns, bytes);
        }
    }
}

/// A slice's task in the profile: `<entry label> (bodies <from>..<to> of <whole>)`.
struct SliceLabel<'f> {
    entry: &'f str,
    from: u32,
    to: u32,
    whole: u32,
}

/// What [`BodiesStage::groups`] did against what its phase owed (rule 67: the floor and the
/// ratio, in the profile). A file is OWED when an entered `BodyCheck` task's body is in it
/// (`Task::planned.file`, run_phase's `owed`); a member unit is owed when it holds an owed file.
/// `Holders::decide` (engine_body_plan.rs) asks only the claims of an entered task's file, so
/// an owed file's entries are all a phase's decisions read.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct OwedListing {
    /// Member units whose records were opened (run_names.rs `names_records_with_snapshot`):
    /// those holding an owed file, and those whose listing row was not in the store.
    members_opened: u32,
    /// Member units of the crate list.
    members: u32,
    /// Member units holding an owed file: the floor of `members_opened`.
    members_owed: u32,
    /// (unit, file) pairs whose entries were outlined and keyed by chain (`index_by_chain`).
    files_listed: u32,
    /// (unit, file) pairs the members' items records hold.
    files: u32,
    /// (unit, file) pairs of owed files a unit holds: the floor of `files_listed`.
    files_owed: u32,
    /// Listed bodies keyed by (file, chain) in the listed files.
    entries_keyed: u64,
    /// Members' listing rows read by key, made from a whole listing, or found damaged
    /// (engine_member_rows.rs): after an edit, made is the members holding an edited file (their
    /// files' texts are in the key) and read is every other member.
    rows: crate::engine_member_rows::RowCounts,
    /// D168 (2): members whose check scope was opened (every scope crate's names record asked
    /// of the request's reader, `scope_of`), and the members that needed it ([`OpenWorld`]: an
    /// owed file, a row to make, a scope cut at an input): its floor. Under [`Whole`] every
    /// member is opened.
    scopes_opened: u32,
    scopes_needed: u32,
    /// What `groups` asked of the request's reader (engine_records.rs `ReadCounts`): names
    /// records opened (their bytes) and asks answered by a record opened before (repeat asks,
    /// floor 0: a lookup made once per member and crate, then memoized).
    records_opened: u64,
    record_bytes: u64,
    repeat_asks: u64,
    /// The wall of `groups` (ns): the setup before the first body runs.
    wall_ns: u64,
    /// Members taken from the last request's members record, unvisited ([`StandingMembers`]),
    /// and the members that record held.
    members_stood: u32,
    members_recorded: u32,
    /// Of `members_stood`, those a moved file is in that stood below their heads (piece A,
    /// [`stands_below`]); and the members stood below their heads that an entered row of their
    /// own needed visited ([`own_row_entered`]: counted visited, not stood).
    members_below: u32,
    members_needed: u32,
    /// Stored members records that did not open (another version, damage): made again.
    members_record_refused: u32,
    /// Where `wall_ns` went, by part ([`SetupParts`]).
    parts: SetupParts,
}

/// WHERE THE MEMBERS' SETUP SPENT ITS WALL ([`BodiesStage::groups`]), by part, in ns: the
/// profile's `members' setup by part` line, so the setup's cost is named by the profile before
/// any claim of why it is slow (rule 17). Each part is a lap of the setup's clock
/// ([`lap`]); what is left of `wall_ns` past their sum is printed as `rest`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct SetupParts {
    /// From the setup's start: the crate list read and every tree's pack opened (body_types.rs
    /// `Kept::list`, `Kept::trees`).
    list_and_trees_ns: u64,
    /// The read grains made and put (engine_scope_reads.rs `ReadGrains`).
    grains_ns: u64,
    /// The last request's members record read and opened (engine_members_record.rs `View`).
    members_record_ns: u64,
    /// The members taken from it, unvisited ([`stands`]).
    stood_ns: u64,
    /// The visited members' own names records read and checked (engine_records.rs
    /// `scope_records`, front_load.rs `checked_records`), or their scopes opened whole.
    own_records_ns: u64,
    /// The visited members' environments (body_types.rs `owner_env_by`).
    env_ns: u64,
    /// The visited members' items records opened again, their file rows matched to the
    /// outlines and their listing rows probed.
    files_ns: u64,
    /// The visited members' check scopes made by need (`scope_inputs_whole`, `scope_by_need`).
    scope_ns: u64,
    /// The visited members' records opened for their listing (run_names.rs
    /// `names_records_over`), their rows read or made.
    opened_ns: u64,
    /// The owed files' bodies listed and keyed by chain.
    listing_ns: u64,
    /// Of `listing_ns` (not in the sum): the members' bodies listed from their records (front2
    /// project_records.rs `list_files_with`, which walks every item of the crate), and the owed
    /// files' runs keyed by chain (`index_outlined_by_chain`, in the walk's one outline of the
    /// file); the rest is the walk of the file's entries (`with_outline`: the file's one outline,
    /// and each entered body's keys, label and cost).
    listing_list_ns: u64,
    listing_chains_ns: u64,
    /// This request's members record written and put.
    put_ns: u64,
}

impl SetupParts {
    fn add(&mut self, other: SetupParts) {
        self.list_and_trees_ns = self.list_and_trees_ns.saturating_add(other.list_and_trees_ns);
        self.grains_ns = self.grains_ns.saturating_add(other.grains_ns);
        self.members_record_ns = self.members_record_ns.saturating_add(other.members_record_ns);
        self.stood_ns = self.stood_ns.saturating_add(other.stood_ns);
        self.own_records_ns = self.own_records_ns.saturating_add(other.own_records_ns);
        self.env_ns = self.env_ns.saturating_add(other.env_ns);
        self.files_ns = self.files_ns.saturating_add(other.files_ns);
        self.scope_ns = self.scope_ns.saturating_add(other.scope_ns);
        self.opened_ns = self.opened_ns.saturating_add(other.opened_ns);
        self.listing_ns = self.listing_ns.saturating_add(other.listing_ns);
        self.listing_list_ns = self.listing_list_ns.saturating_add(other.listing_list_ns);
        self.listing_chains_ns = self.listing_chains_ns.saturating_add(other.listing_chains_ns);
        self.put_ns = self.put_ns.saturating_add(other.put_ns);
    }

    fn sum(&self) -> u64 {
        [self.list_and_trees_ns, self.grains_ns, self.members_record_ns, self.stood_ns, self.own_records_ns, self.env_ns, self.files_ns, self.scope_ns, self.opened_ns, self.listing_ns, self.put_ns].iter().fold(0u64, |sum, one| sum.saturating_add(*one))
    }
}

/// The ns from `*mark` to now, `*mark` moved to now: one lap of [`SetupParts`].
fn lap(clock: &Clock, mark: &mut bstd::clock::Instant) -> u64 {
    let now = clock.now();
    let ns = ns_between(*mark, now);
    *mark = now;
    ns
}

impl OwedListing {
    fn add(&mut self, other: OwedListing) {
        self.parts.add(other.parts);
        self.members_stood = self.members_stood.saturating_add(other.members_stood);
        self.members_recorded = self.members_recorded.saturating_add(other.members_recorded);
        self.members_below = self.members_below.saturating_add(other.members_below);
        self.members_needed = self.members_needed.saturating_add(other.members_needed);
        self.members_record_refused = self.members_record_refused.saturating_add(other.members_record_refused);
        self.scopes_opened = self.scopes_opened.saturating_add(other.scopes_opened);
        self.scopes_needed = self.scopes_needed.saturating_add(other.scopes_needed);
        self.records_opened = self.records_opened.saturating_add(other.records_opened);
        self.record_bytes = self.record_bytes.saturating_add(other.record_bytes);
        self.repeat_asks = self.repeat_asks.saturating_add(other.repeat_asks);
        self.wall_ns = self.wall_ns.saturating_add(other.wall_ns);
        self.rows.add(other.rows);
        self.members_opened = self.members_opened.saturating_add(other.members_opened);
        self.members = self.members.saturating_add(other.members);
        self.members_owed = self.members_owed.saturating_add(other.members_owed);
        self.files_listed = self.files_listed.saturating_add(other.files_listed);
        self.files = self.files.saturating_add(other.files);
        self.files_owed = self.files_owed.saturating_add(other.files_owed);
        self.entries_keyed = self.entries_keyed.saturating_add(other.entries_keyed);
    }
}

/// How a cached dependency/pack `FileItems` CAS record is pinned for GC at phase merge:
/// - `Toolchain`: public toolchain pack file -> pinned under the toolchain root via
///   `store.keep_with_toolchain(key)` (shared across checkouts/worktrees, zero impact on
///   checkout `stored.root`).
/// - `MemberRow`: non-toolchain dependency pack file -> pinned in `BodiesStage::member_rows`
///   (identical across `Phases` and `Ready`).
/// - `LocalOnly`: unread checkout file (`/0/...` on `Ready`) -> stored locally in CAS for warm
///   reuse without touching `keep_with_toolchain` (trust boundary) or `member_rows` (keeping
///   `Ready` and `Phases` `stored.root` byte-identical).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum DepFilePin {
    Toolchain,
    MemberRow,
    LocalOnly,
}

enum CachedDepData {
    /// Zero-copy CAS hit in the current phase's committed snapshot (0 heap bytes copied).
    Snapshot,
    /// Cold CAS miss, with validation tied to the final aligned allocation.
    Owned(crate::front_load::OwnedPackRecord),
    /// Shared 16-aligned `[plain_head | file_items]` buffer from command-wide
    /// [`crate::front_load::SharedPackOutlines`], zero-copy shared across `Heads` and `Bodies`
    /// and persisted deterministically to CAS at `Bodies` merge.
    Shared(blaze_own::Arc<crate::front_load::OwnedPackRecord, SharedAlloc<'static>>),
}

/// One packed or unread dependency file's cached `FileItemsView` entry, cached once per phase
/// so stretches do not re-lex, re-outline, or re-digest immutable dependency files and never leak
/// temporary `Outline` ASTs into a stretch's bump frame.
struct CachedDepFile {
    world_at: usize,
    index: u32,
    edition: u16,
    text_len: usize,
    text_digest: ContentId,
    surface: ContentId,
    key: Key,
    pin: DepFilePin,
    data: CachedDepData,
}

impl CachedDepFile {
    fn owned(&self) -> Option<&crate::front_load::OwnedPackRecord> {
        match &self.data {
            CachedDepData::Snapshot => None,
            CachedDepData::Owned(record) => Some(record),
            CachedDepData::Shared(record) => Some(record),
        }
    }

    fn open_checked<'n>(
        &'n self,
        snapshot: &'n StoreSnapshot,
        index: u32,
        text: &'n str,
        expected_surface: ContentId,
        check_surface: bool,
    ) -> Result<blaze_scope::items_record::CurrentFile<'n>, blaze_scope::items_record::ItemsRecordError> {
        if check_surface && self.surface != expected_surface {
            return Err(blaze_scope::items_record::ItemsRecordError::FileItemsSurfaceConflict {
                file: index,
                expected: expected_surface,
                found: self.surface,
            });
        }
        if let Some(record) = self.owned() {
            return Ok(blaze_scope::items_record::CurrentFile { view: record.file_items(index)?, text, surface: self.surface });
        }
        match snapshot.get_pack(self.key) {
            Ok(Some(bytes)) => {
                let check_expected = if check_surface { expected_surface } else { self.surface };
                let (surface, view) = bytes.open(index, self.text_digest, check_expected)?;
                Ok(blaze_scope::items_record::CurrentFile { view, text, surface })
            }
            Ok(None) => Err(blaze_scope::items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "cached dependency FileItems record disappeared from committed snapshot (engine_bodies.rs)",
                why: blaze_scope::items_record::OpenRefusal::Found,
            }),
            Err(error) => Err(blaze_scope::items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "reading cached dependency FileItems record from committed snapshot failed (engine_bodies.rs)",
                why: crate::front_load::store_refusal(self.key, error),
            }),
        }
    }
}

/// Power-of-two slot counts and linear-probe bounds for [`DependencyFiles`]'s lock-free cache:
/// a compact 64-slot slab covers incremental edits (~9 KiB, 0 locks), spilling to a 4096-slot
/// slab only when a large cold phase exceeds a probe chain.
const DEP_FILE_SMALL_SLOTS: usize = 64;
const DEP_FILE_SMALL_PROBES: usize = 8;
const DEP_FILE_SLOTS: usize = 4096;
const DEP_FILE_PROBES: usize = 16;

/// Test-only planted-bug controls for the [`DependencyFiles`] publication & durability DST
/// (Rules 23, 43). Absent in non-test builds.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum DepFilesPlant {
    #[default]
    None,
    /// Pre-fix control 1: publish and persist a cold-miss outline even when its surface disagrees
    /// with `expected_surface`.
    PublishMismatchedSurface,
    /// Pre-fix control 2: skip surface validation on in-phase slab hits.
    SkipSlotSurfaceCheck,
    /// Pre-fix control 3: treat a conflicting CAS surface as a silent miss instead of failing with
    /// `FileItemsSurfaceConflict`.
    SilentCasConflictFallback,
}

/// Cold-miss outline output of [`DependencyFiles::outline_cold_entry`], separating publishable
/// matching entries from mismatched uncached views so DSTs can interleave publication deterministically.
enum ColdDepOutline<'n> {
    Publish(CachedDepFile),
    Uncached(blaze_scope::items_record::CurrentFile<'n>),
}

/// Lock-free request-wide cache of outlined dependency files (owned by [`Prepared`], dropped with
/// the phase): checks the committed CAS snapshot first (zero-copy `FileItemsView` with zero lex,
/// zero parse, zero `to_file_items` hashing, zero heap copies, and zero locks), falling back on
/// cold misses to outlining once in a warm task frame, publishing into lazy `PublishOnce` slots
/// for the current phase, and persisting deterministically to CAS at phase merge.
struct DependencyFiles {
    small: bstd::sync::PublishOnce<Vec<bstd::sync::PublishOnce<CachedDepFile>, SharedAlloc<'static>>>,
    large: bstd::sync::PublishOnce<Vec<bstd::sync::PublishOnce<CachedDepFile>, SharedAlloc<'static>>>,
    shared: Option<blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>>,
    heap: &'static blaze_own::Heap,
    #[cfg(test)]
    plant: DepFilesPlant,
}

impl DependencyFiles {
    #[cfg(test)]
    fn new(heap: &'static blaze_own::Heap) -> DependencyFiles {
        Self::with_shared(heap, None)
    }

    fn with_shared(
        heap: &'static blaze_own::Heap,
        shared: Option<blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>>,
    ) -> DependencyFiles {
        DependencyFiles {
            small: bstd::sync::PublishOnce::new(),
            large: bstd::sync::PublishOnce::new(),
            shared,
            heap,
            #[cfg(test)]
            plant: DepFilesPlant::None,
        }
    }

    #[cfg(test)]
    fn with_plant(heap: &'static blaze_own::Heap, plant: DepFilesPlant) -> DependencyFiles {
        DependencyFiles { plant, ..Self::new(heap) }
    }

    #[cfg(test)]
    fn check_slot_surface(&self) -> bool {
        self.plant != DepFilesPlant::SkipSlotSurfaceCheck
    }

    #[cfg(not(test))]
    fn check_slot_surface(&self) -> bool {
        true
    }

    #[cfg(test)]
    fn allow_mismatched_publish(&self) -> bool {
        self.plant == DepFilesPlant::PublishMismatchedSurface
    }

    #[cfg(not(test))]
    fn allow_mismatched_publish(&self) -> bool {
        false
    }

    #[cfg(test)]
    fn silent_cas_conflict(&self) -> bool {
        self.plant == DepFilesPlant::SilentCasConflictFallback
    }

    #[cfg(not(test))]
    fn silent_cas_conflict(&self) -> bool {
        false
    }

    fn slot_hash(world_at: usize, index: u32, edition: u16) -> usize {
        let idx = usize::try_from(index).unwrap_or(0);
        world_at.wrapping_mul(0x9E37_79B9) ^ idx.wrapping_mul(0x85EB_CA6B) ^ usize::from(edition)
    }

    fn matches(cached: &CachedDepFile, world_at: usize, index: u32, ed: u16, text_len: usize, digest: Option<ContentId>) -> bool {
        cached.world_at == world_at
            && cached.index == index
            && cached.edition == ed
            && cached.text_len == text_len
            && digest.map_or(true, |d| cached.text_digest == d)
    }

    fn find_in<'n>(
        slots: &'n [bstd::sync::PublishOnce<CachedDepFile>],
        probes: usize,
        hash: usize,
        world_at: usize,
        index: u32,
        ed: u16,
        text_len: usize,
        digest: Option<ContentId>,
    ) -> Option<&'n CachedDepFile> {
        let mask = slots.len().saturating_sub(1);
        for probe in 0..probes {
            let at = hash.wrapping_add(probe) & mask;
            let slot = slots.get(at)?;
            let cached = slot.get()?;
            if Self::matches(cached, world_at, index, ed, text_len, digest) {
                return Some(cached);
            }
        }
        None
    }

    /// One bounded publication path for snapshot hits, shared outlines and cold misses.
    /// On saturation the caller keeps its candidate and can still use its verified bytes.
    fn publish<'n>(&'n self, candidate: &mut Option<CachedDepFile>) -> Option<&'n CachedDepFile> {
        let entry = candidate.as_ref()?;
        let hash = Self::slot_hash(entry.world_at, entry.index, entry.edition);
        let (world, file, ed, len, digest) = (entry.world_at, entry.index, entry.edition, entry.text_len, Some(entry.text_digest));
        for (slab, count, probes) in [
            (&self.small, DEP_FILE_SMALL_SLOTS, DEP_FILE_SMALL_PROBES),
            (&self.large, DEP_FILE_SLOTS, DEP_FILE_PROBES),
        ] {
            if slab.get().is_none() {
                let table = Vec::from_iter_in((0..count).map(|_| bstd::sync::PublishOnce::new()), self.heap.shared());
                // A concurrent publisher keeps its table. PublishOnce never waits for it.
                if let Err(unused) = slab.set(table) {
                    drop(unused);
                }
            }
            let Some(slots) = slab.get() else { continue };
            for probe in 0..probes {
                let slot = &slots[hash.wrapping_add(probe) & (count - 1)];
                if slot.get().is_none() {
                    match slot.set(candidate.take()?) {
                        Ok(()) => return slot.get(),
                        Err(returned) => *candidate = Some(returned),
                    }
                }
                if let Some(cached) = slot.get() {
                    if Self::matches(cached, world, file, ed, len, digest) {
                        return Some(cached);
                    }
                }
            }
        }
        None
    }

    /// Phase 1 of [`Self::get_or_outline_with_cx`]: probe the in-phase lock-free slabs and committed CAS
    /// snapshot, publishing a zero-copy `Snapshot` slot on CAS hit. Returns `Ok(None)` on a cold miss.
    #[expect(clippy::too_many_arguments, reason = "dependency file lookup: snapshot, identity, text, digest, expected surface, edition, pin")]
    fn lookup_slab_or_cas<'n>(
        &'n self,
        snapshot: &'n StoreSnapshot,
        world_at: usize,
        index: u32,
        text: &'n str,
        digest: Option<ContentId>,
        expected_surface: ContentId,
        edition: impl Into<work::FileEdition>,
        pin: DepFilePin,
        shared_lookup: Option<(Option<&Clock>, Option<&Cx>, blaze_own::Bump<'n>)>,
    ) -> Result<Option<blaze_scope::items_record::CurrentFile<'n>>, blaze_scope::items_record::ItemsRecordError> {
        let edition = edition.into();
        let ed = crate::front_load::pack_edition(edition);
        let hash = Self::slot_hash(world_at, index, ed);
        let check_surface = self.check_slot_surface();
        // 1. In-phase lock-free cache: skips even re-hashing immutable pack file text on repeat asks,
        //    failing loudly with `FileItemsSurfaceConflict` if `cached.surface != expected_surface`.
        if let Some(small) = self.small.get() {
            if let Some(cached) = Self::find_in(small.as_slice(), DEP_FILE_SMALL_PROBES, hash, world_at, index, ed, text.len(), digest) {
                return cached.open_checked(snapshot, index, text, expected_surface, check_surface).map(Some);
            }
        }
        if let Some(large) = self.large.get() {
            if let Some(cached) = Self::find_in(large.as_slice(), DEP_FILE_PROBES, hash, world_at, index, ed, text.len(), digest) {
                return cached.open_checked(snapshot, index, text, expected_surface, check_surface).map(Some);
            }
        }
        if pin != DepFilePin::LocalOnly {
            if let Some(shared) = self.shared.as_ref() {
                if let Some((clock, cx, bump)) = shared_lookup {
                    if let Some(result) = shared.get_or_outline(snapshot, world_at, index, expected_surface, edition, text, digest, false, clock, cx, bump) {
                        let hit = result?;
                        if let Some(entry) = hit.entry {
                            let data = match entry.owned_record() {
                                Some(record) => CachedDepData::Shared(blaze_own::Share::share(record)),
                                None => CachedDepData::Snapshot,
                            };
                            let mut candidate = Some(CachedDepFile {
                                world_at, index, edition: ed, text_len: text.len(), text_digest: entry.text_digest(),
                                surface: entry.surface(), key: entry.key(), pin, data,
                            });
                            let _published = self.publish(&mut candidate);
                        }
                        return Ok(Some(hit.current));
                    }
                }
            }
        }
        // 2. Committed CAS lookup: zero-copy `FileItemsView` straight from `snapshot`. Because
        //    `pack_file_items_key` binds the producer digest, all four outliner domains,
        //    edition, and text digest, a stored surface mismatch is a typed CAS conflict error
        //    (`FileItemsSurfaceConflict`), never silently re-outlined.
        let digest = digest.unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
        let cas_key = crate::front_load::pack_file_items_key(index, edition, digest)?;
        match snapshot.get_pack(cas_key) {
            Ok(Some(bytes)) => {
                let (surface, view) = match bytes.open(index, digest, expected_surface) {
                    Ok(opened) => opened,
                    Err(blaze_scope::items_record::ItemsRecordError::FileItemsSurfaceConflict { .. }) if self.silent_cas_conflict() => {
                        return Ok(None);
                    }
                    Err(err) => return Err(err),
                };
                let mut candidate = Some(CachedDepFile {
                    world_at,
                    index,
                    edition: ed,
                    text_len: text.len(),
                    text_digest: digest,
                    surface,
                    key: cas_key,
                    pin,
                    data: CachedDepData::Snapshot,
                });
                let _published = self.publish(&mut candidate);
                Ok(Some(blaze_scope::items_record::CurrentFile { view, text, surface }))
            }
            Ok(None) => Ok(None),
            Err(error) => Err(blaze_scope::items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "reading cached dependency FileItems record from committed snapshot failed (engine_bodies.rs)",
                why: crate::front_load::store_refusal(cas_key, error),
            }),
        }
    }

    /// Phase 2 of [`Self::get_or_outline_with_cx`]: outline a cold miss once in a warm task frame.
    /// Matching surfaces produce [`ColdDepOutline::Publish`] for lock-free slab publication and
    /// deterministic CAS persistence; mismatched surfaces return [`ColdDepOutline::Uncached`]
    /// directly in `bump` so the caller reports `Stale` without publishing or double-outlining.
    #[expect(clippy::too_many_arguments, reason = "cold dependency file outline: identity, text, digest, expected surface, edition, pin, bump")]
    fn outline_cold_entry<'n>(
        &'n self,
        world_at: usize,
        index: u32,
        text: &'n str,
        digest: Option<ContentId>,
        expected_surface: ContentId,
        edition: impl Into<work::FileEdition>,
        pin: DepFilePin,
        bump: blaze_own::Bump<'n>,
    ) -> Result<ColdDepOutline<'n>, blaze_scope::items_record::ItemsRecordError> {
        let edition = edition.into();
        let ed = crate::front_load::pack_edition(edition);
        let digest = digest.unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
        let cas_key = crate::front_load::pack_file_items_key(index, edition, digest)?;
        let allow_mismatched = self.allow_mismatched_publish();
        with_scratch_bump(blaze_mem::Tag::Parse, |scratch| {
            let (surface, raw) = crate::front_load::encode_file_items(index, text, edition, digest, scratch)?;
            if surface != expected_surface && !allow_mismatched {
                let view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(&raw, bump))
                    .map_err(|why| blaze_scope::items_record::ItemsRecordError::FileItemsRead { file: index, why })?;
                return Ok(ColdDepOutline::Uncached(blaze_scope::items_record::CurrentFile { view, text, surface }));
            }
            let head = crate::front_load::pack_file_items_head(cas_key, digest, surface, raw.len(), scratch.alloc());
            let head = head.try_as_slice().map_err(|error| crate::front_load::pack_head_refusal(index, error))?;
            let record = crate::front_load::OwnedPackRecord::from_record(index, head, &raw, self.heap.shared())?;
            record.file_items(index)?;
            Ok(ColdDepOutline::Publish(CachedDepFile {
                world_at, index, edition: ed, text_len: text.len(), text_digest: digest,
                surface, key: cas_key, pin, data: CachedDepData::Owned(record),
            }))
        })
    }

    /// Phase 3 of [`Self::get_or_outline_with_cx`]: race lock-free `PublishOnce` insertion into `small` /
    /// `large` slabs and open from the winning slot (falling back to `bump` only if both probe
    /// chains are completely full).
    fn publish_cold_entry<'n>(
        &'n self,
        snapshot: &'n StoreSnapshot,
        text: &'n str,
        expected_surface: ContentId,
        built: ColdDepOutline<'n>,
        bump: blaze_own::Bump<'n>,
    ) -> Result<blaze_scope::items_record::CurrentFile<'n>, blaze_scope::items_record::ItemsRecordError> {
        let entry = match built {
            ColdDepOutline::Uncached(file) => return Ok(file),
            ColdDepOutline::Publish(entry) => entry,
        };
        let index = entry.index;
        let mut candidate = Some(entry);
        if let Some(published) = self.publish(&mut candidate) {
            let check_surface = self.check_slot_surface() && !self.allow_mismatched_publish();
            return published.open_checked(snapshot, index, text, expected_surface, check_surface);
        }
        let Some(entry) = candidate else {
            return Err(blaze_scope::items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "cached dependency FileItems entry was unavailable after insert (engine_bodies.rs)",
                why: blaze_scope::items_record::OpenRefusal::Found,
            });
        };
        let Some(raw) = entry.owned().and_then(|record| record.file_items_bytes()) else {
            return Err(blaze_scope::items_record::ItemsRecordError::FileItemsUnavailable {
                file: index,
                what: "cached dependency FileItems bytes missing after build (engine_bodies.rs)",
                why: blaze_scope::items_record::OpenRefusal::Found,
            });
        };
        let view = blaze_surface::FileItemsView::read(blaze_scope::resolve::aligned(raw, bump))
            .map_err(|why| blaze_scope::items_record::ItemsRecordError::FileItemsRead { file: index, why })?;
        Ok(blaze_scope::items_record::CurrentFile { view, text, surface: entry.surface })
    }

    #[cfg(test)]
    #[expect(clippy::too_many_arguments, reason = "dependency file lookup: snapshot, identity, text, digest, expected surface, edition, pin, bump")]
    fn get_or_outline<'n>(
        &'n self,
        snapshot: &'n StoreSnapshot,
        world_at: usize,
        index: u32,
        text: &'n str,
        digest: Option<ContentId>,
        expected_surface: ContentId,
        edition: blaze_surface::Edition,
        pin: DepFilePin,
        bump: blaze_own::Bump<'n>,
    ) -> Result<blaze_scope::items_record::CurrentFile<'n>, blaze_scope::items_record::ItemsRecordError> {
        self.get_or_outline_with_cx(snapshot, world_at, index, text, digest, expected_surface, edition.into(), pin, None, None, bump)
    }

    #[expect(clippy::too_many_arguments, reason = "dependency file lookup: snapshot, identity, text, digest, expected surface, edition, pin, clock, cx, bump")]
    fn get_or_outline_with_cx<'n>(
        &'n self,
        snapshot: &'n StoreSnapshot,
        world_at: usize,
        index: u32,
        text: &'n str,
        digest: Option<ContentId>,
        expected_surface: ContentId,
        edition: work::FileEdition,
        pin: DepFilePin,
        clock: Option<&Clock>,
        cx: Option<&Cx>,
        bump: blaze_own::Bump<'n>,
    ) -> Result<blaze_scope::items_record::CurrentFile<'n>, blaze_scope::items_record::ItemsRecordError> {
        if let Some(hit) = self.lookup_slab_or_cas(snapshot, world_at, index, text, digest, expected_surface, edition, pin, Some((clock, cx, bump)))? {
            return Ok(hit);
        }
        let built = self.outline_cold_entry(world_at, index, text, digest, expected_surface, edition, pin, bump)?;
        self.publish_cold_entry(snapshot, text, expected_surface, built, bump)
    }

    /// Persists newly built dependency `FileItems` CAS records in deterministic key order
    /// (rule 25) and pins read/written toolchain and dependency keys so GC retains them.
    fn persist<'r>(
        &self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        member_rows: &mut Option<Vec<Key, blaze_own::Alloc<'static>>>,
        heap: &'static blaze_own::Heap,
    ) -> Result<(), CliError> {
        if self.small.get().is_none() && self.large.get().is_none() {
            return Ok(());
        }
        let g = heap.alloc();
        let mut entries: Scratch<'static, (Key, DepFilePin, Option<&[u8]>)> = with alloc = g { Scratch::new() };
        for slab in [self.small.get(), self.large.get()].into_iter().flatten() {
            for slot in slab.iter() {
                if let Some(entry) = slot.get() {
                    let bytes = entry.owned().and_then(|record| record.record_bytes());
                    if bytes.is_some() || entry.pin != DepFilePin::LocalOnly {
                        with alloc = g { entries.push((entry.key, entry.pin, bytes)); }
                    }
                }
            }
        }
        if entries.is_empty() {
            return Ok(());
        }
        entries.sort_unstable_by_key(|&(key, pin, bytes)| (key, bytes.is_none(), pin));
        let mut last_put: Option<Key> = None;
        let mut last_pin: Option<(Key, DepFilePin)> = None;
        for (key, pin, bytes) in entries {
            if let Some(bytes) = bytes {
                if last_put != Some(key) {
                    store.put(cx, key, bytes)?;
                    last_put = Some(key);
                }
            }
            if pin != DepFilePin::LocalOnly && last_pin != Some((key, pin)) {
                last_pin = Some((key, pin));
                match pin {
                    DepFilePin::Toolchain => store.keep_with_toolchain(key)?,
                    DepFilePin::MemberRow => {
                        member_rows.get_or_insert_with(|| Vec::new_in(g)).push(key);
                    }
                    DepFilePin::LocalOnly => {}
                }
            }
        }
        Ok(())
    }
}

/// Stretch-local [`blaze_ladder::front2::source::Load`] over [`crate::front_load::StoreLoad`]:
/// reuses each crate's already-verified `CrateRecords::names_proof` (avoiding repeat
/// `Verified::check` per stretch), answers `proc_macro` directly from the crate graph (avoiding
/// opening unused dependency `CrateScope` records during impl lookup), uses planned outlines
/// whenever present, and caches outlined packed/unread dependency files across stretches.
struct BodiesLoad<'n> {
    scope_ids: &'n [Key],
    names_keys: Option<crate::engine_names::NamesKeys<'n>>,
    inner: &'n crate::front_load::StoreLoad<'n>,
    crates: crate::front_load::CratesFrom<'n>,
    texts: &'n crate::job_texts::JobTexts<'n>,
    world_ats: &'n [usize],
    packages: &'n [&'n str],
    list: &'n blaze_world::crate_list::CrateList<'static>,
    outlines: &'n [Outlined<'n>],
    has_unread_outlines: bool,
    unread_digests: Option<&'n [(blaze_own::String<SharedAlloc<'static>>, ContentId)]>,
    dep_files: &'n DependencyFiles,
    snapshot: &'n StoreSnapshot,
    clock: &'n Clock,
}

impl<'n> blaze_ladder::front2::source::Load<'n> for BodiesLoad<'n> {
    fn content_id(&self, krate: usize) -> Option<ContentId> {
        let id = *self.scope_ids.get(krate)?;
        if id != Key::default() {
            return Some(id.0);
        }
        // Standing rows defer their Names input until first use. Resolve the
        // same drive record the loader would open, never hash its placeholder.
        let name = blaze_drive::key::crate_scope_name(&self.crates.key(krate)?);
        let input = self.names_keys?.input_of(name)?;
        (input.at != Key::default()).then_some(input.at.0)
    }

    fn names(&self, krate: usize) -> Option<&'n [u8]> {
        self.inner.names(krate)
    }

    fn names_verified(&self, krate: usize) -> Option<blaze_scope::names_record::Verified<'n>> {
        // Delegate through `self.inner` so crate 0 (`own`) uses its bound `VerifiedModules`
        // bitmap cache and any open failure is recorded in `StoreLoad::refused` on first ask.
        self.inner.names_verified(krate)
    }

    fn items(&self, krate: usize) -> Option<&'n [u8]> {
        self.inner.items(krate)
    }

    fn items_verified(&self, krate: usize) -> Option<blaze_scope::items_record::VerifiedItems<'n>> {
        self.inner.items_verified(krate)
    }

    fn proc_macro(&self, krate: usize) -> Option<bool> {
        self.world_ats.get(krate).map(|&at| CrateGraph::proc_macro(self.list, at))
    }

    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> {
        self.inner.file(krate, path)
    }

    fn file_items(
        &self,
        krate: usize,
        index: u32,
        path: blaze_scope::package_path::PackagePath<'_>,
        surface: ContentId,
        syntax: blaze_surface::Edition,
        blaze: Option<edition::BlazeEdition>,
        bump: blaze_own::Bump<'n>,
    ) -> Result<Option<blaze_scope::items_record::CurrentFile<'n>>, blaze_scope::items_record::ItemsRecordError> {
        let Some(package) = self.packages.get(krate) else { return Ok(None) };
        with_scratch_bump(blaze_mem::Tag::Parse, |scratch| {
            let alloc = scratch.alloc();
            let Some(full) = path.in_package(package, alloc) else { return Ok(None) };
            let edition = work::FileEdition { syntax, blaze };
            if let Some(real) = full.strip_prefix("/0/") {
                if !self.has_unread_outlines || crate::job_texts::checkout_outline(self.outlines, real, None, alloc).is_some() {
                    return self.inner.file_items_in(krate, index, &full, surface, edition, bump, scratch);
                }
            }
            // The planner stores the package edition. Cold parses additionally enable .bl syntax.
            let edition = edition.for_path(&full);
            let Some(text) = blaze_scope::resolve::SourceTexts::read(self.texts, krate, &full) else {
                return Ok(None);
            };
            // Packed dependency sources (`!full.starts_with("/0/")`) come from immutable packs, so
            // `DependencyFiles` only hashes `text` on first outline miss. Unread checkout files
            // (`/0/...`) still hash and check `unread_digests` against the request's initial sweep.
            let checkout_digest = if let Some(real) = full.strip_prefix("/0/") {
                let digest = self.texts.checkout_digest(real).unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
                if let Some(digests) = self.unread_digests {
                    let find = |path: &str| digests.binary_search_by(|(p, _)| p.as_str().cmp(path)).ok().and_then(|i| digests.get(i)).map(|row| row.1);
                    let expected = find(real).or_else(|| {
                        let stem = crate::sweep::module_slot_stem(real)?;
                        with alloc = alloc {
                            let mut slot = crate::guarded::guard(blaze_own::cap::String::from_str(stem), alloc);
                            slot.0.push_str(".rs");
                            find(slot.0.as_str())
                        }
                    });
                    if let Some(saw) = expected {
                        if saw != digest {
                            if let Some(key) = self.crates.key(krate) {
                                return Err(blaze_scope::items_record::ItemsRecordError::Stale {
                                    krate: key,
                                    file: Some(index),
                                    call: None,
                                    saw,
                                    found: digest,
                                });
                            }
                        }
                    }
                }
                Some(digest)
            } else {
                None
            };
            let Some(&world_at) = self.world_ats.get(krate) else {
                // A standalone CurrentFile uses FILE_DOMAIN, while pack footers contain plain BLAKE3.
                let digest = checkout_digest.unwrap_or_else(|| ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()));
                return crate::front_load::outline_current_file(
                    index, text, edition, digest, scratch, StretchBump::from_stretch(bump),
                ).map(Some);
            };
            let digest = checkout_digest.or_else(|| crate::front_load::pack_entry_digest(self.texts, &full));
            let pin = if full.starts_with("/0/") {
                DepFilePin::LocalOnly
            } else if CrateGraph::toolchain(self.list, world_at) {
                DepFilePin::Toolchain
            } else {
                DepFilePin::MemberRow
            };
            self.dep_files
                .get_or_outline_with_cx(
                    self.snapshot,
                    world_at,
                    index,
                    text,
                    digest,
                    surface,
                    edition,
                    pin,
                    Some(self.clock),
                    Some(self.texts.cx),
                    bump,
                )
                .map(Some)
        })
    }

    fn expansion(&self, krate: usize, call: ItemKey) -> Option<blaze_ladder::front2::source::LoadedExpansion<'n>> {
        self.inner.expansion(krate, call)
    }

    fn expansion_call_part(&self, krate: usize, call: ItemKey) -> Option<Option<&'n [u8]>> {
        self.inner.expansion_call_part(krate, call)
    }
}

/// Immutable reader order. No stretch rebuilds the scope's parallel columns
/// or copies every crate's verified records into worker scratch.
struct ReaderColumns<'r> {
    names: Vec<&'r str, Global>,
    packages: Vec<&'r str, Global>,
    world: Vec<usize, Global>,
    keys: Vec<blaze_id::CrateItemKey, Global>,
    ids: Vec<Key, Global>,
    callers: Vec<(usize, usize, blaze_expand::Edition), Global>,
    opened: Vec<crate::front_load::CrateRecords<'r>, Global>,
}

impl<'r> ReaderColumns<'r> {
    fn new(
        crates: &GroupCrates<'_, 'r>,
        own: Key,
        input: impl Fn(usize) -> Result<Key, CliError>,
    ) -> Result<Self, CliError> {
        let count = crates.len();
        let mut out = Self {
            names: Vec::with_capacity_in(count, Global),
            packages: Vec::with_capacity_in(count, Global),
            world: Vec::with_capacity_in(count, Global),
            keys: Vec::with_capacity_in(count, Global),
            ids: Vec::with_capacity_in(count, Global),
            callers: Vec::new_in(Global),
            opened: Vec::new_in(Global),
        };
        match crates {
            GroupCrates::Opened(all) => {
                for (place, one) in all.iter().enumerate() {
                    out.names.push(one.name);
                    out.packages.push(one.package);
                    out.world.push(one.world_at);
                    out.keys.push(one.records.key);
                    out.ids.push(if place == 0 { own } else { input(one.world_at)? });
                    out.callers.push((place, one.world_at, one.records.edition));
                    out.opened.push(one.records);
                }
            }
            GroupCrates::ByNeed { own: member, rest } => {
                out.names.push(member.name);
                out.packages.push(member.package);
                out.world.push(member.world_at);
                out.keys.push(member.records.key);
                out.ids.push(own);
                out.callers.push((0, member.world_at, member.records.edition));
                for one in *rest {
                    out.names.push(one.name);
                    out.packages.push(one.package);
                    out.world.push(one.world_at);
                    out.keys.push(one.key);
                    out.ids.push(one.input.at);
                }
            }
        }
        Ok(out)
    }
}

/// Opens one stretch's `Records` directly over [`BodiesLoad`], matching
/// `run_names::names_records_over` while reusing verified names proofs, crate-graph `proc_macro`
/// flags, planned outlines, and cached dependency file outlines.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "a stretch's records edge: each argument one input of them")]
fn open_stretch_records<'n>(
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    crates: crate::run_names::ScopeCrates<'_, 'n>,
    columns: &'n ReaderColumns<'n>,
    names_keys: Option<crate::engine_names::NamesKeys<'n>>,
    list: &'n blaze_world::crate_list::CrateList<'static>,
    packs: crate::job_texts::Packs<'n>,
    outlines: &'n [Outlined<'n>],
    has_unread_outlines: bool,
    unread_digests: Option<&'n [(blaze_own::String<SharedAlloc<'static>>, ContentId)]>,
    dep_files: &'n DependencyFiles,
    corrected: &'n [(u32, &'n str, &'n str)],
    procs: Option<&'n crate::proc_runner::ProcRunner<'static>>,
    env: Option<&'n blaze_scope::crate_env::CrateEnv<'n>>,
    snapshot: &'n StoreSnapshot,
    expansion_keys: &'n SharedSet<Key, SharedAlloc<'static>>,
    expansion_cache: Option<&'n crate::front_load::SharedExpansionCache>,
    clock: &'n Clock,
    frame: &'n Frame,
    stretch: StretchBump<'n>,
    g: blaze_own::Alloc<'static>,
) -> crate::run_names::Opened<'n> {
    use core::cell::RefCell;
    let crate_names = columns.names.as_slice();
    let packages = columns.packages.as_slice();
    let world_ats = columns.world.as_slice();
    let callers = columns.callers.as_slice();
    let (from, by_need) = match crates {
        crate::run_names::ScopeCrates::Opened(_) => (crate::front_load::CratesFrom::Opened(&columns.opened), None),
        crate::run_names::ScopeCrates::ByNeed(scope) => (
            crate::front_load::CratesFrom::ByNeed {
                own: scope.own.records, own_world_at: scope.own.world_at, rest: scope.rest, records: scope.records,
            },
            Some((scope.rest, scope.records)),
        ),
    };
    let texts: &'n crate::job_texts::JobTexts<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        crate::job_texts::JobTexts {
            cx,
            root,
            frame,
            packs,
            outlined: Some(outlines),
            corrected,
            env: env.map(|env| (0, env)),
            envs: None,
            read: RefCell::new(std::vec::Vec::new_in(Global)),
            unread: RefCell::new(with alloc = frame.arena().alloc() { crate::guarded::Scratch::new() }),
            data: RefCell::new(std::vec::Vec::new_in(Global)),
            left: RefCell::new(std::vec::Vec::new_in(Global)),
            procs: crate::job_texts::Procs::of(procs),
            own: None,
            callers,
            by_need,
            run_stopped: core::cell::Cell::new(None),
            proc_exports_cache: core::cell::OnceCell::new(),
            activity: None,
        },
        frame,
    ));
    let mut load_val = crate::front_load::StoreLoad::from_crates_in_stretch(
        from, packages, texts, Some(snapshot), Some(expansion_keys), Some(outlines), stretch, stretch.alloc(),
    );
    if let Some(cache) = expansion_cache {
        load_val = load_val.with_expansion_cache(cache);
    }
    let load: &'n crate::front_load::StoreLoad<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        load_val,
        frame,
    ));
    let bodies_load: &'n BodiesLoad<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        BodiesLoad { scope_ids: &columns.ids, names_keys, inner: load, crates: from, texts, world_ats, packages, list, outlines, has_unread_outlines, unread_digests, dep_files, snapshot, clock },
        frame,
    ));
    let log: &'n blaze_ladder::front2::source::Log<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        blaze_ladder::front2::source::Log::new(crate_names, g),
        frame,
    ));
    let keys = columns.keys.as_slice();
    let records: &'n blaze_ladder::front2::source::Records<'n> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(
        blaze_ladder::front2::source::Records::new(keys, bodies_load, log, frame, g),
        frame,
    ));
    let sources: &'n blaze_ladder::front2::body_host::Sourced<'n, crate::job_texts::JobTexts<'n>> =
        blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(blaze_ladder::front2::body_host::Sourced(texts), frame));
    crate::run_names::Opened { records, load, sources }
}

/// Cap on stage-wide verified immutable fn-text proofs retained across stretches in `Bodies`
/// (dropped when the Bodies phase finishes, rule 18 + rule 70).
const MOST_SHARED_VERIFIED: usize = 1 << 18;

/// Stage-wide bounded set of verified `(fn_key, text_prefix, want_digest, text_len, edge_bytes)`
/// proofs shared across stretches so repeated imports of unchanged frozen heads skip BLAKE3
/// fn-text re-hashing (rule 74).
struct SharedVerifiedTexts {
    set: SharedSet<blaze_ladder::front2::tables::head::VerifiedTextKey, SharedAlloc<'static>>,
    count: CachePadded<AtomicUsize>,
}

impl SharedVerifiedTexts {
    fn new(heap: &'static blaze_own::Heap) -> Self {
        Self {
            set: SharedSet::new_in("engine.bodies verified fn-text proofs", heap.shared()),
            count: CachePadded::new(AtomicUsize::new(0)),
        }
    }
}

impl blaze_ladder::front2::tables::head::VerifiedTextCache for SharedVerifiedTexts {
    fn contains(&self, key: blaze_ladder::front2::tables::head::VerifiedTextKey) -> bool {
        self.set.pin().contains(&key)
    }

    fn insert(&self, key: blaze_ladder::front2::tables::head::VerifiedTextKey) {
        if self.count.load(Ordering::Relaxed) >= MOST_SHARED_VERIFIED {
            return;
        }
        if self.set.pin().insert(key) {
            self.count.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Number of lock-sharded buckets for cross-worker dependency-head singleflight in `Bodies`.
const BODY_FLIGHT_SHARDS: usize = 64;

/// Maximum concurrent in-flight dependency-head entries tracked per shard (rule 18).
const BODY_MOST_IN_FLIGHT_PER_SHARD: usize = 256;

/// Bounded wait duration for a worker waiting on a peer's dependency-head freeze (rule 18).
const BODY_FLIGHT_WAIT_TIMEOUT: core::time::Duration = core::time::Duration::from_secs(30);

#[derive(Clone, Copy)]
struct BodyInFlight {
    key: [u8; blaze_ladder::front2::tables::head::WANT_BYTES],
    token: u64,
}

struct BodyFlightShard {
    entries: blaze_core::lock::Lock<Vec<BodyInFlight, SharedAlloc<'static>>>,
    signal: bstd::sync::Signal,
}

/// Stage-wide bounded, rank-ordered singleflight table for cold dependency head freezes inside
/// `Bodies`: prevents N workers from concurrently freezing identical dependency heads while
/// enforcing strict total-order acyclicity (`(crate_rank, kind_tier, want_bytes)` strictly
/// decreasing across `caller_stack`). Dropped when the Bodies phase finishes (rule 70).
struct BodyDepFlights {
    ranks: Option<Vec<([u8; 8], u32), SharedAlloc<'static>>>,
    shards: Vec<CachePadded<BodyFlightShard>, SharedAlloc<'static>>,
    next_token: CachePadded<core::sync::atomic::AtomicU64>,
}

impl BodyDepFlights {
    fn new(list: Option<&blaze_world::crate_list::CrateList<'static>>, heap: &'static blaze_own::Heap) -> Self {
        let shared = heap.shared();
        let ranks = list.and_then(|list| {
            let n = CrateGraph::len(list);
            let mut depth: Vec<u32, SharedAlloc<'static>> = Vec::with_capacity_in(n, shared);
            depth.resize(n, 0);
            let mut converged = false;
            for _ in 0..=n {
                let mut changed = false;
                for at in 0..n {
                    let Some(&cur) = depth.get(at) else { continue };
                    let mut best = cur;
                    for dep in CrateGraph::deps(list, at) {
                        if let Some(&dep_rank) = depth.get(dep) {
                            let cand = dep_rank.saturating_add(1);
                            if cand > best {
                                best = cand;
                            }
                        }
                    }
                    if best > cur {
                        if let Some(slot) = depth.get_mut(at) {
                            *slot = best;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    converged = true;
                    break;
                }
            }
            if !converged {
                return None;
            }
            let mut pairs: Vec<([u8; 8], u32), SharedAlloc<'static>> = Vec::with_capacity_in(n, shared);
            for (at, &rank) in depth.iter().enumerate() {
                pairs.push((list.key(at).prefix(), rank));
            }
            pairs.sort_unstable_by_key(|(prefix, _)| *prefix);
            pairs.dedup_by(|b, a| {
                if a.0 == b.0 {
                    a.1 = a.1.max(b.1);
                    true
                } else {
                    false
                }
            });
            Some(pairs)
        });
        let mut shards: Vec<CachePadded<BodyFlightShard>, SharedAlloc<'static>> = Vec::with_capacity_in(BODY_FLIGHT_SHARDS, shared);
        for _ in 0..BODY_FLIGHT_SHARDS {
            shards.push(CachePadded::new(BodyFlightShard {
                entries: blaze_core::lock::Lock::new("engine.bodies dep-head singleflight shard", Vec::new_in(shared)),
                signal: bstd::sync::Signal::new("engine.bodies dep-head singleflight wait"),
            }));
        }
        Self {
            ranks,
            shards,
            next_token: CachePadded::new(core::sync::atomic::AtomicU64::new(0)),
        }
    }

    fn rank_of(&self, prefix: [u8; 8]) -> Option<u32> {
        let pairs = self.ranks.as_ref()?;
        pairs.binary_search_by_key(&prefix, |(p, _)| *p).ok().and_then(|at| pairs.get(at).map(|p| p.1))
    }

    fn kind_tier(want: Want) -> u8 {
        match want {
            Want::Adt(_) | Want::Head(_) => 0,
            Want::Members(_) => 1,
            Want::Impl(_) => 2,
            Want::Fn(_) => 3,
            Want::MemberFn(_, _) => 4,
        }
    }

    fn shard_index(want: Want) -> usize {
        let b = blaze_ladder::front2::tables::head::want_bytes(want);
        let h = u64::from_le_bytes([b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8]])
            ^ u64::from_le_bytes([b[9], b[10], b[11], b[12], b[13], b[14], b[15], b[16]]);
        usize::try_from(h).unwrap_or(0) & (BODY_FLIGHT_SHARDS - 1)
    }

    fn can_wait_for(&self, cell: Want, caller_stack: &[Want]) -> bool {
        let Some(callee_rank) = self.rank_of(cell.key().crate_prefix()) else {
            return false;
        };
        let callee_ord = (callee_rank, Self::kind_tier(cell), blaze_ladder::front2::tables::head::want_bytes(cell));
        for &caller in caller_stack {
            let Some(r) = self.rank_of(caller.key().crate_prefix()) else {
                return false;
            };
            let caller_ord = (r, Self::kind_tier(caller), blaze_ladder::front2::tables::head::want_bytes(caller));
            if !(callee_ord < caller_ord) {
                return false;
            }
        }
        true
    }

    fn claim_or_wait<'k, 't, 'n, 's: 'n>(
        &self,
        heads: &'k crate::engine_seeds::StretchHeads<'t, 's, 'n>,
        cell: Want,
        caller_stack: &[Want],
    ) -> blaze_ladder::front2::tables::head::KnownClaim<'k> {
        use blaze_ladder::front2::tables::head::{Known, KnownClaim, KnownHeads};
        match heads.known(cell) {
            Known::Bytes(bytes) => return KnownClaim::Bytes(bytes),
            Known::Refused(why) => return KnownClaim::Refused(why),
            Known::Freeze => {}
        }
        let Some(shard) = self.shards.get(Self::shard_index(cell)) else {
            return KnownClaim::Freeze(None);
        };
        let key = blaze_ladder::front2::tables::head::want_bytes(cell);
        let may_wait = self.can_wait_for(cell, caller_stack);
        let mut waited = false;
        loop {
            let mut guard = shard.entries.lock();
            match heads.known(cell) {
                Known::Bytes(bytes) => {
                    drop(guard);
                    return KnownClaim::Bytes(bytes);
                }
                Known::Refused(why) => {
                    drop(guard);
                    return KnownClaim::Refused(why);
                }
                Known::Freeze => {}
            }
            if let Some(in_flight) = guard.iter().find(|e| e.key == key).copied() {
                if !may_wait || waited {
                    drop(guard);
                    return KnownClaim::Freeze(None);
                }
                waited = true;
                let target_tok = in_flight.token;
                let timed_out = shard.signal.wait_while_for(
                    &mut guard,
                    |entries| entries.iter().any(|e| e.key == key && e.token == target_tok),
                    BODY_FLIGHT_WAIT_TIMEOUT,
                );
                drop(guard);
                if timed_out {
                    return KnownClaim::Freeze(None);
                }
                continue;
            }
            if guard.len() >= BODY_MOST_IN_FLIGHT_PER_SHARD {
                drop(guard);
                return KnownClaim::Freeze(None);
            }
            let token = self.next_token.fetch_add(1, Ordering::Relaxed).wrapping_add(1);
            guard.push(BodyInFlight { key, token });
            drop(guard);
            return KnownClaim::Freeze(Some(token));
        }
    }

    fn release(&self, cell: Want, token: u64) {
        let Some(shard) = self.shards.get(Self::shard_index(cell)) else {
            return;
        };
        let key = blaze_ladder::front2::tables::head::want_bytes(cell);
        let mut guard = shard.entries.lock();
        if let Some(pos) = guard.iter().position(|e| e.key == key && e.token == token) {
            guard.remove_swap(pos);
            shard.signal.notify_all();
        }
    }
}

/// A Bodies phase's setup ([`BodiesStage::prepare`]): what every body check of the phase reads,
/// made once on the coordinator and read by its runs through [`Prepared::runner`] from any
/// worker. Owned here,
/// never in a frame: the snapshot's owning handle and the expansion key set have destructors a
/// frame never runs; kept until every body worker has joined.
pub(crate) struct Prepared<'s, 'f, 'r> {
    /// The store's committed snapshot, for lazy expansion texts.
    snapshot: crate::store::SharedSnapshot,
    expansion_keys: SharedSet<Key, SharedAlloc<'static>>,
    /// Admitted payloads are shared across Heads and Bodies. Each stretch retains only
    /// distinct compressed payloads it actually needs beyond the shared cache's limits.
    expansion_cache: blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>,
    /// Stage-wide bounded verified fn-text proof set shared across stretches.
    verified_texts: SharedVerifiedTexts,
    /// Stage-wide bounded cross-worker singleflight table for cold dependency head freezes.
    dep_flights: BodyDepFlights,
    /// Outlined dependency files cached once per phase across all stretches.
    dep_files: DependencyFiles,
    /// Command-scoped singleflight pack `FileItems` outline cache shared with `Heads`.
    pack_outlines: Option<blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>>,
    /// Each member's check scope, files and item keys (`groups`); `None` when the stage stopped
    /// (every task's row is then in the phase's buffer, filed by `prepare`).
    found: Option<Found<'f, 'r>>,
    /// The bodies to check, by (member, file, name).
    ones: &'f [One<'f>],
    /// Sorted `(task.planned.name, index in ones)` for O(log N) lookup in `BodyRunner` and `join_ready`.
    ones_by_name: &'f [(Name, usize)],
    outlined: &'s [Outlined<'s>],
    root: &'s Dir<ReadWrite>,
    fs: &'s bstd::fs::Fs,
    board: &'s crate::engine_status::Board<'s>,
    clock: &'s Clock,
    listings: &'s crate::engine_heads::Listings,
    seeds: Option<&'s crate::engine_seeds::RequestTable<'s>>,
    names_keys: Option<crate::engine_names::NamesKeys<'s>>,
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    heap: &'static blaze_own::Heap,
    keep_scratch: bool,
    has_unread_outlines: bool,
    unread_digests: Option<blaze_own::Arc<std::vec::Vec<(blaze_own::String<SharedAlloc<'static>>, ContentId), SharedAlloc<'static>>, SharedAlloc<'static>>>,
    plants: RowPlants,
}

/// Scope records opened by need, resolving each crate's `CrateScope` input lazily on its first
/// actual question when [`scope_by_need`] deferred upfront lookups for a standing member.
pub(crate) struct LazyScopeRecords<'r> {
    inner: crate::front_load::ScopeRecords<'r>,
    names: Option<crate::engine_names::NamesKeys<'r>>,
    crates: usize,
    resolved: std::sync::OnceLock<std::vec::Vec<std::sync::OnceLock<Result<Input, &'static str>>, SharedAlloc<'static>>>,
    heap: &'static blaze_own::Heap,
}

impl<'r> LazyScopeRecords<'r> {
    fn with_pack_outlines(
        snapshot: &'r StoreSnapshot,
        crates: usize,
        names: Option<crate::engine_names::NamesKeys<'r>>,
        pack_outlines: Option<blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>>,
        expansion_cache: Option<blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>>,
        clock: Option<&'r Clock>,
        heap: &'static blaze_own::Heap,
    ) -> LazyScopeRecords<'r> {
        let mut inner = match pack_outlines {
            Some(shared) => crate::front_load::ScopeRecords::with_pack_outlines(snapshot, crates, shared, clock, heap),
            None => crate::front_load::ScopeRecords::new(snapshot, crates, heap),
        };
        if let Some(cache) = expansion_cache {
            inner = inner.with_expansion_cache(cache);
        }
        if let Some(keys) = names {
            inner = inner.with_live_names(keys.live_names());
        }
        LazyScopeRecords { inner, names, crates, resolved: std::sync::OnceLock::new(), heap }
    }

    pub(crate) fn counts(&self) -> crate::front_load::ByNeedCounts {
        self.inner.counts()
    }
}

impl crate::front_load::OpenByNeed for LazyScopeRecords<'_> {
    fn open<'s>(&'s self, one: &crate::front_load::Unopened) -> Result<crate::front_load::CrateRecords<'s>, &'static str> {
        if one.input.at != Key::default() {
            return self.inner.open(one);
        }
        let resolved = self.resolved.get_or_init(|| {
            let mut slots = std::vec::Vec::with_capacity_in(self.crates, self.heap.shared());
            slots.resize_with(self.crates, std::sync::OnceLock::new);
            slots
        });
        let Some(slot) = resolved.get(one.world_at) else {
            return Err("its place is past the request's crate list (engine_bodies.rs `LazyScopeRecords`)");
        };
        let input = (*slot.get_or_init(|| {
            let keys = self.names.ok_or("its crate's names inputs were not given to resolve a lazy scope crate (engine_bodies.rs `LazyScopeRecords`)")?;
            keys.input_of(one.input.name).ok_or_else(|| {
                crate::engine_head_notes::leak(self.heap.alloc(), format_args!("crate `{}` has no names record this command (engine_bodies.rs `LazyScopeRecords`)", one.name))
            })
        }))?;
        let resolved = crate::front_load::Unopened { input, ..*one };
        self.inner.open(&resolved)
    }

    fn pack_file_items<'s>(
        &'s self,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: work::FileEdition,
        text: &'s str,
        verify_digest: bool,
        bump: blaze_own::Bump<'s>,
    ) -> Option<Result<blaze_scope::items_record::CurrentFile<'s>, blaze_scope::items_record::ItemsRecordError>> {
        self.inner.pack_file_items(world_at, nfiles, file, expected_surface, edition, text, verify_digest, bump)
    }

    fn pack_file_items_with_cx<'s>(
        &'s self,
        cx: Option<&Cx>,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: work::FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        bump: blaze_own::Bump<'s>,
    ) -> Option<Result<blaze_scope::items_record::CurrentFile<'s>, blaze_scope::items_record::ItemsRecordError>> {
        self.inner.pack_file_items_with_cx(cx, world_at, nfiles, file, expected_surface, edition, text, known_digest, verify_digest, bump)
    }

    fn expansion_cache(&self) -> Option<&crate::front_load::SharedExpansionCache> {
        self.inner.expansion_cache()
    }
}

/// One entry's check by [`BodyRunner::run_body`]: its row in `out` (made or failed, by
/// [`Outcome`]), its body record and its findings, and its frozen-head counts.
pub(crate) struct BodyRun<'a, 'f> {
    pub(crate) out: Buffer<'a>,
    pub(crate) ran: SVec<'a, Ran<'f>>,
    pub(crate) findings: RunOut<'a>,
    pub(crate) tally: crate::engine_seeds::SeedTally,
    /// The run's thread stretch `(start, end)` in ns since request start, for `Times::job`.
    pub(crate) span: (u64, u64),
}

// Bounded where declared (rule 76; [`Census`]): 62 KiB each with the census by value.
const _: () = assert!(core::mem::size_of::<BodyRun<'static, 'static>>() <= 4 << 10);
const _: () = assert!(core::mem::size_of::<BodiesStage<'static>>() <= 4 << 10);
const _: () = assert!(core::mem::size_of::<Result<(Buffer<'static>, SVec<'static, Ran<'static>>, RunOut<'static>), EngineCheckError>>() <= 4 << 10);

/// What a body run reads of its [`BodiesStage`], and nothing more: the request-wide impl shelf,
/// the heads not frozen and how names reads are kept, all read only and `Sync`. A run never
/// borrows the stage itself, whose frame-held parts (its findings, its notes) are the
/// coordinator's alone: the phase path's workers and the `Ready` driver's `BodyCheck` kind
/// (engine_ready_check.rs) hold this view across threads (rule 30: one view, both drivers).
pub(crate) struct StageReads<'v> {
    discoveries: Option<&'v CheckedEdges>,
    early_jit: Option<&'v crate::engine_check::EarlyJit>,
    ready: Option<&'v crate::engine_check::BodyReadyStream>,
    shelf: &'v ImplShelf,
    /// Where a crate the shelf lacks is read from on a body's first probe (the `Ready` driver's
    /// stored rows, engine_shelf_pages.rs); `None` on the phase path, whose shelf holds every
    /// crate's tables before the bodies run (engine_heads.rs `complete`).
    source: Option<blaze_own::Box<blaze_ladder::front2::buckets::SharedPages<'v>, Global>>,
    heads_failed: &'v crate::engine_head_notes::Failed,
    scope_reads: crate::engine_scope_reads::ScopeReadsAs,
    unsafe_policy: crate::names::UnsafePolicy,
}

/// What every body run of one setup reads but today's digests: the parts of [`Shared`] that are
/// the setup's ([`Prepared`]) and the stage's ([`StageReads`]), with the bodies to check and the
/// command's clock. Made once on the coordinator ([`Prepared::runner`]) and borrowed by runs on
/// any worker: every part is one a phase's workers already share ([`Shared`]), so it is `Sync`
/// where `Prepared` is not (its setup's own lists, `Found::took`, are on a one-thread
/// allocator). A run is [`Shared`] over this and its own digests ([`BodyRunner::over`]): one
/// shape for both drivers (rule 30).
pub(crate) struct BodyRunner<'v, 'f, 'r> {
    snapshots: Vec<std::boxed::Box<dyn MemberSnapshot + 'v>, Global>,
    names_keys: Option<crate::engine_names::NamesKeys<'v>>,
    grains: &'v ReadGrains<'static>,
    outlined: &'v [Outlined<'v>],
    listings: &'v crate::engine_heads::Listings,
    root: &'v Dir<ReadWrite>,
    fs: &'v bstd::fs::Fs,
    packs: &'v crate::body_types::SyncLazyTrees<'f>,
    corrected: &'v [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    groups: &'v [Group<'f, 'r>],
    snapshot: &'v StoreSnapshot,
    expansion_keys: &'v SharedSet<Key, SharedAlloc<'static>>,
    expansion_cache: &'v crate::front_load::SharedExpansionCache,
    verified_texts: &'v SharedVerifiedTexts,
    dep_flights: &'v BodyDepFlights,
    heads: &'v crate::engine_heads::Subjects,
    subject_digests: crate::engine_heads::SubjectDigests<'v>,
    heap: &'static blaze_own::Heap,
    stage: StageReads<'v>,
    seeds: Option<&'v crate::engine_seeds::RequestTable<'v>>,
    board: &'v crate::engine_status::Board<'v>,
    keep_scratch: bool,
    has_unread_outlines: bool,
    unread_digests: Option<&'v [(blaze_own::String<SharedAlloc<'static>>, ContentId)]>,
    plants: RowPlants,
    /// The bodies this setup left to check, by (member, file, name).
    ones: &'v [One<'f>],
    /// Sorted `(task.planned.name, index in ones)` for O(log N) lookup.
    ones_by_name: &'v [(Name, usize)],
    clock: &'v Clock,
    /// The request's scope records opened by need ([`Prepared::scope_records`]): every run's
    /// crates past its member ([`GroupCrates::ByNeed`]) are opened here at their first question.
    by_need: &'v dyn crate::front_load::OpenByNeed,
    /// Outlined dependency files cached once per phase across stretches.
    dep_files: &'v DependencyFiles,
}

/// A body a run was asked for that its setup did not leave to check (rule 19), in the owned,
/// `Copy` form a worker's run hands the coordinator; the command's error is
/// `EngineCheckError::Unplaced`, by `From`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NotInSetup {
    pub(crate) body: Name,
    pub(crate) what: &'static str,
}

impl From<NotInSetup> for EngineCheckError {
    fn from(NotInSetup { body, what }: NotInSetup) -> EngineCheckError {
        EngineCheckError::Unplaced { body, what }
    }
}

impl<'v, 'f, 'r> BodyRunner<'v, 'f, 'r> {
    /// What a run reads: this setup's parts over today's digests `reads`.
    fn over<'x, R: ?Sized + CellDigests>(&'x self, reads: &'x R) -> Shared<'x, 'v, 'f, 'r, R> {
        Shared {
            runner: self,
            reads,
            source: self.stage.source.as_deref().map(|pages| pages as &dyn blaze_ladder::front2::buckets::ShelfSource),
        }
    }

    fn find_one(&self, name: Name) -> Option<&'v One<'f>> {
        let pos = self.ones_by_name.binary_search_by_key(&name, |&(n, _)| n).ok()?;
        let &(_, at) = self.ones_by_name.get(pos)?;
        self.ones.get(at)
    }

    /// The member's own `CrateScope` cell (`Stage::Names`) for `body`: what `BodyKind::run`
    /// peeks before opening scope crates or typechecking so a body scheduled in the same tick as
    /// `FileItems` (`Stage::Outlines`) parks in O(1) instead of running twice.
    pub(crate) fn own_scope_cell(&self, body: Name) -> Option<CellId> {
        let one = self.find_one(body)?;
        let group = self.groups.get(usize::try_from(one.group).ok()?)?;
        Some(CellId { of: group.own, cell: WHOLE })
    }

    /// One entered body's check (its whole entry, never sliced) over today's digests `reads`,
    /// on the calling thread, from any worker (the `Ready` driver, D187). A task this setup
    /// did not leave to check is refused, naming it.
    pub(crate) fn run_body<'a, R: CellDigests>(&self, cx: &Cx, reads: &R, task: &Task, alloc: SharedAlloc<'a>) -> Result<BodyRun<'a, 'f>, NotInSetup> {
        let name = task.planned.name;
        let one = self.find_one(name).ok_or(NotInSetup { body: name, what: "not a body its phase's setup left to check (engine_bodies.rs `prepare`)" })?;
        let shared = self.over(reads);
        let mut run = BodyRun { out: Buffer::new_in(alloc), ran: SVec::new_in(alloc), findings: RunOut::new(alloc), tally: crate::engine_seeds::SeedTally::default(), span: (0, 0) };
        let began = crate::engine_times::ns(self.clock.now().since_start());
        let caps = WorkerFrameCaps::for_workers(usize::try_from(cx.workers()).unwrap_or(1).max(1));
        run_bodies(cx, &shared, core::slice::from_ref(one), self.clock, caps, &mut run.out, &mut run.ran, &mut run.findings, &mut run.tally, alloc, alloc);
        run.span = (began, crate::engine_times::ns(self.clock.now().since_start()));
        Ok(run)
    }
}

impl<'s, 'f, 'r> Prepared<'s, 'f, 'r> {
    /// This setup's runner over `found` (this setup's, `Prepared::found`) and the stage's view
    /// `stage` ([`BodiesStage::reads_view`]).
    fn runner_of<'v>(&'v self, found: &'v Found<'f, 'r>, stage: StageReads<'v>, by_need: &'v dyn crate::front_load::OpenByNeed) -> BodyRunner<'v, 'f, 'r> {
        let (packs, corrected) = found.trees;
        BodyRunner {
            names_keys: self.names_keys,
            snapshots: Vec::from_iter_in(found.groups.iter().map(|group| -> std::boxed::Box<dyn MemberSnapshot + 'v> {
                std::boxed::Box::new(CrateSnapshot {
                    group,
                    store: self.snapshot.as_ref(),
                    by_need,
                    heap: self.heap,
                    held: std::sync::OnceLock::new(),
                    scopes: blaze_ladder::front2::body::CrateBodyScopes::default(),
                })
            }), Global),
            grains: &found.grains,
            outlined: self.outlined,
            listings: self.listings,
            root: self.root,
            fs: self.fs,
            packs,
            corrected,
            procs: self.procs,
            groups: &found.groups,
            snapshot: self.snapshot.as_ref(),
            expansion_keys: &self.expansion_keys,
            expansion_cache: &*self.expansion_cache,
            verified_texts: &self.verified_texts,
            dep_flights: &self.dep_flights,
            heads: &found.heads,
            subject_digests: crate::engine_heads::SubjectDigests::new(&found.heads, self.heap.shared()),
            heap: self.heap,
            stage,
            seeds: self.seeds,
            board: self.board,
            keep_scratch: self.keep_scratch,
            has_unread_outlines: self.has_unread_outlines,
            unread_digests: self.unread_digests.as_deref().map(std::vec::Vec::as_slice),
            plants: self.plants,
            ones: self.ones,
            ones_by_name: self.ones_by_name,
            clock: self.clock,
            by_need,
            dep_files: &self.dep_files,
        }
    }

    /// The runner every body run of this setup borrows (the `Ready` driver's `BodyCheck` kind,
    /// D187), its scope crates opened by need through `by_need` (this setup's
    /// [`Prepared::scope_records`]): `None` when the setup stopped before any crate was read,
    /// every task's row then filed by `prepare` (decided, never run).
    pub(crate) fn runner<'v>(&'v self, stage: StageReads<'v>, by_need: &'v dyn crate::front_load::OpenByNeed) -> Option<BodyRunner<'v, 'f, 'r>> {
        self.found.as_ref().map(|found| self.runner_of(found, stage, by_need))
    }

    /// The request's scope records opened by need (piece C (a)), over this setup's committed
    /// snapshot, one slot a crate of its list: made by the caller beside the runs that borrow
    /// it (its records are borrowed from the snapshot this setup holds), its counts read after
    /// they end ([`BodiesStage::add_by_need`]). One a request: a crate is opened once whichever
    /// job asks it first (the floor: the crates the checks ask, each once).
    pub(crate) fn scope_records(&self) -> LazyScopeRecords<'_> {
        let crates = self.found.as_ref().and_then(|found| found.groups.first()).map_or(0, |group| CrateGraph::len(&group.list));
        LazyScopeRecords::with_pack_outlines(
            self.snapshot.as_ref(),
            crates,
            self.names_keys,
            self.pack_outlines.as_ref().map(blaze_own::Share::share),
            Some(blaze_own::Share::share(&self.expansion_cache)),
            Some(self.clock),
            self.heap,
        )
    }

    /// Pre-opens the distinct lang crates (`core`, `alloc`, `std`, `bstd`) of active groups (those
    /// referenced by `self.ones`) ONCE in parallel across `workers` before body stretches begin,
    /// avoiding redundant nested spawns and `OnceLock` contention across concurrent stretches.
    pub(crate) fn pre_open_lang(&self, cx: &Cx, by_need: &LazyScopeRecords<'_>, workers: NonZeroU32) -> Result<(), CliError> {
        self.pre_open_lang_with(cx, by_need, workers, |_| ())
    }

    /// Runs `work` on the current thread while pre-opening the distinct lang crates (`core`,
    /// `alloc`, `std`, `bstd`) of active groups in parallel on `workers`. Skips spawning worker
    /// threads for tiny edits (at most one body) so lang crates open lazily on demand
    /// without waking 3 parallel opener workers.
    pub(crate) fn pre_open_lang_with<T>(&self, cx: &Cx, by_need: &LazyScopeRecords<'_>, workers: NonZeroU32, work: impl FnOnce(&Cx) -> T) -> Result<T, CliError> {
        let Some(found) = self.found.as_ref() else { return Ok(work(cx)) };
        if self.ones.len() <= 1 || workers.get() <= 1 {
            return Ok(work(cx));
        }
        let mut to_open: [Option<&crate::front_load::Unopened>; 8] = [None; 8];
        let mut count = 0usize;
        // prepare sorts by group, so every active member is visited exactly once.
        for entries in crate::adjacent_runs(&self.ones, |left, right| left.group == right.group) {
            let first = entries.first().ok_or(CliError::Text { what: "empty member run during lang crate setup" })?;
            let group = usize::try_from(first.group).ok().and_then(|at| found.groups.get(at)).ok_or(EngineCheckError::Unplaced {
                body: first.task.planned.name,
                what: "its member group is missing during lang crate setup",
            })?;
            let GroupCrates::ByNeed { rest, .. } = &group.crates else { continue };
            for &place in group.lang.iter() {
                if place > 0 {
                    if let Some(unopened) = rest.get(place - 1) {
                        if !to_open.iter().take(count).flatten().any(|prev| prev.world_at == unopened.world_at) {
                            if let Some(slot) = to_open.get_mut(count) {
                                *slot = Some(unopened);
                                count += 1;
                            }
                        }
                    }
                }
            }
            if count == to_open.len() {
                break;
            }
        }
        if count < 2 {
            return Ok(work(cx));
        }
        let pre_cx = cx.span("engine: pre-open lang crates");
        let scope = pre_cx.scope();
        scope.narrow_workers(workers, Class::Foreground);
        let mut handles = blaze_run::guarded::GuardedVec::with_capacity_in(count, pre_cx.frame().arena().alloc());
        for unopened in to_open.iter().take(count).flatten().copied() {
            let task = scope.may_overlap("engine: open lang crate", 1 << 20, move |_cx: &Cx| {
                if let Err(why) = crate::front_load::OpenByNeed::open(by_need, unopened) {
                    bstd::error::ignored(why, Ignore::LangPreopen);
                }
                Ok::<_, Infallible>(())
            });
            // If work unwinds, join every outstanding opener before the scope drops.
            handles.push(blaze_own::LinearGuard::new(task, |task| drop(task.join(&pre_cx))));
        }
        let out = work(cx);
        let mut first_err: Option<CliError> = None;
        for handle in handles.into_iter() {
            if let Err(err) = blaze_own::LinearGuard::dismiss(handle).join(&pre_cx) {
                if first_err.is_none() {
                    first_err = Some(CliError::Pool(err));
                }
            }
        }
        if let Err(err) = scope.join(&pre_cx) {
            if first_err.is_none() {
                first_err = Some(CliError::Pool(err));
            }
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(out)
    }

    /// The `Ready` driver's bodies joined into `stage` (D187): the runs its `BodyCheck` kind
    /// sank, each one entry's [`BodyRunner::run_body`] whose row the engine took, merged by THE
    /// ONE JOIN ([`BodiesStage::join_runs`]) as the phase path merges its runs; the setup's
    /// counts the phase path keeps after its runs kept the same way. Each run's bodies are found
    /// among this setup's `ones` by name (a run is one entry, never sliced). The rows the runs
    /// still hold (none but their owed names: the engine took each run's own row) go to a
    /// scratch buffer and are dropped. Its run facts, in `at_phase`, for the caller's puts.
    #[expect(clippy::too_many_arguments, reason = "the join's edge: each argument one handle of it")]
    pub(crate) fn join_ready<'a, 'st, 'p>(
        &self,
        stage: &mut BodiesStage<'f>,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'st>,
        runs: SVec<'a, BodyRun<'a, 'f>>,
        times: &mut crate::engine_times::Times,
        frame: &'f Frame,
        alloc: SharedAlloc<'a>,
        at_phase: SharedAlloc<'p>,
    ) -> Result<MadeFacts<'p>, CliError> {
        stage.runs = u32::try_from(runs.len()).unwrap_or(u32::MAX);
        if let Some(found) = self.found.as_ref() {
            stage.uncovered = found.uncovered;
            stage.persist_stretch_fronts(cx, store, &found.groups, self.heap)?;
        }
        self.dep_files.persist(cx, store, &mut stage.member_rows, self.heap)?;
        let mut entries: SVec<'a, &[One<'f>]> = SVec::with_capacity_in(runs.len(), alloc);
        let mut buffers: SVec<'a, (Buffer<'a>, SVec<'a, Ran<'f>>, RunOut<'a>)> = SVec::with_capacity_in(runs.len(), alloc);
        for run in runs.into_iter() {
            stage.seeds.add(&run.tally);
            times.job(crate::engine_times::Step::BodiesRun, run.span.0, run.span.1);
            // The run's one entry: its body's `One` (`run_body` runs one, never a slice).
            let one = run.ran.first().and_then(|ran| {
                let pos = self.ones_by_name.binary_search_by_key(&ran.name, |&(name, _)| name).ok()?;
                let &(_, at) = self.ones_by_name.get(pos)?;
                self.ones.get(at)
            });
            entries.push(one.map_or(&[][..], core::slice::from_ref));
            buffers.push((run.out, run.ran, run.findings));
        }
        stage.expansion_demands = self.snapshot.expansion_demands();
        stage.expansion_keys = self.expansion_keys.len().widen_to::<u64>();
        let mut scratch = Buffer::new_in(alloc);
        stage.join_runs(cx, store, &mut scratch, times, &entries, buffers, 0, self.heap, frame, at_phase)
    }
}

impl<'f> BodiesStage<'f> {
    /// What a body run reads of this stage ([`StageReads`]): borrowed by the runs, on any
    /// worker, while the stage is read only.
    pub(crate) fn reads_view(&self) -> StageReads<'_> {
        StageReads {
            discoveries: None, early_jit: self.early_jit.as_deref(), ready: self.ready.as_deref(),
            shelf: &self.shelf, source: None, heads_failed: &self.heads_failed,
            scope_reads: self.scope_reads, unsafe_policy: self.unsafe_policy,
        }
    }

    /// [`Self::reads_view`] whose runs read a crate the shelf lacks from `source` on their
    /// first probe of it (the `Ready` driver, D187: only the crates its bodies probe are read).
    pub(crate) fn reads_paged<'v>(&'v self, source: &'v dyn blaze_ladder::front2::buckets::ShelfSource) -> StageReads<'v> {
        StageReads { source: Some(blaze_own::Box::new_in(blaze_ladder::front2::buckets::SharedPages::new(source), Global)), ..self.reads_view() }
    }

    pub(crate) fn new(scope_reads: crate::engine_scope_reads::ScopeReadsAs) -> BodiesStage<'f> {
        BodiesStage {
            early_jit: None,
            ready: None,
            kept: Kept::default(),
            shelf: ImplShelf::new(ImplShelfOpts {}),
            ran: Vec::new_in(Global),
            findings: None,
            data_files: None,
            clean: 0,
            items: 0,
            item_tasks: 0,
            ownerless: 0,
            ownerless_files: blaze_own::BTreeSet::new_in(Global),
            wall_ns: 0,
            runs: 0,
            uncovered: 0,
            uncovered_note: None,
            groups_found: false,
            scratch_most: 0,
            frames: FramesHeld::default(),
            seeds: crate::engine_seeds::SeedTally::default(),
            heads_failed: crate::engine_head_notes::Failed::new(),
            outside: crate::engine_body_plan::Outside::new(),
            scope_reads,
            expansion_demands: 0,
            expansion_keys: 0,
            owed_listing: OwedListing::default(),
            member_rows: None,
            typed_puts: 0,
            typed_bytes: 0,
            untyped_clean: 0,
            reader_blooms: None,
            d189_held_bodies: 0,
            setup: StretchSetup::default(),
            cost: blaze_ladder::front2::tables::cost::Spent::default(),
            slices: None,
            cost_fit: CostFit::default(),
            grains_last: None,
            grains_entered: None,
            grains_key: None,
            grains_line: None,
            members_last: None,
            outlines_moved: None,
            outlines_entered: None,
            unread: None,
            unread_digests: None,
            members_key: None,
            standing_drops_heads: false,
            row_key_unit_only: false,
            deferral: Deferral::Below,
            reach: None,
            shared_rows: None,
            unreadable: None,
            by_need: crate::front_load::ByNeedCounts::default(),
            standing_views: core::cell::RefCell::new(None),
            members_cached: None,
            pack_outlines: None,
            expansion_cache: None,
            pipelined_partial: false,
            unsafe_policy: crate::names::UnsafePolicy::Allow,
        }
    }

    /// Sets the active [`crate::names::UnsafePolicy`] enforced during Stage-2 body checking.
    pub(crate) fn set_unsafe_policy(&mut self, policy: crate::names::UnsafePolicy) {
        self.unsafe_policy = policy;
    }

    /// Attaches the command-scoped [`crate::front_load::SharedPackOutlines`] cache shared with
    /// `Heads` so `Bodies` reuses pack `FileItems` outlined during `Heads` and persists them to
    /// CAS cleanly at phase merge (zero cross-command state, rule 51).
    pub(crate) fn set_pack_outlines(&mut self, pack_outlines: blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>) {
        self.pack_outlines = Some(pack_outlines);
    }

    /// Attaches the command-scoped [`crate::front_load::SharedExpansionCache`] shared with
    /// `Heads` so compressed and uncompressed macro expansions decode at most once across the
    /// command (zero cross-command state, rule 51).
    pub(crate) fn set_expansion_cache(&mut self, cache: blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>) {
        self.expansion_cache = Some(cache);
    }

    /// Marks whether the upcoming `Bodies` phase is a pipelined partial wave running alongside
    /// still-unsettled `Scripts`/`Names`/`Heads` for other crates.
    pub(crate) fn set_pipelined_partial(&mut self, partial: bool) {
        self.pipelined_partial = partial;
    }

    /// Plants crate `krate`'s record unreadable for a scope made by need, as `read`'s
    /// `plant_unreadable` does for [`scope_of_cached`]: a test's cause (rule 23), never the command's.
    pub(crate) fn plant_unreadable(&mut self, krate: Option<&'static str>) {
        self.unreadable = krate;
    }

    /// Plants the members' row key's control when `plant` is
    /// `CommitPlant::RowKeyUnitOnly`: a test's cause (rule 23), never the command's.
    pub(crate) fn plant_rows(&mut self, plant: crate::engine_ready_edit::CommitPlant) {
        // A pattern, not a value: only the tests construct the plant (its `expect(dead_code)`).
        self.row_key_unit_only = matches!(plant, crate::engine_ready_edit::CommitPlant::RowKeyUnitOnly);
    }

    /// What the request's scope records opened by need did (`counts`, read after every run
    /// that borrowed them ended), added to the profile's line.
    pub(crate) fn add_by_need(&mut self, counts: crate::front_load::ByNeedCounts) {
        self.by_need.asks = self.by_need.asks.saturating_add(counts.asks);
        self.by_need.opened = self.by_need.opened.saturating_add(counts.opened);
        self.by_need.bytes = self.by_need.bytes.saturating_add(counts.bytes);
    }

    /// The last request's members record (`record`: the key the checkout's members root names,
    /// `None` for none) and the serial of the answer this request starts from: a member stands
    /// from the record only where it was made over that answer (engine_members_record.rs
    /// `Header::made_at`). Both drivers set it; only [`StandingMembers`] reads it.
    pub(crate) fn members_from(&mut self, record: Option<Key>, last_serial: u64) {
        if self.members_cached.as_ref().map_or(false, |(cached_key, _)| Some(*cached_key) != record) {
            self.members_cached = None;
        }
        self.members_last = Some((record, last_serial));
    }

    /// Opens the last request's `BLZMEMB` members record at most once per request, caching the
    /// shared `Rc<View<'static>>` (or refusal) across `plan_reach`, `ready_reads`, and `groups`.
    fn open_members<'r>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        g: blaze_own::Alloc<'static>,
    ) -> Result<
        Option<Result<blaze_own::Rc<crate::engine_members_record::View<'static>, blaze_own::Alloc<'static>>, crate::engine_members_record::MembersRefused>>,
        CliError,
    > {
        let Some(key) = self.members_last.and_then(|(record, _)| record) else {
            return Ok(None);
        };
        if let Some((cached_key, cached)) = self.members_cached.as_ref() {
            if *cached_key == key {
                return Ok(Some(match cached {
                    Ok(view) => Ok(blaze_own::Share::share(view)),
                    Err(err) => Err(*err),
                }));
            }
        }
        let Some(held) = store.get(cx, key)? else {
            return Ok(None);
        };
        let mut copy: Vec<u8, blaze_own::Alloc<'static>> = Vec::with_capacity_in(held.bytes.len(), g);
        copy.extend_from_slice(held.bytes);
        let bytes: &'static [u8] = copy.leak_static();
        let opened = match crate::engine_members_record::View::open(bytes, g) {
            Ok(view) => Ok(blaze_own::Rc::new_in(view, g)),
            Err(err) => Err(err),
        };
        let out = match &opened {
            Ok(view) => Ok(blaze_own::Share::share(view)),
            Err(err) => Err(*err),
        };
        self.members_cached = Some((key, opened));
        Ok(Some(out))
    }

    pub(crate) fn reach(&self) -> Option<&Reach> {
        self.reach.as_ref()
    }

    /// THE PLAN'S REACH (D191): which member units reach each file, made once a request from
    /// `list`, THE CRATE LIST THE PLAN ALREADY HOLDS (the names stage's world, engine_names.rs
    /// `NamesStage`: on the phase path made or read back by engine_units.rs `discover` before
    /// the plan, the very bytes the `UnitGraph` record is sealed with; on the ready path read
    /// back by its setup), never read from the store: on the phase path the graph's record is
    /// filed only when the engine merges the Units stage, after the plan, so a store read here
    /// misses on every request whose Units stage runs (a new blaze, a moved manifest, a fresh
    /// home). Kept for every Bodies phase's setup and returned for the plan ([`plan_views`],
    /// called by engine_ready_edit.rs `file_tasks`): one object for both (rule 30), so a task's
    /// row is named by the setup exactly as the plan named it. `from`: the phase path walks every
    /// member's tree over `outlined`, the outlines this request made before the plan
    /// ([`ReachFrom::Walk`]); the ready path reads the last members record
    /// ([`ReachFrom::MembersRecord`]; [`BodiesStage::members_from`] first), as its outlines are
    /// the edited files alone. `None`: no crate list (its world was not made: the graph's record
    /// is sealed with none, so the setup finds none either, and the plan names no view). A
    /// members record that does not open over today's graph (`graph`), or holds no entry of a
    /// member, refuses the ready request ([`crate::engine_ready_edit::ReadyRefused::Members`],
    /// rule 3), never a reach guessed.
    #[expect(clippy::too_many_arguments, reason = "the plan's edge: each argument one handle of it")]
    pub(crate) fn plan_reach<'r>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        graph: Option<Input>,
        list: Option<&blaze_world::crate_list::CrateList<'_>>,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        outlined: &[Outlined<'_>],
        // Every member unit's found files (engine_body_plan.rs `FoundEdge`): its walk's beside
        // its root, and the setup's walk of it (`groups`).
        found: &[crate::engine_body_plan::FoundEdge],
        from: ReachFrom,
        g: blaze_own::Alloc<'static>,
    ) -> Result<Option<&Reach>, CliError> {
        use crate::engine_ready_edit::ReadyRefused;
        self.reach = None;
        *self.standing_views.borrow_mut() = None;
        let Some(list) = list else { return Ok(None) };
        let reach = match from {
            ReachFrom::Walk => Reach::walk(list, scoped, outlined, found, g).map_err(EngineCheckError::Unoutlined)?,
            ReachFrom::MembersRecord => {
                let refused = |unit: Option<Name>| EngineCheckError::ReadyRefused(ReadyRefused::Members { unit });
                let Some(graph) = graph else { return Err(refused(None).into()) };
                // No record, one of another form (made again, D160) or over another graph: the
                // phase path walks the trees and writes it (`not_ready_edit`). A record of this
                // form whose bytes do not read is a failure under every driver (rule 3).
                let view = match self.open_members(cx, store, g)? {
                    Some(Ok(view)) if view.header.graph_out == graph.out => view,
                    None | Some(Ok(_)) | Some(Err(crate::engine_members_record::MembersRefused::Magic)) => return Err(refused(None).into()),
                    Some(Err(why)) => return Err(EngineCheckError::ReadyRefused(ReadyRefused::MembersRecord(why)).into()),
                };
                Reach::of_members_shared(list, scoped, view, found, g).map_err(|unknown| refused(Some(unknown.unit)))?
            }
        };
        self.reach = Some(reach);
        *self.standing_views.borrow_mut() = Some(StandingViewCache::new(g));
        Ok(self.reach.as_ref())
    }

    /// The ready driver's setup: `entering` (the wake's names, any kinds) holds every outline
    /// this request moves; the next setups take a member none of whose files moved, and none of
    /// whose files a body entered is in, from the members record ([`StandingMembers`]).
    pub(crate) fn stand_members(&mut self, entering: &[Name], plant: crate::engine_ready_edit::CommitPlant, heap: blaze_own::Alloc<'static>) {
        let mut moved: Scratch<'static, Name> = with alloc = heap { Scratch::new() };
        with alloc = heap { moved.extend_from_iter(entering.iter().copied().filter(|name| name.kind == Kind::FileItems)); }
        moved.sort_unstable();
        moved.dedup();
        self.outlines_moved = Some(moved);
        // A pattern, not a value: only the tests construct the plant (its `expect(dead_code)`).
        self.standing_drops_heads = matches!(plant, crate::engine_ready_edit::CommitPlant::StandingDropsHeads);
        self.deferral = Deferral::for_plant(plant);
    }

    /// The ready setup's: the files it has an outline of and did not read back (sorted, each
    /// once). Under [`StandingMembers`] a visited member's held file among them is refused by
    /// name in `groups` (it would key the member's row apart from the phase path's).
    pub(crate) fn unread_outlines(
        &mut self,
        unread: Vec<Name, blaze_own::Alloc<'static>>,
        digests: Option<blaze_own::Arc<std::vec::Vec<(blaze_own::String<SharedAlloc<'static>>, ContentId), SharedAlloc<'static>>, SharedAlloc<'static>>>,
    ) {
        self.unread = Some(unread);
        self.unread_digests = digests;
    }

    /// THE READY SETUP'S READS (piece B2): which outlines the bodies' setup will need, before any
    /// is read back, so the ready setup reads only those (engine_check.rs `checking`) and never
    /// every file's. A member taken from the members record ([`stands`], the one decision
    /// `groups` makes under [`StandingMembers`] over the same `moved`) needs none of its outlines:
    /// its claims are made by name. A member it will visit needs its module tree (`reached` from
    /// its root) and each file it holds: its root, and the files the record last held and
    /// reached for it (a hint the caller closes under each outline's file parts, so a reach the
    /// edit grew is read whole; a held file outside it is refused by name in `groups`, never
    /// taken as not outlined). `moved`: the wake's outlines and the owed bodies' files, sorted,
    /// as `groups` makes it. Returned sorted, each once; empty when no crate list is read
    /// (`groups` then stops before any member).
    #[expect(clippy::too_many_arguments, reason = "the setup's edge: each argument one handle of it")]
    pub(crate) fn ready_reads<'r>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        graph: blaze_drive::Input,
        names: NamesInputs<'_, '_>,
        scoped: Option<&crate::engine_check::ScopedUnits>,
        tool: blaze_drive::Tool,
        moved: &[Name],
        outlined: &[Outlined<'_>],
        plant: crate::engine_ready_edit::CommitPlant,
        frame: &'f Frame,
        g: blaze_own::Alloc<'static>,
    ) -> Result<Vec<Name, blaze_own::Alloc<'static>>, CliError> {
        use crate::engine_members_record as rec;
        let mut seeds: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
        let Some(list) = self.kept.list(cx, store, &graph, frame)? else { return Ok(seeds) };
        let today = rec::Header { graph_out: graph.out, tool, made_at: self.members_last.map_or(0, |(_, serial)| serial) };
        // A record that does not open stands no member (`groups` counts it and visits each):
        // every member's tree is then read, never one taken from a record it will not take.
        let view = match self.open_members(cx, store, g)? {
            Some(Ok(view)) => Some(view),
            Some(Err(why)) => {
                bstd::error::ignored(why, Ignore::MembersSeed);
                None
            }
            None => None,
        };
        let world = names.stage().names.as_ref();
        let is_test = |name: Name| world.map_or(false, |names| names.crate_at(name.subject).map_or(false, |at| names.list().test(at)));
        let root_of = |at: usize| Name::file(list.root(at).strip_prefix("/0/").unwrap_or(list.root(at)).as_bytes());
        let deferral = Deferral::for_plant(plant);
        let row_key_unit_only = matches!(plant, crate::engine_ready_edit::CommitPlant::RowKeyUnitOnly);
        let entries_now = |slot| held_entries_now(outlined, deferral, slot);
        let stand_ctx = StandContext::new(&list, names, g);
        // Only members whose heads or module tree moved need their full module tree read back
        // upfront. Members that stand whole (`stands`) OR stand below their heads (`stands_below`:
        // body-only edits where every moved held file is already in `outlined` with matching
        // `entries_of`) reuse their recorded reach, held file map, and listing row key in
        // `groups` (`kept_below`), so none of their untouched submodules are fetched from CAS.
        for member in (0..CrateGraph::len(&list)).filter(|at| list.member(*at) && scoped.map_or(true, |s| s.allows(*at))) {
            let own_name = blaze_drive::key::crate_scope_name(&list.key(member));
            let unit = crate::engine_body_plan::Unit { name: own_name, prefix: list.key(member).prefix(), test: is_test(own_name) };
            let place = u32::try_from(member).unwrap_or(u32::MAX);
            if view.as_deref().and_then(|view| stands(view, member, &today, moved, &unit, &stand_ctx)).is_some() {
                continue;
            }
            if !row_key_unit_only
                && view
                    .as_deref()
                    .and_then(|view| stands_below(view, member, &today, moved, &unit, &stand_ctx, &entries_now))
                    .is_some()
            {
                continue;
            }
            seeds.push(root_of(member));
            if let Some(kept) = view.as_deref().and_then(|view| view.member(place)) {
                seeds.extend(crate::engine_body_plan::member_files(kept));
            }
        }
        seeds.sort_unstable();
        seeds.dedup();
        Ok(seeds)
    }

    /// The members record this request put: the key the checkout's members root names from the
    /// next commit on (engine_check.rs pins it). `None`: no Bodies phase reached the crate list.
    pub(crate) fn members_record(&self) -> Option<Key> {
        self.members_key
    }

    /// The members the setups took from the members record, unvisited, and the members they
    /// visited, over the request's Bodies phases.
    pub(crate) fn members_stood(&self) -> (u32, u32) {
        let o = &self.owed_listing;
        (o.members_stood, o.members.saturating_sub(o.members_stood))
    }

    /// The visited members' listing rows over the request's Bodies phases: read by key, made,
    /// damaged (engine_member_rows.rs `RowCounts`).
    pub(crate) fn member_row_counts(&self) -> crate::engine_member_rows::RowCounts {
        self.owed_listing.rows
    }

    /// The last request's grains record (`record`: the key the checkout's grains root names,
    /// `None` for none) and the serial of the answer this request starts from: read grains are
    /// then taken from the record (engine_scope_reads.rs `GrainsIn`). THE OBLIGATION that comes
    /// with it: [`BodiesStage::note_entered`] is told every phase's tasks before the Bodies
    /// phase, or a fact a task of this request moved is taken stale.
    pub(crate) fn grains_from(&mut self, record: Option<Key>, last_serial: u64) {
        self.grains_last = Some((record, last_serial));
    }

    /// One phase's entered tasks: its `CrateScope` and `ImplBucket` ones are kept for read
    /// grains, and its `FileItems` ones for standing-member invalidation, sorted, in `heap`.
    pub(crate) fn note_entered(&mut self, names: impl Iterator<Item = Name>, heap: blaze_own::Alloc<'static>) {
        let grains = self.grains_entered.get_or_insert_with(|| Covariant::new(CapVec::new(), heap));
        let outlines = self.outlines_entered.get_or_insert_with(|| Covariant::new(CapVec::new(), heap));
        let grains_alloc = grains.get().1;
        let outlines_alloc = outlines.get().1;
        for name in names {
            match name.kind {
                Kind::CrateScope | Kind::ImplBucket => with alloc = grains_alloc { grains.push(name) },
                Kind::FileItems => with alloc = outlines_alloc { outlines.push(name) },
                Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group
                | Kind::Expansion | Kind::Signature | Kind::BodyCheck | Kind::Code | Kind::Test
                | Kind::MacroModule | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links
                | Kind::Native | Kind::Given | Kind::Lint => {}
            }
        }
        grains.sort_unstable();
        grains.dedup();
        outlines.sort_unstable();
        outlines.dedup();
    }

    /// Whether the last request's members record was loaded and is available to stand members from.
    pub(crate) fn has_members_record(&self) -> bool {
        self.members_last.and_then(|(record, _)| record).is_some()
    }

    /// The `FileItems` tasks entered in earlier phases of this request, sorted.
    pub(crate) fn outlines_entered(&self) -> &[Name] {
        self.outlines_entered.as_ref().map(|rows| rows.as_slice()).unwrap_or(&[])
    }

    /// Whether any `ImplBucket` task entered in earlier phases of this request.
    pub(crate) fn entered_impl_bucket(&self) -> bool {
        self.grains_entered.as_ref().map(|rows| rows.as_slice()).unwrap_or(&[]).iter().any(|name| name.kind == Kind::ImplBucket)
    }

    /// The grains record this request put: the key the checkout's grains root names from the
    /// next commit on (engine_check.rs pins it), so the next request takes its read grains
    /// from it. `None`: no Bodies phase reached the crate list.
    pub(crate) fn grains_record(&self) -> Option<Key> {
        self.grains_key
    }

    /// Each checkout file a body read as data through its `Given` cell this request (a computed
    /// include, [`data_read`]), as a script's `file:` read: the leaf rows engine_check.rs hook H2
    /// keeps beside the scripts' (`ScriptsStage::script_rows`), so the next request follows the
    /// file and plans its `Given` task.
    pub(crate) fn data_files(&self) -> impl Iterator<Item = (crate::engine_script_reads::ReadKind, &str, ContentId)> + '_ {
        self.data_files.iter().flatten().map(|&(path, answer)| (crate::engine_script_reads::ReadKind::File, path, answer))
    }

    /// Pillar #4 `ModBloom` filters accumulated from `Recorder::mod_blooms()` for every body's
    /// `InterfaceCell::ModNames` and `InterfaceCell::ModExports` reads, sorted by `(CellId, Name)`
    /// with duplicate edges unioned by bitwise OR (rule 25) so the driver can feed them directly
    /// into `Overlay::set_reader_bloom`.
    pub(crate) fn reader_blooms(&mut self) -> &[(CellId, Name, blaze_engine::ModBloom)] {
        match self.reader_blooms.as_mut() {
            Some(blooms) => {
                crate::engine_scope_reads::union_reader_blooms(blooms);
                blooms.as_slice()
            }
            None => &[],
        }
    }

    /// The keys of the member listing rows this request read or put, sorted, each once: the
    /// records the answer's root must name (store/roots.rs: a record lives while a root reaches
    /// it), or the next command makes each row again.
    pub(crate) fn member_row_keys(&mut self) -> &[Key] {
        match self.member_rows.as_mut() {
            Some(keys) => {
                keys.sort_unstable();
                keys.dedup();
                keys
            }
            None => &[],
        }
    }

    /// The paths of the first files (8 at most) whose bodies no member crate holds.
    pub(crate) fn ownerless_paths(&self, outlined: &[Outlined<'_>]) -> std::vec::Vec<std::string::String, Global> {
        let mut paths = std::vec::Vec::new_in(Global);
        for file in self.ownerless_files.iter().take(8) {
            paths.push(reported_path(outlined, *file).into_owned());
        }
        paths
    }

    /// The plan's notes into the request's lines (engine_body_plan.rs `Outside::lines`): a file
    /// no unit holds, said once, with no engine row; kept from `last` where no body of the file
    /// was entered. Its scratch is `frame`'s.
    pub(crate) fn plan_lines<'a>(&self, outlined: &[Outlined<'_>], unread: &[Name], last: Option<&crate::engine_lines::Last<'a, '_>>, lines: &mut crate::engine_lines::Lines<'a>, frame: &Frame) {
        self.outside.lines(self.ran.iter().map(|one| one.file), outlined, unread, last, lines, frame);
        // The bodies a macro wrote that no task checks: named once a request, never silent.
        // Decided by this request's phase when it read the members' records; else the last
        // request's note stands (nothing it is a function of was read again).
        let name = crate::engine_body_plan::note_name(UNCOVERED_NOTE);
        match (self.groups_found, self.uncovered_note) {
            (true, Some(words)) => lines.note(name, crate::engine_lines::Class::Unchecked, words.as_bytes()),
            (true, None) => {}
            (false, _) => {
                if let Some(block) = last.and_then(|last| last.block(name)) {
                    lines.keep(name, block);
                }
            }
        }
    }

    /// Whether every body entered was checked: none refused, none in a file no crate holds.
    pub(crate) fn whole(&self) -> bool {
        self.ownerless == 0 && self.ran.iter().all(|one| matches!(one.said(), None | Some(Said::BorrowsUnchecked(_))))
    }

    /// Merges newly completed `Ran` entries into sorted `self.ran`, replacing any prior entry with
    /// the same task `name`. Enforces strict `name` uniqueness so re-entered bodies across multiple
    /// pipelined `Bodies` waves never leave stale failed entries that poison `whole()` or make
    /// `binary_search_by_key` ambiguous.
    fn merge_ran(&mut self, incoming: &mut Vec<Ran<'f>, Global>) {
        if incoming.is_empty() {
            return;
        }
        incoming.sort_by_key(|one| one.name);
        // Keep the latest entry if `incoming` itself contains duplicate names.
        let mut deduped: Vec<Ran<'f>, Global> = Vec::with_capacity_in(incoming.len(), Global);
        for one in incoming.drain(..) {
            if let Some(last) = deduped.last_mut().filter(|last| last.name == one.name) {
                *last = one;
            } else {
                deduped.push(one);
            }
        }
        if self.ran.is_empty() {
            self.ran = deduped;
            return;
        }
        let cap = self.ran.len() + deduped.len();
        let existing = core::mem::replace(&mut self.ran, Vec::with_capacity_in(cap, Global));
        let mut old_iter = existing.into_iter().peekable();
        for new in deduped {
            while let Some(old) = old_iter.next_if(|old| old.name < new.name) {
                self.ran.push(old);
            }
            let _ = old_iter.next_if(|old| old.name == new.name);
            self.ran.push(new);
        }
        self.ran.extend(old_iter);
        debug_assert!(self.ran.windows(2).all(|w| w[0].name < w[1].name), "BodiesStage::ran must stay strictly sorted and unique by name");
    }

    /// A Bodies phase's setup, on the coordinator, once a phase: each member crate's check scope
    /// and files the entered bodies touch, their listings and item keys (`groups`), and each
    /// task decided: a body to check (in [`Prepared`]), or its row now, in `buffer` (a refusal at
    /// the plan, a body no unit holds, a file no member holds). The bodies are then checked by
    /// [`BodyRunner::run_body`], one an entry, from any worker over [`Prepared::runner`], or by the phase's
    /// runs ([`BodiesStage::run_phase`]).
    /// `view` is today's digests through the engine's read seam (`CellDigests`): the phase
    /// engine's `View`, or the `Ready` driver's host (D187); a refusal's read list is read from it.
    #[expect(clippy::too_many_arguments, reason = "a phase's edge: each argument one handle of it")]
    pub(crate) fn prepare<'s, 'a, 'r, V: ?Sized + CellDigests>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        read: &mut EngineRecords<'r>,
        handles: &Handles<'s, '_, '_, '_>,
        tasks: &[Task],
        view: &V,
        buffer: &mut Buffer<'a>,
        request_heads: Option<&'s crate::engine_seeds::RequestTable<'s>>,
        listings: &'s crate::engine_heads::Listings,
        alloc: SharedAlloc<'a>,
        frame: &'f Frame,
    ) -> Result<Prepared<'s, 'f, 'r>, CliError> {
        let cx = cx.span("engine: the bodies phase's setup");
        let heap = handles.env.heap;
        let snapshot_owner = store.snapshot()?.ok_or_else(|| CliError::Text { what: "the Bodies stage needs a committed store snapshot for lazy expansion texts (engine_bodies.rs)" })?;
        let snapshot: &StoreSnapshot = snapshot_owner.as_ref();
        // In the request's heap through its handle that crosses threads: the body workers insert
        // (a frame is one thread's, and the set's `insert` takes a `'static` allocator).
        let expansion_keys: SharedSet<Key, SharedAlloc<'static>> = SharedSet::new_in("engine bodies expansion text record keys", heap.shared());
        let stopped_out = |stage: &mut BodiesStage<'f>, reach, snapshot_owner, expansion_keys| {
            stage.reach = reach;
            let procs = handles.names.and_then(|inputs| inputs.stage().names.as_ref()).and_then(|names| names.procs());
            let names_keys = handles.names.map(|inputs| inputs.keys());
            Ok(Prepared {
                snapshot: snapshot_owner,
                expansion_keys,
                expansion_cache: stage.expansion_cache.as_ref().map(blaze_own::Share::share).unwrap_or_else(|| {
                    blaze_own::Arc::new_in(crate::front_load::SharedExpansionCache::new(heap), heap.shared())
                }),
                verified_texts: SharedVerifiedTexts::new(heap),
                dep_flights: BodyDepFlights::new(None, heap),
                dep_files: DependencyFiles::with_shared(heap, stage.pack_outlines.as_ref().map(blaze_own::Share::share)),
                pack_outlines: stage.pack_outlines.as_ref().map(blaze_own::Share::share),
                found: None,
                ones: &[],
                ones_by_name: &[],
                outlined: handles.outlined,
                root: handles.root,
                fs: &handles.env.fs,
                board: handles.board,
                clock: handles.clock,
                listings,
                seeds: request_heads,
                names_keys,
                procs,
                heap,
                keep_scratch: planted_keep_scratch(),
                has_unread_outlines: stage.unread.as_ref().map_or(false, |unread| !unread.is_empty()),
                unread_digests: stage.unread_digests.as_ref().map(blaze_own::Share::share),
                plants: planted_rows(),
            })
        };
        if handles.board.stopping().is_some() {
            let reach = self.reach.take();
            return stopped_out(self, reach, snapshot_owner, expansion_keys);
        }
        // 0. What this phase OWES: the files of the entered tasks' bodies (each task's
        // `planned.file`, the outline its `BodyCheck` part is in: `plan` above), by outline
        // index, sorted, each once. Only these files' entries are outlined and keyed by chain
        // (`groups`): `Holders::decide` asks no claim of any other file.
        let mut owed: Vec<u32, &'f Frame> = Vec::with_capacity_in(tasks.len(), frame);
        // A task whose file the request has no outline of is the setup's typed refusal (rule 3:
        // the ready setup reads back every owed file, engine_check.rs `checking`), never a body
        // dropped from what is owed.
        for (idx, task) in tasks.iter().enumerate() {
            if (idx & 255) == 0 && handles.board.stopping().is_some() {
                let reach = self.reach.take();
                return stopped_out(self, reach, snapshot_owner, expansion_keys);
            }
            owed.push(task_outline(handles.outlined, task)?);
        }
        owed.sort_unstable();
        owed.dedup();
        // 0b. WHICH ROW EACH TASK IS (D191): a body's row at one unit, named from the plan's
        // reach exactly as the plan named it (engine_body_plan.rs `task_rows`); taken out for the
        // phase and put back below. No reach: no crate list, so `groups` stops before any member
        // (a task decided over a found plan with no reach is the stop below, rule 3).
        let reach = self.reach.take();
        let rows = match reach.as_ref() {
            Some(reach) => crate::engine_body_plan::task_rows::<Production>(tasks, handles.outlined, reach, heap.alloc()).map_err(|body| EngineCheckError::Unplaced {
                body,
                what: "a body task that is no unit's row of a body of its file under the plan's reach (engine_body_plan.rs `task_rows`): the plan and the Bodies setup disagree",
            })?,
            None => with alloc = heap.alloc() { crate::guarded::Scratch::new() },
        };
        // The rows of bodies two units or more hold, kept for the request's lines: each such
        // row's block names its body and units (engine_lines.rs `VIEW`, [`BodiesStage::lines`]).
        // A row's count is its body's holders (engine_body_plan.rs `TaskRow::rows`: its file's
        // reachers less those its cfg cuts).
        if let Some(reach) = reach.as_ref() {
            // The entered rows plan time kept only because it could not decide their cfg
            // (engine_body_plan.rs `Reach::undecided`): the profile's count, never a quiet guess.
            let undecided = rows.iter().filter(|row| reach.undecided(row.rank, row.cut)).count();
            self.outside.undecided = self.outside.undecided.saturating_add(u32::try_from(undecided).unwrap_or(u32::MAX));
            let shared = self.shared_rows.get_or_insert_with(|| Covariant::new(CapVec::new(), heap.alloc()));
            let owner = shared.get().1;
            with alloc = owner { shared.extend_from_iter(rows.iter().filter(|row| row.rows >= 2).copied()); }
            shared.sort_unstable_by_key(|row| row.name);
            crate::engine_listing_record::dedup_sorted_by_key(shared, |row| row.name);
        }
        if handles.board.stopping().is_some() {
            return stopped_out(self, reach, snapshot_owner, expansion_keys);
        }
        // 1. Each member's check scope and files, and each owed body's item key, on this thread.
        let plants = planted_rows();
        // The open seam (D168 (2), rule 78): by need, or whole under the oracle's plant. The
        // setup's seam (engine_members_record.rs, rule 78): every member visited (the phase
        // path), or a member none of whose files moved taken from the members record (the ready
        // driver's, [`BodiesStage::stand_members`]).
        let standing = self.outlines_moved.is_some();
        let entered = Entered { tasks, rows: rows.as_slice(), reach: reach.as_ref() };
        let found = match standing {
            #[cfg(test)]
            true | false if plants.open_whole => self.groups::<Whole, EveryMember>(&cx, store, read, handles, view, plants, frame, snapshot, &expansion_keys, &owed, entered)?,
            false => self.groups::<ByNeed, EveryMember>(&cx, store, read, handles, view, plants, frame, snapshot, &expansion_keys, &owed, entered)?,
            true => self.groups::<ByNeed, StandingMembers>(&cx, store, read, handles, view, plants, frame, snapshot, &expansion_keys, &owed, entered)?,
        };
        let (mut found, stopped) = match found {
            Ok(found) => (Some(found), None),
            Err(why) => (None, Some(why)),
        };
        // 2. Each task: a body to check, or its result now.
        let mut ones: Vec<One<'f>, &'f Frame> = Vec::with_capacity_in(tasks.len(), frame);
        let mut planned_ran: Vec<Ran<'f>, Global> = Vec::new_in(Global);
        // Who checks each body (engine_body_plan.rs `Holders::decide`), and what that is a
        // function of; reused a task.
        // In `Global` as `Holders::decide` takes them (engine_body_plan.rs, moved here unchanged).
        let mut passed = std::vec::Vec::new();
        let mut met = std::vec::Vec::new();
        // Each file's bodies' labels, made once a file the first time a body of it is refused
        // with none ([`planned_label`]); at most one entry an outlined file.
        let mut labels: Labels<'f> = blaze_own::BTreeMap::new_in(frame);
        let unit_cells = found.as_ref().map(|f| f.holders.unit_cells(&f.grains, heap.alloc()));
        // Each reach rank's unit among the found units (by its `CrateScope` name), once a phase.
        let mut by_rank: Scratch<'static, Option<u32>> = with alloc = heap.alloc() { Scratch::new() };
        let mut outside_seen = blaze_hash::HashSet::new_in(heap.alloc());
        if let (Some(found), Some(reach)) = (found.as_ref(), reach.as_ref()) {
            with alloc = heap.alloc() { by_rank.extend_from_iter((0..reach.len()).map(|rank| reach.unit(rank).and_then(|one| found.holders.unit_named(one.unit)))); }
        }
        if handles.board.stopping().is_some() {
            return stopped_out(self, reach, snapshot_owner, expansion_keys);
        }
        for (idx, task) in tasks.iter().enumerate() {
            if (idx & 255) == 0 && handles.board.stopping().is_some() {
                return stopped_out(self, reach, snapshot_owner, expansion_keys);
            }
            let name = task.planned.name;
            let file = task.planned.file;
            // Each refusal with the cells it is a function of (plan row A8): its failed row
            // stands on them until one moves. A stop of the whole stage reads what `groups` says
            // it is a function of, including the absent graph. A pack that could not be opened
            // is a machine failure and remains owed.
            let none: &[CellId] = &[];
            let (refused, cells, label): (&'static str, &[CellId], &'f str) = match (stopped, found.as_ref()) {
                (Some((why, reads)), _) => (why, reads, ""),
                (None, None) => ("the stage's crates were not read (engine_bodies.rs `groups`)", none, ""),
                (None, Some(found)) => {
                    // THE ROW (D191): which body and which unit this task is; decided from that
                    // unit's claims alone, checked in that unit's world (its find's group).
                    let Some(reach) = reach.as_ref() else {
                        return Err(EngineCheckError::Unplaced { body: name, what: "the Bodies stage was handed no reach though it found the crate list (engine_bodies.rs `BodiesStage::plan_reach` is called before the plan: engine_check.rs `checking`)" }.into());
                    };
                    let Some(row) = crate::engine_body_plan::row_named(&rows, name).copied() else {
                        return Err(EngineCheckError::Unplaced { body: name, what: "a body task no row of the plan's reach names (engine_body_plan.rs `task_rows`)" }.into());
                    };
                    passed.clear();
                    met.clear();
                    let decided = match (row.rank, by_rank.get(bstd::int::idx(row.rank)).copied().flatten()) {
                        (NO_UNIT, _) => Decision::Unreached,
                        (_, Some(unit)) => found.holders.decide(row.base, task.planned.file, unit, &mut passed, &mut met),
                        // A unit the reach ranks and the setup did not find: named, read nothing
                        // (owed: entered again), never another unit's row (rule 3).
                        (_, None) => Decision::Refused { why: NO_CLAIM, took: None },
                    };
                    let label_of = |took: Option<u32>| took.and_then(|at| found.took.get(bstd::int::idx(at))).map_or("", |one| one.label);
                    let cells = unit_cells.as_deref().ok_or(EngineCheckError::Unplaced { body: name, what: "the body plan has no unit cells" })?;
                    let ordered = || crate::engine_body_plan::Holders::cells(cells, decided, &passed, &met, frame);
                    match decided {
                        Decision::Taken { took, .. } => {
                            // A row at a view: checked in its own unit's world (the find `took`
                            // is that unit's: `decide` reads its claims alone), so its item keys
                            // carry that unit's prefix, as run and test ask (run_ids.rs
                            // `views_of`). Counted by its verdict in the plan's line.
                            match found.took.get(bstd::int::idx(took)).map(|one| (one, one.item)) {
                                Some((one, Ok((group, items)))) => {
                                    let owner = usize::try_from(group).ok().and_then(|at| found.groups.get(at)).and_then(|entry| entry.crates.own())
                                        .ok_or(EngineCheckError::Unplaced { body: name, what: "its member group has no checking crate" })?;
                                    let edition = owner.records.edition;
                                    let held = ordered();
                                    ones.push(One { task: *task, items, group, edition, file: task_outline(handles.outlined, task)?, label: one.label, place: one.place, held, part: None, costs: one.costs, asked: one.asked });
                                    continue;
                                }
                                // A taken body is one its records hold (`BodyIs::Held` is an
                                // `Ok` item): named if ever not, never skipped (rule 3).
                                Some((one, Err(why))) => (why, ordered(), one.label),
                                None => ("its checking unit's find is gone (engine_body_plan.rs `decide`)", ordered(), ""),
                            }
                        }
                        // Found by its unit's records, refused by them: their cells.
                        Decision::Refused { why, took } => (why, ordered(), label_of(took)),
                        // Its unit does not hold it: not that unit's body, never a refusal. Done
                        // with no finding on the cell that says so (the unit's items cell), so the
                        // unit coming to hold it enters the row again. The plan's note counts the
                        // body only when no reaching unit holds it ([`Holders::outside`]).
                        Decision::Absent { .. } | Decision::NotHeld => {
                            let label = if let Decision::Absent { took } = decided { label_of(took) } else { "" };
                            let cells = ordered();
                            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(cells.len(), alloc);
                            for id in cells.iter() {
                                reads.push((*id, view.cell(id)));
                            }
                            // No finding: the file's note is the plan's, in the lines record
                            // (engine_body_plan.rs `Outside::lines`), so the row keeps the certificate.
                            buffer.done.push(Outcome::made(task, crate::engine_body_plan::outside_out(name), SVec::new_in(alloc), reads, 0, false));
                            if row.rows <= 1 || outside_seen.insert((row.base, file)) {
                                if let Some(is) = found.holders.outside(row.base, file, reach.ranks(file).len()) {
                                    self.outside.push(row.base, file, is);
                                }
                            }
                            self.clean += 1;
                            planned_ran.push(Ran::without_check(name, label, file));
                            continue;
                        }
                        // No member crate's records hold the body's file: checked by no crate. It
                        // reads every member's names cell, so a member's task that comes moves it.
                        Decision::Unreached if found.members.is_empty() => ("no member crate's records could be read, so no crate holds this body's file", &found.member_cells[..], ""),
                        Decision::Unreached => {
                            self.ownerless += 1;
                            self.ownerless_files.insert(file);
                            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::new_in(alloc);
                            for member in found.members.iter() {
                                let id = CellId { of: *member, cell: WHOLE };
                                reads.push((id, view.cell(&id)));
                            }
                            let out = ContentId::of(OWNERLESS_DOMAIN, &name.subject.0);
                            buffer.done.push(Outcome::made(task, out, SVec::new_in(alloc), reads, 0, false));
                            self.clean += 1;
                            planned_ran.push(Ran::without_check(name, "", file));
                            continue;
                        }
                    }
                }
            };
            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(cells.len(), alloc);
            for id in cells.iter() {
                reads.push((*id, view.cell(id)));
            }
            let (done, stands) = Outcome::failed(task, reads, alloc);
            buffer.push(done, stands);
            // A body refused before any records named it is printed by the label a checked body
            // prints (its outline item's name, `groups`), never an empty name (rule 19). A row at
            // a view (D191) is labelled by its BASE name, the one its file's outline gives the
            // body: its note then says what its base row's says, and the printer folds the two
            // (engine_lines.rs `ViewFold`), so a grouped line names and counts the body once.
            let label = match label.is_empty() {
                true => {
                    let base = crate::engine_body_plan::row_named(&rows, name).map_or(name, |row| row.base);
                    planned_label(&mut labels, &cx, handles.root, handles.outlined, task_outline(handles.outlined, task)?, base, frame)
                }
                false => label,
            };
            let note = frame.alloc(BodyNote { said: Said::RefusedAtPlan(refused), head_failed: None });
            planned_ran.push(Ran { note: Some(note), ..Ran::without_check(name, label, file) });
        }
        self.merge_ran(&mut planned_ran);
        self.outside.finish();
        // The reach is the request's: every later Bodies phase names its rows from it too.
        self.reach = reach;
        // 3. Your code first is the next piece (end-state.md D157); today: by member, file, name.
        ones.sort_unstable_by_key(|one| (one.group, one.file, one.task.planned.name));
        let ones: &'f [One<'f>] = ones.into_bump_slice();
        let mut ones_by_name: Vec<(Name, usize), &'f Frame> = Vec::with_capacity_in(ones.len(), frame);
        ones_by_name.extend(ones.iter().enumerate().map(|(at, one)| (one.task.planned.name, at)));
        ones_by_name.sort_unstable_by_key(|&(name, _)| name);
        let ones_by_name: &'f [(Name, usize)] = ones_by_name.into_bump_slice();
        if let Some(found) = found.as_mut() {
            for one in ones {
                if let Some(group) = usize::try_from(one.group).ok().and_then(|idx| found.groups.get_mut(idx)) {
                    group.bodies = group.bodies.saturating_add(u32::try_from(one.items.len()).unwrap_or(u32::MAX));
                }
            }
        }
        // The memory status's slots sized once for every body to check: a slice has its
        // entry's path and label, so the entries cover the slices `run_phase` cuts.
        handles.board.bodies_mem.prepare(ones, handles.outlined, heap.shared())?;
        let procs = handles.names.and_then(|inputs| inputs.stage().names.as_ref()).and_then(|names| names.procs());
        let names_keys = handles.names.map(|inputs| inputs.keys());
        let dep_flights = BodyDepFlights::new(found.as_ref().and_then(|f| f.groups.first()).map(|g| &g.list), heap);
        Ok(Prepared {
            snapshot: snapshot_owner,
            expansion_keys,
            expansion_cache: self.expansion_cache.as_ref().map(blaze_own::Share::share).unwrap_or_else(|| {
                blaze_own::Arc::new_in(crate::front_load::SharedExpansionCache::new(heap), heap.shared())
            }),
            verified_texts: SharedVerifiedTexts::new(heap),
            dep_flights,
            dep_files: DependencyFiles::with_shared(heap, self.pack_outlines.as_ref().map(blaze_own::Share::share)),
            pack_outlines: self.pack_outlines.as_ref().map(blaze_own::Share::share),
            found,
            ones,
            ones_by_name,
            outlined: handles.outlined,
            root: handles.root,
            fs: &handles.env.fs,
            board: handles.board,
            clock: handles.clock,
            listings,
            seeds: request_heads,
            names_keys,
            procs,
            heap,
            keep_scratch: planted_keep_scratch(),
            has_unread_outlines: self.unread.as_ref().map_or(false, |unread| !unread.is_empty()),
            unread_digests: self.unread_digests.as_ref().map(blaze_own::Share::share),
            plants,
        })
    }

    /// One Bodies phase: every task entered once, its result in `buffer`.
    #[expect(clippy::too_many_arguments, reason = "a phase's edge: each argument one handle of it")]
    pub(crate) fn run_phase<'a, 'r, 'p>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        read: &mut EngineRecords<'r>,
        handles: &Handles<'_, '_, '_, '_>,
        tasks: &[Task],
        view: View<'_, 'a>,
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>,
        frame: &'f Frame,
        request_heads: Option<&crate::engine_seeds::RequestTable<'_>>,
        listings: &crate::engine_heads::Listings,
        paged_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource>,
        roots: Option<&[Name]>,
        checked_edges: Option<&CheckedEdges>,
        admitting: bool,
        at_phase: SharedAlloc<'p>,
    ) -> Result<MadeFacts<'p>, CliError> {
        let cx = cx.span("engine: one bodies phase");
        let began = handles.clock.now();
        let heap = handles.env.heap;
        // 0 to 2: the phase's setup, its plan-time rows in `buffer` ([`BodiesStage::prepare`]).
        let prepared = self.prepare(&cx, store, read, handles, tasks, &view, buffer, request_heads, listings, alloc, frame)?;
        if handles.board.stopping().is_some() {
            return Ok(MadeFacts { bytes: SVec::new_in(at_phase), index: SVec::new_in(at_phase) });
        }
        // 3. The bodies to run, by member, file, name ([`Prepared::ones`]).
        let mut ones: Vec<One<'f>, Global> = Vec::with_capacity_in(prepared.ones.len(), Global);
        // D167 (a): an entry of more than one body predicted past `SLICE_BYTES` (one macro
        // call's expansion) is cut into slices each predicted at most `SLICE_BYTES` (a body past
        // it alone is a slice alone), each its own run ([`Part`]); the entry itself is kept whole
        // in `wholes` for the join, its slices in `parts`, `slice_of` naming each whole's slices.
        // Phase arena: dropped with the phase.
        let mut wholes: SVec<'p, One<'f>> = SVec::new_in(at_phase);
        let mut parts: SVec<'p, One<'f>> = SVec::new_in(at_phase);
        let mut slice_of: SVec<'p, (usize, usize)> = SVec::new_in(at_phase);
        for one in prepared.ones {
            let oversized = |_| EngineCheckError::Sliced { body: one.task.planned.name, what: "the item count exceeds u32" };
            let whole = u32::try_from(one.items.len()).map_err(oversized)?;
            if one.items.len() <= 1 || predicted(one.costs, 0, one.items.len()) <= SLICE_BYTES {
                ones.push(*one);
                continue;
            }
            let first = parts.len();
            let mut from = 0usize;
            while from < one.items.len() {
                let mut to = from + 1;
                let mut cost = predicted(one.costs, from, to);
                while to < one.items.len() && cost + predicted(one.costs, to, to + 1) <= SLICE_BYTES {
                    cost += predicted(one.costs, to, to + 1);
                    to += 1;
                }
                let written = one.place.written;
                let written = &written[from.min(written.len())..to.min(written.len())];
                let costs = &one.costs[from.min(one.costs.len())..to.min(one.costs.len())];
                let asked = &one.asked[from.min(one.asked.len())..to.min(one.asked.len())];
                parts.push(One { items: &one.items[from..to], place: Place { written, ..one.place }, part: Some(Part { from: u32::try_from(from).map_err(oversized)?, whole }), costs, asked, ..*one });
                from = to;
            }
            slice_of.push((first, parts.len()));
            wholes.push(*one);
        }
        // Prepared entries already have stable member/file/name order. Keep demand classes
        // separate in tiny batches and preserve original slots for the final merge.
        // Build dynamic LPT work-stealing items: macro-expansion slices first (each alone for
        // `join_slices`), then individual items for every body >= `SINGLE_BODY_BYTES`, and tiny
        // same-group batches (<= `TINY_BATCH_MAX` bodies and <= `TINY_BATCH_BYTES`) for trivial
        // getters (or 1-body items on small incremental edits so every dirty body fans out).
        let mut runs: SVec<'p, &[One<'f>]> = SVec::new_in(at_phase);
        for part in parts.iter() {
            runs.push(core::slice::from_ref(part));
        }
        let workers = usize::try_from(handles.workers.get()).unwrap_or(1).max(1);
        let tiny_batch_max = if roots.is_some() || ones.len() <= workers.saturating_mul(4) { 1 } else { TINY_BATCH_MAX };
        let mut from = 0usize;
        while from < ones.len() {
            let len = batch_len(
                ones[from..].iter().map(|one| {
                    (one.group, handles.is_reachable(one.task.planned.name), predicted(one.costs, 0, one.items.len()))
                }),
                tiny_batch_max,
            );
            let batch = ones.get(from..).and_then(|tail| tail.get(..len)).filter(|batch| !batch.is_empty())
                .ok_or(CliError::Text { what: "invalid body batch length" })?;
            runs.push(batch);
            from += len;
        }
        self.runs = u32::try_from(runs.len()).unwrap_or(u32::MAX);
        let Some(found) = prepared.found.as_ref() else {
            // Nothing to run: every task's result is in `buffer` above.
            self.ran.sort_unstable_by_key(|one| one.name);
            return Ok(MadeFacts { bytes: SVec::new_in(at_phase), index: SVec::new_in(at_phase) });
        };
        // The same each phase (found from the same records): kept, not summed (deferred on partial pipelined waves).
        if !self.pipelined_partial {
            self.uncovered = found.uncovered;
        }
        // Each item's results in the phase's arena: its `Done`s (in `alloc` for engine merge),
        // its bodies' rows and their findings ([`RunOut`]) in `at_phase`, dropped with the phase.
        let mut buffers: SVec<'p, (Buffer<'a>, SVec<'p, Ran<'f>>, RunOut<'p>)> = SVec::with_capacity_in(runs.len(), at_phase);
        // Each item's thread span (start, end), for the stage's floor (engine_times.rs
        // `Times::job`): what bounds the stage is how many ran at once, measured, not the workers.
        let mut spans: SVec<'p, (u64, u64)> = SVec::with_capacity_in(runs.len(), at_phase);
        // The phase's scope records opened by need, one for all its workers (each crate opened
        // once whichever worker asks it first); its counts read after the workers end.
        let by_need = prepared.scope_records();
        #[cfg(test)]
        let plant_no_inline = PLANT_CHECK_ONLY_GUARD.get();
        #[cfg(not(test))]
        let plant_no_inline = false;
        let run_inline = !plant_no_inline && should_run_inline(runs.len());
        if !run_inline {
            prepared.pre_open_lang(&cx, &by_need, handles.workers)?;
        }
        let mut stage_reads = match paged_shelf {
            Some(source) => self.reads_paged(source),
            None => self.reads_view(),
        };
        if admitting {
            stage_reads.discoveries = checked_edges;
        }
        let runner = prepared.runner_of(found, stage_reads, &by_need);
        let shared = runner.over(&view);
        if run_inline {
            // Exactly one run. Use the Ready driver's fixed-slice path without waking a pool.
            let run = *runs.first().ok_or(CliError::Text { what: "inline body run missing" })?;
            let mut out = Buffer::new_in(alloc);
            let mut ran = SVec::new_in(at_phase);
            let mut run_out = RunOut::new(at_phase);
            let mut tally = crate::engine_seeds::SeedTally::default();
            if shared.board.stopping().is_some() {
                shared.board.refused(Stage::Bodies, u64::try_from(run.len()).unwrap_or(u64::MAX));
            } else {
                let start = crate::engine_times::ns(prepared.clock.now().since_start());
                run_bodies(&cx, &shared, run, prepared.clock, WorkerFrameCaps::for_workers(1), &mut out, &mut ran, &mut run_out, &mut tally, alloc, at_phase);
                spans.push((start, crate::engine_times::ns(prepared.clock.now().since_start())));
            }
            drop(runner);
            if handles.board.stopping().is_some() {
                self.wall_ns = self.wall_ns.saturating_add(ns_between(began, handles.clock.now()));
                return Ok(MadeFacts { bytes: SVec::new_in(at_phase), index: SVec::new_in(at_phase) });
            }
            buffers.push((out, ran, run_out));
            self.seeds.add(&tally);
        } else if !runs.is_empty() {
            let mut keyed = Vec::with_capacity_in(runs.len(), heap.alloc());
            for (at, &run) in runs.iter().enumerate() {
                let first = run.first().ok_or(CliError::Text { what: "empty body run" })?;
                keyed.push(RunPriority {
                    group: first.group,
                    cost: run.iter().map(|one| predicted(one.costs, 0, one.items.len())).sum(),
                    key: first.items.first().copied(),
                    at,
                    reachable: handles.is_reachable(first.task.planned.name),
                });
            }
            let mut queues = RunQueues::new(&mut keyed, heap.alloc(), at_phase)?;
            if let Some(roots) = roots {
                queues.start_demand(&runs, roots, checked_edges, heap.shared())?;
            }
            drop(keyed);
            let worker_count = workers.min(runs.len());
            let mut worker_outs: SVec<'p, CachePadded<WorkerOut<'a, 'p, 'f>>> = SVec::with_capacity_in(worker_count, at_phase);
            for _ in 0..worker_count {
                worker_outs.push(CachePadded::new(WorkerOut::new(at_phase)));
            }
            {
                let runs_slice = runs.as_slice();
                let queues = &queues;
                let clock = prepared.clock;
                let scope = cx.scope();
                scope.narrow_workers(handles.workers, Class::Foreground);
                let mut running = Vec::with_capacity_in(worker_count, heap.alloc());
                let checkout = crate::source_tree::CheckoutBinding::capture();
                for worker_out in worker_outs.iter_mut() {
                    let shared = &shared;
                    let worker_checkout = checkout.clone();
                    running.push(scope.may_overlap("engine bodies worker", BODIES_FRAME, move |cx: &Cx| {
                        let _checkout = worker_checkout.enter();
                        run_worker_stealing(cx, shared, runs_slice, queues, clock, worker_out, alloc, at_phase);
                        Ok::<(), Infallible>(())
                    }));
                }
                let mut failed = None;
                for handle in running.into_iter() {
                    if let Err(error) = handle.join(&cx) {
                        failed.get_or_insert(error);
                    }
                }
                scope.join(&cx).map_err(CliError::Pool)?;
                if let Some(error) = failed {
                    return Err(CliError::Pool(error));
                }
            }
            drop(runner);
            // Stopped while the phase ran: account for any unpulled items
            // and return without merging to stay well within `STOP_BOUND` (rule 18).
            if handles.board.stopping().is_some() {
                let mut unpulled = 0u64;
                if let Some(demand) = &queues.demand {
                    unpulled = (runs.len() - demand.lock().next).widen_to::<u64>();
                } else {
                    let taken = queues.cursor.load(Ordering::Acquire).min(queues.priority.len());
                    for &(_, at) in &queues.priority[taken..] {
                        let run = runs.get(at).ok_or(CliError::Text { what: "missing unclaimed body run" })?;
                        unpulled = unpulled.saturating_add(run.len().widen_to::<u64>());
                    }
                }
                if unpulled > 0 {
                    handles.board.refused(Stage::Bodies, unpulled);
                }
                self.wall_ns = self.wall_ns.saturating_add(handles.clock.now().since(began).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)));
                return Ok(MadeFacts { bytes: SVec::new_in(at_phase), index: SVec::new_in(at_phase) });
            }
            let mut all_items: SVec<'p, ItemDone<'a, 'p, 'f>> = SVec::with_capacity_in(runs.len(), at_phase);
            for worker_out in worker_outs.into_iter() {
                let worker = worker_out.into_inner();
                self.seeds.add(&worker.tally);
                self.setup.add(worker.setup);
                self.frames.fold(worker.frames);
                all_items.extend(worker.items.into_iter());
            }
            // Rule 25: reassemble work items in exact original `0..runs.len()` order before merging.
            all_items.sort_unstable_by_key(|item| item.at);
            if all_items.len() != runs.len() || all_items.iter().enumerate().any(|(slot, item)| item.at != slot) {
                return Err(CliError::Text { what: "the Bodies stage's work-stealing workers did not return every scheduled item (engine_bodies.rs `run_phase`)" });
            }
            for item in all_items.into_iter() {
                buffers.push((item.out, item.ran, item.run_out));
                spans.push(item.span);
            }
        } else {
            drop(runner);
        }
        self.expansion_demands = prepared.snapshot.expansion_demands();
        self.expansion_keys = prepared.expansion_keys.len().widen_to::<u64>();
        self.add_by_need(by_need.counts());
        // Predicted against measured, a run at a time: what states the slice cap in ms
        // (`SLICE_BYTES` times the ms a byte) and how far a run strays from it.
        for (run, &(start, end)) in runs.iter().zip(spans.iter()) {
            times.job(crate::engine_times::Step::BodiesRun, start, end);
            let cost: u64 = run.iter().map(|one| predicted(one.costs, 0, one.items.len())).sum();
            self.cost_fit.add(cost, end.saturating_sub(start));
        }
        // D167 (a): each sliced entry's slices joined into its one result ([`join_slices`]), in
        // place of the slices' runs: from here `buffers` and `runs` are the entries' runs, the
        // joined ones first. Each slice's time is its own task's in the profile, named by its
        // first body ([`BodiesStage::task_label`]); a joined row's time is not pushed again.
        let joined_runs = wholes.len();
        let mut slices_done = buffers.into_iter();
        let mut buffers: SVec<'p, (Buffer<'a>, SVec<'p, Ran<'f>>, RunOut<'p>)> = SVec::with_capacity_in(runs.len() - parts.len() + wholes.len(), at_phase);
        let mut group: SVec<'p, (Buffer<'a>, SVec<'p, Ran<'f>>, RunOut<'p>)> = SVec::new_in(at_phase);
        for (whole, &(first, end)) in wholes.iter().zip(slice_of.iter()) {
            group.clear();
            group.extend(slices_done.by_ref().take(end - first));
            let invalid = || EngineCheckError::Sliced { body: whole.task.planned.name, what: "invalid body slice bounds" };
            for (part, (_, ran, _)) in parts.get(first..end).ok_or_else(invalid)?.iter().zip(group.iter()) {
                let name = Name::new(Kind::BodyCheck, part.items.first().ok_or_else(invalid)?.0);
                for one in ran.iter() {
                    times.push(name, one.ns);
                }
                let bounds = part.part.ok_or_else(invalid)?;
                let len = u32::try_from(part.items.len()).map_err(|_| invalid())?;
                let to = bounds.from.checked_add(len).filter(|&to| to <= bounds.whole).ok_or_else(invalid)?;
                let label = SliceLabel { entry: whole.label, from: bounds.from, to, whole: bounds.whole };
                self.slices.get_or_insert_with(|| blaze_own::BTreeMap::new_in(frame)).entry(name).or_insert(label);
            }
            let owner = usize::try_from(whole.group).ok().and_then(|at| found.groups.get(at))
                .ok_or(EngineCheckError::Sliced { body: whole.task.planned.name, what: "the entry has no check group" })?;
            let widening = (!prepared.plants.fine_buckets).then(|| SliceWidening {
                own_tables: owner.crates.own().map(|c| blaze_ladder::front2::buckets::impl_tables_name(c.records.key)),
                view: &view,
            });
            buffers.push(join_slices(whole, &mut group, widening, heap.alloc(), alloc, at_phase)?);
        }
        buffers.extend(slices_done);
        let mut entry_runs: SVec<'p, &[One<'f>]> = SVec::with_capacity_in(buffers.len(), at_phase);
        entry_runs.extend(wholes.iter().map(core::slice::from_ref));
        entry_runs.extend(runs[parts.len()..].iter().copied());
        self.persist_stretch_fronts(&cx, store, &found.groups, heap)?;
        prepared.dep_files.persist(&cx, store, &mut self.member_rows, heap)?;
        let made = self.join_runs(&cx, store, buffer, times, &entry_runs, buffers, joined_runs, heap, frame, at_phase)?;
        self.wall_ns = self.wall_ns.saturating_add(handles.clock.now().since(began).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)));
        Ok(made)
    }

    /// Persists any newly built `BSF1` [`blaze_ladder::front2::tables::task::StretchFront`]
    /// records from `groups` into `store`, pins every read or put `BSF1` key under
    /// `self.member_rows` so GC keeps it alive across requests, and surfaces any corrupt `BSF1`
    /// or snapshot-read error (rule 3).
    fn persist_stretch_fronts<'r>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        groups: &[Group<'f, '_>],
        heap: &'static blaze_own::Heap,
    ) -> Result<(), CliError> {
        let g = heap.alloc();
        for group in groups.iter() {
            let Some(state) = group.front.get() else { continue };
            match state {
                GroupFrontState::Ready { key, put, .. } => {
                    if let Some((put_key, bytes)) = put.as_ref() {
                        store.put(cx, *put_key, bytes.as_slice())?;
                    }
                    if let Some(kept_key) = *key {
                        self.member_rows.get_or_insert_with(|| Vec::new_in(g)).push(kept_key);
                    }
                }
                GroupFrontState::Error(what) => {
                    return Err(CliError::Text { what: *what });
                }
                GroupFrontState::None => {}
            }
        }
        Ok(())
    }

    /// THE BODIES' JOIN, one function both drivers call (rule 30): each run's results merged
    /// into the stage and the phase's `buffer`, `buffers[i]` the results of the bodies of
    /// `runs[i]` (the `One`s whose covered keys its run facts name). Its rows' `Done`s, made
    /// records and owed names appended to `buffer`; each finding into the request's list, each
    /// note made the body's, each clean body's typed record put, each body's run facts made
    /// (engine_body_facts.rs) and handed back; the rows kept in the stage, sorted by name. A run
    /// at `joined_runs` or after has its bodies' times pushed here (one before was a sliced
    /// entry's join, whose slices pushed theirs). The phase path calls it after its runs
    /// ([`BodiesStage::run_phase`]); the `Ready` driver after its drive over the runs its
    /// `BodyCheck` kind sank ([`Prepared::join_ready`]).
    #[expect(clippy::too_many_arguments, reason = "the join's edge: each argument one handle of it")]
    fn join_runs<'a, 'b, 'r, 'p>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        runs: &[&[One<'f>]],
        buffers: SVec<'b, (Buffer<'a>, SVec<'b, Ran<'f>>, RunOut<'b>)>,
        joined_runs: usize,
        heap: &'static blaze_own::Heap,
        frame: &'f Frame,
        at_phase: SharedAlloc<'p>,
    ) -> Result<MadeFacts<'p>, CliError> {
        let findings = self.findings.get_or_insert_with(|| Vec::new_in(frame));
        let mut total = findings.len();
        for (_, ran, run) in &buffers {
            run.check_records(heap.alloc())?;
            // The exclusive end of every row's range must fit in u32. Name the first
            // unrepresentable finding's body before reserving or merging any of the runs.
            let remaining = bstd::int::idx(u32::MAX).checked_sub(total).ok_or(CliError::Text { what: "body findings exceed u32" })?;
            if let Some(&(row, ..)) = run.found.get(remaining) {
                return Err(EngineCheckError::Unplaced {
                    body: ran.get(row).ok_or(CliError::Text { what: "body finding references a missing result" })?.name,
                    what: "the Bodies stage exceeds its limit of 4294967295 retained findings",
                }.into());
            }
            total += run.found.len();
        }
        findings.try_reserve_exact(total - findings.len()).map_err(|_| EngineCheckError::Grow { what: "the Bodies stage's findings", had: findings.len() })?;
        let mut made = MadeFacts { bytes: SVec::new_in(at_phase), index: SVec::new_in(at_phase) };
        let mut covers: SVec<'p, [u8; 16]> = SVec::new_in(at_phase);
        // A run's typed and BSD1 records' keys by check, sorted: what each body's run facts name.
        let mut typed_keys: SVec<'p, (Name, Key)> = SVec::new_in(at_phase);
        let mut semantic_deps_keys: SVec<'p, (Name, Key)> = SVec::new_in(at_phase);
        // Collect all pre-CRC'd typed and BSD1 records across all runs into ONE flat
        // batch so CAS segment probing and commits execute in parallel via `CxPar` instead of
        // serial per-body `store.put` calls on the coordinator thread.
        let total_puts: usize = buffers
            .iter()
            .map(|(_, _, run_out)| {
                run_out
                    .typed
                    .len()
                    .saturating_add(run_out.semantic_deps.len())
            })
            .sum();
        if total_puts > 0 {
            let drive_tag = blaze_keyed::kind::ReservedTag::Drive.tag();
            let mut put_batch: SVec<'_, (Key, blaze_keyed::kind::Tag, &[u8], u32)> =
                SVec::with_capacity_in(total_puts, at_phase);
            for (_, _, run_out) in buffers.iter() {
                for one in run_out.typed.iter() {
                    put_batch.push((one.key, drive_tag, one.bytes.as_slice(), one.crc));
                }
                for one in run_out.semantic_deps.iter() {
                    put_batch.push((one.key, drive_tag, one.bytes.as_slice(), one.crc));
                }
            }
            store.put_local_batch_with_crc(cx, put_batch.as_slice())?;
        }
        let mut incoming_ran: Vec<Ran<'f>, Global> = Vec::new_in(Global);
        for (run_at, (mut out, mut ran, run_out)) in buffers.into_iter().enumerate() {
            buffer.done.append(&mut out.done);
            buffer.made.append(&mut out.made);
            buffer.owed.append(&mut out.owed);
            if run_at >= joined_runs {
                for one in ran.iter() {
                    times.push(one.name, one.ns);
                }
            }
            for (row, said, head_failed) in run_out.notes {
                let said = said.map_task(|error| {
                    let text = blaze_own::text::format(frame, core::format_args!("{error}"));
                    &*text.into_bump_str()
                });
                ran.get_mut(row).ok_or(CliError::Text { what: "body note references a missing result" })?.note = Some(frame.alloc(BodyNote { said, head_failed }));
            }
            self.clean += run_out.clean;
            if !run_out.data_files.is_empty() {
                let kept = self.data_files.get_or_insert_with(|| Vec::new_in(frame));
                kept.extend(run_out.data_files.iter().map(|(path, answer)| (crate::work::held_str(path.as_str(), frame), *answer)));
            }
            // Each clean body's typed record, put under the key of its bytes (rule 21: a clean
            // body's verdict digest does not move with every column the record holds, so a key
            // of (check, out) met other bytes on the second command; engine_body_record.rs, THE
            // KEY), and its key kept by check for the body's run facts below, which name it.
            // `blaze run` builds from it.
            self.untyped_clean = self.untyped_clean.saturating_add(run_out.untyped_clean);
            self.d189_held_bodies = self.d189_held_bodies.saturating_add(run_out.d189_held_bodies);
            self.setup.add(run_out.setup);
            self.cost.add(&run_out.cost);
            if !run_out.mod_blooms.is_empty() {
                let blooms = self.reader_blooms.get_or_insert_with(|| std::vec::Vec::new_in(heap.alloc()));
                blooms.extend_from_slice(&run_out.mod_blooms);
            }
            let preencoded = run_out.facts_index.len() == ran.len();
            typed_keys.clear();
            self.typed_puts = self.typed_puts.saturating_add(run_out.typed.len());
            for one in run_out.typed.iter() {
                self.typed_bytes = self.typed_bytes.saturating_add(one.bytes.len().widen_to::<u64>());
                if !preencoded {
                    typed_keys.push((one.check, one.key));
                }
            }
            if !preencoded {
                semantic_deps_keys.clear();
                semantic_deps_keys.extend(run_out.semantic_deps.iter().map(|one| (one.check, one.key)));
                typed_keys.sort_unstable_by_key(|one| one.0);
                semantic_deps_keys.sort_unstable_by_key(|one| one.0);
            }
            self.items += run_out.items;
            self.item_tasks += run_out.item_tasks;
            // One copy of the run's messages. Each row addresses its contiguous findings in
            // the request's list, including after the rows are sorted by name.
            self.scratch_most = self.scratch_most.max(run_out.scratch_most);
            self.frames.fold(run_out.frames);
            let messages: &'f [u8] = frame.alloc_slice_copy(&run_out.messages);
            let mut from = 0usize;
            for &(body, rule, at, end) in &run_out.found {
                let row = ran.get_mut(body).ok_or(CliError::Text { what: "body finding references a missing result" })?;
                let name = row.name;
                let range = &mut row.found;
                if range.len == 0 {
                    range.start = u32::try_from(findings.len()).map_err(|_| EngineCheckError::Unplaced { body: name, what: "finding index exceeds u32" })?;
                }
                range.len = range.len.checked_add(1).ok_or(EngineCheckError::Unplaced { body: name, what: "finding count exceeds u32" })?;
                let message = messages.get(from..end).ok_or(EngineCheckError::Unplaced { body: name, what: "invalid finding message range" })?;
                findings.push(BodyFinding { rule, at, message });
                from = end;
            }
            if preencoded {
                let base = made.bytes.len();
                made.bytes.extend_from_slice(&run_out.facts_bytes);
                made.index.reserve(run_out.facts_index.len());
                for &(at, from, to) in run_out.facts_index.iter() {
                    let one = ran.get(at).ok_or(CliError::Text { what: "body facts reference a missing result" })?;
                    if from > to || to > run_out.facts_bytes.len() {
                        return Err(EngineCheckError::BodyEncoding { body: one.name, what: "invalid encoded fact bounds" }.into());
                    }
                    // Both positions lie in the bytes appended above.
                    made.index.push((one.name, base + from, base + to));
                }
            } else {
                // Fallback path for sliced entries (`join_slices`) and runs with refused rows:
                // reuse any pre-encoded row verbatim, and encode any remaining row here.
                for (at, one) in ran.iter().enumerate() {
                    if let Ok(idx) = run_out.facts_index.binary_search_by_key(&at, |entry| entry.0) {
                        let (_, start, end) = run_out.facts_index[idx];
                        let slice = run_out.facts_bytes.get(start..end)
                            .ok_or(EngineCheckError::BodyEncoding { body: one.name, what: "invalid encoded fact bounds" })?;
                        let from = made.bytes.len();
                        made.bytes.extend_from_slice(slice);
                        made.index.push((one.name, from, made.bytes.len()));
                        continue;
                    }
                    // Its bodies as a program calls them ([`asked_keys`]: a method by its member
                    // key), not each library key's first 16 bytes. Each run appends `Ran` rows in
                    // exact `runs[run_at]` index order (0..len), so `runs[run_at][at]` is O(1).
                    let run_tasks = runs.get(run_at).copied().unwrap_or(&[]);
                    let matched = run_tasks.get(at).filter(|task| task.task.planned.name == one.name);
                    debug_assert!(
                        matched.is_some() || run_tasks.iter().all(|task| task.task.planned.name != one.name),
                        "join_runs expected ran[{at}] ({:?}) to match runs[{run_at}][{at}]",
                        one.name,
                    );
                    let asked: &[blaze_typeck::ItemKey] = matched.map_or(&[], |task| task.asked);
                    let found_from = run_out.found.partition_point(|found| found.0 < at);
                    let found_to = run_out.found.partition_point(|found| found.0 <= at);
                    let rules = run_out.found.get(found_from..found_to).unwrap_or(&[]).iter().map(|found| found.1);
                    let rule = note_rule(one.said(), true);
                    let class = crate::engine_body_facts::class_of(rule.into_iter().chain(rules));
                    let from = run_out.locals.partition_point(|local| local.0 < at);
                    let to = run_out.locals.partition_point(|local| local.0 <= at);
                    covers.clear();
                    covers.extend(asked.iter().map(|key| key.0.to_be_bytes()));
                    // A fn declared in a body is always `Free` (front2 tables/task.rs `locals`): its
                    // checker key is its library key's first 16 bytes (keys.rs `Keys::local`).
                    for item in run_out.locals[from..to].iter().map(|local| &local.1) {
                        covers.push(blaze_ladder::front2::keys::checker_of(*item).0.to_be_bytes());
                    }
                    covers.sort_unstable();
                    covers.dedup();
                    let typed = typed_keys.binary_search_by_key(&one.name, |typed| typed.0).ok().map(|at| typed_keys[at].1);
                    let semantic_deps = semantic_deps_keys.binary_search_by_key(&one.name, |sd| sd.0).ok().map(|at| semantic_deps_keys[at].1);
                    let from = made.bytes.len();
                    crate::engine_body_facts::write_with_body_ir(class, &covers, typed, None, semantic_deps, &mut made.bytes)
                        .map_err(|why| EngineCheckError::BodyFacts { body: one.name, why: crate::engine_body_facts::MakeError::Bytes(why) })?;
                    made.index.push((one.name, from, made.bytes.len()));
                }
            }
            incoming_ran.extend(ran.drain(..));
        }
        made.index.sort_unstable_by_key(|row| row.0);
        self.merge_ran(&mut incoming_ran);
        Ok(made)
    }

    /// Each member crate's [`Group`] and each body of its OWED files (`owed`: outline indexes,
    /// sorted) as a [`Took`]; `Err((why, reads))` when no body can be checked this command: the
    /// stop is every body's note, and `reads` the cells it is a function of (plan row A8; none:
    /// owed, see each stop).
    ///
    /// What is done per owed file alone: the file's entries are outlined and keyed by chain
    /// (`index_by_chain`, one call a file, so a file's keys and refusals are a function of that
    /// file's entries alone, whichever files a request owes), and its `FileClaim` and `Took`s
    /// made. A file no entered task is in gets no claim: `Holders::decide` reads only the claims
    /// of the file of the task it decides.
    ///
    /// What the WHOLE listing was for (D149 piece I1): the uncovered note ([`Uncovered`],
    /// published whole each request in `plan_lines`) counts every member's bodies no entry
    /// covers, and a block's body is told from an uncovered one only by the listed body whose
    /// block it is, which may be in any file. That is each member's listing row
    /// (engine_member_rows.rs: its uncovered bodies, the bodies a macro wrote by the file entry
    /// their walk ends at, the bodies of blocks by owner), keyed by everything it is a function
    /// of (its unit, its names record, its files' texts, the tool) and read by that key. A
    /// member is opened only when it holds an owed file or its row is not stored (made from its
    /// whole listing, `engine_member_rows::make`, and put); an owed file's own bodies are listed
    /// from that file alone (`list_files_with`). Floor: members opened = the owed files' members.
    ///
    /// THE SETUP'S SEAM (`S`, engine_members_record.rs, rule 78): under [`StandingMembers`] a
    /// member none of whose held or reached files is among the outlines this request moved or
    /// owes is taken from the last request's members record (its unit, head subjects, claims of
    /// the files it reaches and does not hold, row key and uncovered bodies), unvisited: no names
    /// record asked, no environment made, no items record opened, no module tree walked. Every
    /// member visited ([`EveryMember`]) gives the same outputs; both write the record.
    fn groups<'r, O: OpenWorld, S: SetupInputs>(&mut self, cx: &Cx, store: &mut dyn crate::store::Store<'r>, read: &mut EngineRecords<'r>, handles: &Handles<'_, '_, '_, '_>, view: &(impl CellDigests + ?Sized), _plants: RowPlants, frame: &'f Frame, snapshot: &StoreSnapshot, expansion_keys: &SharedSet<Key, SharedAlloc<'static>>, owed: &[u32], asked: Entered<'_>) -> Result<Result<Found<'f, 'r>, Stop<'f>>, CliError> {
        let Entered { tasks, rows, reach: plan_reach } = asked;
        let heap = handles.env.heap;
        let g = heap.alloc();
        let mut tally = OwedListing::default();
        // What this phase asks of the request's reader, and its wall: the setup's counters.
        let asked_before = read.counts();
        let began = handles.clock.now();
        // Set again when this phase finds the members' records whole (the end of this fn).
        if !self.pipelined_partial {
            self.groups_found = false;
            self.uncovered_note = None;
        }
        // The graph can be read at ABSENT before a task defines it. A graph with no names
        // world holds an empty crate list. Both stops move when a usable graph is published.
        let graph_cell: &'f [CellId] = frame.alloc_slice_copy(&[CellId { of: Name::unit_graph(), cell: WHOLE }]);
        let Some(graph) = handles.graph else {
            return Ok(Err(("this command has no unit graph (no lock file to match), so no crate's names, so no types", graph_cell)));
        };
        let Some(names) = handles.names else {
            return Ok(Err(("this command resolved no crate's names, so no body is checked", graph_cell)));
        };
        // The crate list is the `UnitGraph` record's: its world not made is a function of the
        // graph's cell; a new graph record moves it.
        let Some(list) = self.kept.list(cx, store, &graph, frame)? else {
            return Ok(Err(("the crates' inputs could not be made (names.rs `world`; the `UnitGraph` record's finding says why)", graph_cell)));
        };
        // The setup's reader of scope crates made by need (`scope_by_need`): a member's row and
        // listing ask its own crate, opened already; one past it is opened here only if asked.
        // The runs read through the request's memo instead (`Prepared::scope_records`).
        let setup_records = LazyScopeRecords::with_pack_outlines(
            snapshot,
            CrateGraph::len(&list),
            Some(names.keys()),
            self.pack_outlines.as_ref().map(blaze_own::Share::share),
            self.expansion_cache.as_ref().map(blaze_own::Share::share),
            Some(handles.clock),
            heap,
        );
        let planted_unreadable = self.unreadable;
        // The trees are packs mapped from the shelf and the sources store (body_types.rs
        // `Kept::lazy_trees`, shared across `Names`, `Heads`, and `Bodies`): a refusal there is
        // of the machine's files, not of a cell (a pack missing or not the one the list's world
        // read), so it reads nothing and is owed, entered again each request (rule 3: no invented
        // read to make it stand).
        let (packs, corrected) = match self.kept.lazy_trees(handles.env, graph.out, list) {
            Ok(trees) => trees,
            Err(why) => return Ok(Err((why, &[]))),
        };
        // The setup's laps ([`SetupParts`]): from its start to here, the list and the trees.
        let mut mark = began;
        tally.parts.list_and_trees_ns = lap(handles.clock, &mut mark);
        // The read grains (engine_scope_reads.rs `ReadGrains`): taken from the last request's
        // record where it is valid today, only the crates whose names or tables task this
        // request entered read from the answer again; the record for the next request put under
        // the key of its bytes, which the driver names under the checkout's grains root.
        let stored_grains = match self.grains_last.and_then(|(record, _)| record) {
            Some(key) => store.get(cx, key)?.map(|held| held.bytes),
            None => None,
        };
        let from = crate::engine_scope_reads::GrainsIn {
            graph_out: graph.out,
            stored: stored_grains,
            last_serial: self.grains_last.map_or(0, |(_, serial)| serial),
            entered: self.grains_entered.as_ref().map(|rows| rows.as_slice()).unwrap_or(&[]),
            #[cfg(test)]
            rebuilt: _plants.grains_rebuilt,
            #[cfg(not(test))]
            rebuilt: false,
        };
        let made = ReadGrains::new(list, graph_cell[0], view, from, heap.shared());
        if !self.pipelined_partial {
            let grains_key = blaze_drive::key::content_key(&made.record);
            store.put(cx, grains_key, &made.record)?;
            self.grains_key = Some(grains_key);
        }
        match self.grains_line.as_mut() {
            Some(line) => line.add(made.line),
            None => self.grains_line = Some(made.line),
        }
        let grains = made.grains;
        tally.parts.grains_ns = lap(handles.clock, &mut mark);
        // THE MEMBERS RECORD (engine_members_record.rs): today's header (the crate list, the
        // tool, the answer this request starts from); under `S::STANDING` the last request's
        // record, opened once, and the outlines this request moved or owes, sorted. A record
        // that does not open (another version, damage) is counted and every member visited: the
        // record is made again below (D160), never read in part.
        use crate::engine_members_record as rec;
        let today = rec::Header { graph_out: graph.out, tool: handles.tool, made_at: self.members_last.map_or(0, |(_, serial)| serial) };
        let stood_view = if S::STANDING {
            match self.open_members(cx, store, g)? {
                Some(Ok(view)) => {
                    tally.members_recorded = u32::try_from(view.len()).unwrap_or(u32::MAX);
                    Some(view)
                }
                Some(Err(_refused)) => {
                    tally.members_record_refused = tally.members_record_refused.saturating_add(1);
                    None
                }
                None => None,
            }
        } else {
            None
        };
        tally.parts.members_record_ns = lap(handles.clock, &mut mark);
        let mut moved: Scratch<'static, Name> = with alloc = g { Scratch::new() };
        if S::STANDING {
            with alloc = g { moved.extend_from_iter(self.outlines_moved.iter().flat_map(|rows| rows.iter()).copied()); }
            with alloc = g { moved.extend_from_iter(owed.iter().filter_map(|at| handles.outlined.get(bstd::int::idx(*at))).map(|one| one.name)); }
            moved.sort_unstable();
            moved.dedup();
        }
        // This request's record, content-stable (`CONTENT_STABLE_SERIAL`): unchanged body edits
        // reuse the prior `BLZMEMB` key with zero bytes encoded, hashed, or put (rule 77).
        let out_header = rec::Header { made_at: rec::CONTENT_STABLE_SERIAL, ..today };
        let prior_members = self.members_last.and_then(|(k, _)| k).zip(stood_view.as_deref());
        let mut members_out = MembersOut::new(out_header, prior_members, g);
        // Every member's names cell, with a `Names` task or without: what "no member crate's
        // records could be read" reads.
        let mut member_cells: Vec<CellId, Global> = Vec::new_in(Global);
        member_cells.push(graph_cell[0]);
        let procs = names.stage().names.as_ref().and_then(|names| names.procs());
        let mut needed_units: Scratch<'static, Name> = with alloc = g { Scratch::new() };
        if self.pipelined_partial {
            if let Some(reach) = plan_reach {
                for row in rows.iter() {
                    if let Some(unit) = reach.unit(row.rank) {
                        with alloc = g { needed_units.push(unit.unit); }
                    }
                }
                needed_units.sort_unstable();
                needed_units.dedup();
            }
        }
        // Pre-group entered rows once (`O(R log R)`) so per-file matching and `own_row_entered`
        // run in `O(log R)` instead of scanning all `rows` for every owed file (`O(F * R)`).
        let rows_index = RowsIndex::build(rows, tasks, plan_reach.is_some(), heap.shared());
        // The entered tasks' names, sorted (in `heap.shared()` so Stage 2 workers can read it on
        // the rare cross-edition fallback path).
        let mut entered: Vec<Name, SharedAlloc<'static>> = Vec::with_capacity_in(tasks.len(), heap.shared());
        entered.extend(tasks.iter().map(|task| task.planned.name));
        entered.sort_unstable();
        // Precomputed `(slot, outline_at)` pairs for the owed files, sorted by `slot`, so a
        // member stood below its heads (`kept_below`) intersects its recorded held files with
        // `owed` in O(held * log(owed)) without scanning `items.files()`.
        let mut owed_slots: Scratch<'static, (Name, u32)> = with alloc = g { Scratch::with_capacity(owed.len()) };
        for &outline_at in owed.iter() {
            if let Some(one) = usize::try_from(outline_at).ok().and_then(|at| handles.outlined.get(at)) {
                with alloc = g { owed_slots.push((one.name, outline_at)); }
            }
        }
        owed_slots.sort_unstable_by_key(|&(slot, _)| slot);
        let setup_dep_files = DependencyFiles::with_shared(heap, self.pack_outlines.as_ref().map(blaze_own::Share::share));
        let has_unread_outlines = self.unread.as_ref().map_or(false, |u| !u.is_empty());
        let unread_digests_arc = self.unread_digests.as_ref().map(blaze_own::Share::share);
        let unread_digests = unread_digests_arc.as_deref().map(std::vec::Vec::as_slice);
        let silent_absent = planted_silent_absent();
        let stand_ctx = StandContext::new(&list, names, g);
        let mut stage1 = GroupsStage1State {
            groups: Vec::new_in(Global),
            member_files: std::vec::Vec::new(),
            units: std::vec::Vec::new(),
            members: Vec::new_in(Global),
            member_cells,
            heads: SVec::new_in(heap.shared()),
            needed: with alloc = g { Scratch::new() },
            deferred_out: with alloc = g { Scratch::new() },
            jobs: with alloc = g { Scratch::new() },
            tally,
        };
        {
            let stage1_ctx = GroupsStage1Ctx {
                handles,
                graph,
                names,
                list: &list,
                scope_closures: self.kept.scopes(graph.out),
                grains: &grains,
                today,
                stood_view: stood_view.as_deref(),
                moved: &moved,
                stand_ctx: &stand_ctx,
                rows_index: &rows_index,
                plan_reach,
                owed,
                owed_slots: &owed_slots,
                frame,
                snapshot,
                heap,
                g,
                #[cfg(test)]
                all_dependencies_settled: _plants.all_dependencies_settled,
                deferral: self.deferral,
                drop_standing_heads: self.standing_drops_heads,
                row_key_unit_only: self.row_key_unit_only,
                planted_unreadable,
                unread: self.unread.as_deref(),
                grains_entered: self.grains_entered.as_ref().map(|rows| rows.as_slice()).unwrap_or(&[]),
                pipelined_partial: self.pipelined_partial,
                needed_units: &needed_units,
            };
            if let Err(stop) = groups_stage1_collect::<O, S>(&stage1_ctx, cx, store, read, &mut stage1)? {
                return Ok(Err(stop));
            }
        }

        // STAGE 2 (parallel when `jobs.len() >= 2 && workers > 1`, inline otherwise): open each
        // visited member's stretch records, open/make its `MemberRow`, list its owed files, and
        // match all entered entries into flat per-member scratch buffers (zero `.leak_static()`).
        let results = if !stage1.jobs.is_empty() {
            if handles.board.stopping().is_some() {
                return Ok(Err(("stopped by signal", &[])));
            }
            let owed_reach = match plan_reach {
                Some(reach) if stage1.jobs.iter().any(|job| !job.owed_files.is_empty()) => {
                    Some(SyncOwedReach::build(reach, handles.outlined, owed, heap.shared()))
                }
                Some(_) | None => None,
            };
            let setup_ctx = MemberSetupCtx {
                root: handles.root,
                fs: &handles.env.fs,
                packs,
                corrected,
                procs,
                list: &list,
                groups: &stage1.groups,
                outlined: handles.outlined,
                has_unread_outlines,
                unread_digests,
                setup_records: &setup_records,
                setup_dep_files: &setup_dep_files,
                snapshot,
                expansion_keys,
                board: handles.board,
                clock: handles.clock,
                heap,
                rows_index: &rows_index,
                entered: &entered,
                owed_reach: owed_reach.as_ref(),
                silent_absent,
            };
            run_member_setup_stage2(cx, &setup_ctx, &stage1.jobs, handles.workers, &mut stage1.tally)?
        } else {
            with alloc = g { Scratch::new() }
        };

        // STAGE 3 (serial, deterministic ascending order — rule 25): surface any stop/error, put
        // newly made member rows, emit `members_out` & `uncovered_named` in exact `first_turn`
        // order, append `member_files`, and batch-materialize `took` into `frame`.
        let Stage3Done { took, uncovered, uncovered_named } = {
            let stage3_ctx = GroupsStage3Ctx {
                list: &list,
                board: handles.board,
                frame,
                graph_name: graph.name,
                grains: &grains,
                stood_view: stood_view.as_deref(),
                g,
            };
            match apply_member_setup_stage3(&stage3_ctx, cx, store, &mut self.member_rows, &mut members_out, &mut stage1, results)? {
                Ok(done) => done,
                Err(stop) => return Ok(Err(stop)),
            }
        };
        let GroupsStage1State { groups, member_files, units, members, mut member_cells, mut heads, mut tally, .. } = stage1;
        // Each unit's word on each body it found (its base name): a row is decided from its own
        // unit's word alone (engine_body_plan.rs `Holders::decide`, D191); what no unit holds is
        // no unit's.
        let claims = took.iter().enumerate().map(|(at, one)| BodyClaim {
            name: one.name,
            unit: one.unit,
            is: match one.item {
                Ok(_) => BodyIs::Held,
                Err(why) => BodyIs::of_refusal(why),
            },
            took: u32::try_from(at).unwrap_or(u32::MAX),
        });
        let holders = crate::engine_body_plan::Holders::new(units, member_files, claims);
        heads.sort_unstable();
        heads.dedup();
        member_cells.sort_unstable();
        member_cells.dedup();
        // This request's members record, under the key of its bytes; the driver names it under
        // the checkout's members root at the commit (engine_check.rs). Partial pipelined waves
        // skip publishing a partial `BLZMEMB` / `uncovered_note` so the final post-upstream wave
        // writes the complete workspace record.
        let mut put_mark = handles.clock.now();
        if !self.pipelined_partial {
            let (members_key, _) = members_out.finish_and_put(cx, store)?;
            self.members_key = Some(members_key);
        }
        setup_dep_files.persist(cx, store, &mut self.member_rows, heap)?;
        tally.parts.put_ns = lap(handles.clock, &mut put_mark);
        if !self.pipelined_partial {
            self.uncovered_note = (uncovered > 0).then(|| crate::engine_head_notes::leak(g, format_args!("{}", Uncovered { count: uncovered, named: &uncovered_named })));
            self.groups_found = true;
        }
        let counts = read.counts();
        tally.records_opened = counts.records.saturating_sub(asked_before.records);
        tally.record_bytes = counts.bytes.saturating_sub(asked_before.bytes);
        tally.repeat_asks = counts.hits.saturating_sub(asked_before.hits);
        tally.wall_ns = handles.clock.now().since(began).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        self.owed_listing.add(tally);
        Ok(Ok(Found { grains, groups, took, holders, members, member_cells, heads, uncovered, trees: (packs, corrected) }))
    }

    /// Body `name`'s block of the request's lines (engine_lines.rs): each finding of its verdict
    /// as `check` files it, placed in its entry's item by the item's chain in its file (a
    /// placed finding: printed, counted and stored as an outline's or a names task's findings
    /// are), then its note when it has one. Nothing when it was not entered. A finding whose
    /// file or edition is not known is a typed stop naming the body, never dropped (rule 3).
    pub(crate) fn lines(&self, name: Name, outlined: &[Outlined<'_>], lines: &mut crate::engine_lines::Lines<'_>, frame: &Frame) -> Result<(), EngineCheckError> {
        let Ok(at) = self.ran.binary_search_by_key(&name, |one| one.name) else { return Ok(()) };
        let one = &self.ran[at];
        // A row of a body two units or more reach (D191) opens its block with its view: the
        // body, its place among the units and each unit's label (engine_lines.rs `VIEW`), so the
        // printer folds the body's rows' equal findings and names the view of the rest.
        let placed = (one.found.len != 0).then(|| placement(outlined, one.file, name)).transpose()?;
        let says = placed.is_some() || one.said().is_some() || one.note.and_then(|note| note.head_failed).is_some();
        let row = self.shared_rows.as_deref().and_then(|rows| crate::engine_body_plan::row_named(rows, name));
        if let (true, Some(row), Some(reach)) = (says, row, self.reach.as_ref()) {
            let mut units: Vec<crate::engine_lines::ViewUnit<'_>, &Frame> = Vec::new_in(frame);
            // The body's holders (its file's reachers less those its cfg cuts), whose places
            // `row.at` counts among.
            for rank in reach.body_ranks(row.file, row.cut) {
                units.push(reach.label(rank).ok_or(EngineCheckError::Unplaced { body: name, what: "a unit that holds a row of the body has no label in the plan's reach (engine_body_plan.rs `Reach::label`)" })?);
            }
            lines.view(name, row.base, row.at, &units);
        }
        if let Some((file, _)) = placed {
            let (chain, edition) = one.origin.ok_or(EngineCheckError::Unplaced {
                body: name, what: "its findings have no checking member's outline",
            })?;
            let start = bstd::int::idx(one.found.start);
            let findings = self.findings.as_deref().and_then(|all| all.get(start..)?.get(..bstd::int::idx(one.found.len)))
                .ok_or(EngineCheckError::Unplaced { body: name, what: "its finding range is outside the Bodies stage's list" })?;
            for found in findings {
                match found.at {
                    FoundAt::Start => lines.placed(name, found.rule, 0, 0, &file.path, chain, edition, &found.message),
                    // Printed at the tokens' bytes in the item as it is when printed (print.rs).
                    FoundAt::Tokens(at) => lines.placed_tokens(name, found.rule, at, &file.path, chain, edition, &found.message),
                }
            }
        }
        // Its note as records (D164): a noted finding a cause its verdict says (`Said::causes`),
        // its subject the body's file and item; what each counts as, how it is drawn and
        // whether the default view groups it (a refused call's readers, the plan's refusal of a
        // member's bodies: one line a cause) are its rule's row's, never decided here. The own
        // causes come before the calls: the printer counts the body once, at its first.
        if let Some(said) = one.said() {
            let subject = body_subject(one, name, row.map_or(name, |row| row.base), outlined, frame)?;
            said.causes(&mut |cause| lines.noted(name, subject, cause));
        }
        if let Some(first) = one.note.and_then(|note| note.head_failed) {
            lines.note(name, crate::engine_lines::Class::Head, crate::engine_head_notes::seed_words(first.head, first.why, frame).as_bytes());
        }
        Ok(())
    }

    /// Computes today's `VIEW` header for a standing `BodyCheck` row with findings so a standing
    /// finding carried from a whole-workspace answer into a scoped check (or across a target
    /// addition/removal) never keeps a stale `VIEW` unit list.
    ///
    /// Returns `Ok(None)` when `file` is not in `outlined` (e.g. an unread outline on the `Ready`
    /// path, where no unit was added or removed so the stored `VIEW` header is already exact) or
    /// when `self.reach` is absent; returns `Ok(Some(None))` when today's reach has `< 2` holders
    /// (strip any stale `VIEW`); returns `Ok(Some(Some((base, at, units))))` when `>= 2` holders.
    #[expect(clippy::type_complexity, reason = "optional refresh result for standing body VIEW header")]
    pub(crate) fn standing_view<'s, 'r>(
        &'s self,
        name: Name,
        outlined: &[Outlined<'_>],
        file: Name,
        frame: &'r Frame,
    ) -> Result<Option<Option<(Name, u32, Vec<crate::engine_lines::ViewUnit<'s>, &'r Frame>)>>, EngineCheckError> {
        let Some(reach) = self.reach.as_ref() else { return Ok(None) };
        if reach.ranks(file).len() < 2 {
            return Ok(Some(None));
        }
        let mut cache_slot = self.standing_views.borrow_mut();
        let entry = if let Some(cache) = cache_slot.as_mut() {
            let tag = (outlined.as_ptr().addr(), outlined.len());
            if cache.outlined_tag != tag {
                cache.files.clear();
                cache.outlined_tag = tag;
            }
            if !cache.files.contains_key(&file) {
                let state = match outlined.binary_search_by(|one| one.name.cmp(&file)).ok().and_then(|at| outlined.get(at)) {
                    None => StandingFileState::Missing,
                    Some(one) => match &one.made {
                        Err(_) => StandingFileState::NoMultiHolder,
                        Ok(record) => {
                            let erased = blaze_own::Erased::new(frame);
                            let cuts = crate::engine_plan_cfg::file_cuts(one, erased.handle())?;
                            let mut views = with alloc = erased.handle() { Scratch::new() };
                            let mut map: blaze_hash::Map<Name, StandingFileEntry, blaze_hash::BuildKeyHasher, blaze_own::Alloc<'static>> =
                                blaze_hash::Map::new(blaze_hash::MapOpts {
                                    hasher: blaze_hash::BuildKeyHasher::default(),
                                    alloc: cache.alloc,
                                    capacity: None,
                                });
                            for part in record.parts.iter().filter(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)))) {
                                let cut = crate::engine_plan_cfg::part_cut(cuts.as_ref(), part);
                                with alloc = erased.handle() { reach.views_into(file, cut, &mut views); }
                                if views.len() < 2 {
                                    continue;
                                }
                                for i in 0..views.len() {
                                    let view_name = at_view(part.name, Production::view_of(&views, i));
                                    map.entry(view_name).or_insert(StandingFileEntry {
                                        base: part.name,
                                        row_at: u32::try_from(i).unwrap_or(u32::MAX),
                                        cut,
                                    });
                                }
                            }
                            if map.is_empty() { StandingFileState::NoMultiHolder } else { StandingFileState::Multi(map) }
                        }
                    },
                };
                cache.files.insert(file, state);
            }
            match cache.files.get(&file) {
                Some(StandingFileState::Missing) => return Ok(None),
                Some(StandingFileState::NoMultiHolder) | None => return Ok(Some(None)),
                Some(StandingFileState::Multi(map)) => match map.get(&name).copied() {
                    Some(found) => found,
                    None => return Ok(Some(None)),
                },
            }
        } else {
            let Ok(file_at) = outlined.binary_search_by(|one| one.name.cmp(&file)) else {
                return Ok(None);
            };
            let Some(one) = outlined.get(file_at) else {
                return Ok(None);
            };
            let Ok(record) = &one.made else {
                return Ok(Some(None));
            };
            let erased = blaze_own::Erased::new(frame);
            let cuts = crate::engine_plan_cfg::file_cuts(one, erased.handle())?;
            let mut views = with alloc = erased.handle() { Scratch::new() };
            let mut found = None;
            for part in record.parts.iter().filter(|part| matches!((part.name.kind, part.locate), (Kind::BodyCheck, Locate::Source(_)))) {
                let cut = crate::engine_plan_cfg::part_cut(cuts.as_ref(), part);
                with alloc = erased.handle() { reach.views_into(file, cut, &mut views); }
                for i in 0..views.len() {
                    if at_view(part.name, Production::view_of(&views, i)) == name {
                        if views.len() < 2 {
                            return Ok(Some(None));
                        }
                        found = Some(StandingFileEntry {
                            base: part.name,
                            row_at: u32::try_from(i).unwrap_or(u32::MAX),
                            cut,
                        });
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            let Some(found) = found else { return Ok(Some(None)) };
            found
        };
        drop(cache_slot);
        let mut units: Vec<crate::engine_lines::ViewUnit<'s>, &'r Frame> = Vec::new_in(frame);
        for r in reach.body_ranks(file, entry.cut) {
            units.push(reach.label(r).ok_or(EngineCheckError::Unplaced {
                body: name,
                what: "a unit that holds a row of the body has no label in the plan's reach (engine_body_plan.rs `Reach::label`)",
            })?);
        }
        if units.len() < 2 {
            return Ok(Some(None));
        }
        Ok(Some(Some((entry.base, entry.row_at, units))))
    }

    /// Body `name`'s item as written, when it ran.
    pub(crate) fn label(&self, name: Name) -> Option<&'f str> {
        self.ran.binary_search_by_key(&name, |one| one.name).ok().map(|at| self.ran[at].label).filter(|label| !label.is_empty())
    }

    /// A body task's time as the profile names it (engine_times.rs `Label`): a slice of an
    /// entry ([`Part`]) by its entry's item and its bodies' place in it, else the body's item.
    pub(crate) fn task_label(&self, name: Name, into: &mut dyn core::fmt::Write) -> bool {
        if let Some(slice) = self.slices.as_ref().and_then(|slices| slices.get(&name)) {
            return into.write_fmt(format_args!("{} (bodies {}..{} of {})", slice.entry, slice.from, slice.to, slice.whole)).is_ok();
        }
        self.label(name).map_or(false, |label| into.write_str(label).is_ok())
    }

    /// Whether body `name` was entered this request (else its row stands from the stored answer).
    pub(crate) fn entered(&self, name: Name) -> bool {
        self.ran.binary_search_by_key(&name, |one| one.name).is_ok()
    }

    /// Whether body `name` is an item the check could not check (refused by this stage or by
    /// the checker), which `check` counts apart from failures (main.rs `UNCHECKED_ITEMS`); a
    /// finding or a task error is a failure instead.
    pub(crate) fn not_checked(&self, name: Name) -> bool {
        self.ran.binary_search_by_key(&name, |one| one.name).is_ok_and(|at| self.ran[at].not_checked())
    }

    /// Body `name`'s run facts record's payload (engine_body_facts.rs) onto `into`: its class and
    /// the sorted item keys its task covers, made from what this stage holds of the body.
    ///
    /// THE CLASS is `engine_body_facts::class_of` over the rules of the task's findings (their
    /// rules, as the lines record keeps them) and the one rule its note says: `Said::Unchecked`
    /// is `TYPES_NOT_CHECKED`, `Said::BorrowsUnchecked` is `BORROWS_NOT_CHECKED`, and every
    /// refusal, panic, frame refusal and task fault ([`Said::Task`], [`Said::Panicked`],
    /// [`Said::FrameUsedUp`], [`Said::Refused`]) is `work::NOT_RUN`, since these notes carry no
    /// rule number of their own (only [`RULE`], the file's name). A body that was not checked and
    /// has no note (no unit holds its file, or none holds the file's crate) is `NOT_RUN` too: never
    /// `Clean` for a body nobody checked. So only a body whose check ran to a verdict, with no error
    /// finding and no note, is `Clean`.
    ///
    /// THE COVERED KEYS are the task's `One::asked`: each of its items as a program calls it
    /// ([`asked_keys`]: a fn of an impl or a trait by its member key, any other item by its
    /// library key's first 16 bytes), then each fn its check reached declared in a body
    /// (`checker_of`), sorted, one each. A task refused before its records named its items
    /// covers none.
    ///
    /// `Err(MakeError::NotRan)`: `name` was not entered this request (its record stands).
    ///
    /// The bytes of a body that ran in a run were made at the merge, while its `One` (its items)
    /// was in hand ([`BodiesStage::run_phase`]), so a body row does not hold them; a body that
    /// never reached a run (a file no unit holds, or refused at the plan) has no items and no
    /// check: `NOT_RUN`, with its note's rule when it has one.
    pub(crate) fn write_facts<A: core::alloc::Allocator + Copy>(&self, made: &MadeFacts<'_>, name: Name, into: &mut Vec<u8, A>) -> Result<(), crate::engine_body_facts::MakeError> {
        use crate::engine_body_facts::MakeError;
        if let Ok(at) = made.index.binary_search_by_key(&name, |row| row.0) {
            let (_, from, to) = made.index[at];
            into.extend_from_slice(made.bytes.get(from..to).ok_or(MakeError::NoRow)?);
            return Ok(());
        }
        let at = self.ran.binary_search_by_key(&name, |one| one.name).map_err(|_| MakeError::NotRan)?;
        let class = crate::engine_body_facts::class_of([note_rule(self.ran[at].said(), false).unwrap_or(work::NOT_RUN)]);
        crate::engine_body_facts::write_with_body_ir(class, &[], None, None, None, into).map_err(MakeError::Bytes)
    }

    /// Every body's note ([`BodiesStage::note`]) in name order, and how many bodies were
    /// checked with no finding and no note: what the command's tests read.
    pub(crate) fn notes(&self, outlined: &[Outlined<'_>], frame: &Frame) -> (std::vec::Vec<std::string::String, Global>, u32) {
        let mut notes = std::vec::Vec::new_in(Global);
        // D191, A BODY IS ONE ITEM: the rows of a body several units hold are its rows, so a note
        // their rows say in equal words is one note (as the printer folds it, engine_lines.rs
        // `print_with`), by the body's base name; and a body is counted clean once, when every
        // one of its rows is (a row whose unit does not hold the body checks nothing and is
        // clean): `extra` is the clean rows past each such body's one count.
        let shared = self.shared_rows.as_deref();
        let base_of = |name: Name| shared.and_then(|rows| crate::engine_body_plan::row_named(rows, name)).map(|row| row.base);
        let mut said_of: blaze_own::BTreeSet<(Name, &str), &Frame> = blaze_own::BTreeSet::new_in(frame);
        let mut by_base: blaze_own::BTreeMap<Name, (u32, u32), &Frame> = blaze_own::BTreeMap::new_in(frame);
        for one in self.ran.iter() {
            let Some(base) = base_of(one.name) else { continue };
            let counts = by_base.entry(base).or_insert((0, 0));
            counts.0 += 1;
            counts.1 += u32::from(one.note.is_none() && one.found.len == 0);
        }
        let extra: u32 = by_base.values().map(|&(rows, clean)| clean - u32::from(clean == rows && clean != 0)).sum();
        // A query over the bodies' noted findings (D164): each said as `--each` says it, a
        // finding a line. A body whose subject cannot be named says that error instead, never
        // a "?" in its place (rule 19; [`BodiesStage::lines`] stops on it).
        for one in self.ran.iter() {
            let Some(said) = one.said() else { continue };
            let base = base_of(one.name);
            let subject = match body_subject(one, one.name, base.unwrap_or(one.name), outlined, frame) {
                Ok(subject) => subject,
                Err(why) => {
                    notes.push(std::string::String::from(blaze_own::text::format(frame, core::format_args!("{why}")).as_str()));
                    continue;
                }
            };
            said.causes(&mut |cause| {
                let mut words = blaze_own::text::format(frame, core::format_args!(""));
                let line = match blaze_report::finding::Finding::of_cause(subject, cause).words(&mut words) {
                    Ok(()) => words,
                    Err(why) => blaze_own::text::format(frame, core::format_args!("{why}")),
                };
                // Another row of this body said these words already: one note (D191).
                if let Some(base) = base {
                    if !said_of.insert((base, work::held_str(line.as_str(), frame))) {
                        return;
                    }
                }
                notes.push(std::string::String::from(line.as_str()));
            });
        }
        // A file no unit holds: one note each (engine_body_plan.rs).
        notes.extend(self.outside.notes(outlined, frame));
        // A body in a file no member holds, or no unit's, has no note of its own and was not
        // checked (never by its time: a simulated clock gives a fast body 0 ns).
        (notes, self.clean.saturating_sub(extra).saturating_sub(self.ownerless).saturating_sub(self.outside.len()))
    }

    /// What the stage holds past its bodies' tasks, an upper bound: each body's row, its label's
    /// bytes, its findings (rows and messages) and its note (record and words), summed over the bodies
    /// entered (a label or words shared by many bodies is counted at each). Its floor is
    /// [`HELD_FLOOR`] a body (rule 67); the profile's `bodies:` line says both.
    pub(crate) fn held(&self) -> Held {
        let mut held = Held { bodies: self.ran.len().widen_to::<u64>(), labels: 0, findings: 0, words: 0 };
        for one in self.ran.iter() {
            held.labels += one.label.len().widen_to::<u64>();
            if let Some(note) = one.note {
                let words = match &note.said {
                    Said::Task(words) | Said::Refused(words) | Said::RefusedAtPlan(words) | Said::BorrowsUnchecked(words) => words.len(),
                    // The calls' list and each call's words, counted at each body under them.
                    Said::Unchecked { why, calls } => why.len() + core::mem::size_of_val(*calls) + calls.iter().map(|call| call.len()).sum::<usize>(),
                    Said::Panicked | Said::FrameUsedUp { .. } => 0,
                };
                let head = note.head_failed.map_or(0, |first| first.head.len() + first.why.len());
                held.words += (core::mem::size_of_val(note) + words + head).widen_to::<u64>();
            }
        }
        if let Some(findings) = &self.findings {
            for finding in findings {
                held.findings += (core::mem::size_of_val(finding) + finding.message.len()).widen_to::<u64>();
            }
        }
        held
    }

    /// The profile's lines: per body microseconds (sum, median, the 10 slowest with their
    /// paths), bodies per second of CPU, and the phase's wall against its CPU.
    pub(crate) fn profile(&self, outlined: &[Outlined<'_>], workers: NonZeroU32, into: &mut blaze_own::String<&Frame>) -> core::fmt::Result {
        use core::fmt::Write as _;
        let mut checked: std::vec::Vec<(u64, Name, Name), Global> = std::vec::Vec::new_in(Global);
        checked.extend(self.ran.iter().filter(|one| one.note.is_none() && one.ns > 0).map(|one| (one.ns, one.name, one.file)));
        checked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        let sum: u64 = checked.iter().map(|one| one.0).sum();
        let median = checked.get(checked.len() / 2).map_or(0, |one| one.0);
        let per_cpu_s = if sum == 0 { 0 } else { checked.len().widen_to::<u64>().saturating_mul(1_000_000_000) / sum };
        let parallel = if self.wall_ns == 0 { 0.0 } else { metric(sum) / metric(self.wall_ns) };
        writeln!(into, "\nbodies: {} entered, {} checked, {} refused, {} in files no crate holds; {} run(s) on {} worker(s)", self.ran.len(), checked.len(), self.ran.iter().filter(|one| one.note.is_some()).count(), self.ownerless, self.runs, workers)?;
        let fit = self.cost_fit;
        if fit.runs > 0 && fit.bytes > 0 {
            let ns_a_byte = metric(fit.ns) / metric(fit.bytes);
            writeln!(
                into,
                "bodies cost: {} runs, {} bytes of body text predicted, {:.1} ms of thread time: {:.1} us a KiB, so the cap of {} bytes a run is {:.1} ms predicted; the longest run {:.1} ms at {} bytes ({:.1} ms predicted); the densest {:.1} ms at {} bytes ({:.1}x the mean a byte)",
                fit.runs,
                fit.bytes,
                metric(fit.ns) / 1e6,
                ns_a_byte * 1024.0 / 1e3,
                SLICE_BYTES,
                ns_a_byte * metric(SLICE_BYTES) / 1e6,
                metric(fit.longest.0) / 1e6,
                fit.longest.1,
                ns_a_byte * metric(fit.longest.1) / 1e6,
                metric(fit.densest.0) / 1e6,
                fit.densest.1,
                if fit.densest.1 == 0 || ns_a_byte == 0.0 { 0.0 } else { metric(fit.densest.0) / metric(fit.densest.1) / ns_a_byte }
            )?;
        }
        for one in &self.ran {
            if let Some(Said::FrameUsedUp { used, reserve, what, offers, kept, kinds, .. }) = one.said() {
                writeln!(into, "bodies: frame used up by `{}`: {what}, {used} of {reserve} bytes reserved, offers {offers}, kept {kept} distinct, top kept [{kinds}]", one.label)?;
            }
        }
        let frame = *into.allocator();
        let mut refused = blaze_own::BTreeMap::new_in(frame);
        for one in self.ran.iter() {
            let Some(note) = one.note else { continue };
            let cause = refused_cause(&note.said, note.head_failed, frame);
            match refused.entry(cause) {
                blaze_own::btree::Entry::Vacant(entry) => {
                    entry.insert(RefusedCause { count: 1, file: one.file });
                }
                blaze_own::btree::Entry::Occupied(mut entry) => {
                    let stats = entry.get_mut();
                    stats.count += 1;
                    stats.file = stats.file.min(one.file);
                }
            }
        }
        let mut ordered = blaze_run::guarded::GuardedVec::with_capacity_in(refused.len(), frame.arena().alloc());
        ordered.extend(refused.iter().map(|(cause, stats)| (cause, stats)));
        ordered.sort_unstable_by(|(left, left_stats), (right, right_stats)| right_stats.count.cmp(&left_stats.count).then(left.cmp(right)));
        let mut rest = 0usize;
        let mut rest_classes = 0usize;
        for (at, (cause, stats)) in ordered.iter().enumerate() {
            if at < REFUSED_CAUSES_SHOWN {
                let path = reported_path(outlined, stats.file);
                writeln!(into, "bodies: refused by cause: {} {} (first: {path})", stats.count, cause)?;
            } else {
                rest += stats.count;
                rest_classes += 1;
            }
        }
        if rest_classes != 0 {
            writeln!(into, "bodies: refused by cause: {rest} in {rest_classes} other classes")?;
        }
        for path in self.ownerless_paths(outlined).iter() {
            writeln!(into, "bodies: in no member's module tree: {path}")?;
        }
        // What outlives the bodies' tasks (rule 67: the floor and the ratio), and the most one
        // body's scratch held (reset as each body ends).
        let held = self.held();
        writeln!(
            into,
            "bodies: held per body {} bytes (floor {HELD_FLOOR}, {:.1}x) over {} bodies; row {}, label {}, findings {}, words {}; a body's scratch at most {} bytes",
            held.per_body(),
            metric(held.per_body()) / metric(HELD_FLOOR.widen_to::<u64>()),
            held.bodies,
            Held::ROW,
            held.mean(held.labels),
            held.mean(held.findings),
            held.mean(held.words),
            self.scratch_most
        )?;
        // What the runs' frames held committed (rule 16, rule 67): a scratch's floor is the most
        // one body used, so the ratio is committed over used; a reset keeps up to
        // `SCRATCH_KEEP` and a trim gives the rest back as the next body begins.
        let frames = self.frames;
        writeln!(
            into,
            "bodies: frames committed: a run's scratch at most {} bytes (floor {} used, {:.2}x; kept {SCRATCH_KEEP} between bodies, trimmed {} times); a stretch's frame at most {} bytes at its end (given back with it); a stretch's heads frame at most {} bytes",
            frames.scratch_committed_most,
            self.scratch_most,
            metric(frames.scratch_committed_most) / metric(self.scratch_most.max(1)),
            frames.scratch_trims,
            frames.stretch_committed_most,
            frames.heads_committed_most
        )?;
        // What the plan left to no unit (engine_body_plan.rs): entries, and files, counted; and
        // the rows entered by view (D191): a row is called checked only when its own check ran
        // to a verdict ([`BodiesStage::not_checked`] is false), a view row by its own unit.
        // A row its unit does not hold (or no unit's) checks nothing ([`Ran::without_check`]: no
        // stretch, no note): it is "not", never "checked".
        //
        // THE BODIES, DISTINCT (D191): a body's rows (its base row and each view row) are one
        // body, by its base name: HELD when some unit holds it (a row with a note, or one that
        // ran in a stretch); of those, REFUSED when some row's check did not reach a verdict
        // ([`BodiesStage::not_checked`]), else CHECKED WHOLE; NOT CHECKED when no unit holds it
        // (a file no unit holds, an entry no unit's records hold, no member's tree). So held =
        // checked whole + refused, and held + not checked = the distinct bodies entered.
        let mut by_view = crate::engine_body_plan::RowsByView::default();
        let mut distinct: blaze_own::BTreeMap<Name, (bool, bool), &Frame> = blaze_own::BTreeMap::new_in(frame);
        for one in self.ran.iter() {
            let row = self.shared_rows.as_deref().and_then(|rows| crate::engine_body_plan::row_named(rows, one.name));
            let at_view = row.map_or(false, |row| row.at > 0);
            let held = one.note.is_some() || !matches!(one.stretch, InStretch::No);
            let refused = one.not_checked();
            let checked = held && !refused;
            match (at_view, checked) {
                (false, true) => by_view.base_checked += 1,
                (false, false) => by_view.base_not += 1,
                (true, true) => by_view.view_checked += 1,
                (true, false) => by_view.view_not += 1,
            }
            let body = distinct.entry(row.map_or(one.name, |row| row.base)).or_insert((false, false));
            body.0 |= held;
            body.1 |= held && refused;
        }
        self.outside.profile(self.ran.len(), by_view, outlined, into, frame)?;
        let held_bodies = distinct.values().filter(|body| body.0).count();
        let refused_bodies = distinct.values().filter(|body| body.1).count();
        writeln!(
            into,
            "bodies (distinct): {held_bodies} held, {} checked whole, {refused_bodies} refused, {} not checked",
            held_bodies - refused_bodies,
            distinct.len() - held_bodies
        )?;
        // What `groups` opened, listed and keyed against what the phase owed (rule 67): the
        // floor is the members holding an owed file and the owed files (each a unit's).
        let o = self.owed_listing;
        let ratio = |did: u64, floor: u64| if floor == 0 { metric(did) } else { metric(did) / metric(floor) };
        writeln!(
            into,
            "bodies: members opened {} of {}, files listed {} of {}, entries keyed {} (floor: the owed entries' members and files, {} and {}; members {:.1}x, files {:.1}x); member rows read {}, made {}, damaged {}",
            o.members_opened,
            o.members,
            o.files_listed,
            o.files,
            o.entries_keyed,
            o.members_owed,
            o.files_owed,
            ratio(u64::from(o.members_opened), u64::from(o.members_owed)),
            ratio(u64::from(o.files_listed), u64::from(o.files_owed)),
            o.rows.read,
            o.rows.made,
            o.rows.damaged,
        )?;
        // D168 (2): what the members' world opening asked of the request's reader, each against
        // its floor (rule 67): scopes opened against the members that needed one, member rows
        // against the owed members (the rows of the rest are read by key, small), repeat asks
        // against 0, and the setup's wall beside the bodies' CPU.
        writeln!(
            into,
            "bodies: world opened by need: scopes opened {} of {} members (floor: the members that needed one, {}; {:.1}x); names records opened {} ({} bytes; floor: the opened scopes' crates, each once); repeat asks {} (floor 0); member rows read {} (floor: the owed members, {}); members stood from the members record {} of {} recorded (below their heads {}; stood below their heads and visited for a body no unit before them holds {}; records refused {}); members' setup wall {} us",
            o.scopes_opened,
            o.members,
            o.scopes_needed,
            ratio(u64::from(o.scopes_opened), u64::from(o.scopes_needed)),
            o.records_opened,
            o.record_bytes,
            o.repeat_asks,
            o.rows.read,
            o.members_owed,
            o.members_stood,
            o.members_recorded,
            o.members_below,
            o.members_needed,
            o.members_record_refused,
            o.wall_ns / 1000,
        )?;
        // Where that wall went, by part ([`SetupParts`]): what names the setup's cost (rule 17).
        let p = o.parts;
        writeln!(
            into,
            "bodies: members' setup by part (us): list and trees {}, grains {}, members record {}, stood {}; visited: own records {}, environment {}, files and row probe {}, scope {}, records opened and row {}, listing {} (its list {}, chains {}, entries {}); members record put {}; rest {}",
            p.list_and_trees_ns / 1000,
            p.grains_ns / 1000,
            p.members_record_ns / 1000,
            p.stood_ns / 1000,
            p.own_records_ns / 1000,
            p.env_ns / 1000,
            p.files_ns / 1000,
            p.scope_ns / 1000,
            p.opened_ns / 1000,
            p.listing_ns / 1000,
            p.listing_list_ns / 1000,
            p.listing_chains_ns / 1000,
            p.listing_ns.saturating_sub(p.listing_list_ns).saturating_sub(p.listing_chains_ns) / 1000,
            p.put_ns / 1000,
            o.wall_ns.saturating_sub(p.sum()) / 1000,
        )?;
        // Piece C (a): the runs' scope crates opened by need (front_load.rs `ScopeRecords`),
        // against their floor (rule 67): each crate a check asked, opened once.
        let b = self.by_need;
        writeln!(
            into,
            "bodies: scope crates opened by need {} ({} bytes; floor: the crates the checks asked, each once); asks {}",
            b.opened, b.bytes, b.asks,
        )?;
        // The read grains' facts, against their floor: the crates whose names or tables task ran
        // (engine_scope_reads.rs `GrainsLine`).
        if let Some(line) = self.grains_line {
            writeln!(into, "{line}")?;
        }
        let s = self.setup;
        let [first, second, third] = s.largest();
        writeln!(
            into,
            "bodies: stretch setup {} us over {} stretch(es), before each first body (floor: the asks of its first body alone); largest: {} {} us, {} {} us, {} {} us",
            s.ns / 1000,
            s.stretches,
            first.0,
            first.1 / 1000,
            second.0,
            second.1 / 1000,
            third.0,
            third.1 / 1000,
        )?;
        // Each item body is in one task's list alone (engine_bodies.rs `groups`), so this sum
        // counts each item body checked this request once (rule 77).
        let items = self.items;
        let tasks = self.item_tasks;
        writeln!(into, "bodies: {items} item bodies checked in {tasks} task(s); {} body(ies) a macro wrote that no entry covers", self.uncovered)?;
        let max_single_ns = if self.cost_fit.longest.0 > 0 {
            self.cost_fit.longest.0
        } else {
            checked.first().map_or(0, |one| one.0)
        };
        let tail = lpt_tail_stats(max_single_ns, sum, self.wall_ns, workers);
        writeln!(into, "bodies: us a body: sum {}, median {}; {} bodies a CPU second; phase wall {} us against {} us of body CPU ({parallel:.1}x)", sum / 1000, median / 1000, per_cpu_s, self.wall_ns / 1000, sum / 1000)?;
        writeln!(
            into,
            "bodies: lpt tail: bodies_max_single_ms={:.1} bodies_lpt_tail_ratio={:.2} (wall_over_ideal={:.2}x)",
            tail.bodies_max_single_ms, tail.bodies_lpt_tail_ratio, tail.wall_over_ideal,
        )?;
        if self.cost.rounds > 0 || self.cost.ns.iter().any(|&ns| ns > 0) {
            let parts_ns: u64 = self.cost.ns.iter().copied().sum();
            write!(into, "bodies: cost parts (us / entries): total {} us;", parts_ns / 1000)?;
            for (i, part) in blaze_ladder::front2::tables::cost::PARTS.into_iter().enumerate() {
                write!(into, " {} {} us ({});", part.name(), self.cost.ns[i] / 1000, self.cost.entries[i])?;
            }
            writeln!(
                into,
                " rounds {}, steps {}, stopped {} ({} us)",
                self.cost.rounds,
                self.cost.steps,
                self.cost.stopped,
                self.cost.stopped_ns / 1000,
            )?;
        }
        // What the bodies' recorders were offered and kept (front2 tables/recorder.rs
        // `ReadTally`): a repeat is never pushed, so only `kept` reads are sorted.
        let reads = self.seeds.reads;
        writeln!(into, "bodies: reads offered {}, kept {}, compares sorting them {} (front2 tables/recorder.rs)", reads.offered, reads.kept, reads.sort_compares)?;
        // The floor is 1.0 offered per kept (each question distinct, each cell offered once).
        let per_kept = ratio(reads.offered, reads.kept);
        write!(into, "bodies: reads answered from the run memo {} (not offered), met by the filter {}, kept under a whole names read {}; {per_kept:.2} offered per kept (floor 1.00); most offered by question:", reads.memo, reads.filtered, reads.covered)?;
        let (most, shown) = reads.most_offering(10);
        for &(slot, n) in &most[..shown] {
            write!(into, " {} {n};", blaze_ladder::front2::tables::recorder::ReadTally::kind_name(slot))?;
        }
        writeln!(into)?;
        writeln!(into, "bodies: expansion origin columns opened {} (once per expansion asked per stretch: front2 source.rs `Records::text_marks`)", self.seeds.origins_opened)?;
        writeln!(into, "bodies: expansion text record demands {}, distinct keys {} (engine_bodies.rs `StoreSnapshot::get`)", self.expansion_demands, self.expansion_keys)?;
        // What `blaze run` builds from (blaze-typeck checked_record.rs): a clean body with no
        // record is one `run` must check a second time (floor 0).
        writeln!(
            into,
            "bodies: typed records put {} ({} bytes); bodies clean with no typed record {} (floor 0)",
            self.typed_puts,
            self.typed_bytes,
            self.untyped_clean,
        )?;
        if self.d189_held_bodies > 0 {
            writeln!(into, "bodies: d189 held bodies matched {}", self.d189_held_bodies)?;
        }
        for (ns, _, file) in checked.iter().take(10) {
            let path = reported_path(outlined, *file);
            writeln!(into, "bodies: slow  {:>9} us  {path}", ns / 1000)?;
        }
        // The most one body grew its stretch's frame by, and which body (the frame's cap is
        // `BODIES_FRAME`; a stretch ends past `STRETCH_FULL`).
        if let Some(most) = self.ran.iter().max_by(|a, b| a.bytes.cmp(&b.bytes).then(b.name.cmp(&a.name))).filter(|one| one.bytes > 0) {
            let path = reported_path(outlined, most.file);
            let used_up = self.ran.iter().filter(|one| matches!(one.said(), Some(Said::FrameUsedUp { .. }))).count();
            writeln!(into, "bodies: largest frame a body used: {} bytes, `{}` in {path} (of {BODIES_FRAME} reserved a stretch, a stretch ends past {STRETCH_FULL}); {used_up} body(ies) used one up", most.bytes, most.label)?;
        }
        // What the bodies left in their stretches' frames, summed (the guard's line).
        crate::engine_memory::BodyFrames::of(self.ran.iter().map(|one| (one.bytes, one.stretch, one.label))).line(into);
        Ok(())
    }
}

/// A body task's row, built here alone: whatever runs the check (a phase's run, the `Ready`
/// driver's worker, D187), a made row and a failed one (a refusal, a panic, a frame's limit)
/// are these two calls, never a hand-built [`Done`].
pub(crate) struct Outcome;

impl Outcome {
    /// The row the check made: its verdict `out`, the cells it defines, what it read and its
    /// findings; `failed` when the body failed by a read (a head with no frozen head).
    pub(crate) fn made<'a>(task: &Task, out: ContentId, defines: SVec<'a, (Cell, ContentId)>, reads: SVec<'a, (CellId, ContentId)>, findings: u32, failed: bool) -> Done<'a> {
        Done { name: task.planned.name, key: task.key, out, defines, reads, findings, failed }
    }

    /// A failed row and how it stands: on its reads while it has any (it is entered again when
    /// one moves), else owed to the next request (a panic, a frame's limit, a refusal before
    /// any read): a failed row on no read would stand on nothing (rule 3).
    pub(crate) fn failed<'a>(task: &Task, reads: SVec<'a, (CellId, ContentId)>, alloc: SharedAlloc<'a>) -> (Done<'a>, Stands) {
        let stands = if reads.is_empty() { Stands::OwedNextRequest } else { Stands::ByReads };
        (Done { reads, ..crate::engine_tasks::failed(task, alloc) }, stands)
    }

    /// A failed row on no read: owed to the next request (a panic, a frame's limit).
    pub(crate) fn owed<'a>(task: &Task, alloc: SharedAlloc<'a>) -> (Done<'a>, Stands) {
        Outcome::failed(task, SVec::new_in(alloc), alloc)
    }
}

/// What every run reads: all read-only, and shared across the phase's workers when `R` is
/// `Sync` (the phase path's [`View`]). Today's digests are read through blaze-engine's
/// [`CellDigests`] alone (by [`Shared::reads`]; [`row_of`], [`widen`]), never a concrete view:
/// the phase driver's [`View`], or the `Ready` driver's recorded host, one body on the thread
/// that runs it (engine_ready_check.rs `HostCells`, D187).
struct Shared<'s, 'v, 'f, 'r, R: ?Sized + CellDigests> {
    runner: &'s BodyRunner<'v, 'f, 'r>,
    reads: &'s R,
    source: Option<&'s dyn blaze_ladder::front2::buckets::ShelfSource>,
}

impl<'v, 'f, 'r, R: ?Sized + CellDigests> core::ops::Deref for Shared<'_, 'v, 'f, 'r, R> {
    type Target = BodyRunner<'v, 'f, 'r>;

    fn deref(&self) -> &Self::Target {
        self.runner
    }
}

impl<R: ?Sized + CellDigests> Shared<'_, '_, '_, '_, R> {
    fn missing_data(&self, label: &str, path: &str, id: CellId) -> Option<&'static str> {
        (self.reads.row_failed(id.of) != Some(false)).then(|| {
            leak(self.heap.alloc(), format_args!("body `{label}` read `{path}` without an available FileItems record"))
        })
    }

    /// A recorder that filled, or a fact with no cell, cannot certify its prefix. Names
    /// records alone miss edits inside an existing item (FileItems::SURFACE did not move).
    /// Cover each checkout file in the scope, the graph, names, impl tables, script and
    /// holder selection. Includes can lie outside those files, even when read at ABSENT.
    /// Build this proof outside both worker frames so exhausting either can still file it.
    fn refused_scope<'a>(&self, one: &One<'_>, group: &Group<'_, '_>, extra: impl Iterator<Item = CellId>, alloc: SharedAlloc<'a>) -> Done<'a> {
        let whole = |of| CellId { of, cell: WHOLE };
        let mut cells = Vec::new_in(self.heap.alloc());
        cells.push(whole(Name::unit_graph()));
        cells.extend(group.scope.iter().copied().map(whole));
        cells.extend(group.script.map(whole));
        for key in group.crates.keys() {
            cells.push(self.grains.place(whole(blaze_ladder::front2::buckets::impl_tables_name(key)), false));
            let prefix = key.prefix();
            let at = self.heads.partition_point(|file| file.prefix < prefix);
            cells.extend(self.heads[at..].iter().take_while(|file| file.prefix == prefix).map(|file| whole(file.slot)));
        }
        cells.extend_from_slice(one.held);
        cells.extend(extra);
        cells.sort_unstable();
        cells.dedup();
        let mut reads = SVec::with_capacity_in(cells.len(), alloc);
        reads.extend(cells.iter().map(|id| (*id, self.reads.cell(id))));
        Outcome::failed(&one.task, reads, alloc).0
    }
}

/// Clock-backed internal [`Gauge`] for `Cost`: reports the 7 `cost::Part` exclusive timing
/// buckets (`setup`, `lower`, `heads`, `rounds`, `impls`, `borrows`, `reads`) into `.blaze/profile.txt`.
struct BodyGauge<'c> {
    clock: &'c Clock,
}

#[inline]
fn placed_cell_of(id: CellId) -> PlacedCell {
    PlacedCell { kind: id.of.kind.wire_byte(), subject: id.of.subject.0, cell: id.cell.0 }
}

/// Only the body keyer produces these tags. The bulk widening probe is metadata and
/// must never reach the recorder as a dependency.
#[inline]
fn retained_cell_id(placed: PlacedCell) -> Result<CellId, EvalReadError> {
    let kind = Kind::from_wire_byte(placed.kind).ok_or(EvalReadError::InvalidKind(placed.kind))?;
    Ok(CellId { of: Name::new(kind, ContentId(placed.subject)), cell: Cell(placed.cell) })
}

/// A graph cell can certify both names and impls. A scope record can only certify
/// names and source reads. Even in that case the impl record has a different producer.
#[derive(Clone, Copy)]
enum CertifiedTarget {
    FrozenGraph(CellId),
    ScopeWhole(CellId),
    ImplWhole(CellId),
}

impl CertifiedTarget {
    fn cell(self) -> CellId {
        match self {
            Self::FrozenGraph(cell) | Self::ScopeWhole(cell) | Self::ImplWhole(cell) => cell,
        }
    }
}

#[derive(Clone, Copy)]
struct CertifiedCrate {
    key16: [u8; 16],
    names: u32,
    tables: Option<u32>,
}

#[derive(Clone, Copy)]
struct FrozenEntry {
    slot: u32,
    cell: CellId,
}

impl FrozenEntry {
    fn coarse(self) -> CoarseRead {
        CoarseRead { slot: self.slot, placed: placed_cell_of(self.cell) }
    }
}

/// Immutable member-group directory. Ordinals identify complete CellIds, so even
/// graphs without per-crate cells share a single bit for UnitGraph::WHOLE.
struct FrozenScope<'a> {
    /// Owners resolve even ambiguous prefixes to the first crate in reader order.
    /// Certification below instead excludes all ambiguous prefixes.
    first_by_prefix: crate::engine_heads::FirstByPrefix,
    by_prefix: blaze_hash::Map<u64, CertifiedCrate, blaze_hash::BuildKeyHasher, SharedAlloc<'a>>,
    targets: Vec<CertifiedTarget, SharedAlloc<'a>>,
    target_count: u32,
}

impl<'a> FrozenScope<'a> {
    #[cfg(test)]
    fn new<'n, S: NamesSource<'n>>(
        records: S,
        grains: &ReadGrains<'_>,
        subjects: &crate::engine_heads::Subjects,
        alloc: blaze_own::Alloc<'a>,
    ) -> Self {
        Self::for_stretch(records, grains, subjects, None, alloc).unwrap_or_else(|e| panic!("test scope fits u32: {e:?}"))
    }

    fn for_stretch<'n, S: NamesSource<'n>>(
        records: S,
        grains: &ReadGrains<'_>,
        subjects: &crate::engine_heads::Subjects,
        own: Option<[u8; 8]>,
        alloc: blaze_own::Alloc<'a>,
    ) -> Result<Self, &'static str> {
        let crate_count = records.crate_count();
        let shared = SharedAlloc::global();
        let mut first_by_prefix = blaze_hash::Map::with_capacity_and_hasher_in(crate_count, blaze_hash::BuildKeyHasher::default(), shared);
        let mut keys = with alloc = alloc {
            let mut keys = crate::guarded::Scratch::with_capacity(crate_count);
            keys.extend_from_iter((0..crate_count).filter_map(|k| {
                let key = records.crate_key(k)?;
                let prefix = u64::from_ne_bytes(key.prefix());
                first_by_prefix.entry(prefix).or_insert(k);
                Some((prefix, key))
            }));
            keys
        };
        keys.sort_unstable_by_key(|&(prefix, _)| prefix);
        let capacity = crate_count.min(usize::try_from(grains.frozen_count()).unwrap_or(crate_count));
        let mut by_prefix = blaze_hash::Map::with_capacity_and_hasher_in(capacity, blaze_hash::BuildKeyHasher::default(), shared);
        let mut targets = Vec::with_capacity_in(capacity, shared);
        let mut ordinals = blaze_hash::HashMap::<CellId, u32, _>::with_capacity_in(capacity, alloc);
        let mut target_count = 0u32;
        let mut intern = |target: CertifiedTarget| -> Result<u32, &'static str> {
            let id = target.cell();
            if let Some(&slot) = ordinals.get(&id) {
                return Ok(slot);
            }
            let slot = target_count;
            target_count = target_count.checked_add(1).ok_or("too many certified body read targets")?;
            targets.push(target);
            ordinals.insert(id, slot);
            Ok(slot)
        };
        for i in 0..keys.len() {
            let (prefix_u64, key) = keys[i];
            let prefix = key.prefix();
            if prefix == blaze_scope::BUILTIN_PREFIX || Some(prefix) == own
                || (i > 0 && keys[i - 1].0 == prefix_u64)
                || keys.get(i + 1).map_or(false, |&(p, _)| p == prefix_u64)
            {
                continue;
            }
            // A member signature is owned by its outlined file. Never widen it
            // on the strength of a coarse names row alone (Rule 21).
            let at = subjects.partition_point(|row| row.prefix < prefix);
            if subjects.get(at).map_or(false, |row| row.prefix == prefix) {
                continue;
            }
            let mut key16 = [0u8; 16];
            key16.copy_from_slice(&key.0.0[..16]);
            let signature = CellId { of: blaze_ladder::front2::tables::head::signature_name(key16), cell: WHOLE };
            let Some(id) = grains.place_signature(&signature) else { continue };
            let (names, tables) = if let Some(frozen) = grains.frozen_by_prefix(prefix) {
                if frozen.key16 != key16 || frozen.graph_cell != id || id.of.kind != Kind::UnitGraph {
                    continue;
                }
                let slot = intern(CertifiedTarget::FrozenGraph(id))?;
                (slot, frozen.tables_frozen.then_some(slot))
            } else {
                let scope = CellId { of: blaze_drive::key::crate_scope_name(&key), cell: WHOLE };
                if id != scope {
                    continue;
                }
                let names = intern(CertifiedTarget::ScopeWhole(scope))?;
                // Probe a non-WHOLE cell. Passing WHOLE itself would also match
                // a fine-grained table whose placement is the identity.
                let of = blaze_ladder::front2::buckets::impl_tables_name(key);
                let whole = CellId { of, cell: WHOLE };
                let tables = (grains.place(CellId { of, cell: Cell([1; 16]) }, false) == whole)
                    .then(|| intern(CertifiedTarget::ImplWhole(whole))).transpose()?;
                (names, tables)
            };
            by_prefix.insert(prefix_u64, CertifiedCrate { key16, names, tables });
        }
        Ok(Self { first_by_prefix, by_prefix, targets, target_count })
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.targets.is_empty()
    }

    #[inline]
    fn len_u32(&self) -> u32 {
        self.target_count
    }

    #[inline]
    fn contains_prefix(&self, prefix: [u8; 8]) -> bool {
        self.by_prefix.get(&u64::from_ne_bytes(prefix)).is_some()
    }

    #[inline]
    fn target(&self, slot: u32) -> Option<FrozenEntry> {
        Some(FrozenEntry { slot, cell: self.targets.get(bstd::int::idx(slot))?.cell() })
    }

    #[inline]
    fn classify(&self, read: TableRead, fine_buckets: bool, lookup: impl FnOnce([u8; 8]) -> Option<CertifiedCrate>) -> Option<FrozenEntry> {
        if self.is_empty() {
            return None;
        }
        let slot = match read {
            TableRead::Names(cell) => lookup(cell.crate_prefix())?.names,
            TableRead::Impls { krate, .. } => {
                if fine_buckets || krate == [0u8; 16] {
                    return None;
                }
                let mut prefix = [0u8; 8];
                prefix.copy_from_slice(&krate[..8]);
                let entry = lookup(prefix)?;
                if entry.key16 != krate {
                    return None;
                }
                entry.tables?
            }
            TableRead::Head { item, .. } => {
                let mut prefix = [0u8; 8];
                prefix.copy_from_slice(&item[..8]);
                lookup(prefix)?.names
            }
            TableRead::Signature { key } | TableRead::Text { key } => lookup(key.crate_prefix())?.names,
            TableRead::File { krate, .. } => lookup(krate)?.names,
        };
        self.target(slot)
    }

    #[inline]
    fn entry_for_read(&self, read: TableRead, fine_buckets: bool) -> Option<FrozenEntry> {
        self.classify(read, fine_buckets, |prefix| self.by_prefix.get(&u64::from_ne_bytes(prefix)).copied())
    }

    #[inline]
    fn place_cell(&self, read: TableRead, fine_buckets: bool) -> Option<CellId> {
        self.entry_for_read(read, fine_buckets).map(|entry| entry.cell)
    }
}

/// Maximum distinct fine-grained `ImplBucket` cells retained per body for a foreign non-frozen
/// crate (workspace member dependency, path dep, script/proc-macro dep) before collapsing that
/// crate's impl reads to its single `ImplBucket::WHOLE` cell (Rules 21, 60, 62).
const FOREIGN_IMPL_WIDEN_THRESHOLD: u32 = 2;

/// Maximum distinct fine-grained `ImplBucket` cells retained per body for the body's own crate
/// before collapsing to `ImplBucket::WHOLE`, keeping fine local incrementality for normal edits
/// while bounding mega-functions.
const OWN_IMPL_WIDEN_THRESHOLD: u32 = 32;

#[derive(Clone, Copy)]
enum ForeignImplState {
    Fine { buckets: [[u8; 16]; bstd::int::idx(FOREIGN_IMPL_WIDEN_THRESHOLD)], len: u8 },
    Widened,
}

/// Per-body adaptive `ImplBucket` read widener for non-frozen crates (`!fine_buckets`).
///
/// Tracks distinct fine-grained `ImplBucket` cells per non-frozen crate up to
/// [`FOREIGN_IMPL_WIDEN_THRESHOLD`] (foreign workspace/path deps) or [`OWN_IMPL_WIDEN_THRESHOLD`]
/// (the body's own crate). Once a crate exceeds its threshold — or observes [`WHOLE`] directly —
/// every subsequent `ImplBucket` read of that crate collapses in O(1) to `CellId { of, cell: WHOLE }`,
/// bounding both `Recorder` scratch memory and kept `Done::reads` rows while remaining 100% sound
/// (Rule 21: `ImplBucket::WHOLE` hashes the crate's directory and `NoImplsOf`, so any added,
/// removed, or modified impl moves `WHOLE`).
struct ImplBucketWidener<'w> {
    own_tables: Option<Name>,
    own_widened: bool,
    own_buckets: crate::guarded::Scratch<'w, [u8; 16]>,
    foreign: crate::guarded::Guarded<'w, blaze_hash::cap::Map<Name, ForeignImplState, blaze_hash::BuildKeyHasher>>,
    last_widened: Option<Name>,
    collapsed: u64,
}

impl<'w> ImplBucketWidener<'w> {
    fn new(own_tables: Option<Name>, alloc: blaze_own::Alloc<'w>) -> Self {
        Self {
            own_tables,
            own_widened: false,
            own_buckets: with alloc = alloc { crate::guarded::Scratch::new() },
            foreign: crate::guarded::guard(blaze_hash::cap::Map::with_hasher(blaze_hash::BuildKeyHasher::default()), alloc),
            last_widened: None,
            collapsed: 0,
        }
    }

    #[inline]
    fn collapsed(&self) -> u64 {
        self.collapsed
    }

    #[inline]
    fn entry_count(&self) -> u64 {
        let own = if self.own_widened { 1 } else { self.own_buckets.len().widen_to::<u64>() };
        let mut foreign = 0u64;
        for &state in self.foreign.0.values() {
            foreign = foreign.saturating_add(match state {
                ForeignImplState::Widened => 1,
                ForeignImplState::Fine { len, .. } => u64::from(len),
            });
        }
        own.saturating_add(foreign)
    }

    /// Set union with WHOLE as the absorbing element. Finalization and live
    /// recording share the same threshold and duplicate treatment.
    fn observe_placed(&mut self, of: Name, bucket: [u8; 16]) {
        self.union_bucket(of, bucket);
    }

    #[inline]
    fn is_widened(&self, of: Name) -> bool {
        if Some(of) == self.own_tables {
            return self.own_widened;
        }
        if self.last_widened == Some(of) {
            return true;
        }
        matches!(self.foreign.0.get(&of), Some(ForeignImplState::Widened))
    }

    #[inline]
    fn mark_widened(&mut self, of: Name) {
        if Some(of) == self.own_tables {
            self.own_widened = true;
            self.own_buckets.clear();
        } else {
            let alloc = self.foreign.1;
            with alloc = alloc { self.foreign.0.insert(of, ForeignImplState::Widened); }
            self.last_widened = Some(of);
        }
    }

    fn observe(&mut self, of: Name, bucket: [u8; 16]) -> Cell {
        let cell = self.union_bucket(of, bucket);
        if cell == WHOLE && bucket != WHOLE.0 {
            self.collapsed = self.collapsed.saturating_add(1);
        }
        cell
    }

    fn union_bucket(&mut self, of: Name, bucket: [u8; 16]) -> Cell {
        if bucket == WHOLE.0 {
            self.mark_widened(of);
            return WHOLE;
        }
        if Some(of) == self.own_tables {
            if self.own_widened {
                return WHOLE;
            }
            if self.own_buckets.as_slice().contains(&bucket) {
                return Cell(bucket);
            }
            let limit = bstd::int::idx(OWN_IMPL_WIDEN_THRESHOLD);
            if self.own_buckets.len() < limit {
                let alloc = self.foreign.1;
                with alloc = alloc {
                    if self.own_buckets.capacity() == 0 {
                        self.own_buckets.reserve_exact(limit);
                    }
                    self.own_buckets.push(bucket);
                }
                return Cell(bucket);
            }
            self.own_widened = true;
            self.own_buckets.clear();
            return WHOLE;
        }
        if self.last_widened == Some(of) {
            return WHOLE;
        }
        let alloc = self.foreign.1;
        match self.foreign.0.get_mut(&of) {
            Some(ForeignImplState::Widened) => {
                self.last_widened = Some(of);
                WHOLE
            }
            Some(state @ ForeignImplState::Fine { .. }) => {
                let ForeignImplState::Fine { buckets, len } = state else {
                    return WHOLE;
                };
                let count = usize::from(*len);
                if buckets.get(..count).map_or(false, |seen| seen.contains(&bucket)) {
                    return Cell(bucket);
                }
                if let Some(slot) = buckets.get_mut(count) {
                    *slot = bucket;
                    *len = len.saturating_add(1);
                    return Cell(bucket);
                }
                *state = ForeignImplState::Widened;
                self.last_widened = Some(of);
                WHOLE
            }
            None => {
                let mut buckets = [[0u8; 16]; bstd::int::idx(FOREIGN_IMPL_WIDEN_THRESHOLD)];
                buckets[0] = bucket;
                with alloc = alloc { self.foreign.0.insert(of, ForeignImplState::Fine { buckets, len: 1 }); }
                Cell(bucket)
            }
        }
    }

    fn emit_into(&self, wide: &mut DistinctIds<'_>, mem: &mut BodyMem) {
        if let Some(own) = self.own_tables {
            if self.own_widened {
                mem.place(wide, CellId { of: own, cell: WHOLE });
            } else {
                for &bucket in self.own_buckets.iter() {
                    mem.place(wide, CellId { of: own, cell: Cell(bucket) });
                }
            }
        }
        for (&of, &state) in self.foreign.0.iter() {
            match state {
                ForeignImplState::Widened => mem.place(wide, CellId { of, cell: WHOLE }),
                ForeignImplState::Fine { buckets, len } => {
                    for &bucket in buckets.iter().take(usize::from(len)) {
                        mem.place(wide, CellId { of, cell: Cell(bucket) });
                    }
                }
            }
        }
    }
}

struct BodyReadKeyer<'g, 'ga, 'fs, 't, 'n, 'a, 'w> {
    grains: &'g ReadGrains<'ga>,
    frozen: &'g FrozenScope<'fs>,
    frozen_seen: &'g crate::engine_scope_reads::FrozenCrateBitset<'w>,
    /// 1-slot MRU cache `(prefix_u64, entry)` so consecutive reads into `core`/`alloc`/`std`
    /// resolve in a single `u64` compare with zero hashing.
    last_frozen: core::cell::Cell<Option<(u64, Option<CertifiedCrate>)>>,
    /// Distinct fine-grained reads into frozen crates that hit an already-set bit in
    /// `frozen_seen` and short-circuited in O(1) without touching `ReadIds`.
    frozen_collapsed: core::cell::Cell<u64>,
    fine_buckets: bool,
    /// When `Some(own_prefix)` (`ScopeReadsAs::Interface`), projects `NameCell::{Binding, Module,
    /// Textual}` and crate-meta cells onto `InterfaceCell::{ModNames, ModExports, CrateMeta}`.
    interface_own: Option<[u8; 8]>,
    /// Optional per-body adaptive `ImplBucket` widener for non-frozen crates (`!fine_buckets`).
    impl_widener: Option<&'g core::cell::RefCell<ImplBucketWidener<'w>>>,
    ids: core::cell::RefCell<&'g mut ReadIds<'t, 'n, 'a>>,
}

impl<'g, 'ga, 'fs, 't, 'n, 'a, 'w> BodyReadKeyer<'g, 'ga, 'fs, 't, 'n, 'a, 'w> {
    fn new(
        grains: &'g ReadGrains<'ga>,
        frozen: &'g FrozenScope<'fs>,
        frozen_seen: &'g crate::engine_scope_reads::FrozenCrateBitset<'w>,
        fine_buckets: bool,
        ids: &'g mut ReadIds<'t, 'n, 'a>,
    ) -> Self {
        Self {
            grains,
            frozen,
            frozen_seen,
            last_frozen: core::cell::Cell::new(None),
            frozen_collapsed: core::cell::Cell::new(0),
            fine_buckets,
            interface_own: None,
            impl_widener: None,
            ids: core::cell::RefCell::new(ids),
        }
    }

    fn with_interface_own(mut self, own_prefix: Option<[u8; 8]>) -> Self {
        self.interface_own = own_prefix;
        self
    }

    fn with_impl_widener(mut self, widener: &'g core::cell::RefCell<ImplBucketWidener<'w>>) -> Self {
        self.impl_widener = Some(widener);
        self
    }

    #[inline]
    fn frozen_collapsed(&self) -> u64 {
        self.frozen_collapsed.get()
    }

    #[inline]
    fn lookup_frozen(&self, prefix: [u8; 8]) -> Option<CertifiedCrate> {
        if self.frozen.is_empty() {
            return None;
        }
        let key = u64::from_ne_bytes(prefix);
        if let Some((last_key, entry)) = self.last_frozen.get() {
            if last_key == key {
                return entry;
            }
        }
        let entry = self.frozen.by_prefix.get(&key).copied();
        self.last_frozen.set(Some((key, entry)));
        entry
    }

    #[inline]
    fn match_frozen(&self, read: TableRead) -> Option<FrozenEntry> {
        self.frozen.classify(read, self.fine_buckets, |prefix| self.lookup_frozen(prefix))
    }

    fn place_uncertified(&self, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
        if matches!(read, TableRead::Head { .. } | TableRead::Signature { .. } | TableRead::Text { .. } | TableRead::File { .. }) {
            // Owners::place and source_read resolve member reads at item/file grain.
            return Ok(None);
        }
        let Some(mut id) = self.ids.borrow_mut().id(read)? else { return Ok(None) };
        project_interface_read(&mut id, read, self.interface_own);
        Ok(Some(placed_cell_of(self.grains.place(id, self.fine_buckets))))
    }
}

/// Single source of truth for projecting a `TableRead::Names` cell onto its `InterfaceCell`
/// under `ScopeReadsAs::Interface` (Rule 30): used both at recording time (`BodyReadKeyer::key`,
/// where `Recorder` deduplicates by `PlacedCell`) and at placement time (`EvalReadError::place`)
/// so the placed `CellId` matches the deduplication key and `collect_mod_blooms`.
fn project_interface_read(id: &mut CellId, read: TableRead, interface_own: Option<[u8; 8]>) {
    if let (Some(own_prefix), TableRead::Names(cell)) = (interface_own, read) {
        if !matches!(
                cell,
                blaze_scope::names_cells::NameCell::Root { .. }
                    | blaze_scope::names_cells::NameCell::Files { .. }
            ) {
            if let Some(projected) = crate::engine_scope_reads::project_interface_cell(own_prefix, cell) {
                id.cell = projected;
            }
        }
    }
}

impl ReadKeyer for BodyReadKeyer<'_, '_, '_, '_, '_, '_, '_> {
    fn keeps_item_keys(&self) -> bool {
        // ScopeWhole intercepts item reads even in a stretch without frozen crates.
        self.frozen.is_empty()
    }

    #[inline]
    fn coarse_key(&self, read: TableRead) -> Option<CoarseRead> {
        self.match_frozen(read).map(FrozenEntry::coarse)
    }

    #[inline]
    fn coarse_binding(&self, module: ItemKey, _ns: blaze_surface::Namespace, _name: &str) -> Option<CoarseRead> {
        let entry = self.lookup_frozen(module.crate_prefix())?;
        Some(self.frozen.target(entry.names)?.coarse())
    }

    // Cached slices must depend only on the stretch. Never consult or update a
    // particular entry's bucket set while constructing them.
    fn bulk_key(&self, _: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
        if let TableRead::Impls { krate, bucket } = read {
            if krate == [0; 16] && bucket == ImplShelf::WIDEN_PROBE {
                // The cached policy belongs to the stretch, even before any entry has a widener.
                return Ok((!self.fine_buckets).then(|| ImplShelf::encode_widen_limits(
                    Kind::ImplBucket.wire_byte(),
                    FOREIGN_IMPL_WIDEN_THRESHOLD,
                    OWN_IMPL_WIDEN_THRESHOLD,
                )));
            }
        }
        if let Some(entry) = self.match_frozen(read) {
            return Ok(Some(placed_cell_of(entry.cell)));
        }
        self.place_uncertified(read)
    }

    fn key(&self, _: Tables<'_, '_>, read: TableRead) -> Result<Option<PlacedCell>, TaskError> {
        let mut placed = if let Some(entry) = self.match_frozen(read) {
            if self.frozen_seen.test_and_set(entry.slot) {
                self.frozen_collapsed.set(self.frozen_collapsed.get().saturating_add(1));
            }
            placed_cell_of(entry.cell)
        } else {
            let Some(cell) = self.place_uncertified(read)? else { return Ok(None) };
            cell
        };
        if !self.fine_buckets
            && placed.kind == Kind::ImplBucket.wire_byte()
            && placed.subject != ABSENT.0
        {
            if let Some(widener) = self.impl_widener {
                let of = Name::new(Kind::ImplBucket, ContentId(placed.subject));
                placed.cell = widener.borrow_mut().observe(of, placed.cell).0;
            }
        }
        Ok(Some(placed))
    }
}

impl Gauge for BodyGauge<'_> {
    #[inline]
    fn now_ns(&self) -> u64 {
        crate::engine_times::ns(self.clock.now().since_start())
    }

    #[inline]
    fn bytes(&self) -> u64 {
        0
    }
}

/// What a seed's freeze error says of the head a body needed ([`unmade_head`]).
enum Unmade {
    /// The head of this cell could not be made: the body is not checked, its note naming it.
    Head(Want),
    /// A head could not be made and the error names no cell of an item (an anonymous
    /// constant's key): not checked, its note the error.
    Unnamed,
    /// The engine's own inconsistency, not the head's: the body's failure.
    Engine,
}

/// The head a seed's freeze could not make, by the error's kind. Every variant is named (no
/// `_` arm), so a new one is classed here when it is added (rule 76).
fn unmade_cell(error: &FreezeError) -> Unmade {
    let Some(failure) = error.failure() else { return Unmade::Engine };
    match failure {
        FreezeFailure::Fill { want, .. }
        | FreezeFailure::Head { want, .. }
        | FreezeFailure::Const { want, .. }
        | FreezeFailure::Record { want, .. }
        | FreezeFailure::TooBig { want, .. }
        | FreezeFailure::NoText { want }
        | FreezeFailure::Steps { want, .. } => Unmade::Head(*want),
        // The body read this cell. Its retained direct need may lead to a different root.
        FreezeFailure::Again { want, .. } => Unmade::Head(*want),
        // A member's head not frozen for this body's unit (engine_seeds.rs `StretchHeads`):
        // seeded as `SeedError::NotInItsUnit`/`NoMemberCell`, here only as its kind.
        FreezeFailure::NotTheirs { want, .. } => Unmade::Head(*want),
        FreezeFailure::TooDeep { outermost, .. } => Unmade::Head(*outermost),
        FreezeFailure::NoWant { .. } => Unmade::Unnamed,
        // A cell asked that is no cell, bytes that do not read, or the driver's own signal
        // escaping it: faults of the engine, never of the project's head.
        FreezeFailure::OwnerScope { .. } | FreezeFailure::NotACell { .. } | FreezeFailure::Read { .. } => Unmade::Engine,
    }
}

/// Explain an ask using the same root for its words and its counter. Direct errors from
/// outside the freezer (for example, a failed import) are still classed by the caller.
pub(crate) fn unmade_head<E>(
    asked: Want,
    step: impl FnMut(Want) -> Option<Step>,
    label: impl Fn(Want) -> &'static str,
    tally: &mut crate::engine_seeds::SeedTally,
    scratch: impl core::alloc::Allocator + Copy,
    g: blaze_own::Alloc<'static>,
) -> Said<E> {
    let cause = root_cause(asked, step, &label, scratch, g);
    if cause.kind == RootKind::Constant {
        tally.refused_const = tally.refused_const.saturating_add(1);
    }
    let words = leak(g, format_args!("not checked because the head of `{}` it reads could not be frozen: {}", label(asked), cause.words));
    match cause.kind {
        RootKind::Engine => Said::Refused(words),
        RootKind::Head | RootKind::Constant => Said::Unchecked { why: words, calls: &[] },
    }
}

/// A root in the stretch's freezer. Its first publication has the words used to group
/// dependency heads across workers. Even past the publication cap the source can explain it.
fn seed_cause<'n>(
    cell: Want,
    failure: CellFailure<'_>,
    table: Option<&crate::engine_seeds::RequestTable<'_>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    grouped: &mut Option<crate::engine_seeds::FirstFailure>,
    g: blaze_own::Alloc<'static>,
) -> Step {
    use crate::engine_seeds::FirstFailed;
    let CellFailure::Own(error) = failure else { return Step::retained(cell, failure, records, g) };
    let cause = match table.map(|table| table.first_failure(cell)) {
        Some(FirstFailed::Kept(first)) => {
            let cause = Cause::from_reason(error, first.why, records, g);
            if cause.kind != RootKind::Engine {
                *grouped = Some(first);
            }
            cause
        }
        Some(FirstFailed::PastCap { kept }) => {
            let mut cause = Cause::own(error, records, g);
            cause.words = leak(g, format_args!("{} (the request's table of {kept} failed heads is full)", cause.words));
            cause
        }
        Some(FirstFailed::None) | None => {
            let mut cause = Cause::own(error, records, g);
            cause.words = leak(g, format_args!("{} (the request has no entry for the stretch's failed head)", cause.words));
            cause
        }
    };
    Step::End(cell, cause)
}

/// A stretch's frame past this many bytes takes no further body: the next body opens its
/// records into a new frame. A body's local items' rows live in the frame until the records go
/// (`check_body` borrows them for the records' lifetime; no question copies into it any more:
/// front2 source.rs `Records::walk`, `VariantRows`), so a frame is reset by ending its stretch, never per body; half the reserve leaves the next body the
/// other half (tempo, g124650: three 32-body runs used up the whole 1 GiB in one frame).
const STRETCH_FULL: usize = BODIES_FRAME / 2;

/// One completed work item from a work-stealing Bodies worker, tagged with its original index
/// `at` in `0..runs.len()` so the coordinator reassembles results in deterministic order (rule 25).
struct ItemDone<'a, 'b, 'f> {
    at: usize,
    out: Buffer<'a>,
    ran: SVec<'b, Ran<'f>>,
    run_out: RunOut<'b>,
    span: (u64, u64),
}

impl<'a, 'b, 'f> ItemDone<'a, 'b, 'f> {
    fn new(at: usize, len: usize, clock: &Clock, alloc: SharedAlloc<'a>, at_phase: SharedAlloc<'b>) -> Self {
        // Filing a refusal must work even when the allocation for the successful row failed.
        // Each body consumes at most one slot in each of these four lists.
        let mut out = Buffer::new_in(alloc);
        out.done.reserve_exact(len);
        out.owed.reserve_exact(len);
        let ran = SVec::with_capacity_in(len, at_phase);
        let mut run_out = RunOut::new(at_phase);
        run_out.notes.reserve_exact(len);
        let began = crate::engine_times::ns(clock.now().since_start());
        ItemDone { at, out, ran, run_out, span: (began, began) }
    }
}

/// Work carried across a stretch boundary by a stealing worker when either a stolen item belongs
/// to a different member group or a multi-body item was interrupted mid-batch by `STRETCH_FULL`
/// or an unwind.
enum Pending<'a, 'b, 'f> {
    Whole(usize),
    Partial { item: ItemDone<'a, 'b, 'f>, offset: usize },
}

/// Per-worker results accumulated without locks across a multi-item Bodies phase, wrapped in
/// [`CachePadded`] at its owner to eliminate false sharing across cores (rule 86).
struct WorkerOut<'a, 'b, 'f> {
    items: SVec<'b, ItemDone<'a, 'b, 'f>>,
    tally: crate::engine_seeds::SeedTally,
    setup: StretchSetup,
    frames: FramesHeld,
}

impl<'a, 'b, 'f> WorkerOut<'a, 'b, 'f> {
    fn new(at_phase: SharedAlloc<'b>) -> Self {
        WorkerOut {
            items: SVec::new_in(at_phase),
            tally: crate::engine_seeds::SeedTally::default(),
            setup: StretchSetup::default(),
            frames: FramesHeld::default(),
        }
    }
}

struct RunPriority {
    group: u32,
    cost: u64,
    key: Option<ItemKey>,
    at: usize,
    reachable: bool,
}

/// Take one run from the prepared order. A batch inherits its first body's demand
/// and member, so neither may change before the next run.
fn batch_len(bodies: impl Iterator<Item = (u32, bool, u64)>, limit: usize) -> usize {
    let mut bodies = bodies.take(limit);
    let Some((group, reachable, mut cost)) = bodies.next() else { return 0 };
    let mut len = 1;
    if cost < SINGLE_BODY_BYTES {
        for (member, demand, next) in bodies {
            if member != group || demand != reachable || next >= SINGLE_BODY_BYTES || cost.saturating_add(next) > TINY_BATCH_BYTES {
                break;
            }
            cost += next;
            len += 1;
        }
    }
    len
}

/// Every run, including a tiny batch, competes on the same global cursor.
/// Slots retain their original run ordinals for the deterministic merge.
struct RunQueues<'p> {
    priority: SVec<'p, (u32, usize)>,
    cursor: CachePadded<AtomicUsize>,
    // The mutex is invariant. Keep only owned indices behind it so a
    // stretch can shorten the borrow of the phase's priority slice.
    demand: Option<blaze_core::lock::Lock<BodyDemand<'static>>>,
}

/// A phase owns only its entered rows. Other phases and standing callers can
/// already have established demand, and implicit calls (notably drop glue)
/// need not have a callee column. Keep those obligations in priority order
/// behind the checked frontier. Each index and each alias chain is consumed once.
struct BodyDemand<'p> {
    by_item: blaze_hash::HashMap<blaze_typeck::ItemKey, usize, SharedAlloc<'p>>,
    aliases: SVec<'p, (usize, Option<usize>)>,
    admitted: SVec<'p, bool>,
    ready: SVec<'p, (u32, usize)>,
    next: usize,
    residual: usize,
}

/// The inline entry batch has no stealing queue. Preserve its typed calls
/// across Engine admission, indexed by checker identity rather than file rank.
pub(crate) type CheckedEdges = SharedSet<blaze_typeck::ItemKey, SharedAlloc<'static>>;

impl<'p> BodyDemand<'p> {
    fn new(count: usize, alloc: SharedAlloc<'p>) -> Self {
        Self {
            by_item: blaze_hash::HashMap::with_capacity_in(count, alloc),
            aliases: SVec::with_capacity_in(count, alloc),
            admitted: SVec::from_elem_in(false, count, alloc),
            ready: SVec::with_capacity_in(count, alloc),
            next: 0,
            residual: 0,
        }
    }

    fn index(&mut self, key: blaze_typeck::ItemKey, rank: usize) {
        let prior = self.by_item.insert(key, self.aliases.len());
        self.aliases.push((rank, prior));
    }

    fn admit(&mut self, run: (u32, usize)) {
        if let Some(false) = self.admitted.get_mut(run.1).map(|slot| core::mem::replace(slot, true)) {
            self.ready.push(run);
        }
    }

    fn discover(&mut self, key: blaze_typeck::ItemKey, priority: &[(u32, usize)]) {
        let mut link = self.by_item.remove(&key);
        while let Some(&(rank, prior)) = link.and_then(|slot| self.aliases.get(slot)) {
            if let Some(&run) = priority.get(rank) {
                self.admit(run);
            }
            link = prior;
        }
    }

    fn claim(&mut self, group: Option<u32>, priority: &[(u32, usize)]) -> Option<(u32, usize)> {
        // Every entered task owes a Done. While producers are busy, idle
        // workers can take any outstanding obligation. Once exhausted,
        // discovery can only name already claimed work.
        if self.next == self.ready.len() {
            while let Some(&run) = priority.get(self.residual) {
                self.residual += 1;
                if !*self.admitted.get(run.1)? {
                    self.admit(run);
                    break;
                }
            }
        }
        let run = *self.ready.get(self.next)?;
        if group.map_or(false, |wanted| wanted != run.0) {
            return None;
        }
        self.next += 1;
        Some(run)
    }
}

impl<'p> RunQueues<'p> {
    fn new(
        runs: &mut [RunPriority],
        g: blaze_own::Alloc<'static>,
        alloc: SharedAlloc<'p>,
    ) -> Result<Self, CliError> {
        // NodeId breaks equal-cost ties by member, ItemKey, then original run slot.
        runs.sort_unstable_by_key(|run| (run.group, run.key, run.at));
        let order = crate::engine_heads::ready_order(runs.iter().map(|run| (run.cost, run.reachable)), g)?;
        let mut priority = SVec::with_capacity_in(runs.len(), alloc);
        for at in order {
            let run = runs.get(at).ok_or(CliError::Text { what: "invalid body dispatch index" })?;
            priority.push((run.group, run.at));
        }
        Ok(Self { priority, cursor: CachePadded::new(AtomicUsize::new(0)), demand: None })
    }

    fn start_demand(&mut self, runs: &[&[One<'_>]], roots: &[Name], checked: Option<&CheckedEdges>, alloc: SharedAlloc<'static>) -> Result<(), CliError> {
        let mut demand = BodyDemand::new(runs.len(), alloc);
        let calls = checked.map(|set| set.pin());
        for (rank, &run) in self.priority.iter().enumerate() {
            let batch = runs.get(run.1).copied().ok_or(CliError::Text { what: "missing body demand run" })?;
            for one in batch {
                if roots.binary_search(&one.task.planned.name).is_ok()
                    || calls.as_ref().map_or(false, |set| one.asked.iter().any(|key| set.contains(key)))
                {
                    demand.admit(run);
                }
                for &key in one.asked {
                    demand.index(key, rank);
                }
            }
        }
        self.demand = Some(blaze_core::lock::Lock::new("engine.bodies.demand", demand));
        Ok(())
    }

    /// A warm stretch can keep its scratch only if the next global run belongs to it.
    fn next_in_group(&self, group: u32) -> Option<usize> {
        if let Some(demand) = &self.demand {
            return demand.lock().claim(Some(group), &self.priority).map(|run| run.1);
        }
        loop {
            let slot = self.cursor.load(Ordering::Relaxed);
            let &(member, at) = self.priority.get(slot)?;
            if member != group {
                return None;
            }
            if self.cursor.compare_exchange(slot, slot + 1, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                return Some(at);
            }
        }
    }

    fn claim_priority(&self) -> Option<(u32, usize)> {
        if let Some(demand) = &self.demand {
            return demand.lock().claim(None, &self.priority);
        }
        self.priority.get(self.cursor.fetch_add(1, Ordering::Relaxed)).copied()
    }
}

/// Deterministic LPT (Longest-Processing-Time-First) tail summary emitted into `.blaze/profile.txt`
/// so single-core straggler bodies surface immediately in `runs.last().bottlenecks()`.
#[derive(Clone, Copy, Debug, PartialEq)]
struct BodyLptTailStats {
    bodies_max_single_ms: f64,
    /// Ratio of the single slowest body to total phase wall time (`max_single_ns / wall_ns`).
    /// Approaches `1.0` when a single straggler body dominates the entire `Bodies` phase.
    bodies_lpt_tail_ratio: f64,
    /// Phase wall time divided by ideal parallel time (`wall_ns / (sum_cpu_ns / workers)`).
    wall_over_ideal: f64,
}

fn lpt_tail_stats(max_single_ns: u64, sum_cpu_ns: u64, wall_ns: u64, workers: NonZeroU32) -> BodyLptTailStats {
    let bodies_max_single_ms = metric(max_single_ns) / 1e6;
    let bodies_lpt_tail_ratio = if wall_ns == 0 { 0.0 } else { metric(max_single_ns) / metric(wall_ns) };
    let ideal_ns = metric(sum_cpu_ns) / f64::from(workers.get().max(1));
    let wall_over_ideal = if ideal_ns <= 0.0 { 0.0 } else { metric(wall_ns) / ideal_ns };
    BodyLptTailStats { bodies_max_single_ms, bodies_lpt_tail_ratio, wall_over_ideal }
}

/// Feeds bodies into [`run_stretch_with`]: either a fixed slice ([`run_bodies`], used by the
/// single-item fast path and the `Ready` driver) or a group-affinity LPT work-stealing worker
/// that reuses the current stretch for consecutive claims on the same member.
enum StretchDriver<'d, 'a, 'b, 'f> {
    Fixed {
        run: &'d [One<'f>],
        at: usize,
        out: &'d mut Buffer<'a>,
        ran: &'d mut SVec<'b, Ran<'f>>,
        run_out: &'d mut RunOut<'b>,
    },
    Stealing {
        group: u32,
        runs: &'d [&'d [One<'f>]],
        queues: &'d RunQueues<'d>,
        current: Option<(ItemDone<'a, 'b, 'f>, usize)>,
        worker_items: &'d mut SVec<'b, ItemDone<'a, 'b, 'f>>,
        worker_setup: &'d mut StretchSetup,
        pending: Option<Pending<'a, 'b, 'f>>,
    },
}

impl<'d, 'a, 'b, 'f> StretchDriver<'d, 'a, 'b, 'f> {
    fn queues(&self) -> Option<&'d RunQueues<'d>> {
        match self {
            StretchDriver::Fixed { .. } => None,
            StretchDriver::Stealing { queues, .. } => Some(*queues),
        }
    }

    fn group_id(&self) -> Option<u32> {
        match self {
            StretchDriver::Fixed { run, .. } => run.first().map(|one| one.group),
            StretchDriver::Stealing { group, .. } => Some(*group),
        }
    }

    /// Whether this stretch can check 2 or more body items and therefore benefits from reserving
    /// [`HEADS_STRETCH_FRAME`] (`StretchStore`) to reuse frozen heads across bodies. A 1-body
    /// incremental edit (`items <= 1`) skips the 512 MiB `mmap`/`munmap` completely.
    fn wants_stretch_store(&self, group_bodies: u32) -> bool {
        let remaining = match self {
            StretchDriver::Fixed { run, at, .. } => run.get(*at..),
            StretchDriver::Stealing { runs, current, .. } => {
                if group_bodies >= 2 {
                    return true;
                }
                current.as_ref().and_then(|(item, offset)| runs.get(item.at)?.get(*offset..))
            }
        };
        let mut count = 0usize;
        for one in remaining.unwrap_or_default() {
            count = count.saturating_add(one.items.len());
            if count >= 2 {
                return true;
            }
        }
        false
    }

    fn refuse_current<'s, R: ?Sized + CellDigests>(
        &mut self,
        why: &'static str,
        scope: Option<(&Shared<'s, '_, 'f, '_, R>, &Group<'_, '_>)>,
        local_mem: &mut LocalBodyMem<'s, 'f>,
        clock: &Clock,
        alloc: SharedAlloc<'a>,
    ) -> usize {
        let scoped = scope.map(|(shared, group)| (shared, group, local_mem));
        match self {
            StretchDriver::Fixed { run, at, out, ran, run_out } => {
                let took = refuse::<R>(run, why, scoped, out, ran, run_out, alloc);
                *at = took;
                took
            }
            StretchDriver::Stealing { runs, current, worker_items, .. } => {
                if let Some((mut item, offset)) = current.take() {
                    if let Some(rest) = runs.get(item.at).and_then(|r| r.get(offset..)) {
                        let _ = refuse::<R>(rest, why, scoped, &mut item.out, &mut item.ran, &mut item.run_out, alloc);
                    }
                    item.span.1 = crate::engine_times::ns(clock.now().since_start());
                    worker_items.push(item);
                }
                0
            }
        }
    }

    fn record_setup(&mut self, setup: StretchSetup) {
        match self {
            StretchDriver::Fixed { run_out, .. } => run_out.setup.add(setup),
            StretchDriver::Stealing { worker_setup, .. } => worker_setup.add(setup),
        }
    }

    fn next_body<R: ?Sized + CellDigests>(
        &mut self,
        taken: usize,
        frame_used: usize,
        shared: &Shared<'_, '_, '_, '_, R>,
        clock: &Clock,
        alloc: SharedAlloc<'a>,
        at_phase: SharedAlloc<'b>,
    ) -> Option<(&'d One<'f>, &mut Buffer<'a>, &mut SVec<'b, Ran<'f>>, &mut RunOut<'b>)> {
        match self {
            StretchDriver::Fixed { run, at, out, ran, run_out } => {
                if *at >= run.len() {
                    return None;
                }
                if taken > 0 && frame_used > STRETCH_FULL {
                    return None;
                }
                // The workers' scheduling point (engine_status.rs): stopped, the stretch ends, and
                // `run_bodies` refuses the rest.
                if taken > 0 && shared.board.stopping().is_some() {
                    return None;
                }
                let one = run.get(*at)?;
                *at += 1;
                Some((one, out, ran, run_out))
            }
            StretchDriver::Stealing { runs, group, queues, current, worker_items, pending, .. } => {
                loop {
                    let needs_next = match current.as_ref() {
                        None => true,
                        Some((item, offset)) => *offset >= runs.get(item.at).map_or(0, |r| r.len()),
                    };
                    if needs_next {
                        if let Some((mut item, _)) = current.take() {
                            item.span.1 = crate::engine_times::ns(clock.now().since_start());
                            worker_items.push(item);
                        }
                        if taken > 0 && frame_used > STRETCH_FULL {
                            return None;
                        }
                        if shared.board.stopping().is_some() {
                            return None;
                        }
                        let next_at = queues.next_in_group(*group)?;
                        let next_run = *runs.get(next_at)?;
                        *current = Some((ItemDone::new(next_at, next_run.len(), clock, alloc, at_phase), 0));
                        continue;
                    }
                    if taken > 0 && frame_used > STRETCH_FULL {
                        if let Some((item, offset)) = current.take() {
                            *pending = Some(if offset == 0 { Pending::Whole(item.at) } else { Pending::Partial { item, offset } });
                        }
                        return None;
                    }
                    if shared.board.stopping().is_some() {
                        if let Some((item, offset)) = current.take() {
                            let rem = runs.get(item.at).map_or(0, |r| r.len().saturating_sub(offset));
                            shared.board.refused(Stage::Bodies, u64::try_from(rem).unwrap_or(u64::MAX));
                        }
                        return None;
                    }
                    break;
                }
                let (item, offset) = current.as_mut()?;
                let one = runs.get(item.at).copied().and_then(|r| r.get(*offset))?;
                *offset += 1;
                Some((one, &mut item.out, &mut item.ran, &mut item.run_out))
            }
        }
    }

    fn after_body(&mut self, stopped: bool, clock: &Clock) -> bool {
        if !stopped {
            return false;
        }
        if let StretchDriver::Stealing { runs, current, worker_items, pending, .. } = self {
            if let Some((mut item, offset)) = current.take() {
                let len = runs.get(item.at).map_or(0, |r| r.len());
                if offset < len {
                    *pending = Some(Pending::Partial { item, offset });
                } else {
                    item.span.1 = crate::engine_times::ns(clock.now().since_start());
                    worker_items.push(item);
                }
            }
        }
        true
    }
}

/// Both caches belong to the worker heap. No item or stretch frame survives its
/// reset through these buffers. Only binding keys retain their contents.
struct WorkerReads {
    bindings: SharedBindingKeys,
    scratch: BodyReadScratch<'static>,
}

impl WorkerReads {
    fn new(heap: blaze_own::Alloc<'static>) -> Self {
        Self { bindings: SharedBindingKeys::new(heap), scratch: BodyReadScratch::new(heap) }
    }
}

/// Reserve all three frames in order and preserve the exact refusal for every driver.
fn reserve_body_frames(caps: WorkerFrameCaps, g: blaze_own::Alloc<'static>) -> Result<(Frame, blaze_ladder::front2::tables::head::FreezeScratch, Frame), &'static str> {
    let scratch = Frame::with_reserve(BODY_SCRATCH, bstd::mem::Tag::Diagnostics)
        .map_err(|why| leak(g, format_args!("its body scratch frame could not be reserved: {why} (engine_bodies.rs `BODY_SCRATCH`)")))?;
    let freeze = blaze_ladder::front2::tables::head::FreezeScratch::new(FREEZE_SCRATCH, caps.freeze_scratch_keep, bstd::mem::Tag::Infer)
        .map_err(|why| leak(g, format_args!("its dependency-head freeze scratch frame could not be reserved: {why} (engine_bodies.rs `FREEZE_SCRATCH`)")))?;
    let stretch = Frame::with_reserve(BODIES_FRAME, bstd::mem::Tag::Infer)
        .map_err(|why| leak(g, format_args!("its stretch frame could not be reserved: {why} (engine_bodies.rs `BODIES_FRAME`)")))?;
    Ok((scratch, freeze, stretch))
}

/// Long-lived Bodies worker. Keep one scratch frame for the phase and reuse the
/// stretch until a member change, the frame limit, or an unwind.
#[expect(clippy::too_many_arguments, reason = "a stealing worker's edge: each argument one handle of it")]
fn run_worker_stealing<'s, 'a, 'b, 'f, R: ?Sized + CellDigests>(
    cx: &Cx,
    shared: &Shared<'s, '_, 'f, '_, R>,
    runs: &[&[One<'f>]],
    queues: &RunQueues<'_>,
    clock: &Clock,
    worker: &mut WorkerOut<'a, 'b, 'f>,
    alloc: SharedAlloc<'a>,
    at_phase: SharedAlloc<'b>,
) {
    #[cfg(test)]
    crate::engine_check::stack_probe::at("run_bodies");
    let caps = WorkerFrameCaps::for_workers(usize::try_from(cx.workers()).unwrap_or(1).max(1));
    let (mut scratch, mut freeze_scratch, mut stretch) = match reserve_body_frames(caps, shared.heap.alloc()) {
        Ok(frames) => frames,
        Err(why) => loop {
            if shared.board.stopping().is_some() {
                return;
            }
            let Some((_, at)) = queues.claim_priority() else { return };
            let Some(&run) = runs.get(at) else { return };
            let mut item = ItemDone::new(at, run.len(), clock, alloc, at_phase);
            refuse::<R>(run, why, None, &mut item.out, &mut item.ran, &mut item.run_out, alloc);
            item.span.1 = crate::engine_times::ns(clock.now().since_start());
            worker.items.push(item);
        },
    };
    let mut body_mem = MergeBodyMem::new(&shared.board.bodies_mem);
    let mut worker_reads = WorkerReads::new(shared.heap.alloc());
    let mut pending: Option<(u32, Pending<'a, 'b, 'f>)> = None;
    loop {
        let (group, next) = match pending.take() {
            Some((group, item)) => {
                if shared.board.stopping().is_some() {
                    let rem = match item {
                        Pending::Whole(at) => runs.get(at).map_or(0, |r| r.len()),
                        Pending::Partial { item, offset } => runs.get(item.at).map_or(0, |r| r.len().saturating_sub(offset)),
                    };
                    if rem > 0 {
                        shared.board.refused(Stage::Bodies, u64::try_from(rem).unwrap_or(u64::MAX));
                    }
                    break;
                }
                (group, item)
            }
            None => {
                if shared.board.stopping().is_some() {
                    break;
                }
                let Some((group, at)) = queues.claim_priority() else { break };
                (group, Pending::Whole(at))
            }
        };
        let (item, offset) = match next {
            Pending::Whole(at) => {
                let Some(run) = runs.get(at).copied() else { continue };
                (ItemDone::new(at, run.len(), clock, alloc, at_phase), 0)
            }
            Pending::Partial { item, offset } => (item, offset),
        };
        let Some(run) = runs.get(item.at).copied() else { continue };
        if run.is_empty() {
            let mut item = item;
            item.span.1 = crate::engine_times::ns(clock.now().since_start());
            worker.items.push(item);
            continue;
        }
        let stretch_cycle = stretch.reset_guard(caps.stretch_keep.min(STRETCH_KEEP));
        let mut driver = StretchDriver::Stealing {
            group,
            runs,
            queues,
            current: Some((item, offset)),
            worker_items: &mut worker.items,
            worker_setup: &mut worker.setup,
            pending: None,
        };
        let _ = freeze_scratch.with_resettable_alloc(|freeze_alloc, freeze_reset| {
            if shared.stage.ready.is_some() {
                run_stretch_with::<R, true>(cx, shared, &mut driver, &stretch_cycle, &mut scratch, &mut worker_reads, freeze_alloc, freeze_reset, clock, &mut worker.tally, &mut body_mem.local, alloc, at_phase)
            } else {
                run_stretch_with::<R, false>(cx, shared, &mut driver, &stretch_cycle, &mut scratch, &mut worker_reads, freeze_alloc, freeze_reset, clock, &mut worker.tally, &mut body_mem.local, alloc, at_phase)
            }
        });
        worker.frames.stretch_committed_most = worker.frames.stretch_committed_most.max(stretch_cycle.committed().widen_to::<u64>());
        drop(stretch_cycle);
        if let StretchDriver::Stealing { pending: carry, .. } = driver {
            pending = carry.map(|item| (group, item));
        }
    }
    worker.frames.scratch_committed_most = worker.frames.scratch_committed_most.max(u64::try_from(scratch.committed()).unwrap_or(u64::MAX));
}

/// A single run has no parallel work or ordering choice, regardless of cost.
const fn should_run_inline(run_count: usize) -> bool {
    run_count == 1
}

/// Fixed run on the calling thread, shared by Ready and single-run phases.
#[expect(clippy::too_many_arguments, reason = "a run's edge: each argument one handle of it")]
fn run_bodies<'s, 'a, 'b, 'f, R: ?Sized + CellDigests>(
    cx: &Cx,
    shared: &Shared<'s, '_, 'f, '_, R>,
    run: &[One<'f>],
    clock: &Clock,
    caps: WorkerFrameCaps,
    out: &mut Buffer<'a>,
    ran: &mut SVec<'b, Ran<'f>>,
    run_out: &mut RunOut<'b>,
    tally: &mut crate::engine_seeds::SeedTally,
    alloc: SharedAlloc<'a>,
    at_phase: SharedAlloc<'b>,
) {
    let (mut scratch, mut freeze_scratch, mut stretch) = match reserve_body_frames(caps, shared.heap.alloc()) {
        Ok(frames) => frames,
        Err(why) => {
            refuse::<R>(run, why, None, out, ran, run_out, alloc);
            return;
        }
    };
    #[cfg(test)]
    crate::engine_check::stack_probe::at("run_bodies");
    let mut body_mem = MergeBodyMem::new(&shared.board.bodies_mem);
    let mut worker_reads = WorkerReads::new(shared.heap.alloc());
    // Filing a refusal must work even when the allocation for the successful row failed.
    // Each body consumes at most one slot in each of these four lists.
    out.done.reserve_exact(run.len());
    out.owed.reserve_exact(run.len());
    ran.reserve_exact(run.len());
    run_out.notes.reserve_exact(run.len());
    let mut at = 0;
    while let Some(rest) = run.get(at..) {
        if rest.is_empty() {
            break;
        }
        // Stopped (engine_status.rs): the bodies not begun are refused, each named, and the
        // driver stops before the merge.
        if shared.board.stopping().is_some() {
            shared.board.refused(Stage::Bodies, u64::try_from(rest.len()).unwrap_or(u64::MAX));
            refuse::<R>(rest, "not checked: the command was stopped by a signal before this body began (engine_status.rs)", None, out, ran, run_out, alloc);
            return;
        }
        let stretch_cycle = stretch.reset_guard(caps.stretch_keep.min(STRETCH_KEEP));
        let mut driver = StretchDriver::Fixed { run: rest, at: 0, out, ran, run_out };
        let took = freeze_scratch.with_resettable_alloc(|freeze_alloc, freeze_reset| {
            if shared.stage.ready.is_some() {
                run_stretch_with::<R, true>(cx, shared, &mut driver, &stretch_cycle, &mut scratch, &mut worker_reads, freeze_alloc, freeze_reset, clock, tally, &mut body_mem.local, alloc, at_phase)
            } else {
                run_stretch_with::<R, false>(cx, shared, &mut driver, &stretch_cycle, &mut scratch, &mut worker_reads, freeze_alloc, freeze_reset, clock, tally, &mut body_mem.local, alloc, at_phase)
            }
        });
        run_out.frames.stretch_committed_most = run_out.frames.stretch_committed_most.max(stretch_cycle.committed().widen_to::<u64>());
        drop(stretch_cycle);
        at += took.max(1);
    }
    run_out.frames.scratch_committed_most = run_out.frames.scratch_committed_most.max(u64::try_from(scratch.committed()).unwrap_or(u64::MAX));
}

/// Every body of `rest` refused for one reason, each named (rule 3): how many it took (all).
fn refuse<'s, 'a, 'b, 'f, R: ?Sized + CellDigests>(
    rest: &[One<'f>],
    why: &'static str,
    scope: Option<(&Shared<'s, '_, 'f, '_, R>, &Group<'_, '_>, &mut LocalBodyMem<'s, 'f>)>,
    out: &mut Buffer<'a>,
    ran: &mut SVec<'b, Ran<'f>>,
    run_out: &mut RunOut<'b>,
    alloc: SharedAlloc<'a>,
) -> usize {
    if let Some((shared, group, local_mem)) = scope {
        for one in rest {
            let done = shared.refused_scope(one, group, core::iter::empty(), alloc);
            let mut mem = BodyMem { scope: u64::try_from(group.crates.len()).unwrap_or(u64::MAX), ..BodyMem::default() };
            mem.count_scope(&done);
            mem.count_done(&done);
            local_mem.record(&mem, one.task.planned.name, one.path(shared.outlined), one.label);
            out.push(done, Stands::ByReads);
            run_out.notes.push((ran.len(), Said::Refused(why), None));
            ran.push(Ran::without_check(one.task.planned.name, one.label, one.task.planned.file));
        }
    } else {
        for one in rest {
            let (done, stands) = Outcome::owed(&one.task, alloc);
            out.push(done, stands);
            run_out.notes.push((ran.len(), Said::Refused(why), None));
            ran.push(Ran::without_check(one.task.planned.name, one.label, one.task.planned.file));
        }
    }
    rest.len()
}

struct SliceWidening<'a> {
    own_tables: Option<Name>,
    view: &'a dyn CellDigests,
}

/// Fold a sorted, duplicate-free union in place. A whole table absorbs every bucket.
/// Otherwise a table widens exactly when its distinct bucket count exceeds its limit,
/// whether that happened in a slice or only after union. A new whole cell must take
/// its own digest from the phase view, never inherit a bucket's digest.
fn widen_joined_impls(
    rows: &mut [(CellId, ContentId)],
    own_tables: Option<Name>,
    digest: impl Fn(&CellId) -> ContentId,
) -> usize {
    let mut write = 0;
    let mut start = 0;
    while start < rows.len() {
        let of = rows[start].0.of;
        let mut end = start + 1;
        if of.kind == Kind::ImplBucket && of.subject != ABSENT {
            while end < rows.len() && rows[end].0.of == of {
                end += 1;
            }
            let limit = if Some(of) == own_tables { OWN_IMPL_WIDEN_THRESHOLD } else { FOREIGN_IMPL_WIDEN_THRESHOLD };
            // WHOLE is the all-zero cell and sorts first.
            if rows[start].0.cell == WHOLE {
                rows[write] = rows[start];
                write += 1;
                start = end;
                continue;
            }
            if end - start > bstd::int::idx(limit) {
                let id = CellId { of, cell: WHOLE };
                rows[write] = (id, digest(&id));
                write += 1;
                start = end;
                continue;
            }
        }
        if start != write {
            rows.copy_within(start..end, write);
        }
        write += end - start;
        start = end;
    }
    write
}

#[test]
fn joined_impl_reads_widen_at_the_entry_boundary() {
    let sentinel = Name::new(Kind::ImplBucket, ABSENT);
    let own = Name::new(Kind::ImplBucket, ContentId([1; 32]));
    let foreign = Name::new(Kind::ImplBucket, ContentId([2; 32]));
    let already_wide = Name::new(Kind::ImplBucket, ContentId([3; 32]));
    let row = |of, b| (CellId { of, cell: Cell([b; 16]) }, ContentId([b; 32]));
    let mut rows = [
        row(sentinel, 1), row(sentinel, 2), row(sentinel, 3),
        row(own, 1), row(own, 2), row(own, 3),
        row(foreign, 1), row(foreign, 2), row(foreign, 3),
        row(already_wide, 0), row(already_wide, 1),
    ];
    let whole = CellId { of: foreign, cell: WHOLE };
    let fresh = ContentId([42; 32]);
    let len = widen_joined_impls(&mut rows, Some(own), |id| {
        assert_eq!(*id, whole);
        fresh
    });
    assert_eq!(&rows[..len], &[
        row(sentinel, 1), row(sentinel, 2), row(sentinel, 3),
        row(own, 1), row(own, 2), row(own, 3),
        (whole, fresh), row(already_wide, 0),
    ]);
    assert_eq!(widen_joined_impls(&mut rows[..len], Some(own), |_| panic!("already canonical")), len);
}

/// D167 (a): the runs of one entry's slices ([`Part`], in item order, one row each) joined into
/// the run one run of the whole entry would have made, so its key, its out and its row's shape
/// are an unsliced entry's: out the digest of every body's verdict in item order under
/// [`ENTRY_DOMAIN`] (the slices' [`RunOut::outs`]), the verdict cell defined unless a slice
/// cleared it (a head with no frozen head), findings summed, failed if any slice failed, the
/// reads the union (each cell once, sorted: each slice's row holds today's digest of each cell
/// from the one view), the findings re-sorted as one body's are (rule 25), the not-checked
/// notes one note (their words joined by "; " and the calls each once, as the bodies of one
/// entry's are). The first slice that was not checked (a refusal, a panic, a frame used up)
/// decides as the first body that stopped decides an entry: its result and note, the reads of
/// the slices before it beside its own, none of their findings.
fn join_slices<'a, 'b, 'f>(
    entry: &One<'f>,
    slices: &mut SVec<'b, (Buffer<'a>, SVec<'b, Ran<'f>>, RunOut<'b>)>,
    widening: Option<SliceWidening<'_>>,
    g: blaze_own::Alloc<'static>,
    alloc: SharedAlloc<'a>,
    at_phase: SharedAlloc<'b>,
) -> Result<(Buffer<'a>, SVec<'b, Ran<'f>>, RunOut<'b>), EngineCheckError> {
    let name = entry.task.planned.name;
    let mut join_frame = Frame::new(bstd::mem::Tag::Infer)
        .map_err(|_| EngineCheckError::Sliced { body: name, what: "the slice-join scratch frame could not be reserved" })?;
    let result = (|| -> Result<(Buffer<'a>, SVec<'b, Ran<'f>>, RunOut<'b>), EngineCheckError> {
        let scratch = &join_frame;
        let mut total_reads = 0usize;
        let mut total_made = 0usize;
        let mut total_locals = 0usize;
        let mut total_mod_blooms = 0usize;
        let mut total_data_files = 0usize;
        let mut total_found = 0usize;
        let mut total_messages = 0usize;
        let mut stopped_at = None;
        let mut owed = false;
        for (at, (out, ran, run_out)) in slices.iter().enumerate() {
            run_out.check_records(g)?;
            if stopped_at.is_none() {
                if ran.len() != 1 || out.done.len() != 1 {
                    return Err(EngineCheckError::Sliced { body: name, what: "a slice's run did not file exactly one row" });
                }
                owed |= !out.owed.is_empty();
                total_reads = total_reads.saturating_add(out.done[0].reads.len());
                total_made = total_made.saturating_add(out.made.len());
                total_locals = total_locals.saturating_add(run_out.locals.len());
                total_mod_blooms = total_mod_blooms.saturating_add(run_out.mod_blooms.len());
                total_data_files = total_data_files.saturating_add(run_out.data_files.len());
                total_found = total_found.saturating_add(run_out.found.len());
                total_messages = total_messages.saturating_add(run_out.messages.len());
                if run_out.items == 0 {
                    stopped_at = Some(at);
                }
            }
        }
        let mut buffer = Buffer::new_in(alloc);
        buffer.made.reserve_exact(total_made);
        let mut joined = RunOut::new(at_phase);
        joined.locals.reserve_exact(total_locals);
        joined.mod_blooms.reserve_exact(total_mod_blooms);
        joined.data_files.reserve_exact(total_data_files);
        // Concatenate, sort, and deduplicate slice reads in `join_frame` so `RequestMem` receives
        // one exact-capacity allocation of unique reads instead of doubling and stranding raw
        // duplicate buffers.
        let mut raw_reads: Vec<(CellId, ContentId), &Frame> = Vec::with_capacity_in(total_reads, scratch);
        let (mut ns, mut bytes, mut stretch) = (0u64, 0u64, InStretch::No);
        let mut stopped = None;
        for (at, (out, ran, run_out)) in slices.iter_mut().enumerate() {
            let first = ran.first().ok_or(EngineCheckError::Sliced { body: name, what: "missing slice result" })?;
            ns = ns.saturating_add(first.ns);
            bytes = bytes.max(first.bytes);
            if at == 0 {
                stretch = first.stretch;
            }
            joined.scratch_most = joined.scratch_most.max(run_out.scratch_most);
            joined.frames.fold(run_out.frames);
            let done = out.done.first().ok_or(EngineCheckError::Sliced { body: name, what: "missing slice row" })?;
            raw_reads.extend_from_slice(&done.reads);
            joined.locals.extend(run_out.locals.iter().map(|local| (0, local.1)));
            joined.mod_blooms.extend(run_out.mod_blooms.drain(..).map(|(cell, _, bloom)| (cell, name, bloom)));
            joined.untyped_clean = joined.untyped_clean.saturating_add(run_out.untyped_clean);
            joined.d189_held_bodies = joined.d189_held_bodies.saturating_add(run_out.d189_held_bodies);
            joined.setup.add(run_out.setup);
            joined.cost.add(&run_out.cost);
            // Its data files followed as its reads are joined: each slice's up to a stopped one.
            joined.data_files.append(&mut run_out.data_files);
            buffer.made.append(&mut out.made);
            // Not checked: `run_stretch` counts a slice's items only when it was.
            if run_out.items == 0 {
                stopped = Some(at);
                break;
            }
        }
        // Count work done by slices past a stopped one too.
        if let Some(at) = stopped {
            for (_, _, run_out) in slices.iter_mut().skip(at + 1) {
                joined.untyped_clean = joined.untyped_clean.saturating_add(run_out.untyped_clean);
                joined.d189_held_bodies = joined.d189_held_bodies.saturating_add(run_out.d189_held_bodies);
                joined.setup.add(run_out.setup);
                joined.cost.add(&run_out.cost);
            }
        }
        raw_reads.sort_unstable_by_key(|read| read.0);
        if raw_reads.windows(2).any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1) {
            return Err(EngineCheckError::Sliced { body: name, what: "slices observed different digests for one read" });
        }
        raw_reads.dedup_by_key(|read| read.0);
        if let Some(widening) = widening {
            let len = widen_joined_impls(&mut raw_reads, widening.own_tables, |id| widening.view.cell(id));
            raw_reads.truncate(len);
        }
        let mut ran: SVec<'b, Ran<'f>> = SVec::with_capacity_in(1, at_phase);
        ran.push(Ran { name, label: entry.label, ns, bytes, origin: Some((entry.place.chain, entry.edition)), note: None, found: FindingRange::default(), file: entry.task.planned.file, stretch });
        // Any consumed slice can have read unnamed data, even if it checked successfully.
        let stands = if owed { Stands::OwedNextRequest } else { Stands::ByReads };
        if let Some(at) = stopped {
            // A stopped slice has no complete masks. A partial mask from an earlier
            // slice could exclude a binding read in the stopped slice's prefix.
            joined.mod_blooms.clear();
            let (out, _, run_out) = slices.get_mut(at).ok_or(EngineCheckError::Sliced { body: name, what: "missing stopped slice" })?;
            let Some(mut done) = out.done.pop() else {
                return Err(EngineCheckError::Sliced { body: name, what: "its stopped slice filed no row" });
            };
            if out.owed.is_empty() {
                let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(raw_reads.len(), alloc);
                reads.extend_from_slice(&raw_reads);
                done.reads = reads;
            }
            joined.notes.extend(run_out.notes.drain(..).map(|(_, said, head_failed)| (0, said, head_failed)));
            buffer.push(done, stands);
            return Ok((buffer, ran, joined));
        }
        crate::engine_scope_reads::union_reader_blooms(&mut joined.mod_blooms);
        let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(raw_reads.len(), alloc);
        reads.extend_from_slice(&raw_reads);
        let mut whole = Hasher::new(ENTRY_DOMAIN);
        let (mut verdict, mut failed, mut findings) = (true, false, 0u32);
        // Build combined note text in `join_frame` before copying once via `leak`; `calls` may
        // leak into `Said::Unchecked` so it allocates in `g`.
        let mut joined_why = blaze_own::String::new_in(scratch);
        let mut calls: Vec<&'static str, blaze_own::Alloc<'static>> = Vec::new_in(g);
        let mut seen_calls = blaze_own::BTreeSet::new_in(scratch);
        let (mut noted, mut types_short) = (false, false);
        for (out, _, run_out) in slices.iter() {
            let done = out.done.first().ok_or(EngineCheckError::Sliced { body: name, what: "missing joined slice row" })?;
            for out in run_out.outs.iter() {
                whole.update(&out.0);
            }
            if done.defines.is_empty() {
                verdict = false;
            }
            failed |= done.failed;
            findings = findings.saturating_add(done.findings);
            joined.items += run_out.items;
            for (_, said, _) in run_out.notes.iter() {
                let words = match said {
                    Said::Unchecked { why, calls: under } => {
                        types_short = true;
                        for call in under.iter() {
                            if seen_calls.insert(*call) {
                                calls.push(*call);
                            }
                        }
                        *why
                    }
                    Said::BorrowsUnchecked(why) => *why,
                    Said::Task(_) | Said::Panicked | Said::FrameUsedUp { .. } | Said::Refused(_) | Said::RefusedAtPlan(_) => return Err(EngineCheckError::Sliced { body: name, what: "a checked slice's note is no not-checked note" }),
                };
                noted = true;
                if !words.is_empty() {
                    if !joined_why.is_empty() {
                        joined_why.push_str("; ");
                    }
                    joined_why.push_str(words);
                }
            }
        }
        let out = whole.finish();
        let mut defines: SVec<'a, (Cell, ContentId)> = SVec::with_capacity_in(usize::from(verdict), alloc);
        if verdict {
            defines.push((blaze_ladder::front2::tables::task::VERDICT_CELL, out));
        }
        if noted {
            let words = leak(g, format_args!("{joined_why}"));
            let said = match types_short {
                true => Said::Unchecked { why: words, calls: if calls.is_empty() { &[] } else { calls.leak_static() } },
                false => Said::BorrowsUnchecked(words),
            };
            joined.notes.push((0, said, None));
        } else if findings == 0 {
            joined.clean = 1;
        }
        joined.item_tasks = 1;
        // Rule 25: one entry's findings in one order, whatever its slices' were.
        let mut found: Vec<(FoundAt, u16, &[u8]), &Frame> = Vec::with_capacity_in(total_found, scratch);
        let mut merged_semantic_deps: Vec<[u8; 8], &Frame> = Vec::new_in(scratch);
        for (_, _, run_out) in slices.iter() {
            merged_semantic_deps.extend_from_slice(&run_out.slice_semantic_deps);
            let mut from = 0;
            for &(_, rule, at, end) in run_out.found.iter() {
                let message = run_out.messages.get(from..end).ok_or(EngineCheckError::Sliced { body: name, what: "invalid slice finding message bounds" })?;
                found.push((at, rule, message));
                from = end;
            }
        }
        merged_semantic_deps.sort_unstable();
        merged_semantic_deps.dedup();
        let bsd1_bytes = crate::unused_deps::encode_semantic_deps(&merged_semantic_deps, at_phase);
        let bsd1_key = crate::unused_deps::semantic_deps_key(&bsd1_bytes);
        let bsd1_crc = blaze_cas::plain::record_crc(&bsd1_key.0, blaze_keyed::kind::ReservedTag::Drive.tag(), &bsd1_bytes);
        joined.semantic_deps.push(SemanticDepsPut {
            check: name,
            key: bsd1_key,
            crc: bsd1_crc,
            bytes: bsd1_bytes,
        });
        found.sort_unstable();
        joined.messages.reserve_exact(total_messages);
        joined.found.reserve_exact(found.len());
        for &(at, rule, message) in found.iter() {
            joined.messages.extend_from_slice(message);
            joined.found.push((0, rule, at, joined.messages.len()));
        }
        buffer.push(Outcome::made(&entry.task, out, defines, reads, findings, failed), stands);
        Ok((buffer, ran, joined))
    })();
    join_frame.reset();
    if join_frame.committed() > STRETCH_KEEP {
        join_frame.trim(STRETCH_KEEP);
    }
    result
}

#[derive(Debug)]
struct LangIndexRefused(&'static str);

impl core::fmt::Display for LangIndexRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.0)
    }
}

#[derive(Clone, Copy)]
struct LazyFreezer<'n> {
    index: &'n blaze_ladder::front2::index::Index<'n>,
    sized: Option<ItemKey>,
    pointers: blaze_ladder::front2::receiver::Pointers,
}

/// Per-miss [`KnownHeads`] adapter for `Bodies` cold dependency head freezes: delegates reads to
/// `StretchHeads`, coordinates cross-worker rank-ordered singleflight via `BodyDepFlights`, and
/// immediately publishes newly frozen dependency heads directly into `RequestTable` before
/// releasing the singleflight claim.
struct BodiesFlightKnown<'k, 'ht, 'hs: 'n, 'n> {
    names: &'n blaze_ladder::front2::source::Records<'n>,
    heads: &'k crate::engine_seeds::StretchHeads<'ht, 'hs, 'n>,
    flights: &'k BodyDepFlights,
}

impl<'k, 'ht, 'hs: 'n, 'n> blaze_ladder::front2::tables::head::KnownHeads for BodiesFlightKnown<'k, 'ht, 'hs, 'n> {
    fn known(&self, cell: Want) -> blaze_ladder::front2::tables::head::Known<'_> {
        self.heads.known(cell)
    }

    fn known_or_claim(&self, cell: Want, caller_stack: &[Want]) -> blaze_ladder::front2::tables::head::KnownClaim<'_> {
        self.flights.claim_or_wait(self.heads, cell, caller_stack)
    }

    fn publish_frozen(
        &self,
        want: Want,
        bytes: &[u8],
        _out: ContentId,
        _heads: &[Want],
        _consts: &[(ItemKey, u128)],
    ) -> bool {
        let krate = NamesSource::crate_of(self.names, want.key()).and_then(|k| NamesSource::crate_key(self.names, k));
        blaze_ladder::front2::tables::seeds::RequestHeads::publish(self.heads, want, krate, bytes).is_ok()
    }

    fn release_claim(&self, cell: Want, token: u64) {
        self.flights.release(cell, token);
    }
}

/// Per-stretch lazy dependency-head seeder: serves all already-frozen member and dependency heads
/// (`KnownFrozen::Head`) and member refusals (`KnownFrozen::Refused`) in O(1) without constructing
/// `lang_index`, `Pointers`, `HeadConsts`, or `SeededHeads`. On a cold dependency head miss
/// (`KnownFrozen::Freeze`), freezes the miss using a stack-local `SeededHeads` backed entirely by
/// resettable `freeze_alloc` (0 B in `BODIES_FRAME`), publishes directly into `RequestTable` with
/// cross-worker rank-ordered singleflight (`dep_flights`), drops `SeededHeads` before resetting
/// `freeze_scratch`, and imports via `import_cache`.
struct LazyBodySeed<'k, 'ht, 'hs: 'n, 'r, 'm, 'n, 't> {
    names: &'n blaze_ladder::front2::source::Records<'n>,
    heads: &'k crate::engine_seeds::StretchHeads<'ht, 'hs, 'n>,
    dep_flights: &'k BodyDepFlights,
    tables: Tables<'t, 'n>,
    evaluated: &'n Recorder<'n>,
    lang_crates: &'t [usize],
    frame: &'n Frame,
    prepared: PreparedStretch<'n>,
    g: blaze_own::Alloc<'static>,
    freeze_alloc: blaze_own::Alloc<'static>,
    freeze_reset: &'r blaze_ladder::front2::tables::head::FreezeReset<'r, 'm>,
    freeze_exhausted: &'k core::cell::Cell<Option<(usize, usize)>>,
    freeze_depth: core::cell::Cell<u32>,
    body_locals: blaze_ladder::front2::tables::seeds::BodyLocals,
    import_cache: &'k blaze_ladder::front2::tables::head::FrozenImportCache<'n>,
    front: Option<&'n blaze_ladder::front2::tables::task::StretchFront>,
    index_reads: core::cell::Cell<u64>,
    lang_refused: core::cell::Cell<Option<&'static str>>,
    inner: core::cell::OnceCell<Result<LazyFreezer<'n>, LangIndexRefused>>,
    failures: core::cell::RefCell<blaze_hash::Map<[u8; blaze_ladder::front2::tables::head::WANT_BYTES], blaze_ladder::front2::tables::head::OwnedCellFailure, blaze_hash::FixedState, blaze_own::Alloc<'static>>>,
}

impl<'k, 'ht, 'hs: 'n, 'r, 'm, 'n, 't> LazyBodySeed<'k, 'ht, 'hs, 'r, 'm, 'n, 't> {
    fn index_reads(&self) -> u64 {
        self.index_reads.get()
    }

    fn lang_refused(&self) -> Option<&'static str> {
        self.lang_refused.get()
    }

    fn with_failure<R>(&self, cell: Want, inspect: impl FnOnce(CellFailure<'_>) -> R) -> Option<R> {
        let map = self.failures.borrow();
        let owned = map.get(&blaze_ladder::front2::tables::head::want_bytes(cell))?;
        Some(inspect(owned.as_ref()))
    }

    #[inline(never)]
    fn build_lang_index(&self) -> Result<&'n blaze_ladder::front2::index::Index<'n>, LangIndexRefused> {
        match crate::engine_head_consts::lang_index(self.tables, self.evaluated, self.lang_crates) {
            Ok(index) => Ok(self.frame.alloc(index)),
            Err(twice) => {
                let words = crate::engine_head_notes::leak(self.g, format_args!("its scope's constants have no lang index: {twice} (front2 index.rs `LangTwice`)"));
                self.lang_refused.set(Some(words));
                Err(LangIndexRefused(words))
            }
        }
    }

    #[inline(never)]
    fn build_freezer(&self) -> Result<LazyFreezer<'n>, LangIndexRefused> {
        let (index, pointers) = if let Some(sf) = self.front {
            for &read in sf.reads() {
                blaze_ladder::front2::tables::recorder::ReadSink::read(self.evaluated, read);
            }
            self.index_reads.set(self.evaluated.tally().offered);
            (&*self.frame.alloc(sf.borrow_index()), Some(sf.pointers()))
        } else {
            let index = self.build_lang_index()?;
            self.index_reads.set(self.evaluated.tally().offered);
            (index, None)
        };
        let sized = index.lang("sized");
        // The program's receiver pointer types, as the Heads stage's freezes are made with
        // (engine_heads.rs `heads_of`): without them this freezer would write other bytes
        // under a dependency head's key (rule 21; lane H9).
        let pointers = pointers.unwrap_or_else(|| blaze_ladder::front2::receiver::Pointers::find(index, blaze_ladder::resolve::Paths { names: self.tables }));
        Ok(LazyFreezer { index, sized, pointers })
    }
}

impl<'n> HeadSeed<'n> for LazyBodySeed<'_, '_, '_, '_, '_, 'n, '_> {
    fn seed(&self, store: &blaze_ladder::front2::heads::Store<'n>, keys: &blaze_ladder::front2::keys::Keys, need: Want, scratch: blaze_own::Alloc<'static>) -> Result<blaze_ladder::front2::heads::Seeded, SeedError> {
        if self.body_locals == blaze_ladder::front2::tables::seeds::BodyLocals::Lowered
            && blaze_ladder::front2::tables::seeds::of_the_body(store, need)
        {
            return Ok(blaze_ladder::front2::heads::Seeded::Lower);
        }
        let cell = blaze_ladder::front2::tables::head::cell_of(self.names, need).map_err(SeedError::Freeze)?;
        match self.heads.known_frozen(cell).map_err(SeedError::Freeze)? {
            crate::engine_seeds::KnownFrozen::Head(frozen) => {
                blaze_ladder::front2::tables::head::file_frozen_cached(self.names, cell, frozen, store, keys, self.import_cache, scratch)
                    .map_err(SeedError::Freeze)?;
                return Ok(blaze_ladder::front2::heads::Seeded::Filed);
            }
            crate::engine_seeds::KnownFrozen::Refused(why) => {
                return Err(SeedError::of_freeze(FreezeError::failed(FreezeFailure::NotTheirs { want: cell, why })));
            }
            crate::engine_seeds::KnownFrozen::Freeze => {}
        }
        let cell_key = blaze_ladder::front2::tables::head::want_bytes(cell);
        if let Some(prev) = self.failures.borrow().get(&cell_key) {
            let err = match prev {
                blaze_ladder::front2::tables::head::OwnedCellFailure::Own(_) => FreezeError::failed(FreezeFailure::Again { want: cell, failed: cell }),
                blaze_ladder::front2::tables::head::OwnedCellFailure::Needs(failed) => FreezeError::failed(FreezeFailure::Again { want: cell, failed: *failed }),
                blaze_ladder::front2::tables::head::OwnedCellFailure::Refused { want, why } => FreezeError::failed(FreezeFailure::NotTheirs { want: *want, why: *why }),
            };
            return Err(SeedError::of_freeze(err));
        }
        let lazy = match self.inner.get_or_init(|| self.build_freezer()) {
            Ok(lazy) => *lazy,
            Err(refused) => {
                return Err(SeedError::of_freeze(FreezeError::failed(FreezeFailure::NotTheirs { want: cell, why: NotTheirs::Failed { said: refused.0 } })));
            }
        };
        struct FreezeResetGuard<'a, 'k, 'm> {
            depth: &'a core::cell::Cell<u32>,
            reset: &'k blaze_ladder::front2::tables::head::FreezeReset<'k, 'm>,
            exhausted: &'k core::cell::Cell<Option<(usize, usize)>>,
        }
        impl Drop for FreezeResetGuard<'_, '_, '_> {
            fn drop(&mut self) {
                let next = self.depth.get().saturating_sub(1);
                self.depth.set(next);
                if next == 0 {
                    if let Some(ex) = self.reset.reset_and_trim() {
                        self.exhausted.set(Some(ex));
                    }
                }
            }
        }
        self.freeze_depth.set(self.freeze_depth.get().saturating_add(1));
        let reset_guard = FreezeResetGuard { depth: &self.freeze_depth, reset: self.freeze_reset, exhausted: self.freeze_exhausted };
        let froze_res = {
            // The freezer has its own store. Expand constants there through the asking
            // body's sources so its read log also covers includes in dependency heads.
            let mut consts = crate::engine_head_consts::HeadConsts::over_prepared(self.tables.reading_into(self.evaluated), lazy.index, self.prepared)
                .with_sources(store.sources);
            let known = BodiesFlightKnown { names: self.names, heads: self.heads, flights: self.dep_flights };
            let mut freezer = SeededHeads::new(SeededHeadsOpts {
                names: self.names,
                sized: lazy.sized,
                pointers: lazy.pointers,
                frame: self.frame,
                scratch: self.freeze_alloc,
                alloc: self.freeze_alloc,
                consts: Some(&mut consts as &mut dyn ConstValues<'_>),
                known: Some(&known),
                owners: None,
            });
            let res = blaze_ladder::front2::tables::head::HeadSource::frozen(&mut freezer, cell).map(|_| ());
            for (w, bytes) in freezer.frozen_from(0) {
                let krate = NamesSource::crate_of(self.names, w.key()).and_then(|k| NamesSource::crate_key(self.names, k));
                blaze_ladder::front2::tables::seeds::RequestHeads::publish(self.heads, w, krate, bytes)?;
            }
            if let Err(err) = res {
                for (failed, failure, _) in freezer.failures_from(0) {
                    match failure {
                        CellFailure::Own(error) => blaze_ladder::front2::tables::seeds::RequestHeads::refused(self.heads, failed, error),
                        CellFailure::Needs(needed) => blaze_ladder::front2::tables::seeds::RequestHeads::refused(self.heads, failed, &FreezeError::failed(FreezeFailure::Again { want: failed, failed: needed })),
                        CellFailure::Refused { .. } => {}
                    }
                }
                let mut map = self.failures.borrow_mut();
                freezer.take_failures(|w, owned| {
                    map.entry(blaze_ladder::front2::tables::head::want_bytes(w)).or_insert(owned);
                });
                Err(SeedError::of_freeze(err))
            } else {
                Ok(())
            }
        };
        // `freezer` (including `free_stores`) dropped above; reset & trim `freeze_scratch` now.
        drop(reset_guard);
        froze_res?;
        match self.heads.known_frozen(cell).map_err(SeedError::Freeze)? {
            crate::engine_seeds::KnownFrozen::Head(frozen) => {
                blaze_ladder::front2::tables::head::file_frozen_cached(self.names, cell, frozen, store, keys, self.import_cache, scratch)
                    .map_err(SeedError::Freeze)?;
                Ok(blaze_ladder::front2::heads::Seeded::Filed)
            }
            crate::engine_seeds::KnownFrozen::Refused(why) => {
                Err(SeedError::of_freeze(FreezeError::failed(FreezeFailure::NotTheirs { want: cell, why })))
            }
            crate::engine_seeds::KnownFrozen::Freeze => Err(SeedError::NotFrozen { need, cell }),
        }
    }
}

/// One stretch of bodies: its member's records opened once into `frame`, each body supplied by
/// `driver` checked over one view until `driver` stops (group change, [`STRETCH_FULL`], stop
/// signal, or unwind). Returns how many bodies it checked (or refused for a fixed slice).
/// Select staging once per stretch so check-only workers skip both hooks in the body loop.
#[expect(clippy::too_many_arguments, reason = "a stretch's edge: each argument one handle of it")]
fn run_stretch_with<'n, 'd, 's, 'a, 'b, 'f, 'r, 'fr, 'm, R: ?Sized + CellDigests, const STAGE: bool>(
    cx: &'n Cx,
    shared: &'n Shared<'s, '_, 'f, 'r, R>,
    driver: &mut StretchDriver<'d, 'a, 'b, 'f>,
    frame: &'n Frame,
    scratch: &mut Frame,
    worker_reads: &mut WorkerReads,
    freeze_alloc: blaze_own::Alloc<'static>,
    freeze_reset: &'fr blaze_ladder::front2::tables::head::FreezeReset<'fr, 'm>,
    clock: &'n Clock,
    tally: &mut crate::engine_seeds::SeedTally,
    local_mem: &mut LocalBodyMem<'s, 'f>,
    alloc: SharedAlloc<'a>,
    at_phase: SharedAlloc<'b>,
) -> usize
where
    'r: 'n,
    's: 'n,
    'f: 'n,
{
    #[cfg(test)]
    crate::engine_check::stack_probe::at("run_stretch");
    let Some(group_id) = driver.group_id() else { return 0 };
    let Some((group, snapshot)) = usize::try_from(group_id).ok().and_then(|idx| {
        shared.runner.groups.get(idx).zip(shared.runner.snapshots.get(idx))
    }) else {
        return driver.refuse_current::<R>("a body's member group is gone", None, local_mem, clock, alloc);
    };
    // The setup's marks (D168 (2) (e)): what the stretch does before its first body begins.
    let set_began = clock.now();
    let g = shared.heap.alloc();
    // The stretch's frame as an allocator: what is placed in the frame (which runs no drop)
    // allocates its lists in the frame too, so they end with the stretch's reset. Before, the
    // impl table's notes, the evaluator's sink and the constants' lists were placed in the frame
    // but grew on the process heap (`g`), never freed until the request ended: the Bodies
    // stage's growth on a 700-crate workspace (engine_bodies.rs memory table, lane BD1).
    let stretch_bump = StretchBump::from_stretch(blaze_own::Bump::of(frame));
    let fa = stretch_bump.alloc();
    let scope = Some((shared, group));
    let env = match env_in(group.env, stretch_bump) {
        Ok(env) => env,
        Err(error) => return driver.refuse_current(leak(g, format_args!("its member's environment did not copy into the run: {error:?} (blaze-scope crate_env.rs `EnvLent::copy_in`)")), scope, local_mem, clock, alloc),
    };
    // Its scope crates past the member opened by need, at their first question, through the
    // request's memo (`shared.by_need`, piece C (a)); the oracle arm's all opened at the setup.
    let open_records = || open_stretch_records(
        cx,
        shared.root,
        group.scope(shared.by_need, shared.heap),
        &group.columns,
        shared.names_keys,
        &group.list,
        (shared.packs, shared.fs).into(),
        shared.outlined,
        shared.has_unread_outlines,
        shared.unread_digests,
        shared.dep_files,
        shared.corrected,
        shared.procs,
        env,
        shared.snapshot,
        shared.expansion_keys,
        Some(shared.expansion_cache),
        clock,
        frame,
        stretch_bump,
        g,
    );
    let opened = open_records();
    let mut jit_records: Option<crate::run_names::Opened<'_>> = None;
    let set_records = clock.now();
    // Build or borrow the group's immutable `SharedAnyFilter` inverted `NoImplsOf` index ONCE per
    // member group across all workers & stretches, eliminating 32× private `AnyFilterCache` rebuilds.
    let shared_any: Option<&'n blaze_ladder::front2::buckets::SharedAnyFilter> = if group.bodies >= 2 {
        match group
            .shared_any
            .get_or_make(cx, |_| with_scratch_bump(blaze_mem::Tag::Nameres, |scratch| {
                let n = opened.records.crate_count();
                let mut linked = blaze_run::guarded::GuardedVec::with_capacity_in(n, scratch.alloc());
                for krate in 0..n {
                    if !blaze_ladder::front2::linked::links_unit(
                        krate == 0,
                        NamesSource::proc_macro(opened.records, krate) == Some(true),
                    ) {
                        continue;
                    }
                    if let Some(key) = NamesSource::crate_key(opened.records, krate) {
                        linked.push((key, krate));
                    }
                }
                let filter = match blaze_ladder::front2::buckets::SharedAnyFilter::build(
                    shared.stage.shelf,
                    shared.source,
                    linked.as_slice(),
                    shared.heap.shared(),
                ) {
                    Ok(filter) => Some(filter),
                    Err(why) => {
                        bstd::error::ignored(why, Ignore::AnyFilterProbe);
                        None
                    }
                };
                Ok::<_, Infallible>(filter)
            })) {
            Ok(filter) => filter.as_ref(),
            // The maker is infallible, so the wait was stopped. Leave the work owed.
            Err(why) => return driver.refuse_current::<R>(
                leak(g, format_args!("waiting for its member's shared impl index failed: {why}")),
                None, local_mem, clock, alloc,
            ),
        }
    } else {
        None
    };
    // The impls from the request's shelf: each impl question reads its crate's bucket cell
    // (front2 tables/task.rs `cell_id`), which the Heads stage defined. Held in the stretch's
    // frame, so it lives as long as the records it is read beside (`Tables` takes both for one
    // lifetime); its notes in the frame too (`fa`).
    // On the `Ready` driver a crate the shelf lacks is read from the stored rows on its first
    // probe (engine_shelf_pages.rs), the same tables the phase path's shelf holds (rule 78).
    let impls_val = match shared.source {
        Some(source) => TableSet::paged(shared.stage.shelf, source, fa),
        None => TableSet::lent(shared.stage.shelf, fa),
    };
    let impls: &'n TableSet<'n> = frame.alloc(match shared_any {
        Some(any) => impls_val.with_shared_any(any),
        None => impls_val,
    });
    opened.records.share_solver_snapshot(impls, &group.solver_snapshot);
    // The runner borrows this generation's group arenas, store and by-need
    // loader. No borrow of worker scratch can enter the published snapshot.
    let d189_held = match snapshot.held() {
        Ok(held) => held,
        Err(why) => return driver.refuse_current::<R>(why, None, local_mem, clock, alloc),
    };
    let unused: &Recorder<'_> = frame.alloc(Recorder::new(RecorderOpts { alloc: fa }));
    let tables = Tables::new(TablesOpts { records: opened.records, impls: Some(impls), lang_crates: group.lang, reads: unused });
    // A stack owner drops the memo when this stretch ends. Its caller's heap reclaims old
    // buffers as it grows; a bump frame would retain every superseded capacity.
    let mut ids = ReadIds::new(tables, g);
    // Certify foreign graph and whole-scope placements once across all workers.
    let own = group.crates.own().map(|c| c.records.key.prefix());
    let frozen_scope = match group.frozen_scope.get_or_init(|| {
        FrozenScope::for_stretch(opened.records, shared.grains, shared.heads, own, g)
    }) {
        Ok(scope) => scope,
        Err(why) => return driver.refuse_current::<R>(*why, None, local_mem, clock, alloc),
    };
    // `First`: under `All` clap-root's `Cmd` was refused with a false cycle among core's
    // iterator traits (front2 heads.rs `Store::new`; lane FL).
    // The request's frozen heads (engine_seeds.rs): each head a body needs imported from them,
    // or frozen here on its first read and published; none lowered in the body's store. Both
    // in the stretch's frame, for the records' lifetime the body's store takes them for (the
    // frame runs no drop: the freezer's lists are in the frame too, through `fa`). A want is
    // placed by this stretch's names the one way `widen` places a read (engine_seeds.rs
    // `StretchHeads`), on the stack so its `Owners` is dropped with the stretch.
    let open_owners = || crate::engine_heads::Owners::for_bodies(
        &shared.subject_digests, group.crates.scope(shared.by_need), shared.listings, g, &frozen_scope.first_by_prefix,
    );
    let stretch_heads = shared.seeds.map(|table| crate::engine_seeds::StretchHeads::new(
        table, shared.stage.heads_failed, opened.records, open_owners(), g,
    ));
    let set_heads = clock.now();
    // Group-scoped lang IndexIn and receiver Pointers persisted as a content-addressed `BSF1`
    // CAS record: look up from the committed snapshot first (skipping lang-crate scanning and
    // pointer resolution on warm and post-reboot incremental edits), or build once per member
    // group (in `shared.heap.shared()`, zero Global allocs, zero stretch-frame growth) and queue
    // the encoded `BSF1` bytes for coordinator `store.put`.
    let front_state = group.front.get_or_make(cx, |_| {
        let front_key = stretch_front_key(group, shared.reads);
        if let Some(key) = front_key {
            match shared.snapshot.get(key) {
                Ok(Some(bytes)) => {
                    return Ok::<_, core::convert::Infallible>(match blaze_ladder::front2::tables::task::StretchFront::decode(bytes, shared.heap.shared()) {
                        Ok(front) => GroupFrontState::Ready { front, key: Some(key), put: None },
                        Err(err) => GroupFrontState::Error(leak(
                            g,
                            format_args!("stored StretchFront BSF1 record {key} refused: {err} (engine_bodies.rs)"),
                        )),
                    });
                }
                Ok(None) => {}
                Err(err) => {
                    let what = leak(g, format_args!("reading StretchFront BSF1 record {key} from store snapshot failed: {err:?} (engine_bodies.rs)"));
                    bstd::error::ignored(err, Ignore::GroupFrontWords);
                    return Ok::<_, core::convert::Infallible>(GroupFrontState::Error(what));
                }
            }
        }
        let built = with_scratch_bump(blaze_mem::Tag::Nameres, |scratch| {
            blaze_ladder::front2::tables::task::StretchFront::new(tables, scratch.alloc(), shared.heap.shared())
        });
        match built {
            Ok(front) => {
                if let Some(key) = front_key.filter(|_| stretch_front_reads_in_lang_crates(group, &front)) {
                    let mut encoded = blaze_own::Vec::new_in(shared.heap.shared());
                    match front.encode(&mut encoded) {
                        Ok(()) => Ok(GroupFrontState::Ready { front, key: Some(key), put: Some((key, encoded)) }),
                        Err(err) => Ok(GroupFrontState::Error(leak(
                            g,
                            format_args!("encoding StretchFront BSF1 record {key} failed: {err} (engine_bodies.rs)"),
                        ))),
                    }
                } else {
                    Ok(GroupFrontState::Ready { front, key: None, put: None })
                }
            }
            Err(_) => Ok(GroupFrontState::None),
        }
    });
    let front_ref = match front_state {
        Ok(GroupFrontState::Ready { front, .. }) => Some(front),
        Ok(GroupFrontState::None) => None,
        Ok(GroupFrontState::Error(why)) => {
            return driver.refuse_current::<R>(*why, scope, local_mem, clock, alloc);
        }
        Err(_) => None,
    };
    // The stretch shares only immutable placements. Keep the union of all offers' side
    // effects, since e.g. a root can be the sole representative of many semantic reads.
    let own_prefix = own.unwrap_or([0u8; 8]);
    let own_tables = group.crates.own().map(|c| blaze_ladder::front2::buckets::impl_tables_name(c.records.key));
    let interface_own = shared.stage.scope_reads.is_interface().then_some(own_prefix);
    let preplaced_frozen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), fa);
    let mut front_deps = Covariant::new(CapVec::new(), fa);
    let mut front_blooms = with alloc = fa { Scratch::new() };
    let preplaced_front = front_ref.and_then(|sf| {
        let keyer = BodyReadKeyer::new(shared.grains, frozen_scope, &preplaced_frozen, shared.plants.fine_buckets, &mut ids)
            .with_interface_own(interface_own);
        let front = Recorder::new(RecorderOpts { alloc: g });
        for &read in sf.reads() {
            if let Some(coarse) = keyer.coarse_key(read) {
                preplaced_frozen.test_and_set(coarse.slot);
                front.read_coarse(read, coarse);
                continue;
            }
            // Front rows are actual reads, even when a global bucket equals WIDEN_PROBE.
            // Use the live path without an entry widener so no policy reply is retained.
            // A failed placement leaves the front unseeded. Each item's sink then
            // replays all original reads and reports placement errors in its own task.
            let Ok(placed) = keyer.key(tables, read) else {
                return None;
            };
            front.seed_preplaced_one(read, placed);
        }
        let Ok(keys) = front.keys() else { return None };
        let placed = front.placed_keys();
        if keys.len() != placed.len() {
            return Some(Err("StretchFront read and placement counts differ"));
        }
        with alloc = fa {
            let mut out = Scratch::with_capacity(keys.len());
            out.extend_from_iter(keys.iter().copied().zip(placed.iter()));
            front.collect_semantic_deps(own_prefix, &mut front_deps);
            front_blooms.extend_from_slice(&front.mod_blooms());
            Some(Ok(out))
        }
    });
    let preplaced_front = match preplaced_front.transpose() {
        Ok(front) => front,
        Err(why) => return driver.refuse_current::<R>(why, None, local_mem, clock, alloc),
    };
    // The seed freezer's constant evaluator and lang index are built lazily on the first cold
    // dependency head miss (`LazyBodySeed`): warm edits (0 heads frozen) pay 0 us here.
    let evaluated: &Recorder<'_> = frame.alloc(Recorder::new(RecorderOpts { alloc: fa }));
    let mut eval = EvalReads { placed: 0, ids: Covariant::new(CapVec::new(), fa) };
    // Held on the stretch's stack in `g` so it leaves 0 bytes in `frame` and drops cleanly with
    // the stretch; shares verified fn-text proofs across stretches via `shared.verified_texts`.
    let import_cache = blaze_ladder::front2::tables::head::FrozenImportCache::with_shared_verified(g, shared.verified_texts);
    let freeze_exhausted: core::cell::Cell<Option<(usize, usize)>> = core::cell::Cell::new(None);
    // The same preparation table serves bodies and their dependency constants. ScopedBy
    // calls Tables::macro_at (including the definition text read) before probing this table.
    let prepared = PreparedStretch::new(stretch_bump);
    let seed_owner: Option<LazyBodySeed<'_, '_, '_, '_, '_, '_, '_>> = stretch_heads.as_ref().map(|table| LazyBodySeed {
        names: opened.records,
        heads: table,
        dep_flights: shared.dep_flights,
        tables,
        evaluated,
        lang_crates: group.lang,
        frame,
        prepared,
        g,
        freeze_alloc,
        freeze_reset,
        freeze_exhausted: &freeze_exhausted,
        freeze_depth: core::cell::Cell::new(0),
        body_locals: table.body_locals(),
        import_cache: &import_cache,
        front: front_ref,
        index_reads: core::cell::Cell::new(0),
        lang_refused: core::cell::Cell::new(None),
        inner: core::cell::OnceCell::new(),
        failures: core::cell::RefCell::new(blaze_hash::Map::new(blaze_hash::MapOpts {
            hasher: blaze_hash::FixedState,
            alloc: g,
            capacity: None,
        })),
    });
    let seed: Option<&LazyBodySeed<'_, '_, '_, '_, '_, '_, '_>> = seed_owner.as_ref();
    // Clock-backed `Cost` meter reporting the 7 internal `cost::Part` buckets (`setup`, `lower`,
    // `heads`, `rounds`, `impls`, `borrows`, `reads`) and rounds into `.blaze/profile.txt`.
    let gauge: &'n BodyGauge<'n> = frame.alloc(BodyGauge { clock });
    let cost: &'n Cost<'n> = frame.alloc(Cost::new(gauge));
    // D189 record-backed `BodyScopes`: lazily initializes `RecordBodyScopes` only when a body in
    // this stretch actually has held block scopes in `BZHB`, skipping per-body re-parsing.
    let scope_failure = &*frame.alloc(core::cell::Cell::new(None));
    let body_scopes_ref: Option<&'n (dyn blaze_ladder::front2::locals::BodyScopes + 'n)> =
        d189_held.as_ref().map(|held| {
            let lazy: &'n LazyRecordBodyScopes<'n, 'f, 'r> = frame.alloc(LazyRecordBodyScopes {
                snapshot: snapshot.as_ref(),
                failure: scope_failure,
                held: crate::engine_body_plan::OpenedHeldBodies::clone_view(held),
                group,
                records: opened.records,
                load: opened.load,
                sources: &opened.sources.0,
                script: env.and_then(blaze_scope::crate_env::CrateEnv::script),
                prepares: prepared.as_prepares(),
                g,
                stretch: stretch_bump,
                inner: core::cell::OnceCell::new(),
            });
            lazy as &'n (dyn blaze_ladder::front2::locals::BodyScopes + 'n)
        });
    // Per-group shared trait goals table (rule 70: dropped when `Bodies` ends; never shared
    // across member groups; uses `ReplayMode::SameScope` so verified reads memoize per body;
    // skipped when this group has < 2 scheduled bodies so 1-body edits pay 0).
    let goals_ref: Option<&dyn blaze_ladder::front2::tables::goals::GoalShare> = if group.bodies >= 2 {
        match group.goals.get_or_make(cx, |_| {
            let opts = blaze_ladder::front2::tables::goals::GoalTableOpts {
                share: blaze_ladder::front2::tables::goals::share_opts_same_scope(),
                most: blaze_ladder::front2::tables::goals::MOST_GOALS,
            };
            Ok::<_, core::convert::Infallible>(blaze_ladder::front2::tables::goals::GoalTable::new_in(opts, shared.heap.shared()))
        }) {
            Ok(table) => Some(table as &dyn blaze_ladder::front2::tables::goals::GoalShare),
            Err(_) => None,
        }
    } else {
        None
    };
    let body_frame = BodyFrame { frame, alloc: g, plant_drop: None, cost: Some(cost), needs: NeedsMet::First, heads: seed.map(|s| s as &dyn HeadSeed<'_>), sources: Some(opened.sources), goals: goals_ref, prepared: Some(prepared.as_prepares()), front: front_ref, body_scopes: body_scopes_ref };
    // Each crate's listing from the request's table (engine_heads.rs `Listings`): made once a
    // request, not once a stretch that places a read in it.
    let set_lang = clock.now();
    let mut owners = open_owners();
    let set_done = clock.now();
    driver.record_setup(StretchSetup {
        stretches: 1,
        ns: ns_between(set_began, set_done),
        records_ns: ns_between(set_began, set_records),
        heads_ns: ns_between(set_records, set_heads),
        lang_ns: ns_between(set_heads, set_lang),
        owners_ns: ns_between(set_lang, set_done),
    });
    let caps = WorkerFrameCaps::for_workers(usize::try_from(cx.workers()).unwrap_or(1).max(1));
    let mut stretch_store = if body_frame.heads.is_some() && driver.wants_stretch_store(group.bodies) {
        match StretchStore::new(StretchStoreOpts {
            reserve: HEADS_STRETCH_FRAME,
            cap: caps.heads_stretch_cap,
            keep: caps.heads_stretch_keep,
            alloc: g,
        }) {
            Ok(store) => Some(store),
            Err(_) => {
                return driver.refuse_current::<R>(
                    "the heads frame of its run's stretch could not be reserved (engine_bodies.rs `HEADS_STRETCH_FRAME`)",
                    scope,
                    local_mem,
                    clock,
                    alloc,
                );
            }
        }
    } else {
        None
    };
    let mut taken = 0usize;
    let scratch_keep = caps.scratch_keep.min(16 << 20);
    let Ok(mut item_scratch) = Frame::with_reserve(BODY_SCRATCH, bstd::mem::Tag::Diagnostics) else {
        return driver.refuse_current::<R>("the per-function scratch frame could not be reserved (engine_bodies.rs `BODY_SCRATCH`)", scope, local_mem, clock, alloc);
    };
    let frontier = driver.queues().and_then(|queues| queues.demand.as_ref().map(|state| (state, queues.priority.as_slice())));
    while let Some((one, out, ran, run_out)) = driver.next_body(taken, frame.used(), shared, clock, alloc, at_phase) {
        taken += 1;
        let mut entry_use = ScratchUse::default();
        let entry = BodyScratch::new(scratch, scratch_keep, shared.keep_scratch, &mut entry_use);
        #[cfg(test)]
        let small = shared.plants.fault.is_some_and(|(item, _)| item == one.label).then(|| {
            Frame::with_reserve(8 << 20, bstd::mem::Tag::Diagnostics).unwrap_or_else(|e| panic!("the planted body's reservation: {e:?}"))
        });
        let sc = entry.frame();
        #[cfg(test)]
        let sc = small.as_ref().unwrap_or(sc);
        // The scratch as the allocator the check works in (rule 11; lane BD3): its recorder,
        // its cells, its words, every list on the way to its row; the row alone is copied out
        // into the request's arena (`row_of`). Before, all of it was in that arena, and the
        // row kept the capacity of the list before widening.
        let erased = blaze_own::Erased::new(sc);
        let w = erased.handle();
        let mut mem = BodyMem {
            allocating: "the body's input records",
            scope: group.crates.len().widen_to::<u64>(),
            #[cfg(test)]
            fault: shared.plants.fault.filter(|(name, _)| *name == one.label).map(|(_, fault)| fault),
            ..BodyMem::default()
        };
        // The guard (rule 54): the frame's use before and after each body, one load each; a
        // later body's growth is what a question kept past its body (engine_memory.rs
        // `BodyFrames`).
        let stretch = if taken == 1 { InStretch::First } else { InStretch::Later };
        let at_start = frame.used();
        let _body = cx.span("engine: one body");
        let began = clock.now();
        let running = shared.board.show_lazy(
            Stage::Bodies,
            || crate::engine_status::Label::of(one.label),
            u64::try_from(at_start).unwrap_or(u64::MAX),
            shared.board.now(clock),
        );
        let name = one.task.planned.name;
        let (made_before, hits_before) = ids.counts();
        let mut body_tally = crate::engine_seeds::SeedTally::default();
        let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), w);
        let impl_widener = core::cell::RefCell::new(ImplBucketWidener::new(own_tables, w));
        // Keep the include log until publication: a frame can fill after the last include
        // and before the row's reads have been copied out.
        let data_at = opened.sources.0.data.borrow().len();
        // The reads of this body's calls that left its package inside the workspace (D111), told
        // to the texts while it is checked (job_texts.rs `left_package`): its warnings.
        let left_at = opened.sources.0.left.borrow().len();
        let unserved_at = opened.load.unserved_len();
        // A refused large allocation need not increase the peak, and an ordinary panic can
        // happen arbitrarily close to the limit. Read the typed refusal at its source.
        let frame_limit = |what: &'static str, heads: Option<&StretchStore<'_>>, item_full: Option<(usize, usize)>| {
            let scratch_full = item_full.or_else(|| sc.take_refusal().map(|full| (full.used, sc.reserved())));
            let heads_full = heads.and_then(StretchStore::take_exhaustion);
            let freeze_full = freeze_exhausted.take();
            // A shared stretch has space left by its preceding bodies. No source cell
            // certifies that capacity. Only the body's private reservation starts empty.
            match frame.take_refusal().map(|full| full.used) {
                Some(used) => Some((used, frame.reserved(), what, Stands::OwedNextRequest)),
                None => match heads_full {
                    Some((used, reserved)) => Some((used, reserved, what, Stands::OwedNextRequest)),
                    None => match freeze_full {
                        Some((used, reserved)) => Some((used, reserved, what, Stands::OwedNextRequest)),
                        None => scratch_full.map(|(used, reserved)| (used, reserved, what, Stands::ByReads)),
                    },
                },
            }
        };
        enum GatherFailure {
            Frame((usize, usize, &'static str, Stands)),
            MissingData(CellId),
            Placement(&'static str),
            Panicked,
        }
        let mut item_use = ScratchUse::default();
        let gather = || {
            #[cfg(test)]
            if mem.fault == Some(BodyFault::WidenPanic) {
                // Above half full, but the frame still grants allocations. The ordinary
                // panic in widening must be reported as Panicked even at this high water.
                sc.alloc_layout(core::alloc::Layout::array::<u8>(4 << 20).unwrap_or_else(|e| panic!("small test scratch: {e:?}")));
            }
            // Each body the task checks (one; or each an expansion at its entry wrote), merged into
            // the task's one result: its reads the union, its verdict the digest of theirs.
            let mut whole = Hasher::new(ENTRY_DOMAIN);
            let mut reads = with alloc = w { Scratch::new() };
            // Sibling items often share constant sources and coarse targets. Deduplicate
            // these by their complete retained identities across the entry.
            let mut entry_shared = (one.items.len() > 1).then(|| DistinctIds::new_in(w));
            let mut raw_blooms = Vec::new_in(sc);
            let mut semantic_deps = Vec::new_in(sc);
            let offered_before = evaluated.tally().offered;
            // One item's verdict digest: the task's out as it is (more items: the merged digest).
            let mut single: Option<ContentId> = None;
            let (mut findings, mut failed, mut said) = (0u32, false, None);
            // The body's words why and its findings, in its scratch until the body ends.
            let mut why = blaze_own::String::new_in(sc);
            // The refused macro calls the body is not checked under, each once, its words in the
            // request's heap: the note's `calls` ([`Said::Unchecked`]), copied out when it is made.
            let mut calls: Vec<&'static str, _> = Vec::new_in(sc);
            let mut seen_calls: blaze_own::BTreeSet<&'static str, _> = blaze_own::BTreeSet::new_in(sc);
            // Whether a cause of `why` is not about borrows alone: the body's types were then not
            // checked whole ([`Said::Unchecked`]); else only its borrows were ([`Said::BorrowsUnchecked`]).
            let mut types_short = false;
            let mut found: Vec<BodyFinding<'_>, &Frame> = Vec::new_in(sc);
            let mut exact_findings = blaze_own::BTreeSet::new_in(sc);
            let mut written_findings = blaze_own::BTreeSet::new_in(sc);
            // The fns declared in its bodies that the check reached: its covers too.
            let mut locals: Vec<ItemKey, &Frame> = Vec::new_in(sc);
            // Its clean bodies' typed records, copied out of the checker's work.
            let mut typed: Vec<&[u8], &Frame> = Vec::new_in(sc);
            let mut untyped_clean = 0u32;
            let mut d189_held_bodies = 0u32;
            let mut frozen_collapsed = 0u64;
            let before = cost.spent();
            // A head the frozen form could not give it (rule 3: never lowered instead).
            let mut seed_refused = false;
            let mut scope_required = false;
            // The entry's text as its bodies were checked from (its crate's records, the member at
            // 0), and its crate's edition: what its findings' ranges are said as tokens of.
            let item_text = opened.records.file_now(0, one.place.file).and_then(|text| text.get(one.place.item.to_usize())).zip(NamesSource::edition_of(opened.records, 0));
            for (at, item) in one.items.iter().enumerate() {
                let cycle = BodyScratch::new(&mut item_scratch, scratch_keep, shared.keep_scratch, &mut item_use);
                let body_sc = cycle.frame();
                let body_erased = blaze_own::Erased::new(body_sc);
                let body_alloc = body_erased.handle();
                let mut encoding = Covariant::new(blaze_own::cap::String::new(), body_alloc);
                let mut active = Recorder::with_scratch(
                    RecorderOpts { alloc: body_alloc },
                    &worker_reads.bindings,
                    &mut worker_reads.scratch,
                );
                if let Some(preplaced) = preplaced_front.as_deref() {
                    if at == 0 {
                        semantic_deps.extend_from_slice(&front_deps);
                        raw_blooms.extend_from_slice(&front_blooms);
                        frozen_seen.copy_from(&preplaced_frozen);
                    }
                    active.seed_preplaced(preplaced);
                    active.mark_front_seeded();
                }
                if d189_held.as_ref().and_then(|hb| hb.held_body(*item)).is_some() {
                    d189_held_bodies = d189_held_bodies.saturating_add(1);
                }
                let mut asked = one.task;
                asked.planned.name = Name::new(Kind::BodyCheck, item.0);
                mem.allocating = "the body checker's verdict lists";
                #[cfg(test)]
                crate::engine_check::stack_probe::at("run_stretch: a body's check");
                let result = {
                    let keyer = BodyReadKeyer::new(shared.grains, frozen_scope, &frozen_seen, shared.plants.fine_buckets, &mut ids)
                        .with_interface_own(interface_own)
                        .with_impl_widener(&impl_widener);
                    let mut check = || check_body_item(tables, &asked, &body_frame, body_alloc, &mut active, Some(&keyer), &mut encoding, stretch_store.as_mut());
                    #[cfg(test)]
                    let checked = if shared.plants.check_only_guard {
                        match work::unwinding(check) {
                            Ok(result) => result,
                            Err(work::Panicked) => {
                                said = Some(Said::Panicked);
                                break;
                            }
                        }
                    } else {
                        check()
                    };
                    #[cfg(not(test))]
                    let checked = check();
                    frozen_collapsed = frozen_collapsed.saturating_add(keyer.frozen_collapsed());
                    checked
                };
                #[cfg(test)]
                let result = result.and_then(|body| {
                    use blaze_ladder::front2::tables::recorder::ReadSink;
                    if !matches!(mem.fault, Some(BodyFault::MissingFact | BodyFault::OweMissingFact | BodyFault::DropMissingFactRead)) {
                        return Ok(body);
                    }
                    let log = opened.sources.0.data.borrow();
                    let (path, _, _) = log.get(data_at).unwrap_or_else(|| panic!("the missing-fact fixture must read its include"));
                    let data = CellId { of: Name::file(path.as_bytes()), cell: WHOLE };
                    let key = blaze_typeck::ItemKey(u128::from_be_bytes(shared.reads.cell(&data).0[..16].try_into().unwrap_or_else(|e| panic!("a digest prefix: {e:?}"))));
                    let keys = blaze_ladder::front2::keys::Keys::new();
                    let Err(error) = blaze_ladder::front2::tables::head::fact_cell(opened.records, &keys, key) else {
                        panic!("unexpected head for the data digest");
                    };
                    let shown = blaze_ladder::front2::item_shown::FactDefinition::of(opened.records, key, None, body_alloc);
                    active = Recorder::with_shared_bindings(RecorderOpts { alloc: body_alloc }, &worker_reads.bindings);
                    for &key in &body.reads {
                        active.read(key);
                    }
                    Err(TaskError::Cell { key, ask: blaze_ladder::front2::tables::task::CellAsk::Fact(blaze_ladder::front2::reads::FactKind::Head), holder: key, shown, error })
                });
                // A deduplicated read's raw representative can vary with offer order.
                // Only unplaced reads still need source or table lookup.
                let mut resolve = |key, placement: Option<PlacedCell>| match placement {
                    Some(cell) => retained_cell_id(cell).map(Some),
                    None => EvalReadError::place(key, &mut ids, opened.records, shared.heads, frozen_scope, shared.plants.fine_buckets, interface_own),
                };
                match result {
                    Ok(body) => {
                        active.append_semantic_deps(own_prefix, &mut semantic_deps);
                        raw_blooms.extend_from_slice(&active.mod_blooms());
                        mem.recorded += body.read_tally.kept;
                        mem.body_offers += body.read_tally.offered;
                        mem.offered += body.read_tally.offered;
                        mem.asks.add(body.read_tally);
                        add_work(&mut mem.work, &body.work);
                        for &key in &body.reads {
                            mem.kinds.add(key);
                        }
                        mem.allocating = "the body's local function key list";
                        locals.extend_from_slice(&body.locals);
                        // Its typed record (D163 R1), keyed later by its bytes and named by its
                        // run facts: what `blaze run` builds from instead of checking it again.
                        mem.allocating = "the body's typed record";
                        match body.typed.as_ref() {
                            Some(bytes) => typed.push(sc.alloc_slice_copy(bytes.as_slice())),
                            None if !body.failed => untyped_clean = untyped_clean.saturating_add(1),
                            None => {}
                        }
                        // The constants' defining texts the body's evaluator read are reads of the
                        // body (K1h): placed like a head's, or the body is refused by name.
                        mem.allocating = "the constant text cell list";
                        if let Err(unplaced) = crate::engine_head_consts::eval_reads(opened.records, shared.heads, &body.const_texts, &mut |cell| {
                            if entry_shared.as_mut().map_or(true, |seen| seen.insert(cell)) {
                                with alloc = w { reads.push(cell); }
                            }
                        }) {
                            let crates = group.crates.opened(shared.by_need, g);
                            let why = crate::engine_head_consts::UnplacedIn { unplaced: &unplaced, crates: &crates };
                            scope_required = true;
                            said = Some(Said::Refused(crate::engine_head_notes::leak(g, format_args!("a constant body's text read: {why}"))));
                            break;
                        }
                        whole.update(&body.out.0);
                        // A slice's verdicts, digested into its entry's out at the join.
                        if one.part.is_some() {
                            run_out.outs.push(body.out);
                        }
                        mem.allocating = "the recorded cell ID list";
                        #[cfg(test)]
                        let direct_impl_widen = !shared.plants.fine_buckets && !shared.plants.all_dependencies_settled;
                        #[cfg(not(test))]
                        let direct_impl_widen = !shared.plants.fine_buckets;
                        with alloc = w { reads.reserve(body.reads.len()); }
                        let placements = active.transferred_placements();
                        if body.reads.len() != placements.len() {
                            return Err(GatherFailure::Placement("body read placements lost alignment"));
                        }
                        for (&key, placement) in body.reads.iter().zip(placements.iter()) {
                            match resolve(key, placement) {
                                Ok(Some(id)) => {
                                    if direct_impl_widen && id.of.kind == Kind::ImplBucket && id.of.subject != ABSENT {
                                        impl_widener.borrow_mut().observe_placed(id.of, id.cell.0);
                                    } else if (id.of.kind != Kind::UnitGraph && id.cell != WHOLE)
                                        || entry_shared.as_mut().map_or(true, |seen| seen.insert(id))
                                    {
                                        with alloc = w { reads.push(id); }
                                    }
                                }
                                Ok(None) => {}
                                Err(error) => {
                                    scope_required = true;
                                    said = Some(match error {
                                        EvalReadError::Id(error) => Said::Task(error),
                                        other @ (EvalReadError::Full(_) | EvalReadError::InvalidKind(_) | EvalReadError::Text(_)) => {
                                            Said::Refused(other.words(&group.crates.opened(shared.by_need, g), g))
                                        }
                                    });
                                    break;
                                }
                            }
                        }
                        if said.is_some() {
                            break;
                        }
                        mem.allocating = "the body's findings and note words";
                        findings = findings.saturating_add(body.findings);
                        // Its findings as `check` files them. A type error that a refused macro
                        // call may have caused (front2 path_miss_shown.rs `MACRO_REFUSED`: the
                        // name may be one the call would have made) is no error of the body: the
                        // body is NOT CHECKED under that call, and its note says so in the form
                        // every not-checked note has ("not checked because <cause>: ..", as a head
                        // that could not be frozen says it), so the reader sees which item went
                        // unchecked and why (rules 3, 19; check-is-a-whole-check).
                        let written = one.place.written.get(at).copied().flatten();
                        for line in body.said.iter() {
                            if let SaidWhat::Type { .. } = line.what {
                                if let Some((_, cause)) = line.words.as_str().split_once(blaze_ladder::front2::MACRO_REFUSED) {
                                    types_short = true;
                                    // Each call once, apart from the own causes: the cause is the
                                    // call's failure alone, said once (the miss's words before it only
                                    // repeat it: "function `foo` .. unknown, because a macro call of
                                    // its module was refused: <the call's failure>").
                                    if !seen_calls.contains(cause) {
                                        let cause = leak(g, format_args!("{cause}"));
                                        seen_calls.insert(cause);
                                        calls.push(cause);
                                    }
                                    continue;
                                }
                            }
                            // A finding in a local fn of the body (front2 tables/task.rs
                            // `Said::within`) is shown at the item's start, labelled
                            // `<outer>::<local>` (the `Unplaced` form).
                            let local;
                            let written = if let Some(name) = &line.within {
                                let outer = written.map_or(one.label, |place| place.label);
                                local = blaze_own::text::format(body_sc, core::format_args!("{outer}::{name}"));
                                let words = written.map_or("a local function, shown at the item's start: ", |place| place.words);
                                Some(Unplaced { label: local.as_str(), words })
                            } else {
                                written
                            };
                            match found_of(line, written, item_text, body_sc) {
                                Ok(Some(one_found)) => {
                                    // A macro-written free item in a block (e.g. `const` from a
                                    // macro inside a fn body) is checked both via `each_from`
                                    // (`host::ITEM`) and via `in_blocks` (`{a block of host}::ITEM`
                                    // so its block-module library key and nested statics enter
                                    // `covers`). Report each finding once (rule 77).
                                    // Index the structured label and words before formatting can
                                    // make an unrelated suffix look like the same diagnostic.
                                    let BodyFinding { rule, at, message } = one_found;
                                    let leaf = written.and_then(|u| u.label.rsplit_once("::").map(|(_, name)| name));
                                    let words = line.words.as_str();
                                    let dup_block = written.map_or(false, |u| u.words == crate::body_types::covered::BLOCK_UNPLACED)
                                        && leaf.map_or(false, |name| written_findings.contains(&(rule, at, name, words)));
                                    if dup_block || (one.items.len() > 1 && exact_findings.contains(&(rule, at, message))) {
                                        findings = findings.saturating_sub(1);
                                        continue;
                                    }
                                    let message: &[u8] = sc.alloc_slice_copy(message);
                                    if one.items.len() > 1 {
                                        exact_findings.insert((rule, at, message));
                                    }
                                    if let Some(name) = leaf {
                                        written_findings.insert((rule, at, &*sc.alloc_str(name), &*sc.alloc_str(words)));
                                    }
                                    found.push(BodyFinding { rule, at, message });
                                }
                                Ok(None) => {}
                                // Never quietly dropped (rule 3): the body is then not checked whole.
                                Err(cause) => {
                                    types_short = true;
                                    if !why.is_empty() {
                                        why.push_str("; ");
                                    }
                                    why.push_str(cause);
                                }
                            }
                        }
                        // The first failed body's words why (rule 19): its verdict's not-checked lines.
                        if body.failed && !failed {
                            for line in body.said.iter() {
                                let cause = match &line.what {
                                    SaidWhat::NotChecked { cause } => cause.as_str(),
                                    SaidWhat::BorrowsNotChecked => "borrows not checked",
                                    SaidWhat::Type { .. } | SaidWhat::Lint { .. } | SaidWhat::Borrow { .. } => continue,
                                };
                                if !why.is_empty() {
                                    why.push_str("; ");
                                }
                                why.push_str(cause);
                                why.push_str(": ");
                                push_keyless(&mut why, line.words.as_str());
                            }
                        }
                        // A failed verdict whose only gap is the borrow check: types checked whole.
                        let borrows_only = body.said.iter().any(|l| matches!(l.what, SaidWhat::BorrowsNotChecked)) && !body.said.iter().any(|l| matches!(l.what, SaidWhat::NotChecked { .. }));
                        types_short |= body.failed && !borrows_only;
                        failed |= body.failed;
                        if one.items.len() == 1 && one.part.is_none() {
                            single = Some(body.out);
                        }
                    }
                    Err(mut error) => {
                        if let Some(what) = active.allocating() {
                            mem.allocating = what;
                        }
                        mem.unfinished_reads(&active);
                        let item_full = body_sc.take_refusal().map(|full| (full.used, body_sc.reserved()));
                        if let Some(limit) = frame_limit(mem.allocating, stretch_store.as_ref(), item_full) {
                            // A fallible write can return TaskError instead of unwinding.
                            return Err(GatherFailure::Frame(limit));
                        }
                        if let TaskError::Cell { shown, .. } = &mut error {
                            shown.version = shown.krate.and_then(|i| group.crates.world_at(i)).map(|at| group.list.version(at));
                        }
                        seed_refused = matches!(error, TaskError::Seed { .. }) || matches!(&error, TaskError::Cell { error, .. } if matches!(error.failure(), Some(FreezeFailure::Record { .. })));
                        // The checker converts its verdict's facts to reads after checking.
                        // If that conversion stopped, even the unvisited suffix can have
                        // affected the answer. Only a stop during setup has a complete prefix.
                        scope_required = !matches!(error, TaskError::NotABody { .. } | TaskError::Lang(_));
                        // Seed failures can precede both the bulk flush and fact conversion.
                        // Keep the failed head below, but only setup errors certify a prefix.
                        if !scope_required {
                            // The owner's root and the graph selected the lang crates
                            // and the unit in which body_of looked for this item.
                            // An unplaceable key below restores the scope requirement.
                            with alloc = w { reads.push(CellId { of: group.own, cell: WHOLE }); }
                            // D187: the graph's cells of the owner's crate and of its lang
                            // crates (engine_units.rs `crate_cell`), what selected them, not
                            // the whole graph's: a bump of another crate leaves this body.
                            // The graph defines them whenever it has a crate list, the
                            // precondition of any group (engine_check.rs `publish`).
                            for &at in core::iter::once(&0).chain(group.lang.iter()) {
                                if let Some(world_at) = group.crates.world_at(at) {
                                    with alloc = w { reads.push(crate::engine_units::crate_cell_id(&group.list.key(world_at))); }
                                }
                            }
                            match active.keys() {
                                Ok(keys) => {
                                    let placements = active.placed_keys();
                                    if keys.len() != placements.len() {
                                        return Err(GatherFailure::Placement("body read prefix lost placement alignment"));
                                    }
                                    for (&key, placement) in keys.iter().zip(placements.iter()) {
                                        match resolve(key, placement) {
                                            Ok(Some(mut id)) => {
                                                if !shared.plants.fine_buckets && id.of.kind == Kind::ImplBucket && id.of.subject != ABSENT && impl_widener.borrow().is_widened(id.of) {
                                                    id.cell = WHOLE;
                                                }
                                                with alloc = w { reads.push(id); }
                                            }
                                            Ok(None) => {}
                                            Err(EvalReadError::Full(_) | EvalReadError::Id(_) | EvalReadError::InvalidKind(_) | EvalReadError::Text(_)) => {
                                                scope_required = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                Err(_) => scope_required = true,
                            }
                        }
                        said = Some(Said::Task(error));
                        break;
                    }
                }
            }
            // AN INCLUDED DATA FILE IS A READ of the body that included it (rule 21), with the
            // digest of what the body was handed (job_texts.rs `read_data`), so an edit of the
            // file enters the body again: through its `FileItems` record when today's plan has one
            // (a literal include), else through its checkout-read `Given` cell, the one a build
            // script's `file:` read of it has, followed from the next request on ([`data_read`]).
            mem.allocating = "the included data-file read list";
            let mut data_reads = with alloc = w { Scratch::new() };
            let mut data_seen = with alloc = w { Scratch::new() };
            let mut data_unnamed = false;
            for &(path, _, bytes) in opened.sources.0.data.borrow().iter().skip(data_at) {
                let read = data_read(shared.reads, path, bytes);
                with alloc = w {
                    data_reads.push(read.id);
                    data_seen.push((read.id, read.seen));
                }
                match read.cell {
                    DataCell::Planned => {}
                    DataCell::Followed => {
                        // PLANTED CONTROL, tests only (rule 23): the leaf is never kept, so no
                        // task defines the cell and an edit of the file is missed.
                        #[cfg(test)]
                        if mem.fault == Some(BodyFault::DropDataLeaf) {
                            continue;
                        }
                        run_out.data_files.push((blaze_own::String::from_str_in(path, at_phase), read.seen));
                    }
                    DataCell::Unnamed => data_unnamed = true,
                }
            }
            // D111, A BODY'S CALL THAT READ OUTSIDE ITS PACKAGE (inside the workspace): a warning
            // finding of this body at the call, with the words names/include_outside.rs gives the
            // same call at item level (the call, the file read, the package), never an error.
            mem.allocating = "the body's left-package warnings";
            let package = group.crates.world_at(0).map(|at| group.list.shown_from(at));
            for &(from, at, shape, call, path) in opened.sources.0.left.borrow().iter().skip(left_at) {
                found.push(left_found((from, at, shape, call, path), package, one.place.item, item_text, sc));
                findings = findings.saturating_add(1);
            }
            // Stage-2 unsafe policy enforcement: when `UnsafePolicy::ForbidNonBlessed` is active
            // and this crate is not a trusted-origin blessed platform crate, forbid `unsafe`
            // blocks, `unsafe fn`, `unsafe impl`, `unsafe trait`, and `asm!` (in both source and
            // macro-expanded bodies), naming `--allow-unsafe` in the diagnostic.
            let is_blessed_member = group.crates.world_at(0).map_or(false, |at| {
                crate::names::is_blessed_platform_crate(
                    CrateGraph::name(&group.list, at),
                    CrateGraph::toolchain(&group.list, at),
                )
            });
            if shared.stage.unsafe_policy.forbids_non_blessed() && !is_blessed_member && said.is_none() {
                let mut disallowed: Option<(FoundAt, &'static str)> = None;
                if let Some((text, edition)) = item_text {
                    if let Some((start, end, label)) = scan_stage2_unsafe_tokens(text) {
                        let at = blaze_zir::token_place(text, edition, start..end)
                            .map_or(FoundAt::Start, FoundAt::Tokens);
                        disallowed = Some((at, label));
                    }
                }
                if disallowed.is_none() {
                    for item in one.items.iter() {
                        if let Some(it) = NamesSource::text_of(opened.records, *item) {
                            if let Some((_, _, label)) = scan_stage2_unsafe_tokens(it.text) {
                                disallowed = Some((FoundAt::Start, label));
                                break;
                            }
                        }
                    }
                }
                if let Some((at, label)) = disallowed {
                    let mut message: Vec<u8, &Frame> = Vec::new_in(sc);
                    message.extend_from_slice(b"E0133\x1F");
                    message.extend_from_slice(label.as_bytes());
                    message.extend_from_slice(b" is disallowed in non-blessed crates without `--allow-unsafe`");
                    let msg_bytes = &*message.into_bump_slice();
                    whole.update(msg_bytes);
                    found.push(BodyFinding { rule: crate::body_types::TYPES, at, message: msg_bytes });
                    findings = findings.saturating_add(1);
                    failed = true;
                    typed.clear();
                    single = Some(whole.finish());
                }
            }
            // A failed snapshot can reflect a transient file or store read. Even
            // unchanged scope cells cannot certify it on the next request.
            let scope_error = scope_failure.take();
            if let Some(words) = scope_error {
                if !matches!(said, Some(Said::Panicked)) {
                    said = Some(Said::Refused(words));
                    scope_required = true;
                    seed_refused = false;
                }
            }
            // A scope crate opened by need whose record did not open (front_load.rs
            // `StoreLoad::refused`): the records answered this body, and every later one of the
            // stretch, as if the crate held nothing (front2 keeps the miss per job), so its verdict
            // stands on nothing and is refused by name, as the oracle arm cuts the scope at the
            // setup (`scope_of`, `CutWhy::Unreadable`). Sticky: every body after the first ask.
            if let Some((k, words)) = opened.load.refused() {
                if !matches!(said, Some(Said::Panicked)) {
                    let krate = group.crates.world_at(k).map_or("?", |at| CrateGraph::name(&group.list, at));
                    said = Some(Said::Refused(leak(g, format_args!("its member's check scope holds `{krate}`, whose names record could not be read: {words} (engine_bodies.rs `run_stretch`)"))));
                    scope_required = true;
                    seed_refused = false;
                }
            }
            if let Some(words) = seed.and_then(|s| s.lang_refused()) {
                if !matches!(said, Some(Said::Panicked)) {
                    said = Some(Said::Refused(words));
                    scope_required = true;
                    seed_refused = false;
                }
            }
            // Surface any expansion read error (`OldForm`, `Missing`, `Zstd`, etc.) recorded by
            // `StoreLoad` during this body's check when the body was refused, so failures do not
            // collapse into opaque `NoText`.
            if !scope_required && said.is_some() && !matches!(said, Some(Said::Panicked)) {
                if let Some(words) = opened.load.with_first_unserved_error_since(unserved_at, |err| {
                        leak(g, format_args!("an expansion record read during this body's check failed: {err} (engine_bodies.rs `run_stretch`)"))
                    }) {
                    said = Some(Said::Refused(words));
                    seed_refused = false;
                }
            }
            // Evaluator definitions persist across the stretch. Rows with a complete
            // read list take its prefix. Seed refusals already require the entire scope.
            mem.allocating = "the constant evaluator's cell ID list";
            let index_reads = seed.map_or(0, |s| s.index_reads());
            let placed = if !scope_required {
                eval.update(evaluated, index_reads, &mut ids, opened.records, shared.heads, frozen_scope, shared.plants.fine_buckets, interface_own)
                    .map_err(|error| error.words(&group.crates.opened(shared.by_need, g), g))
            } else {
                Ok(())
            };
            mem.offered += evaluated.tally().offered - offered_before;
            let mut head_failed = None;
            if seed_refused {
                // Refused at a seed; never checked by lowering instead (rule 3). A head that cannot
                // be made is reported once, at the head (its head task's refusal, or `check`'s), and
                // each body that needs it is NOT CHECKED, its note naming the head by path (rule 19):
                // the incomplete status, as `check`'s, never a second error a body. Only the engine's
                // own inconsistency (unequal bytes on a second freeze, a table full, a cell the table
                // should hold and does not, bytes that do not read) stays the body's failure.
                mem.allocating = "the refused head's cause and scope read list";
                body_tally.refused = body_tally.refused.saturating_add(1);
                let mut head: Option<Want> = None;
                said = match said {
                    Some(Said::Task(TaskError::Seed { body, error: SeedError::Freeze(error) })) => {
                        match unmade_cell(&error) {
                            Unmade::Head(asked) => {
                                head = Some(asked);
                                let label = |cell| crate::engine_head_notes::cause_label(opened.records, cell, g);
                                let step = |cell| {
                                    // Only failed freezes need a retained entry. A refusal from cell_of,
                                    // for example, is the typed error of this ask itself.
                                    if !matches!(error.failure(), Some(FreezeFailure::Again { .. } | FreezeFailure::NotTheirs { why: NotTheirs::Failed { .. }, .. })) {
                                        return Some(Step::End(cell, Cause::own(&error, opened.records, g)));
                                    }
                                    if let Some(local) = seed.and_then(|s| s.with_failure(cell, |failure| seed_cause(cell, failure, shared.seeds, opened.records, &mut head_failed, g))) {
                                        return Some(local);
                                    }
                                    // A member's head belongs to its head task. This also covers a
                                    // stretch's last Needs edge into another source.
                                    let crate::engine_heads::HeadAt::Cell { cell: id, .. } = owners.place(opened.records, &head_cell_id(cell), g)? else { return None };
                                    let refused = shared.stage.heads_failed.find(id.of, id.cell)?;
                                    Some(Step::End(cell, refused.cause))
                                };
                                Some(unmade_head(asked, step, label, &mut body_tally, sc, g))
                            }
                            Unmade::Unnamed => Some(Said::Unchecked { why: leak(g, format_args!("not checked because a head it reads could not be made: {error}")), calls: &[] }),
                            Unmade::Engine => Some(Said::Task(TaskError::Seed { body, error: SeedError::Freeze(error) })),
                        }
                    }
                    Some(Said::Task(error @ TaskError::Cell { .. })) => {
                        if let TaskError::Cell { error: cell, .. } = &error {
                            if let Some(FreezeFailure::Record { want, .. }) = cell.failure() {
                                head = Some(*want);
                            }
                        }
                        Some(Said::Task(error))
                    }
                    Some(Said::Task(TaskError::Seed { body, error })) => {
                        if let SeedError::NotFrozen { cell, .. } | SeedError::Unequal { cell }
                            | SeedError::Full { cell, .. } | SeedError::NotInItsUnit { cell, .. }
                            | SeedError::NoMemberCell { cell, .. } = &error {
                            head = Some(*cell);
                        }
                        Some(Said::Task(TaskError::Seed { body, error }))
                    }
                    other => other,
                };
                match head {
                    Some(want) => {
                        // Place the failed head's cell to its owning `Signature` task (same rule
                        // as `widen`, rule 21): `head_cell_id(want)` is unplaced (keyed by item,
                        // not task name), and `data_reads` bypasses `widen_as`, so leaving it
                        // unplaced recorded a phantom cell that was forever `ABSENT` and never
                        // woke the body when the head was repaired. Widening a placed member head
                        // to its file would wake unrelated edits; keep its exact head cell.
                        let raw = head_cell_id(want);
                        match owners.place(opened.records, &raw, g) {
                            Some(crate::engine_heads::HeadAt::Cell { cell, .. }) => with alloc = w { data_reads.push(cell) },
                            Some(
                                crate::engine_heads::HeadAt::Dependency(of)
                                | crate::engine_heads::HeadAt::OfTheBody(of)
                                | crate::engine_heads::HeadAt::Unlisted { scope: of, .. },
                            ) => with alloc = w { data_reads.push(CellId { of, cell: WHOLE }) },
                            None => scope_required = true,
                        }
                    }
                    None => scope_required = true,
                }
            }
            if let Err(words) = placed {
                scope_required = true;
                said.get_or_insert(Said::Refused(words));
            }
            let body_cost = cost.spent().since(&before);
            run_out.cost.add(&body_cost);
            if shared.seeds.is_some() && said.is_none() {
                body_tally.seeded = body_tally.seeded.saturating_add(1);
                body_tally.rounds = body_tally.rounds.saturating_add(body_cost.rounds);
            }
            if let Some(said) = said {
                let (done, stands) = if scope_error.is_some() || matches!(said, Said::Panicked) {
                    Outcome::owed(&one.task, alloc)
                } else if scope_required {
                    let done = shared.refused_scope(one, group, data_reads.iter().copied(), alloc);
                    mem.count_scope(&done);
                    (done, Stands::ByReads)
                } else {
                    with alloc = w { reads.extend_from_slice(&eval.ids); }
                    let mut widener_ref = impl_widener.borrow_mut();
                    mem.before = u64::try_from(reads.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(widener_ref.entry_count())
                        .saturating_add(frozen_collapsed)
                        .saturating_add(widener_ref.collapsed());
                    let impl_buckets = (!shared.plants.fine_buckets).then_some(&mut *widener_ref);
                    let (wide, _) = widen_as(shared, &reads, group, &mut owners, opened.records, impl_buckets, w, &mut mem);
                    let row = row_of(wide, one.held, &data_reads, shared, &mut mem, sc, alloc);
                    Outcome::failed(&one.task, row, alloc)
                };
                let (mut done, stands) = (done, data_stands(stands, data_unnamed));
                saw_data(&mut done.reads, &data_seen).map_err(GatherFailure::MissingData)?;
                #[cfg(test)]
                let (done, stands) = match mem.fault {
                    Some(BodyFault::OweMissingFact) => (done, Stands::OwedNextRequest),
                    Some(BodyFault::DropMissingFactRead) => {
                        let mut done = done;
                        done.reads.retain(|(id, _)| *id != data_reads[0]);
                        (done, stands)
                    }
                    None | Some(BodyFault::RowFrame | BodyFault::WidenPanic | BodyFault::MissingFact | BodyFault::DropDataLeaf) => (done, stands),
                };
                let note = Some((said.map_task(|error| blaze_own::Box::new_in(error, at_phase)), head_failed));
                // Its locals keep the entry's class: a call of one is refused naming it, not
                // as a fn the table holds nothing for.
                // Not checked whole: no typed record of it is put.
                return Ok(BodyResult { done, note, found: Vec::new_in(sc), locals, typed: Vec::new_in(sc), mod_blooms: Vec::new_in(sc), semantic_deps: Vec::new_in(sc), untyped_clean: 0, d189_held_bodies, checked: false, stands });
            }
            // Rule 25: the lines record's bytes a function of the findings alone.
            found.sort_unstable_by(|a, b| (a.at, a.rule, a.message).cmp(&(b.at, b.rule, b.message)));
            // Its verdict: one item's as it is (its one define the verdict cell unless it failed);
            // an entry's expansion bodies (or none: an expansion that wrote no body is a pass that
            // read its crate's names), one verdict cell, the merged digest.
            let (out_id, defines_verdict) = match single {
                Some(out_id) => (out_id, !failed),
                None => (whole.finish(), true),
            };
            if one.items.is_empty() {
                with alloc = w { reads.push(CellId { of: group.own, cell: WHOLE }); }
            }
            with alloc = w { reads.extend_from_slice(&eval.ids); }
            let mut widener_ref = impl_widener.borrow_mut();
            mem.before = u64::try_from(reads.len())
                .unwrap_or(u64::MAX)
                .saturating_add(widener_ref.entry_count())
                .saturating_add(frozen_collapsed)
                .saturating_add(widener_ref.collapsed());
            mem.work.cells = (reads.capacity() * core::mem::size_of::<CellId>()).widen_to::<u64>();
            let impl_buckets = (!shared.plants.fine_buckets).then_some(&mut *widener_ref);
            let (wide, unfrozen) = widen_as(shared, &reads, group, &mut owners, opened.records, impl_buckets, w, &mut mem);
            // The row, made now from what it keeps: its reads copied out of the scratch at their
            // length, its one define (rule 11; lane BD3).
            let mut defines: SVec<'a, (Cell, ContentId)> = SVec::with_capacity_in(usize::from(defines_verdict), alloc);
            if defines_verdict {
                defines.push((blaze_ladder::front2::tables::task::VERDICT_CELL, out_id));
            }
            let mut done = Outcome::made(&one.task, out_id, defines, row_of(wide, one.held, &data_reads, shared, &mut mem, sc, alloc), findings, failed);
            saw_data(&mut done.reads, &data_seen).map_err(GatherFailure::MissingData)?;
            // A head it read has no frozen head: the body fails by that read (rule 3), naming the
            // head and quoting why (engine_head_notes.rs), its reads kept so the head's repair
            // enters it again.
            mem.allocating = "the body's retained findings and note words";
            if let Some((task, cell)) = unfrozen {
                if !done.failed {
                    done.failed = true;
                    done.defines.clear();
                    done.findings = done.findings.max(1);
                }
                types_short = true;
                // After the body's own reason when it has one: both are said.
                if !why.is_empty() {
                    why.push_str("; ");
                }
                shared.stage.heads_failed.body_words(task, cell, &mut why);
            }
            // One a body not checked whole (its verdict failed, or a line of it could not be said
            // as a finding): in the request's heap, as the labels are.
            // Reserve destination space without publishing a finding or any message bytes.
            // A panic in either reserve leaves the run's lengths untouched.
            run_out.found.reserve(found.len());
            run_out.messages.reserve(found.iter().map(|finding| finding.message.len()).sum());
            mem.scratch = sc.used().widen_to::<u64>();
            let said = (done.failed || !why.is_empty() || !calls.is_empty()).then(|| {
                let words = leak(g, format_args!("{why}"));
                if types_short {
                    // A body under no call allocates no list: the empty slice is static.
                    let calls: &'static [&'static str] = if calls.is_empty() {
                        &[]
                    } else {
                        let mut kept = Vec::with_capacity_in(calls.len(), g);
                        kept.extend_from_slice(&calls);
                        kept.leak_static()
                    };
                    Said::Unchecked { why: words, calls }
                } else {
                    Said::BorrowsUnchecked(words)
                }
            });
            semantic_deps.sort_unstable();
            semantic_deps.dedup();
            // The evaluator's prefix joins the row above. Its binding lookups must
            // also widen any structural-only or narrower mask from the item checks.
            if !eval.ids.is_empty() {
                raw_blooms.extend_from_slice(&evaluated.mod_blooms());
            }
            let mod_blooms = collect_mod_blooms(opened.records, own_prefix, &raw_blooms, Some(frozen_scope), sc);
            Ok(BodyResult { done, note: said.map(|said| (said, None)), found, locals, typed, mod_blooms, semantic_deps, untyped_clean, d189_held_bodies, checked: true, stands: data_stands(Stands::ByReads, data_unnamed) })
        };
        #[cfg(test)]
        let outcome = if shared.plants.check_only_guard {
            let mut gather = gather;
            Ok(gather())
        } else {
            work::unwinding(gather)
        };
        #[cfg(not(test))]
        let outcome = work::unwinding(gather);
        // The constructor resets between items. Trim the last item's buffers
        // here as well, including when an unwind ends the stretch early.
        worker_reads.scratch.reset();

        // No body has published anything yet. On unwind discard the entire stretch, including
        // its evaluator, freezer and data-file log: they may hold prefixes of this body's work.
        // The next body starts with reset scratch and newly opened stretch records.
        // A frame refusal still did this work. Use the same entry-wide counts on the
        // stage's reads line and on the named body, including the last unfinished item.
        body_tally.reads.offered = mem.body_offers;
        body_tally.reads.kept = mem.recorded;
        body_tally.reads.memo = mem.asks.memo;
        body_tally.reads.filtered = mem.asks.filtered;
        body_tally.reads.covered = mem.asks.covered;
        body_tally.reads.by_kind = mem.asks.by_kind;
        let outcome = match outcome {
            Ok(Ok(body)) => match frame_limit(mem.allocating, stretch_store.as_ref(), item_use.refusal) {
                None => Ok(body),
                Some(limit) => Err(GatherFailure::Frame(limit)),
            },
            Ok(Err(failure)) => Err(failure),
            Err(work::Panicked) => Err(frame_limit(mem.allocating, stretch_store.as_ref(), item_use.refusal)
                .map_or(GatherFailure::Panicked, GatherFailure::Frame)),
        };
        let stopped = outcome.is_err();
        let result = match outcome {
            Ok(result) => {
                tally.add(&body_tally);
                result
            }
            Err(failure) => {
                tally.reads.add(body_tally.reads);
                mem = BodyMem {
                    scratch: sc.peak().max(item_use.peak).widen_to::<u64>(),
                    after: 0, whole: 0, names: 0, heads: 0, buckets: 0, other: 0,
                    ..mem
                };
                let (said, done, stands) = match failure {
                    GatherFailure::Frame((used, reserve, what, stands)) => {
                        let mut said = Said::FrameUsedUp { used: used.widen_to::<u64>(), reserve: reserve.widen_to::<u64>(), what, offers: mem.body_offers, kept: mem.recorded, kinds: mem.kinds.top(), stands };
                        let done = if stands == Stands::ByReads {
                            let log = opened.sources.0.data.borrow();
                            // Each data read as the checked body's ([`data_read`]): a computed
                            // include's file followed too, so its `Given` task's first answer
                            // enters the refused body again; one no cell names refused by name.
                            let data = log.iter().skip(data_at).map(|&(path, _, bytes)| {
                                let read = data_read(shared.reads, path, bytes);
                                match read.cell {
                                    DataCell::Planned => {}
                                    DataCell::Followed => run_out.data_files.push((blaze_own::String::from_str_in(path, at_phase), read.seen)),
                                    DataCell::Unnamed => {
                                        if matches!(said, Said::FrameUsedUp { .. }) {
                                            if let Some(words) = shared.missing_data(one.label, path, read.id) {
                                                said = Said::Refused(words);
                                            }
                                        }
                                    }
                                }
                                read.id
                            });
                            let done = shared.refused_scope(one, group, data, alloc);
                            mem.count_scope(&done);
                            done
                        } else {
                            Outcome::owed(&one.task, alloc).0
                        };
                        (said, done, stands)
                    }
                    GatherFailure::Placement(why) => {
                        let (done, stands) = Outcome::owed(&one.task, alloc);
                        (Said::Refused(why), done, stands)
                    }
                    GatherFailure::MissingData(id) => {
                        let (done, stands) = Outcome::owed(&one.task, alloc);
                        let why = leak(g, format_args!("a body's row lost its read of data file {id:?} (engine_bodies.rs row_of)"));
                        (Said::Refused(why), done, stands)
                    }
                    GatherFailure::Panicked => {
                        let (done, stands) = Outcome::owed(&one.task, alloc);
                        (Said::Panicked, done, stands)
                    }
                };
                #[cfg(test)]
                let stands = if shared.plants.checked_on_panic && matches!(said, Said::Panicked) { Stands::ByKey } else { stands };
                BodyResult { done, note: Some((said, None)), found: Vec::new_in(sc), locals: Vec::new_in(sc), typed: Vec::new_in(sc), mod_blooms: Vec::new_in(sc), semantic_deps: Vec::new_in(sc), untyped_clean: 0, d189_held_bodies: 0, checked: false, stands }
            }
        };
        opened.sources.0.data.borrow_mut().truncate(data_at);
        opened.sources.0.left.borrow_mut().truncate(left_at);
        let index = ran.len();
        // A slice never owns the whole entry's typed slot.
        let owner = if let (None, [_], [bytes]) = (one.part, one.items, result.typed.as_slice()) {
            typed_owner(one.asked, &result.locals).map(|item| (item, *bytes))
        } else {
            None
        };
        let failed = result.done.failed || result.note.is_some()
            || ((STAGE || frontier.is_some() || shared.stage.discoveries.is_some())
                && result.found.iter().any(|finding| crate::every_rule(finding.rule)));
        if let Some(stream) = shared.stage.ready.filter(|_| STAGE && failed) {
            stream.cancel();
        }
        // Hand the checked columns to the front before discovering more work,
        // compressing records or encoding facts. A missing witness prevents release.
        let pending_body = if STAGE && result.checked && !failed && result.done.findings == 0 {
            shared.stage.ready.zip(owner).and_then(|(stream, (item, bytes))| stream.stage(item, name, bytes))
        } else {
            None
        };
        if (frontier.is_some() || shared.stage.discoveries.is_some()) && result.checked && !failed {
            for &bytes in &result.typed {
                match blaze_typeck::checked_record::decode(bytes, g) {
                    Ok(checked) => {
                        let mut edges = Vec::new_in(g);
                        crate::engine_body_plan::checked_references(&checked, |key| edges.push(key));
                        if let Some(next) = shared.stage.discoveries {
                            let calls = next.pin();
                            for &key in &edges {
                                calls.insert(key);
                            }
                        }
                        if let Some((state, priority)) = frontier {
                            let mut demand = state.lock();
                            for &key in &edges {
                                demand.discover(key, priority);
                            }
                        }
                    }
                    Err(why) => {
                        if let Some(stream) = shared.stage.ready {
                            stream.cancel();
                        }
                        run_out.record_failure.get_or_insert((name, RecordFailure::Columns(why)));
                        break;
                    }
                }
            }
        }
        let entry_rule = note_rule(result.note.as_ref().map(|(said, _)| said), true);
        if let Some((said, head_failed)) = result.note {
            run_out.notes.push((index, said, head_failed));
        } else if result.checked && result.done.findings == 0 {
            run_out.clean += 1;
        }
        if result.checked {
            run_out.items += one.items.len().widen_to::<u64>();
            // A slice is counted as its entry's task once, at its first slice.
            run_out.item_tasks += u64::from(!one.items.is_empty() && one.part.map_or(true, |part| part.from == 0));
        }
        for finding in &result.found {
            run_out.messages.extend_from_slice(finding.message);
            run_out.found.push((index, finding.rule, finding.at, run_out.messages.len()));
        }
        let mut entry_typed: Option<Key> = None;
        let mut entry_semantic_deps: Option<Key> = None;
        run_out.d189_held_bodies = run_out.d189_held_bodies.saturating_add(u64::from(result.d189_held_bodies));
        if result.checked {
            run_out.untyped_clean = run_out.untyped_clean.saturating_add(result.untyped_clean);
            let drive_tag = blaze_keyed::kind::ReservedTag::Drive.tag();
            if let Some((_, bytes)) = owner {
                match crate::engine_body_record::prepare_typed_in(bytes, at_phase) {
                    Ok((key, encoded)) => {
                        let kept = match encoded {
                            crate::store::record_codec::Encoded::Compressed(kept) => kept,
                            crate::store::record_codec::Encoded::Raw(raw) => {
                                let mut kept = SVec::with_capacity_in(raw.len(), at_phase);
                                kept.extend_from_slice(raw);
                                kept
                            }
                        };
                        entry_typed = Some(key);
                        let crc = blaze_cas::plain::record_crc(&key.0, drive_tag, kept.as_slice());
                        run_out.typed.push(TypedPut { check: name, key, crc, bytes: kept });
                    }
                    Err(why) => {
                        run_out.record_failure.get_or_insert((name, RecordFailure::Encoding(why)));
                        if let Some(stream) = shared.stage.ready {
                            stream.cancel();
                        }
                    }
                }
            } else if !failed && result.done.findings == 0 {
                let unrecorded = result.typed.len().sat_u32();
                run_out.untyped_clean = run_out.untyped_clean.saturating_add(unrecorded);
            }
            if !result.mod_blooms.is_empty() {
                run_out.mod_blooms.reserve(result.mod_blooms.len());
                for &(cell, bloom) in result.mod_blooms.iter() {
                    run_out.mod_blooms.push((cell, name, bloom));
                }
            }
            if one.part.is_none() {
                let bsd1_bytes = crate::unused_deps::encode_semantic_deps(&result.semantic_deps, at_phase);
                let bsd1_key = crate::unused_deps::semantic_deps_key(&bsd1_bytes);
                let bsd1_crc = blaze_cas::plain::record_crc(&bsd1_key.0, drive_tag, bsd1_bytes.as_slice());
                entry_semantic_deps = Some(bsd1_key);
                run_out.semantic_deps.push(SemanticDepsPut {
                    check: name,
                    key: bsd1_key,
                    crc: bsd1_crc,
                    bytes: bsd1_bytes,
                });
            } else {
                run_out.slice_semantic_deps.extend_from_slice(&result.semantic_deps);
            }
        }
        let mut encoded_facts = false;
        if one.part.is_none() && run_out.record_failure.is_none() {
            let class = crate::engine_body_facts::class_of(entry_rule.into_iter().chain(result.found.iter().map(|finding| finding.rule)));
            let mut covers: SVec<'_, [u8; 16]> = SVec::with_capacity_in(one.asked.len().saturating_add(result.locals.len()), at_phase);
            covers.extend(one.asked.iter().map(|key| key.0.to_be_bytes()));
            for item in result.locals.iter() {
                covers.push(blaze_ladder::front2::keys::checker_of(*item).0.to_be_bytes());
            }
            covers.sort_unstable();
            covers.dedup();
            let from = run_out.facts_bytes.len();
            match crate::engine_body_facts::write_with_body_ir(class, &covers, entry_typed, None, entry_semantic_deps, &mut run_out.facts_bytes) {
                Ok(()) => {
                    let end = run_out.facts_bytes.len();
                    if let Some(pending) = pending_body.filter(|_| class == crate::engine_body_facts::Class::Clean && entry_typed.is_some()) {
                        let facts = crate::engine_store::record_key(
                            one.task.key, result.done.out, &[], &run_out.facts_bytes[from..end],
                        );
                        pending.confirm(facts);
                        // Keep speculative maker reads separate from checker logs.
                        // The selected program must be crate zero in this name view.
                        if let (Some(jit), [lib], Some((item, bytes))) = (shared.stage.early_jit, one.items, owner) {
                            if let Some(unit) = group.crates.world_at(0) {
                                if !group.list.test(unit)
                                    && crate::engine_body_plan::root_file(&group.list, unit) == jit.file
                                    && shared.board.stopping().is_none()
                                {
                                    let open = || {
                                        if shared.board.stopping().is_some() || cx.bound().check().is_err() {
                                            return None;
                                        }
                                        // Do not carry a sticky loader refusal into a sibling order.
                                        if jit_records.as_ref().map_or(false, |code| code.load.refused().is_some()
                                            || code.load.unserved_len() != 0)
                                        {
                                            jit_records = None;
                                        }
                                        let code = jit_records.get_or_insert_with(&open_records);
                                        let names = blaze_ladder::run::make_one::NamesRecords {
                                            records: code.records, frame, lang_crates: group.lang,
                                            body_sources: Some(code.sources), impl_shelf: shared.source,
                                        };
                                        Some((names, code.load))
                                    };
                                    if !jit.front.put_typed_bytes(item, bytes) {
                                        if let Some(stream) = shared.stage.ready {
                                            stream.cancel();
                                        }
                                    } else if jit.file == one.task.planned.file && one.label == "main" {
                                        jit.emit_entry(item, *lib, open, shared.heap);
                                    } else {
                                        jit.emit_call(item, open, shared.heap);
                                    }
                                }
                            }
                        }
                    }
                    run_out.facts_index.push((index, from, end));
                    encoded_facts = true;
                }
                Err(why) => {
                    run_out.record_failure = Some((name, RecordFailure::Facts(why)));
                    if let Some(stream) = shared.stage.ready {
                        stream.cancel();
                    }
                }
            }
        }
        if !encoded_facts {
            run_out.locals.extend(result.locals.iter().map(|key| (index, *key)));
        }
        let (made_now, hits_now) = ids.counts();
        mem.ids_made = made_now - made_before;
        mem.memo_hits = hits_now - hits_before;
        mem.scratch = mem.scratch.max(sc.peak().saturating_add(item_use.peak).widen_to::<u64>());
        mem.count_done(&result.done);
        run_out.scratch_most = run_out.scratch_most.max(mem.scratch);
        if let Some(ss) = stretch_store.as_ref() {
            run_out.frames.heads_committed_most = run_out.frames.heads_committed_most.max(u64::try_from(ss.committed()).unwrap_or(u64::MAX));
        }
        let ns = clock.now().since(began).map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        let bytes = frame.used().saturating_sub(at_start).widen_to::<u64>();
        ran.push(Ran { name, label: one.label, ns, bytes, origin: Some((one.place.chain, one.edition)), note: None, found: FindingRange::default(), file: one.task.planned.file, stretch });
        out.push(result.done, result.stands);
        drop(result.found);
        drop(result.locals);
        drop(result.typed);
        drop(result.mod_blooms);
        drop(result.semantic_deps);
        drop(impl_widener);
        drop(frozen_seen);
        drop(erased);
        local_mem.record(&mem, one.task.planned.name, one.path(shared.outlined), one.label);
        running.end(shared.board.now(clock));
        // Sample before the guard resets the frame at the end of the iteration.
        let entry_committed = entry.frame().committed();
        let entry_trims = u64::from(entry.will_trim(entry_committed));
        run_out.frames.scratch_committed_most = run_out.frames.scratch_committed_most.max(entry_committed.saturating_add(item_use.committed).widen_to::<u64>());
        run_out.frames.scratch_trims += entry_trims + item_use.trims;
        if driver.after_body(stopped, clock) {
            break;
        }
    }
    // The stretch's records opened each expansion's origin column once (front2 source.rs
    // `Records::text_marks`): how many, for the stage's line.
    tally.origins_opened = tally.origins_opened.saturating_add(opened.records.opened().origins);
    taken
}

/// A verdict's line as `check` files it (body_types.rs, where a body's findings are filed; the
/// same rule numbers and message pieces): a type error as `TYPES` with its code and words, a
/// typed lint's finding by its lint's number (lints.rs `number_of`; no level kept: rule 81), a
/// move or borrow finding as `BORROWS` (a note while `BORROWS_ARE_ERRORS` is false: print.rs);
/// `None` for a not-checked line, which the body's note says. `written`: the label of a body a
/// macro wrote, or of a block's module, whose findings are at its entry's start, and the words
/// that say why. `item`: the entry's text its bodies were checked from and its edition, which
/// the entry's own findings' ranges are said as tokens of ([`FoundAt`]). `Err`: the line cannot
/// be said as a finding, and why (the body is then not checked whole: rule 3).
fn found_of<'s>(line: &Line<'_>, written: Option<Unplaced<'_>>, item: Option<(&str, blaze_surface::Edition)>, scratch: &'s Frame) -> Result<Option<BodyFinding<'s>>, &'static str> {
    use blaze_driver::diag_witness::{FindingKind, classify_code};

    if let SaidWhat::Type { code: SYNTAX_CODE } = &line.what {
        return syntax_found(line, written, item, scratch).map(Some);
    }
    let (rule, code) = match &line.what {
        SaidWhat::Type { code } => match classify_code(code).map(|d| d.kind) {
            Some(FindingKind::Lint(rule)) => (crate::lints::number_of(rule), None),
            Some(FindingKind::EditionError | FindingKind::TypeError) | None => (crate::body_types::TYPES, Some(*code)),
        },
        SaidWhat::Borrow { code } => (crate::body_types::BORROWS, Some(*code)),
        SaidWhat::Lint { lint } => match blaze_lint::Rule::from_name(lint) {
            Some(rule) => (crate::lints::number_of(rule), None),
            None => return Err("a typed lint's finding names no rule of blaze-lint"),
        },
        SaidWhat::NotChecked { .. } | SaidWhat::BorrowsNotChecked => return Ok(None),
    };
    let mut message: Vec<u8, &'s Frame> = Vec::new_in(scratch);
    if let Some(code) = code {
        message.extend_from_slice(code.as_bytes());
        message.push(0x1F);
    }
    let at = match written {
        None => {
            let (text, edition) = item.ok_or(ITEM_TEXT_UNREAD)?;
            let range = bstd::int::idx(line.start)..bstd::int::idx(line.end);
            FoundAt::Tokens(blaze_zir::token_place(text, edition, range).map_err(|_| NOT_TOKENS)?)
        }
        Some(unplaced) => {
            message.extend_from_slice(b"in `");
            message.extend_from_slice(unplaced.label.as_bytes());
            message.extend_from_slice(b"`, ");
            message.extend_from_slice(unplaced.words.as_bytes());
            FoundAt::Start
        }
    };
    message.extend_from_slice(line.words.as_str().as_bytes());
    Ok(Some(BodyFinding { rule, at, message: &*message.into_bump_slice() }))
}

// The code of a body's diagnostic that says its text does not parse (front2 project.rs
// `lowering_errors`: a lowering whose findings are all `DiagKind`s, one a `Syntax`): blaze's
// code of a syntax error, the name of `work::SYNTAX`'s wording. One home, the ladder's.
use blaze_ladder::front2::project::SYNTAX_CODE;

/// A body whose text does not parse: ONE error of the body, the parser's first error in its
/// entry's text, as [`work::SYNTAX`] with the parser's own words ("expected expression"), at its
/// tokens (rule 71). The file's outline leaves a body's syntax errors to the body (work.rs
/// `outline_file`), so this is where it is said, once. The lowering keeps no parser message
/// (blaze-zir body `Diag`), so the entry's text is parsed again here, bodies and all: only for a
/// body that does not parse. `Err`: no parser error at or after the lowering's place (the two
/// parses disagree), or the body is a macro's (its text is the expansion's, not the entry's).
fn syntax_found<'s>(line: &Line<'_>, written: Option<Unplaced<'_>>, item: Option<(&str, blaze_surface::Edition)>, scratch: &'s Frame) -> Result<BodyFinding<'s>, &'static str> {
    if written.is_some() {
        return Err(SYNTAX_WRITTEN);
    }
    let (text, edition) = item.ok_or(ITEM_TEXT_UNREAD)?;
    let erased = blaze_own::Erased::new(scratch);
    let outline = blaze_zir::file_items::outline_with(text, edition, blaze_zir::Bodies::Parsed, erased.handle());
    let error = outline.errors().iter().find(|error| error.range.start >= line.start).ok_or(SYNTAX_UNFOUND)?;
    let range = bstd::int::idx(error.range.start)..bstd::int::idx(error.range.end);
    let at = FoundAt::Tokens(blaze_zir::token_place(text, edition, range).map_err(|_| NOT_TOKENS)?);
    let message = scratch.alloc_slice_copy(outline.message(error).as_bytes());
    Ok(BodyFinding { rule: work::SYNTAX, at, message: &*message })
}

/// A body call's read outside its package (D111; job_texts.rs `left_package`) as the body's
/// warning: rule `INCLUDE_OUTSIDE_PACKAGE`, its words names/include_outside.rs's pieces after
/// the place (the call as written in its shape, the file read and the package, each with the
/// texts' `/0/` cut), at the call's path's tokens when the call is in the entry's own text
/// (`at` is a byte of its file, `entry` the entry's range there); else at the entry's start (a
/// call a macro wrote, or a body with no file place: body_left.rs `body_place`).
fn left_found<'s>(
    (from, at, shape, call, path): crate::names::include_outside::Left<'_>,
    package: Option<&str>,
    entry: blaze_surface::Range,
    item: Option<(&str, blaze_surface::Edition)>,
    scratch: &'s Frame,
) -> BodyFinding<'s> {
    fn cut(path: &str) -> &str {
        match path.trim_end_matches('/') {
            "/0" => ".",
            trimmed => trimmed.strip_prefix("/0/").unwrap_or(path),
        }
    }
    let mut message: Vec<u8, &'s Frame> = Vec::new_in(scratch);
    let (before, after): (&[u8], &[u8]) = match shape {
        blaze_surface::CallShape::FnLike => (b"", b"!"),
        blaze_surface::CallShape::Attr => (b"#[", b"]"),
        blaze_surface::CallShape::Derive => (b"#[derive(", b")]"),
    };
    message.extend_from_slice(before);
    message.extend_from_slice(call.as_bytes());
    message.extend_from_slice(after);
    message.push(0x1F);
    message.extend_from_slice(cut(path).as_bytes());
    message.push(0x1F);
    message.extend_from_slice(cut(package.unwrap_or("its member's package (not in its crate list)")).as_bytes());
    let placed = match item {
        Some((text, edition)) if !from.is_empty() && entry.start <= at && at < entry.end => {
            let start = bstd::int::idx(at - entry.start);
            blaze_zir::token_place(text, edition, start..start + call.len()).ok()
        }
        Some(_) | None => None,
    };
    let at = placed.map_or(FoundAt::Start, FoundAt::Tokens);
    BodyFinding { rule: crate::names::include_outside::INCLUDE_OUTSIDE_PACKAGE, at, message: &*message.into_bump_slice() }
}

/// Why a body's syntax error has no place: its text is a macro's expansion.
const SYNTAX_WRITTEN: &str = "a body a macro wrote does not parse: its text is the expansion's, which its entry's text does not hold, so its syntax error has no place (engine_bodies.rs `syntax_found`)";
/// Why a body's syntax error has no words: the parser found none where the lowering did.
const SYNTAX_UNFOUND: &str = "the lowering found a syntax error the parser of the entry's text did not (engine_bodies.rs `syntax_found`: the two parses disagree)";

/// Why a body's finding has no place: its entry's text was not in its crate's records.
const ITEM_TEXT_UNREAD: &str = "its entry's text is not in its crate's records (front2 `Records::file_now`), so its findings cannot be placed by tokens";
/// Why a body's finding has no place: its range is no range of its item's tokens.
const NOT_TOKENS: &str = "a finding's range starts or ends in trivia or cuts a token of its item (blaze_zir::token_place, rule 71)";

/// The note of the bodies a macro wrote that no entry covers: how many, the first by label.
struct Uncovered<'l> {
    count: u32,
    named: &'l [&'static str],
}

impl core::fmt::Display for Uncovered<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} body(ies) a macro wrote are checked by no task: the walk up from their call ends at no file entry and in no block's module (body_types/covered.rs `written_by`, `in_blocks`)", self.count)?;
        for (at, label) in self.named.iter().enumerate() {
            f.write_str(if at == 0 { ": " } else { ", " })?;
            write!(f, "`{label}`")?;
        }
        let rest = bstd::int::idx(self.count).saturating_sub(self.named.len());
        if rest > 0 {
            write!(f, ", and {rest} more")?;
        }
        write!(f, "; not checked ({RULE})")
    }
}

/// Why an entry has no body: its unit's cfg is not in its crate's records.
const CFG_ATOMS_UNREAD: &str = "its crate's cfg atoms are not in its records (front2 source.rs `cfg_atoms`), so whether a `cfg` left this entry out cannot be told; not checked";
/// Why an entry has no body: a `cfg` predicate on it does not read (body_types.rs `CFG_UNREAD`).
const CFG_UNREAD: &str = "a `cfg` predicate on it or on an item it is written in does not read (blaze-scope `Cfg::eval`), so whether its crate holds it cannot be told; not checked";
/// Why an entry has no body: its crate holds it under its cfg, yet its records list no body there.
const ENTRY_UNLISTED: &str = "its crate holds it under its cfg, yet its crate's records list no body at this entry and no macro wrote one at it (front2 project_records.rs `index_by_chain`); not checked";
/// Why the root's replaced `fn main` has no body to check: front2's root `main` has no place.
const ROOT_MAIN_UNPLACED: &str = "this is the root's `fn main`, which D104's launcher replaced; the root `main` has no place in the records (body_types/covered.rs `root_of`); not checked";

/// A body entry of a held file at which its unit's records list no body and no macro wrote one
/// ([`BodiesStage::groups`], step 3), as body_types/covered.rs `root_of` and body_types.rs
/// `Checker::holds` decide it (the reference for coverage): `Err(ENTRY_ABSENT)` when a `cfg` on
/// it or on an item it is written in is false under the unit's cfg (not this unit's body: the
/// Reference, "Conditional compilation"); the key of the launcher's `main` when it is the root
/// file's top-level `fn main` (D104: the launcher `fn main() -> Exit { fn main(..) <the written
/// body> .. }`; its local `main`, the body the user wrote, is checked by the task's work list,
/// front2 tables/task.rs); else a refusal naming why. Never a silent absence (rule 3).
#[expect(clippy::too_many_arguments, reason = "absent-entry cfg/main check shared by FileItemsView and Outline paths")]
fn absent_entry_with<'n>(
    records: &'n blaze_ladder::front2::source::Records<'n>,
    item: &blaze_surface::Item,
    text: &str,
    root_file: bool,
    max_steps: usize,
    parent_item: impl Fn(blaze_surface::ItemIndex) -> Option<blaze_surface::Item>,
    file_cfg: Option<(u32, bool)>,
    eval_attrs: impl Fn(&blaze_surface::Item, blaze_own::Alloc<'static>) -> Option<(u32, bool)>,
    silent_absent: bool,
    g: blaze_own::Alloc<'static>,
) -> Result<ItemKey, &'static str> {
    if silent_absent {
        return Err(crate::engine_body_plan::ENTRY_ABSENT);
    }
    // Check file-level inner `#![cfg(...)]` attributes first (e.g. `#![cfg(target_os = "linux")]`
    // in `symbols.rs` declared via an unconditional `pub mod symbols;`): a false file-level cfg
    // cuts every entry in the file cleanly as `ENTRY_ABSENT`.
    let Some((file_unread, file_ok)) = file_cfg else {
        return Err(CFG_ATOMS_UNREAD);
    };
    if file_unread > 0 {
        return Err(CFG_UNREAD);
    }
    if !file_ok {
        return Err(crate::engine_body_plan::ENTRY_ABSENT);
    }
    // Up the parents, bounded by the outline's length (rule 18).
    let mut at = Some(*item);
    let mut steps = 0usize;
    while let Some(entry) = at {
        let Some((cfg_unread, cfg_ok)) = eval_attrs(&entry, g) else {
            return Err(CFG_ATOMS_UNREAD);
        };
        if cfg_unread > 0 {
            return Err(CFG_UNREAD);
        }
        if !cfg_ok {
            return Err(crate::engine_body_plan::ENTRY_ABSENT);
        }
        steps += 1;
        if steps > max_steps {
            return Err(CFG_UNREAD);
        }
        at = entry.parent.and_then(&parent_item);
    }
    let root_main_entry = root_file && item.parent.is_none() && matches!(item.kind(), blaze_surface::ItemKind::Function) && crate::item_name::shown_name(item, text) == "main";
    if !root_main_entry {
        return Err(ENTRY_UNLISTED);
    }
    let key = blaze_ladder::front2::program::run_entry::root_main(records)
        .map_err(|why| crate::engine_head_notes::leak(g, format_args!("this is the root's `fn main`, which D104's launcher replaced, and the launcher's `main` is not found: {why} (body_types/covered.rs `root_of`); not checked")))?;
    match NamesSource::place_of(records, key).map(|p| p.at) {
        Some(blaze_scope::resolve::At::Expansion(_)) => Ok(key),
        Some(blaze_scope::resolve::At::File(file)) => Err(crate::engine_head_notes::leak(
            g,
            format_args!("this is the root's `fn main`, but the root `main` the records list is written in file {file} and not at this item (body_types/covered.rs `root_of`); not checked"),
        )),
        None => Err(ROOT_MAIN_UNPLACED),
    }
}

/// A member's lent environment copied into the stretch (no allocator of the lending thread is
/// called here, crate_env.rs `EnvLent`), as body_types.rs does for its workers.
fn env_in<'l: 'n, 'n>(lent: Option<EnvLent<'_, 'l>>, stretch: StretchBump<'n>) -> Result<Option<&'n blaze_scope::crate_env::CrateEnv<'n>>, blaze_build_script::outputs::RecordError> {
    let Some(lent) = lent else { return Ok(None) };
    let bump = stretch.retained_bump();
    let env = lent.copy_in(bump)?;
    Ok(Some(&*bump.alloc_val(env)))
}

/// The stretch's evaluator appends distinct keys. Place just the new suffix, retaining at most
/// two IDs per key (the question and, for an item, its text). Commit a key only after both
/// placements succeed, so an unplaceable read continues to refuse every row that needs it.
struct EvalReads<'a> {
    placed: usize,
    ids: Covariant<'a, CapVec<CellId>>,
}

enum EvalReadError {
    Full(blaze_ladder::front2::tables::recorder::ReadsFull),
    Id(TaskError),
    InvalidKind(u8),
    Text(crate::engine_head_consts::Unplaced),
}

impl EvalReadError {
    fn place<'n>(
        key: TableRead,
        memo: &mut ReadIds<'_, '_, '_>,
        records: &'n blaze_ladder::front2::source::Records<'n>,
        subjects: &crate::engine_heads::Subjects,
        frozen: &FrozenScope<'_>,
        fine_buckets: bool,
        interface_own: Option<[u8; 8]>,
    ) -> Result<Option<CellId>, Self> {
        if let Some(cell) = frozen.place_cell(key, fine_buckets) {
            return Ok(Some(cell));
        }
        if key.is_source() {
            crate::engine_head_consts::source_read(records, subjects, key).map_err(Self::Text)
        } else {
            let mut placed = memo.id(key).map_err(Self::Id)?;
            if let Some(id) = placed.as_mut() {
                project_interface_read(id, key, interface_own);
            }
            Ok(placed)
        }
    }

    fn words(&self, crates: &[Crate<'_>], g: blaze_own::Alloc<'static>) -> &'static str {
        match self {
            Self::Full(full) => leak(g, format_args!("its constants' evaluation at the seed read too much: {full}")),
            Self::Id(error) => leak(g, format_args!("a names read of its constants' evaluation at the seed: {error}")),
            Self::InvalidKind(tag) => leak(g, format_args!("a retained body read has an invalid task kind byte {tag}")),
            Self::Text(unplaced) => {
                let shown = crate::engine_head_consts::UnplacedIn { unplaced, crates };
                leak(g, format_args!("its constants' evaluation at the seed read a text no crate of its scope holds: {shown}"))
            }
        }
    }
}

impl EvalReads<'_> {
    #[expect(clippy::too_many_arguments, reason = "evaluator read placement shares EvalReadError::place context")]
    fn update<'n>(
        &mut self,
        evaluated: &Recorder<'_>,
        index_reads: u64,
        memo: &mut ReadIds<'_, '_, '_>,
        records: &'n blaze_ladder::front2::source::Records<'n>,
        subjects: &crate::engine_heads::Subjects,
        frozen: &FrozenScope<'_>,
        fine_buckets: bool,
        interface_own: Option<[u8; 8]>,
    ) -> Result<(), EvalReadError> {
        let keys = evaluated.keys().map_err(EvalReadError::Full)?;
        if evaluated.tally().offered == index_reads {
            return Ok(());
        }
        for &key in keys.iter().skip(self.placed) {
            if let Some(id) = EvalReadError::place(key, memo, records, subjects, frozen, fine_buckets, interface_own)? {
                let owner = self.ids.get().1;
                with alloc = owner { self.ids.push(id); }
            }
            self.placed += 1;
        }
        Ok(())
    }
}

type DistinctIds<'w> = blaze_hash::HashSet<CellId, blaze_own::Alloc<'w>>;

/// Place each raw read according to the command's scope strategy. Only row_of asks the view
/// for a digest, after the evaluator, the plan and the data-file reads have all joined.
fn widen_as<'w, 'n, 's: 'n, R: ?Sized + CellDigests>(
    shared: &Shared<'_, '_, '_, '_, R>,
    reads: &[CellId],
    group: &Group<'_, '_>,
    owners: &mut crate::engine_heads::Owners<'s>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    impl_buckets: Option<&mut ImplBucketWidener<'w>>,
    work: blaze_own::Alloc<'w>,
    mem: &mut BodyMem,
) -> (DistinctIds<'w>, Option<(Name, Cell)>) {
    use crate::engine_scope_reads::{Cells, Interface, ScopeReadsAs, Whole};
    mem.allocating = "the widened cell ID hash table";
    #[cfg(test)]
    if mem.fault == Some(BodyFault::WidenPanic) {
        panic!("planted panic in body read widening");
    }
    match shared.stage.scope_reads {
        ScopeReadsAs::Interface => widen::<Interface, R>(shared, reads, group, owners, records, impl_buckets, work, mem),
        ScopeReadsAs::Whole => widen::<Whole, R>(shared, reads, group, owners, records, impl_buckets, work, mem),
        ScopeReadsAs::Cells => widen::<Cells, R>(shared, reads, group, owners, records, impl_buckets, work, mem),
        #[cfg(test)]
        ScopeReadsAs::PlantedCells => widen::<crate::engine_scope_reads::PlantedCells, R>(shared, reads, group, owners, records, impl_buckets, work, mem),
    }
}

#[expect(clippy::too_many_arguments, reason = "body read widening inputs, each named")]
fn widen<'w, 'n, 's: 'n, S: crate::engine_scope_reads::ScopeReads, R: ?Sized + CellDigests>(
    shared: &Shared<'_, '_, '_, '_, R>,
    reads: &[CellId],
    group: &Group<'_, '_>,
    owners: &mut crate::engine_heads::Owners<'s>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    mut impl_buckets: Option<&mut ImplBucketWidener<'w>>,
    work: blaze_own::Alloc<'w>,
    mem: &mut BodyMem,
) -> (DistinctIds<'w>, Option<(Name, Cell)>) {
    let mut unfrozen = None;
    let mut wide = DistinctIds::new_in(work);
    #[cfg(test)]
    let own_key = group.crates.own().map(|own| own.records.key);
    #[cfg(test)]
    let own_tables = own_key.map(blaze_ladder::front2::buckets::impl_tables_name);
    for &id in reads {
        #[cfg(test)]
        if shared.plants.all_dependencies_settled && match id.of.kind {
            Kind::CrateScope => id.of != group.own,
            Kind::ImplBucket => id.of.subject != ABSENT && own_tables != Some(id.of),
            Kind::Signature => own_key.map_or(true, |k| id.of.subject.0[..8] != k.prefix()),
            Kind::FileItems => own_key.map_or(true, |k| {
                let prefix = k.prefix();
                let from = shared.heads.partition_point(|subject| subject.prefix < prefix);
                !shared.heads[from..].iter().take_while(|subject| subject.prefix == prefix).any(|subject| subject.slot == id.of)
            }),
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group
            | Kind::Expansion | Kind::BodyCheck | Kind::Code | Kind::Test | Kind::MacroModule
            | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => false,
        } {
            mem.place(&mut wide, CellId { of: Name::unit_graph(), cell: WHOLE });
            continue;
        }
        let placed = match id.of.kind {
            Kind::CrateScope if !S::keeps(group.own, id) => continue,
            Kind::ImplBucket if id.of.subject == ABSENT => {
                S::incoherent_fact(group.scope, &mut |of, cell| mem.place(&mut wide, CellId { of, cell }));
                continue;
            }
            Kind::Signature => match owners.place(records, &id, shared.heap.alloc()) {
                Some(crate::engine_heads::HeadAt::Cell { cell, .. }) => {
                    // Earliest failed cell in canonical order, independent of recording order.
                    let at = (cell.of, cell.cell);
                    if unfrozen.map_or(true, |first| at < first) && (shared.reads.row_failed(cell.of) == Some(true) || shared.stage.heads_failed.has(cell.of, cell.cell)) {
                        unfrozen = Some(at);
                    }
                    cell
                }
                Some(crate::engine_heads::HeadAt::Dependency(of) | crate::engine_heads::HeadAt::OfTheBody(of) | crate::engine_heads::HeadAt::Unlisted { scope: of, .. }) => CellId { of, cell: WHOLE },
                None => id,
            },
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems | Kind::ModuleScope
            | Kind::Group | Kind::Expansion | Kind::ImplBucket | Kind::BodyCheck | Kind::Code
            | Kind::Test | Kind::CrateScope | Kind::MacroModule | Kind::Surface | Kind::Owners
            | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => id,
        };
        let final_id = shared.grains.place(placed, shared.plants.fine_buckets);
        if let Some(buckets) = impl_buckets.as_deref_mut()
            .filter(|_| final_id.of.kind == Kind::ImplBucket && final_id.of.subject != ABSENT)
        {
            buckets.observe_placed(final_id.of, final_id.cell.0);
        } else {
            mem.place(&mut wide, final_id);
        }
    }
    if let Some(buckets) = impl_buckets.as_deref() {
        buckets.emit_into(&mut wide, mem);
    }
    if let Some(of) = group.script {
        mem.place(&mut wide, CellId { of, cell: WHOLE });
    }
    (wide, unfrozen)
}

fn row_of<'a, R: ?Sized + CellDigests>(mut wide: DistinctIds<'_>, held: &[CellId], data: &[CellId], shared: &Shared<'_, '_, '_, '_, R>, mem: &mut BodyMem, scratch: &Frame, alloc: SharedAlloc<'a>) -> SVec<'a, (CellId, ContentId)> {
    mem.allocating = "the row's cell ID hash table";
    for &id in held.iter().chain(data) {
        mem.place(&mut wide, id);
    }
    mem.placed_all = true;
    mem.allocating = "the row's sorted cell ID list";
    #[cfg(test)]
    if mem.fault == Some(BodyFault::RowFrame) {
        // Leave less than one CellId free in this body's small reservation. The ordinary
        // sorted-ID allocation below must meet the cap, after the checker produced findings.
        let room = scratch.reserved() - scratch.used();
        scratch.alloc_layout(core::alloc::Layout::array::<u8>(room).unwrap_or_else(|e| panic!("small test scratch: {e:?}")));
    }
    let mut ids = Vec::with_capacity_in(wide.len(), scratch);
    mem.work.cells += (wide.capacity() * (core::mem::size_of::<CellId>() + 1) + ids.capacity() * core::mem::size_of::<CellId>()).widen_to::<u64>();
    ids.extend(wide);
    ids.sort_unstable();
    let room = if shared.plants.row_at_recorded { usize::try_from(mem.before).unwrap_or(ids.len()).max(ids.len()) } else { ids.len() };
    mem.allocating = "the row's cell and content ID list";
    let mut row = SVec::with_capacity_in(room, alloc);
    row.extend(ids.iter().map(|id| (*id, shared.reads.cell(id))));
    mem.count_row(&row);
    row
}

/// Which cell a body's read of an included data file is ([`data_read`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DataCell {
    /// The file's `FileItems` record's `WHOLE`: today's plan lists the file (a literal include,
    /// data_include.rs), its digest the record's out (`data_out`, or `absent_out`).
    Planned,
    /// Its checkout-read `Given` cell (engine_script_reads.rs `file_read`): no `FileItems` task
    /// defines the file (a computed include), so the read is kept as a leaf row, followed by the
    /// sweep and planned as its `Given` task from the next request on, as a build script's
    /// `file:` read of it is. Its digest is the sandbox's answer of what the body was handed.
    Followed,
    /// No cell names it (no checkout-relative path): the row is owed ([`data_stands`]).
    Unnamed,
}

/// One body's read of an included data file: its cell, what it saw there, and which cell it is.
struct DataRead {
    id: CellId,
    seen: ContentId,
    cell: DataCell,
}

/// The cell a body's read of the data file `path` is, given what it was handed (`bytes`, job_texts.rs
/// `read_data`). A plan that lists the file makes it [`DataCell::Planned`]; else the read is the
/// file's `Given` cell, whose leaf the request keeps (`RunOut::data_files`). The digest the row
/// keeps is what the body saw, so a file edited between the read and the next request's sweep
/// enters the body when its `Given` task defines the cell with the new answer: the first
/// request needs no owing, and the next enters no body when nothing moved.
fn data_read<R: ?Sized + CellDigests>(reads: &R, path: &str, bytes: Option<&[u8]>) -> DataRead {
    let file = CellId { of: Name::file(path.as_bytes()), cell: WHOLE };
    let planned = || bytes.map_or_else(crate::data_include::absent_out, crate::data_include::data_out);
    if reads.row_failed(file.of) == Some(false) {
        let seen = planned();
        // Only bind to the `FileItems` task when its `WHOLE` cell IS a `data_include` digest
        // (pure `DATA_FILE`) or its `DATA` cell holds the raw bytes digest (a Rust source file
        // also read via `include_str!` / `include_bytes!`); otherwise fall through to its `Given` cell.
        if reads.cell(&file) == seen {
            return DataRead { id: file, seen, cell: DataCell::Planned };
        }
        let data = CellId { of: file.of, cell: crate::engine_tasks::DATA };
        if reads.cell(&data) == seen {
            return DataRead { id: data, seen, cell: DataCell::Planned };
        }
    }
    match crate::engine_script_reads::file_read(path, bytes) {
        Some((given, answer)) => DataRead { id: CellId { of: given, cell: WHOLE }, seen: answer, cell: DataCell::Followed },
        None => DataRead { id: file, seen: planned(), cell: DataCell::Unnamed },
    }
}

/// How a body's row stands when one of its data reads has no cell at all (`unnamed`): owed to
/// the next request, whatever its reads say, since nothing moves for that file when it is
/// edited (blaze-engine invariants 4 and 13); else as `stands`.
fn data_stands(stands: Stands, unnamed: bool) -> Stands {
    match unnamed {
        true => Stands::OwedNextRequest,
        false => stands,
    }
}

/// Each included data file's read in `row` holds the digest the body saw (job_texts.rs
/// `read_data`), not today's cell: equal while the file's `FileItems` record ran on the same
/// bytes, and the bytes it read when the file moved under the request or no record defines it,
/// so the row is entered again exactly when its cell holds another digest. `row` is sorted by
/// cell ([`row_of`], `Shared::refused_scope`), and each holds every data read: an empty row is
/// a row on no read (a panic), owed whatever it read.
fn saw_data(row: &mut SVec<'_, (CellId, ContentId)>, seen: &[(CellId, ContentId)]) -> Result<(), CellId> {
    if row.is_empty() {
        return Ok(());
    }
    for &(id, digest) in seen {
        let at = row.binary_search_by_key(&id, |(cell, _)| *cell).map_err(|_| id)?;
        row[at].1 = digest;
    }
    Ok(())
}

/// `more` added into `into`, part by part.
fn add_work(into: &mut WorkBytes, more: &WorkBytes) {
    into.recorder = into.recorder.max(more.recorder);
    into.recorder_floor += more.recorder_floor;
    into.cells += more.cells;
    into.held += more.held;
    into.said += more.said;
    into.verdict = into.verdict.max(more.verdict);
    into.goal_hits += more.goal_hits;
}

/// Translates per-module 128-bit Bloom masks accumulated by `Recorder::mod_blooms()` into exact
/// 1x `(CellId, ModBloom)` pairs matching `Done::reads`: `InterfaceCell::ModNames` when `module`
/// belongs to `own_prefix`, or `InterfaceCell::ModExports` for foreign crates, sorted strictly
/// ascending by `CellId` with duplicates coalesced via bitwise OR (rule 25). Modules belonging to
/// crates covered by graph or whole-scope dependencies have no interface cell to filter.
fn collect_mod_blooms<'n, 's, S: NamesSource<'n>>(
    records: S,
    own_prefix: [u8; 8],
    blooms: &[(ItemKey, u128)],
    frozen: Option<&FrozenScope<'_>>,
    sc: &'s Frame,
) -> Vec<(CellId, blaze_engine::ModBloom), &'s Frame> {
    let mut out = Vec::with_capacity_in(blooms.len(), sc);
    // Keep zero for structural-only module reads. Any precise or replayed binding
    // in the same module contributes its bits to the union below.
    for &(module, mask) in blooms {
        if frozen.map_or(false, |scope| scope.contains_prefix(module.crate_prefix())) {
            continue;
        }
        let Some(krate) = records.crate_of(module) else { continue };
        let Some(crate_key) = records.crate_key(krate) else { continue };
        let of = blaze_drive::key::crate_scope_name(&crate_key);
        let cell = crate::engine_scope_reads::module_interface_cell(own_prefix, module);
        out.push((CellId { of, cell }, blaze_engine::ModBloom(mask)));
    }
    out.sort_unstable_by_key(|&(cell, _)| cell);
    let mut write = 0usize;
    for read in 0..out.len() {
        let cur = out[read];
        if write > 0 && out[write - 1].0 == cur.0 {
            out[write - 1].1 = blaze_engine::ModBloom(out[write - 1].1.0 | cur.1.0);
        } else {
            out[write] = cur;
            write += 1;
        }
    }
    out.truncate(write);
    out
}

/// Record-backed [`blaze_ladder::front2::locals::BodyScopes`] supplier over a crate's persisted
/// D189 `HeldBodiesRecord` (`BZHB` v2) and `TreeRecord` (`BZMT` v6) sidecars (via
/// [`crate::engine_body_plan::OpenedHeldBodies::solve_body_scope`] ->
/// `blaze_scope::body_scope::body_scope_from_records`), memoizing decoded `BodyScopeView`s in
/// the stretch without retaining in-memory `CrateNames`.
pub(crate) struct RecordBodyScopes<'a, S> {
    held: crate::engine_body_plan::OpenedHeldBodies<'a>,
    host: &'a blaze_scope::resolve::RecordHost<'a>,
    deps: &'a blaze_scope::resolve::BodyDeps<'a, 'a>,
    input: blaze_scope::resolve::RecordBodyInput<'a>,
    source: usize,
    sources: &'a S,
    prepares: &'a blaze_scope::prepares::Prepares<'a>,
    stretch: StretchBump<'a>,
    memo: core::cell::RefCell<
        blaze_hash::HashMap<
            ItemKey,
            Result<&'a blaze_scope::body_scope::BodyScopeView<'a>, blaze_ladder::front2::locals::NoBodyScope>,
            blaze_own::Alloc<'a>,
        >,
    >,
    refusals: core::cell::RefCell<Scratch<'a, blaze_scope::body_scope::BodyScopeRefusal<'a>>>,
}

impl<'a, S: blaze_scope::resolve::SourceTexts<'a>> RecordBodyScopes<'a, S> {
    #[expect(clippy::too_many_arguments, reason = "record-backed BodyScope supplier inputs, each named")]
    pub(crate) fn new(
        held: crate::engine_body_plan::OpenedHeldBodies<'a>,
        host: &'a blaze_scope::resolve::RecordHost<'a>,
        deps: &'a blaze_scope::resolve::BodyDeps<'a, 'a>,
        input: blaze_scope::resolve::RecordBodyInput<'a>,
        source: usize,
        sources: &'a S,
        prepares: &'a blaze_scope::prepares::Prepares<'a>,
        stretch: StretchBump<'a>,
    ) -> Self {
        let alloc = stretch.alloc();
        Self {
            held,
            host,
            deps,
            input,
            source,
            sources,
            prepares,
            stretch,
            memo: core::cell::RefCell::new(blaze_hash::HashMap::new_in(alloc)),
            refusals: core::cell::RefCell::new(with alloc = alloc { Scratch::new() }),
        }
    }

    #[cfg(test)]
    fn refusals(&self) -> usize {
        self.refusals.borrow().len()
    }

    fn solve(
        &self,
        body: ItemKey,
    ) -> Result<&'a blaze_scope::body_scope::BodyScopeView<'a>, blaze_ladder::front2::locals::NoBodyScope> {
        use blaze_ladder::front2::locals::NoBodyScope;
        let alloc = self.stretch.alloc();
        let bump = self.stretch.retained_bump();
        let scope = match self.held.solve_body_scope(
            self.host,
            body,
            self.deps,
            self.input,
            self.source,
            self.sources,
            self.prepares,
            &|work| {
                blaze_mem::frame::task(blaze_mem::Tag::Nameres, |frame| work(blaze_own::Arena::of_frame(frame)));
                blaze_scope::task::Scratch::Reset
            },
            // The solver ties the host, prepared macros and retained refusals to this arena.
            bump,
        ) {
            Ok(Some(scope)) => scope,
            Ok(None) => return Err(NoBodyScope::NotHeld),
            Err(refusal) => {
                with alloc = alloc { self.refusals.borrow_mut().push(refusal); }
                return Err(NoBodyScope::Refused);
            }
        };
        // The memo borrows the aligned record. Discard the writer's growable buffer.
        let aligned_bytes = with_scratch_bump(blaze_mem::Tag::Nameres, |scratch| {
            let bytes = scope.write(scratch.alloc()).map_err(|_| NoBodyScope::Unwritable)?;
            Ok::<_, NoBodyScope>(blaze_scope::resolve::aligned(&bytes, bump))
        })?;
        let view = blaze_scope::body_scope::BodyScopeView::read(aligned_bytes, alloc)
            .map_err(|_| NoBodyScope::Unreadable)?;
        Ok(bump.alloc_val(view))
    }
}

impl<'a, S: blaze_scope::resolve::SourceTexts<'a>> blaze_ladder::front2::locals::BodyScopes
    for RecordBodyScopes<'a, S>
{
    fn of(
        &self,
        body: ItemKey,
    ) -> Result<&blaze_scope::body_scope::BodyScopeView<'_>, blaze_ladder::front2::locals::NoBodyScope> {
        if let Some(&cached) = self.memo.borrow().get(&body) {
            return cached;
        }
        let made = self.solve(body);
        self.memo.borrow_mut().insert(body, made);
        made
    }
}

/// Only the producer knows the setup lifetime. The ready driver can shorten
/// its borrow of BodyRunner to the local result sink without ever lending a
/// short-lived store or arena to the snapshot's invariant OnceLocks.
trait MemberSnapshot: Send + Sync {
    fn held(&self) -> Result<Option<crate::engine_body_plan::OpenedHeldBodies<'_>>, &'static str>;

    fn inputs<'n>(
        &'n self,
        records: &'n blaze_ladder::front2::source::Records<'n>,
    ) -> Result<ScopeInputs<'n>, &'static str>;
}

struct ScopeInputs<'n> {
    files: &'n [&'n blaze_scope::resolve::SourceFile<'n>],
    deps: &'n blaze_scope::resolve::BodyDeps<'n, 'n>,
}

struct CrateSnapshot<'v, 'f, 'r> {
    group: &'v Group<'f, 'r>,
    store: &'v StoreSnapshot,
    by_need: &'v dyn crate::front_load::OpenByNeed,
    heap: &'static blaze_own::Heap,
    held: std::sync::OnceLock<Result<Option<crate::engine_body_plan::OpenedHeldBodies<'v>>, &'static str>>,
    scopes: blaze_ladder::front2::body::CrateBodyScopes<'v>,
}

impl<'v, 'f, 'r> CrateSnapshot<'v, 'f, 'r> {
    fn arena(&self) -> Result<&'v bstd::mem::SharedBump, &'static str> {
        self.group.scope_arena.get_or_init(|| {
            bstd::mem::SharedBump::new(BODIES_FRAME, bstd::mem::Tag::Nameres)
                .map(|arena| blaze_own::Box::new_in(arena, Global))
                .map_err(|why| leak(self.heap.alloc(), format_args!("cannot reserve the held body scope arena: {why:?}")))
        }).as_deref().map_err(|why| *why)
    }
}

impl MemberSnapshot for CrateSnapshot<'_, '_, '_> {
    fn held(&self) -> Result<Option<crate::engine_body_plan::OpenedHeldBodies<'_>>, &'static str> {
        use crate::engine_body_plan::{HeldBodiesLoadError, OpenedHeldBodies};
        *self.held.get_or_init(|| {
            let Some(parts) = self.group.d189_parts else { return Ok(None) };
            match OpenedHeldBodies::open_from_parts(parts, self.store, blaze_own::Bump::of(self.arena()?)) {
                Ok(held) => Ok(Some(held)),
                Err(why @ (HeldBodiesLoadError::MissingHeldBodies(_) | HeldBodiesLoadError::MissingTreeRecord(_))) => {
                    bstd::error::ignored(why, Ignore::PendingSidecar);
                    Ok(None)
                }
                Err(why) => {
                    let what = leak(self.heap.alloc(), format_args!("its member's held bodies could not be opened: {why}"));
                    bstd::error::ignored(why, Ignore::SaidInRefusal);
                    Err(what)
                }
            }
        })
    }

    fn inputs<'n>(
        &'n self,
        records: &'n blaze_ladder::front2::source::Records<'n>,
    ) -> Result<ScopeInputs<'n>, &'static str> {
        let arena = self.arena()?;
        let own = self.group.crates.own().ok_or("held scope missing its own crate")?;
        let items = records.items_record(0).ok_or("held scope missing its items record")?;
        let shown_from = self.group.list.shown_from(own.world_at);
        // CrateBodyScopes copies paths and text into its shared arena before returning.
        let files = blaze_mem::frame::task(blaze_mem::Tag::Nameres, |frame| {
            let scratch = blaze_own::Bump::of(frame);
            self.scopes.files(arena, items.files(), own.records.edition, shown_from, |idx| {
                let row = items.file_surface(idx)
                    .map_err(|why| leak(self.heap.alloc(), format_args!("held scope file row {idx} failed: {why:?}")))?
                    .ok_or("held scope file index missing from its items record")?;
                let text = records.try_file_now(0, idx)
                    .map_err(|why| leak(self.heap.alloc(), format_args!("held scope file {idx} failed: {why:?}")))?;
                let path = match row.path.in_package(shown_from, scratch.alloc()) {
                    Some(joined) => &*scratch.alloc_str(joined.as_str()),
                    None => row.path.as_str(),
                };
                Ok((path, text))
            })
        })?;
        let deps = self.scopes.dependencies(arena, self.group.crates.len(), |idx| {
            match &self.group.crates {
                GroupCrates::Opened(all) => Ok(all.get(idx).ok_or("held scope dependency missing")?.records.exports_proof),
                GroupCrates::ByNeed { rest, .. } => {
                    let dep = idx.checked_sub(1).and_then(|at| rest.get(at)).ok_or("held scope dependency missing")?;
                    Ok(self.by_need.open(dep)?.exports_proof)
                }
            }
        })?;
        Ok(ScopeInputs { files, deps })
    }
}

/// Stretch-scoped lazy wrapper over [`RecordBodyScopes`]: rejects non-held bodies in O(log H)
/// directly against `BZHB` with 0 setup cost on stretches that never query a held body's block
/// scopes. Only the host's private expansion and body memos belong to the stretch.
struct LazyRecordBodyScopes<'n, 'f, 'r> {
    snapshot: &'n dyn MemberSnapshot,
    failure: &'n core::cell::Cell<Option<&'static str>>,
    held: crate::engine_body_plan::OpenedHeldBodies<'n>,
    group: &'n Group<'f, 'r>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    load: &'n crate::front_load::StoreLoad<'n>,
    sources: &'n crate::job_texts::JobTexts<'n>,
    script: Option<blaze_build_script::outputs::OutputsRef<'n>>,
    prepares: &'n blaze_scope::prepares::Prepares<'n>,
    g: blaze_own::Alloc<'static>,
    stretch: StretchBump<'n>,
    inner: core::cell::OnceCell<Result<RecordBodyScopes<'n, crate::job_texts::JobTexts<'n>>, &'static str>>,
}

impl<'n, 'f, 'r> LazyRecordBodyScopes<'n, 'f, 'r>
where
    'r: 'n,
    'f: 'n,
{
    fn init(&self) -> Result<RecordBodyScopes<'n, crate::job_texts::JobTexts<'n>>, &'static str> {
        let own = self.group.crates.own().ok_or("held scope missing its own crate")?;
        let names = self.records.names_record(0).ok_or("held scope missing its names record")?;
        let items = self.records.items_record(0).ok_or("held scope missing its items record")?;
        let world_at = own.world_at;
        let shown_from = self.group.list.shown_from(world_at);
        let alloc = self.stretch.alloc();
        let ScopeInputs { files, deps } = self.snapshot.inputs(self.records)?;

        // Share checked file snapshots. Expansion reads have a private memo because the front-end
        // loader populates its origin parts on its own first read of each expansion.
        let proof = blaze_ladder::front2::source::Load::items_verified(self.load, 0)
            .ok_or("held scope missing its items proof")?;
        let host_items = blaze_scope::items_record::ItemsRecord::from_verified_with_files(
            proof,
            alloc,
            move |index, _, _, _, _| items.current_file(index).map(Some),
        );
        let bump = self.stretch.retained_bump();
        let expansions = bump.alloc_val(crate::front_load::OwnExpansionSlices(self.load));
        let host = bump.alloc_val(
            blaze_scope::resolve::RecordHost::new(
                names,
                host_items,
                self.held.tree_bytes(),
                expansions,
                files,
                bump,
            )
            .map_err(|why| leak(self.g, format_args!("held scope tree could not be read: {why:?}")))?,
        );

        let input = blaze_scope::resolve::RecordBodyInput {
            name: own.name,
            shown_from,
            proc_macro: CrateGraph::proc_macro(&self.group.list, world_at),
            script: self.script,
        };

        Ok(RecordBodyScopes::new(
            crate::engine_body_plan::OpenedHeldBodies::clone_view(&self.held),
            host,
            deps,
            input,
            0,
            self.sources,
            self.prepares,
            self.stretch,
        ))
    }
}

impl<'n, 'f, 'r> blaze_ladder::front2::locals::BodyScopes for LazyRecordBodyScopes<'n, 'f, 'r>
where
    'r: 'n,
    'f: 'n,
{
    fn of(
        &self,
        body: ItemKey,
    ) -> Result<&blaze_scope::body_scope::BodyScopeView<'_>, blaze_ladder::front2::locals::NoBodyScope> {
        use blaze_ladder::front2::locals::NoBodyScope;
        if self.held.held_body(body).is_none() {
            return Err(NoBodyScope::NotHeld);
        }
        match self.inner.get_or_init(|| self.init()) {
            Ok(scopes) => scopes.of(body),
            Err(why) => {
                self.failure.set(Some(*why));
                Err(NoBodyScope::Refused)
            }
        }
    }
}

#[cfg(test)]
mod worker_frame_caps_tests {
    use super::{
        ABSENT, BodiesStage, BodyDemand, BodyFinding, BodyMem, BodyMemLive, BodyNote, BodyReadKeyer,
        CachedDepData, CapVec, Cell, CellDigests, CellId, ColdDepOutline, ContentId, Covariant, DepFilePin,
        DepFilesPlant, DependencyFiles, DistinctIds, EngineCheckError, EvalReadError,
        FOREIGN_IMPL_WIDEN_THRESHOLD, FREEZE_SCRATCH_KEEP, FREEZE_SCRATCH_KEEP_MIN, FindingRange, FoundAt,
        Frame, FrozenScope, Global, HEADS_STRETCH_CAP, HEADS_STRETCH_CAP_MIN, HEADS_STRETCH_KEEP,
        HEADS_STRETCH_KEEP_MIN, ImplBucketWidener, ImplShelf, ItemKey, Key, Kind, LocalBodyMem,
        MemberTookBuf, MembersOut, MergeBodyMem, Name, NonZeroU32, OWN_IMPL_WIDEN_THRESHOLD, Outlined,
        Phase, PlacedCell, Planned, PreparedStretch, Ran, RawLabel, RawTook, RawUnplaced, ReadGrains,
        ReadIds, ReadKeyer, RecordBodyScopes, Recorder, RecorderOpts, RowsIndex, RunPriority, RunQueues,
        SCRATCH_KEEP, SCRATCH_KEEP_MIN, STRETCH_KEEP, STRETCH_KEEP_MIN, SVec, Said, Scratch, Stage,
        StretchBump, TINY_BATCH_MAX, TableRead, Tables, TablesOpts, Task, TaskError, TaskRow, Took, Vec,
        WHOLE, WorkerFrameCaps, batch_len, build_outlined_by_path, collect_mod_blooms, lpt_tail_stats,
        outline_at_path_indexed, placed_cell_of, reported_path, retained_cell_id, should_run_inline,
        typed_owner, work,
    };

    #[test]
    fn only_inner_covers_can_share_a_roots_typed_slot() {
        let root = blaze_typeck::ItemKey(1);
        let other = ItemKey(ContentId([2; 32]));
        let mut bytes = [3; 32];
        bytes[8] |= ItemKey::INNER;
        let inner = ItemKey(ContentId(bytes));
        let checker = blaze_ladder::front2::keys::checker_of;
        assert_eq!(typed_owner(&[root, checker(inner)], &[inner]), Some(root));
        assert_eq!(typed_owner(&[root, checker(other)], &[]), None);
        assert_eq!(typed_owner(&[root], &[other]), None);
        assert_eq!(typed_owner(&[checker(inner)], &[]), None);
    }

    #[test]
    fn demand_promotes_each_alias_once_while_another_worker_takes_pending_work() {
        use blaze_typeck::ItemKey as CheckerKey;
        let priority = [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)];
        let mut demand = BodyDemand::new(priority.len(), blaze_own::testing::heap().shared());
        demand.index(CheckerKey(1), 3);
        demand.index(CheckerKey(2), 4);
        demand.index(CheckerKey(2), 2);
        demand.index(CheckerKey(3), 0);
        demand.admit(priority[3]);
        assert_eq!(demand.claim(None, &priority), Some(priority[3]));
        assert_eq!(demand.claim(None, &priority), Some(priority[0]));
        demand.discover(CheckerKey(1), &priority);
        demand.discover(CheckerKey(2), &priority);
        demand.discover(CheckerKey(2), &priority);
        assert_eq!(demand.claim(Some(3), &priority), None);
        assert_eq!(demand.claim(None, &priority), Some(priority[2]));
        assert_eq!(demand.claim(Some(4), &priority), Some(priority[4]));
        assert_eq!(demand.claim(None, &priority), Some(priority[1]));
        assert_eq!(demand.claim(None, &priority), None);
        demand.discover(CheckerKey(3), &priority);
        assert_eq!(demand.claim(None, &priority), None);
        assert_eq!(demand.next, priority.len());
    }

    #[test]
    fn worker_frame_caps_scale_inversely_for_128_cores_and_preserve_mac_caps() {
        for w in [0usize, 1, 8, 12, 18] {
            let caps = WorkerFrameCaps::for_workers(w);
            assert_eq!(caps.scratch_keep, SCRATCH_KEEP);
            assert_eq!(caps.stretch_keep, STRETCH_KEEP);
            assert_eq!(caps.heads_stretch_cap, HEADS_STRETCH_CAP);
            assert_eq!(caps.heads_stretch_keep, HEADS_STRETCH_KEEP);
            assert_eq!(caps.freeze_scratch_keep, FREEZE_SCRATCH_KEEP);
        }
        let c64 = WorkerFrameCaps::for_workers(64);
        assert!(c64.scratch_keep < SCRATCH_KEEP && c64.scratch_keep >= SCRATCH_KEEP_MIN);
        assert!(c64.heads_stretch_cap < HEADS_STRETCH_CAP && c64.heads_stretch_cap >= HEADS_STRETCH_CAP_MIN);

        let c128 = WorkerFrameCaps::for_workers(128);
        assert!(c128.scratch_keep <= c64.scratch_keep && c128.scratch_keep >= SCRATCH_KEEP_MIN);
        assert!(c128.stretch_keep <= c64.stretch_keep && c128.stretch_keep >= STRETCH_KEEP_MIN);
        assert!(c128.heads_stretch_cap <= c64.heads_stretch_cap && c128.heads_stretch_cap >= HEADS_STRETCH_CAP_MIN);
        assert!(c128.heads_stretch_keep <= c64.heads_stretch_keep && c128.heads_stretch_keep >= HEADS_STRETCH_KEEP_MIN);
        assert!(c128.freeze_scratch_keep <= c64.freeze_scratch_keep && c128.freeze_scratch_keep >= FREEZE_SCRATCH_KEEP_MIN);
        // Aggregate idle keep across 128 workers stays well under 1 GiB (vs 4.6 GiB unscaled).
        let idle_total_128 = 128usize
            .saturating_mul(c128.scratch_keep + c128.stretch_keep + c128.heads_stretch_keep + c128.freeze_scratch_keep);
        assert!(idle_total_128 <= 700 << 20, "128-core aggregate idle keep should stay <= 700 MiB, got {idle_total_128}");
    }

    #[test]
    fn small_phase_inline_fast_path_boundaries() {
        assert!(!should_run_inline(0), "empty phase does not run inline");
        assert!(should_run_inline(1), "single run always runs inline");
        assert!(!should_run_inline(2), "even two tiny runs fan out to the pool");
    }

    #[test]
    fn dependency_files_persists_to_cas_and_reuses_zero_copy_on_next_phase() {
        use crate::store::{CommandStore, Facts, Home, Store};
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("stderr: {e:?}"));
        let home = Home::of(&cx, &io.need_fs().unwrap_or_else(|e| panic!("files: {e:?}")), Some(crate::store::HomeRoot::UserHome("/h"))).unwrap_or_else(|e| panic!("test home: {e:?}"));
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 73 }, alloc).unwrap_or_else(|e| panic!("store: {e:?}"));
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}")), &err, alloc).unwrap_or_else(|e| panic!("command store: {e:?}"));
        let empty_snap = store.commit_for_body_reads().unwrap_or_else(|e| panic!("empty committed snapshot: {e:?}"));

        let text = "pub fn wrapping_demo(x: u64) -> u64 { x.wrapping_add(1) }\n";
        let ed = blaze_surface::Edition::E2021;
        let expected_surface = blaze_zir::file_items::outline(text, ed, alloc).surface();
        let frame = Frame::new(bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();

        // Phase 1 (cold CAS miss): outlines once into compact `small` slab (never allocates 4096-slot `large`).
        let cold_deps = DependencyFiles::new(heap);
        let cold_file = cold_deps
            .get_or_outline(&empty_snap, 1, 0, text, None, expected_surface, ed, DepFilePin::Toolchain, bump)
            .unwrap_or_else(|e| panic!("cold get_or_outline: {e:?}"));
        assert!(cold_deps.small.get().is_some(), "cold miss populates compact small slab");
        assert!(cold_deps.large.get().is_none(), "single file must not spill to 4096-slot slab");

        let mut member_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
        cold_deps.persist(&cx, &mut store, &mut member_rows, heap).unwrap_or_else(|e| panic!("persist cold dep file: {e:?}"));
        assert!(member_rows.is_none(), "toolchain dep file pins via keep_with_toolchain, not member_rows");
        let warm_snap = store.commit_for_body_reads().unwrap_or_else(|e| panic!("warm committed snapshot: {e:?}"));

        // Phase 2 (warm CAS hit): borrows zero-copy from `warm_snap` (`CachedDepData::Snapshot`), never allocates `large`.
        let warm_deps = DependencyFiles::new(heap);
        let warm_file = warm_deps
            .get_or_outline(&warm_snap, 1, 0, text, None, expected_surface, ed, DepFilePin::Toolchain, bump)
            .unwrap_or_else(|e| panic!("warm get_or_outline: {e:?}"));
        assert_eq!(warm_file.surface, cold_file.surface, "warm CAS hit surface matches cold");
        assert_eq!(warm_file.view.file(), cold_file.view.file(), "warm CAS hit file digest matches cold");
        assert_eq!(warm_file.view.len(), cold_file.view.len(), "warm CAS hit item count matches cold");
        assert!(warm_deps.large.get().is_none(), "warm CAS hit must not allocate 4096-slot slab");
        let snapshot_entries = warm_deps
            .small
            .get()
            .unwrap_or_else(|| panic!("compact slab populated"))
            .iter()
            .filter_map(|slot| slot.get())
            .filter(|entry| matches!(entry.data, CachedDepData::Snapshot))
            .count();
        assert_eq!(snapshot_entries, 1, "warm CAS hit caches zero-copy Snapshot entry without copying bytes");

        // Second lookup in Phase 2 hits `warm_deps.small` directly without re-outlining.
        let repeat_file = warm_deps
            .get_or_outline(&warm_snap, 1, 0, text, None, expected_surface, ed, DepFilePin::Toolchain, bump)
            .unwrap_or_else(|e| panic!("repeat warm get_or_outline: {e:?}"));
        assert_eq!(repeat_file.surface, cold_file.surface);
        assert_eq!(repeat_file.view.len(), cold_file.view.len());

        // A .bl file enables the same extensions under distinct Rust syntax editions.
        let mixed = DependencyFiles::new(heap);
        for syntax in [ed, blaze_surface::Edition::E2024] {
            let edition = work::FileEdition::from(syntax).for_path("mixed.bl");
            let surface = blaze_zir::file_items::outline_with_extensions(
                text, syntax, blaze_zir::Bodies::Skipped, edition.extensions(text), alloc,
            ).surface();
            let file = mixed.get_or_outline_with_cx(
                &warm_snap, 1, 0, text, None, surface, edition, DepFilePin::Toolchain, None, None, bump,
            ).unwrap_or_else(|e| panic!("mixed syntax dependency: {e:?}"));
            assert_eq!(file.surface, surface);
        }
        let slots = mixed.small.get().unwrap_or_else(|| panic!("mixed syntax entries"));
        assert_eq!(slots.iter().filter_map(|slot| slot.get()).count(), 2);

        // Non-toolchain pack file pins into `member_rows` on persist.
        let dep_text = "pub const DEP_VAL: u32 = 42;\n";
        let dep_surface = blaze_zir::file_items::outline(dep_text, ed, alloc).surface();
        let _ = warm_deps
            .get_or_outline(&warm_snap, 2, 0, dep_text, None, dep_surface, ed, DepFilePin::MemberRow, bump)
            .unwrap_or_else(|e| panic!("non-toolchain dep file: {e:?}"));
        warm_deps.persist(&cx, &mut store, &mut member_rows, heap).unwrap_or_else(|e| panic!("persist warm dep files: {e:?}"));
        assert_eq!(member_rows.as_ref().map_or(0, Vec::len), 1, "non-toolchain pack file pins into member_rows");

        // Negative control: a conflicting CAS record under `pack_file_items_key` whose stored
        // `surface` disagrees with `ItemsRecord`'s `expected_surface` must fail loudly with typed
        // `FileItemsSurfaceConflict` rather than silently re-outlining into a non-persistable slot.
        let stale_text = "pub fn stale_surface_demo(a: i32) -> i32 { a + 1 }\n";
        let stale_digest = ContentId::of(crate::sweep::FILE_DOMAIN, stale_text.as_bytes());
        let stale_key = crate::front_load::pack_file_items_key(0, ed, stale_digest).unwrap_or_else(|e| panic!("pack key: {e:?}"));
        let real_outline = blaze_zir::file_items::outline(stale_text, ed, alloc);
        let real_surface = real_outline.surface();
        let bogus_surface = ContentId([0xAB; 32]);
        assert_ne!(real_surface, bogus_surface);
        let raw = real_outline.to_file_items(stale_text, stale_digest, alloc).unwrap_or_else(|e| panic!("to_file_items: {e:?}"));
        let head = crate::front_load::pack_file_items_head(stale_key, stale_digest, bogus_surface, raw.len(), alloc);
        let Ok(head) = head.try_as_slice() else { panic!("encode pack record head") };
        let mut stale_rec = Vec::with_capacity_in(head.len() + raw.len(), alloc);
        stale_rec.extend_from_slice(head);
        stale_rec.extend_from_slice(&raw);
        store.put(&cx, stale_key, &stale_rec).unwrap_or_else(|e| panic!("put stale pack FileItems: {e:?}"));
        let stale_snap = store.commit_for_body_reads().unwrap_or_else(|e| panic!("stale committed snapshot: {e:?}"));

        let conflict_deps = DependencyFiles::new(heap);
        match conflict_deps.get_or_outline(&stale_snap, 3, 0, stale_text, None, real_surface, ed, DepFilePin::MemberRow, bump) {
            Err(blaze_scope::items_record::ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (real_surface, bogus_surface));
            }
            Ok(_) => panic!("conflicting CAS surface must return typed FileItemsSurfaceConflict"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }
        assert!(conflict_deps.small.get().is_none(), "conflicting CAS entry must not silently populate slab");

        // Negative control (in-phase slab): querying a cached entry with a conflicting surface fails loudly.
        match warm_deps.get_or_outline(&warm_snap, 1, 0, text, None, bogus_surface, ed, DepFilePin::Toolchain, bump) {
            Err(blaze_scope::items_record::ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found }) => {
                assert_eq!((expected, found), (bogus_surface, expected_surface));
            }
            Ok(_) => panic!("mismatched in-phase slab surface must fail loudly"),
            Err(other) => panic!("expected FileItemsSurfaceConflict, got {other:?}"),
        }
    }

    /// Cross-stage handoff proof (Wave 5-L2): a cold pack file outlined by `Heads`
    /// (`ScopeRecords::with_pack_outlines`) into `SharedPackOutlines` is reused zero-copy by
    /// `Bodies` (`DependencyFiles::with_shared`) and persisted deterministically to CAS with its
    /// `DepFilePin` intact so subsequent commands hit CAS zero-copy.
    #[test]
    fn dependency_files_reuses_shared_pack_outlines_and_persists_to_cas() {
        use crate::store::{CommandStore, Facts, Home, Store};
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(93, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("stderr: {e:?}"));
        let home = Home::of(&cx, &io.need_fs().unwrap_or_else(|e| panic!("files: {e:?}")), Some(crate::store::HomeRoot::UserHome("/h-shared-pack"))).unwrap_or_else(|e| panic!("test home: {e:?}"));
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let lent = home
            .open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 93 }, alloc)
            .unwrap_or_else(|e| panic!("store: {e:?}"));
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}")), &err, alloc)
            .unwrap_or_else(|e| panic!("command store: {e:?}"));
        let empty_snap = store.commit_for_body_reads().unwrap_or_else(|e| panic!("empty snapshot: {e:?}"));

        let tc_text = "pub fn shared_toolchain_fn(x: u64) -> u64 { x.rotate_left(3) }\n";
        let dep_text = "pub const SHARED_DEP_CONST: u32 = 17;\n";
        let ed = blaze_surface::Edition::E2021;
        let tc_surface = blaze_zir::file_items::outline(tc_text, ed, alloc).surface();
        let dep_surface = blaze_zir::file_items::outline(dep_text, ed, alloc).surface();
        let frame = Frame::new(bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();

        let shared_pack = blaze_own::Arc::new_in(crate::front_load::SharedPackOutlines::new(heap), heap.shared());

        // Stage 1 (`Heads`): outlines both cold pack files into `shared_pack`, then drops `ScopeRecords`.
        {
            let heads_scope = crate::front_load::ScopeRecords::with_pack_outlines(
                &empty_snap,
                8,
                blaze_own::Share::share(&shared_pack),
                None,
                heap,
            );
            let h_tc = heads_scope
                .cached_pack_file_items(1, 4, 0, tc_surface, ed, tc_text, false, bump)
                .unwrap_or_else(|| panic!("heads tc Some"))
                .unwrap_or_else(|e| panic!("heads tc Ok: {e:?}"));
            assert_eq!(h_tc.surface, tc_surface);
            let h_dep = heads_scope
                .cached_pack_file_items(2, 4, 0, dep_surface, ed, dep_text, false, bump)
                .unwrap_or_else(|| panic!("heads dep Some"))
                .unwrap_or_else(|e| panic!("heads dep Ok: {e:?}"));
            assert_eq!(h_dep.surface, dep_surface);
        }

        // Stage 2 (`Bodies`): reuses `shared_pack` zero-copy (`CachedDepData::Shared`) and persists to CAS.
        let bodies_deps = DependencyFiles::with_shared(heap, Some(blaze_own::Share::share(&shared_pack)));
        let b_tc = bodies_deps
            .get_or_outline(&empty_snap, 1, 0, tc_text, None, tc_surface, ed, DepFilePin::Toolchain, bump)
            .unwrap_or_else(|e| panic!("bodies tc Ok: {e:?}"));
        let b_dep = bodies_deps
            .get_or_outline(&empty_snap, 2, 0, dep_text, None, dep_surface, ed, DepFilePin::MemberRow, bump)
            .unwrap_or_else(|e| panic!("bodies dep Ok: {e:?}"));
        assert_eq!(b_tc.surface, tc_surface);
        assert_eq!(b_dep.surface, dep_surface);

        let shared_slots = bodies_deps
            .small
            .get()
            .unwrap_or_else(|| panic!("small slab populated"))
            .iter()
            .filter_map(|slot| slot.get())
            .filter(|entry| matches!(entry.data, CachedDepData::Shared(_)))
            .count();
        assert_eq!(shared_slots, 2, "Bodies must reuse SharedPackOutlines via zero-copy CachedDepData::Shared");

        let mut member_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
        bodies_deps.persist(&cx, &mut store, &mut member_rows, heap).unwrap_or_else(|e| panic!("persist shared dep files: {e:?}"));
        assert_eq!(member_rows.as_ref().map_or(0, Vec::len), 1, "MemberRow pack file must pin into member_rows");

        // Next command (warm CAS): both keys are now present in the committed snapshot.
        let warm_snap = store.commit_for_body_reads().unwrap_or_else(|e| panic!("warm snapshot: {e:?}"));
        let tc_key = crate::front_load::pack_file_items_key(0, ed, ContentId::of(crate::sweep::FILE_DOMAIN, tc_text.as_bytes())).unwrap_or_else(|e| panic!("pack key: {e:?}"));
        let dep_key = crate::front_load::pack_file_items_key(0, ed, ContentId::of(crate::sweep::FILE_DOMAIN, dep_text.as_bytes())).unwrap_or_else(|e| panic!("pack key: {e:?}"));
        assert!(warm_snap.get(tc_key).unwrap_or_else(|e| panic!("tc get: {e:?}")).is_some(), "toolchain pack file must be persisted to CAS");
        assert!(warm_snap.get(dep_key).unwrap_or_else(|e| panic!("dep get: {e:?}")).is_some(), "dep pack file must be persisted to CAS");
    }

    /// Deterministic simulation test (Rules 23, 43) for [`DependencyFiles`] concurrent same-slot
    /// publication, surface conflict detection, deterministic CAS persistence, sync-failure
    /// rejection, and crash recovery across 24 deterministic seeds with an independent oracle and
    /// 3 planted-bug controls (`PublishMismatchedSurface`, `SkipSlotSurfaceCheck`,
    /// `SilentCasConflictFallback`).
    #[test]
    fn dst_dependency_files_concurrent_publication_and_durable_recovery() {
        use crate::store::{CommandStore, Facts, Home, Store};
        use blaze_scope::items_record::ItemsRecordError;
        use bstd::io::{Io, Limits, SimWorld};

        #[derive(Clone, Copy)]
        struct Fixture {
            world_at: usize,
            index: u32,
            text: &'static str,
            pin: DepFilePin,
            digest: ContentId,
            surface: ContentId,
            items_len: usize,
            key: Key,
        }

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum WorkerExpect {
            Match,
            MismatchRace { bogus: ContentId },
            MismatchOnly { bogus: ContentId },
            CasConflict,
        }

        enum WorkerState<'n> {
            Init,
            ColdMiss,
            Outlined(ColdDepOutline<'n>),
            Done,
        }

        struct Worker<'n> {
            fixture_idx: usize,
            expect: WorkerExpect,
            state: WorkerState<'n>,
            saw_conflict: bool,
        }

        fn next_u64(state: &mut u64) -> u64 {
            let mut x = *state;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *state = x;
            x
        }

        /// Why one schedule stopped: the oracle's words, and the store's own error when a store
        /// call is what failed, moved in whole (the store's errors are must-handle: never
        /// dropped unread; a failing seed's panic prints it).
        #[derive(Debug)]
        struct Broke {
            at: &'static str,
            cause: Option<StoreCause>,
        }

        /// The store error that stopped a schedule, by the type its call returns.
        #[derive(Debug)]
        enum StoreCause {
            Cli(crate::CliError),
            Lent(blaze_cas::plain::LentError),
            Snapshot(blaze_cas::plain::SnapshotError),
        }

        impl Broke {
            fn oracle(at: &'static str) -> Broke {
                Broke { at, cause: None }
            }
            fn cli(at: &'static str, e: crate::CliError) -> Broke {
                Broke { at, cause: Some(StoreCause::Cli(e)) }
            }
            fn lent(at: &'static str, e: blaze_cas::plain::LentError) -> Broke {
                Broke { at, cause: Some(StoreCause::Lent(e)) }
            }
            fn snapshot(at: &'static str, e: blaze_cas::plain::SnapshotError) -> Broke {
                Broke { at, cause: Some(StoreCause::Snapshot(e)) }
            }
        }

        /// A failure that carries no error of its own (a refused size conversion, a missing
        /// simulated handle): the `?` of `.map_err(|_| "..")` on errors that are not must-handle.
        impl From<&'static str> for Broke {
            fn from(at: &'static str) -> Broke {
                Broke::oracle(at)
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let ed = blaze_surface::Edition::E2021;
        let bogus_surface = ContentId([0xD5; 32]);

        let mk_fixture = |world_at: usize, index: u32, text: &'static str, pin: DepFilePin| -> Fixture {
            let digest = ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes());
            let outline = blaze_zir::file_items::outline(text, ed, alloc);
            let surface = outline.surface();
            assert_ne!(surface, bogus_surface);
            Fixture {
                world_at,
                index,
                text,
                pin,
                digest,
                surface,
                items_len: outline.items().len(),
                key: crate::front_load::pack_file_items_key(0, ed, digest).unwrap_or_else(|e| panic!("pack key: {e:?}")),
            }
        };

        let fixtures = [
            mk_fixture(1, 0, "pub fn dst_race_slot(x: u32) -> u32 { x + 1 }\n", DepFilePin::Toolchain),
            mk_fixture(2, 0, "pub fn dst_mismatch_only(x: u32) -> u32 { x + 2 }\n", DepFilePin::MemberRow),
            mk_fixture(3, 0, "pub fn dst_cas_conflict(x: u32) -> u32 { x + 3 }\n", DepFilePin::MemberRow),
            mk_fixture(4, 0, "pub const DST_MEMBER_ROW: usize = 99;\n", DepFilePin::MemberRow),
            mk_fixture(5, 0, "pub fn dst_fault_phase(v: u64) -> u64 { v ^ 7 }\n", DepFilePin::Toolchain),
        ];

        // Pre-build a conflicting CAS record under `fixtures[2].key` with `bogus_surface != real_surface`.
        let conflict_record = {
            let f = fixtures[2];
            let outline = blaze_zir::file_items::outline(f.text, ed, alloc);
            let raw = outline.to_file_items(f.text, f.digest, alloc).unwrap_or_else(|e| panic!("conflict to_file_items: {e:?}"));
            let head = crate::front_load::pack_file_items_head(f.key, f.digest, bogus_surface, raw.len(), alloc);
            let Ok(head) = head.try_as_slice() else { panic!("encode pack record head") };
            let mut rec = Vec::with_capacity_in(head.len() + raw.len(), alloc);
            rec.extend_from_slice(head);
            rec.extend_from_slice(&raw);
            rec
        };

        let run_schedule = |seed: u64, plant: DepFilesPlant| -> Result<(), Broke> {
            let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let durable = (seed % 2) == 0;
            let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).map_err(|_| "root cx")?;
            let err = io.need_err().map_err(|_| "stderr")?;
            let mut settings = blaze_cas::plain::Settings::default();
            settings.durable = durable;
            let mut boot = 1u64;
            let mut nonce = seed.wrapping_mul(100);

            let open_store = |boot_id: u64, n: u64| -> Result<_, Broke> {
                let home = Home::of(&cx, &io.need_fs().map_err(|_| "fs")?, Some(crate::store::HomeRoot::UserHome("/h"))).map_err(|e| Broke::cli("home", e))?;
                let lent = home.open_store(&settings, Facts { boot: Some(boot_id), nonce: n }, alloc).map_err(|e| Broke::cli("open_store", e))?;
                if durable {
                    lent.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
                }
                Ok(lent)
            };

            // Seed conflicting CAS entry for fixture 2 and commit baseline snapshot.
            nonce += 1;
            let lent0 = open_store(boot, nonce)?;
            let mut store0 = CommandStore::new(&cx, &lent0, false, 0, None, io.need_clock().map_err(|_| "clock")?, &err, alloc)
                .map_err(|e| Broke::cli("store0", e))?;
            store0.put(&cx, fixtures[2].key, &conflict_record).map_err(|e| Broke::cli("put conflict seed", e))?;
            let snap0 = store0.commit_for_body_reads().map_err(|e| Broke::cli("commit0", e))?;

            let frame = Frame::new(bstd::mem::Tag::Other).map_err(|_| "frame")?;
            let erased = blaze_own::Erased::new(&frame);
            let bump = erased.bump();

            // Phase 1: deterministically interleave 9 workers racing the same slots across
            // Lookup -> Outline -> Publish boundaries.
            let deps1 = DependencyFiles::with_plant(heap, plant);
            let mut workers = Vec::with_capacity_in(9, alloc);
            // 3 matching workers racing slot (1, 0)
            workers.push(Worker { fixture_idx: 0, expect: WorkerExpect::Match, state: WorkerState::Init, saw_conflict: false });
            workers.push(Worker { fixture_idx: 0, expect: WorkerExpect::Match, state: WorkerState::Init, saw_conflict: false });
            workers.push(Worker { fixture_idx: 0, expect: WorkerExpect::Match, state: WorkerState::Init, saw_conflict: false });
            // 2 mismatched workers racing the SAME slot (1, 0)
            workers.push(Worker { fixture_idx: 0, expect: WorkerExpect::MismatchRace { bogus: bogus_surface }, state: WorkerState::Init, saw_conflict: false });
            workers.push(Worker { fixture_idx: 0, expect: WorkerExpect::MismatchRace { bogus: bogus_surface }, state: WorkerState::Init, saw_conflict: false });
            // 2 workers racing a mismatched-only slot (2, 0) — must never publish or persist
            workers.push(Worker { fixture_idx: 1, expect: WorkerExpect::MismatchOnly { bogus: bogus_surface }, state: WorkerState::Init, saw_conflict: false });
            workers.push(Worker { fixture_idx: 1, expect: WorkerExpect::MismatchOnly { bogus: bogus_surface }, state: WorkerState::Init, saw_conflict: false });
            // 1 worker hitting pre-existing conflicting CAS record at slot (3, 0)
            workers.push(Worker { fixture_idx: 2, expect: WorkerExpect::CasConflict, state: WorkerState::Init, saw_conflict: false });
            // 1 matching MemberRow worker at slot (4, 0)
            workers.push(Worker { fixture_idx: 3, expect: WorkerExpect::Match, state: WorkerState::Init, saw_conflict: false });

            // Force at least two matching workers on slot (1, 0) to observe ColdMiss before either
            // publishes so `PublishOnce::set` contention is guaranteed on every seed.
            let mut remaining = workers.len();
            let mut step_num = 0usize;
            while remaining > 0 {
                let pick = if step_num == 0 {
                    0
                } else if step_num == 1 {
                    1
                } else {
                    let mut ready = Vec::with_capacity_in(workers.len(), alloc);
                    for (idx, w) in workers.iter().enumerate() {
                        if !matches!(w.state, WorkerState::Done) {
                            ready.push(idx);
                        }
                    }
                    let chosen_at = usize::try_from(next_u64(&mut rng) % u64::try_from(ready.len()).map_err(|_| "len")?).map_err(|_| "idx")?;
                    ready[chosen_at]
                };
                step_num += 1;

                let w = &mut workers[pick];
                let f = fixtures[w.fixture_idx];
                let expected_surface = match w.expect {
                    WorkerExpect::Match | WorkerExpect::CasConflict => f.surface,
                    WorkerExpect::MismatchRace { bogus } | WorkerExpect::MismatchOnly { bogus } => bogus,
                };

                let prev = core::mem::replace(&mut w.state, WorkerState::Done);
                match prev {
                    WorkerState::Init => {
                        match deps1.lookup_slab_or_cas(&snap0, f.world_at, f.index, f.text, Some(f.digest), expected_surface, ed, f.pin, None) {
                            Ok(Some(file)) => {
                                match w.expect {
                                    WorkerExpect::Match => {
                                        if file.surface != f.surface || file.view.file() != f.digest || file.view.len() != f.items_len {
                                            return Err(Broke::oracle("matching lookup returned wrong file items"));
                                        }
                                    }
                                    WorkerExpect::MismatchRace { .. } => {
                                        // A slot hit for a mismatched caller MUST fail with FileItemsSurfaceConflict!
                                        return Err(Broke::oracle("mismatched lookup hit published slot without returning FileItemsSurfaceConflict"));
                                    }
                                    WorkerExpect::MismatchOnly { .. } => {
                                        return Err(Broke::oracle("mismatched-only slot must never be cached in slab or CAS"));
                                    }
                                    WorkerExpect::CasConflict => {
                                        return Err(Broke::oracle("conflicting CAS entry must not succeed"));
                                    }
                                }
                                remaining -= 1;
                            }
                            Ok(None) => {
                                if w.expect == WorkerExpect::CasConflict {
                                    return Err(Broke::oracle("conflicting CAS entry silently fell back as a miss"));
                                }
                                w.state = WorkerState::ColdMiss;
                            }
                            Err(ItemsRecordError::FileItemsSurfaceConflict { file, expected, found }) => {
                                if file != f.index || expected != expected_surface {
                                    return Err(Broke::oracle("FileItemsSurfaceConflict reported wrong file or expected surface"));
                                }
                                match w.expect {
                                    WorkerExpect::MismatchRace { .. } => {
                                        if found != f.surface {
                                            return Err(Broke::oracle("mismatched race conflict reported wrong found surface"));
                                        }
                                        w.saw_conflict = true;
                                    }
                                    WorkerExpect::CasConflict => {
                                        if found != bogus_surface {
                                            return Err(Broke::oracle("CAS conflict reported wrong found surface"));
                                        }
                                        w.saw_conflict = true;
                                    }
                                    WorkerExpect::Match | WorkerExpect::MismatchOnly { .. } => {
                                        return Err(Broke::oracle("unexpected FileItemsSurfaceConflict on non-conflicting worker"));
                                    }
                                }
                                remaining -= 1;
                            }
                            Err(_) => return Err(Broke::oracle("unexpected ItemsRecordError in lookup_slab_or_cas")),
                        }
                    }
                    WorkerState::ColdMiss => {
                        let built = deps1
                            .outline_cold_entry(f.world_at, f.index, f.text, Some(f.digest), expected_surface, ed, f.pin, bump)
                            .map_err(|_| "outline_cold_entry failed")?;
                        w.state = WorkerState::Outlined(built);
                    }
                    WorkerState::Outlined(built) => {
                        match deps1.publish_cold_entry(&snap0, f.text, expected_surface, built, bump) {
                            Ok(file) => {
                                if file.surface != f.surface || file.view.file() != f.digest || file.view.len() != f.items_len {
                                    return Err(Broke::oracle("published/uncached cold outline returned wrong file items"));
                                }
                                if w.expect == WorkerExpect::CasConflict {
                                    return Err(Broke::oracle("conflicting CAS entry must never reach publish_cold_entry"));
                                }
                            }
                            Err(ItemsRecordError::FileItemsSurfaceConflict { file, expected, found }) => {
                                if file != f.index || expected != expected_surface || found != f.surface {
                                    return Err(Broke::oracle("publish conflict reported wrong metadata"));
                                }
                                if !matches!(w.expect, WorkerExpect::MismatchRace { .. }) {
                                    return Err(Broke::oracle("unexpected FileItemsSurfaceConflict during publish"));
                                }
                                w.saw_conflict = true;
                            }
                            Err(_) => return Err(Broke::oracle("unexpected error in publish_cold_entry")),
                        }
                        remaining -= 1;
                    }
                    WorkerState::Done => {}
                }
            }

            // Post-publication oracle check on slot (1, 0): querying the now-published slot with
            // `bogus_surface` MUST always fail with `FileItemsSurfaceConflict`.
            match deps1.get_or_outline(&snap0, fixtures[0].world_at, fixtures[0].index, fixtures[0].text, Some(fixtures[0].digest), bogus_surface, ed, fixtures[0].pin, bump) {
                Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found })
                    if expected == bogus_surface && found == fixtures[0].surface => {}
                Ok(_) | Err(_) => return Err(Broke::oracle("published slot failed to reject mismatched expected_surface")),
            }

            // Persist Phase 1 and commit durably to disk (`lent0.commit()`).
            let mut member_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
            deps1.persist(&cx, &mut store0, &mut member_rows, heap).map_err(|e| Broke::cli("persist phase 1", e))?;
            if member_rows.as_ref().map_or(0, Vec::len) != 1 || member_rows.as_ref().and_then(|v| v.first().copied()) != Some(fixtures[3].key) {
                return Err(Broke::oracle("member_rows did not pin exclusively fixture 3 (mismatched-only fixture 1 leaked?)"));
            }
            lent0.commit().map_err(|e| Broke::lent("durable commit phase 1", e))?;
            let snap1 = store0.commit_for_body_reads().map_err(|e| Broke::cli("commit1", e))?;

            // Oracle Check 1: committed fixtures (0, 3) exist in CAS; mismatched-only fixture (1)
            // MUST NOT exist in CAS; conflicting fixture (2) still fails loudly.
            if snap1.get(fixtures[1].key).map_err(|e| Broke::snapshot("snap1 get mismatch", e))?.is_some() {
                return Err(Broke::oracle("mismatched-only file was wrongly persisted to CAS"));
            }
            let deps_warm = DependencyFiles::with_plant(heap, plant);
            for idx in [0usize, 3] {
                let f = fixtures[idx];
                let got = deps_warm
                    .get_or_outline(&snap1, f.world_at, f.index, f.text, Some(f.digest), f.surface, ed, f.pin, bump)
                    .map_err(|_| "warm zero-copy hit failed")?;
                if got.surface != f.surface || got.view.file() != f.digest || got.view.len() != f.items_len {
                    return Err(Broke::oracle("warm zero-copy hit mismatched oracle"));
                }
            }
            // Idempotent re-persist of Snapshot-backed entries must never trigger TwoValues.
            let mut warm_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
            deps_warm.persist(&cx, &mut store0, &mut warm_rows, heap).map_err(|e| Broke::cli("warm re-persist", e))?;
            drop(snap1);
            drop(snap0);

            // Phase 2: race fixture 4 (`F_FAULT_PHASE`), persist it, and inject a durable sync
            // failure + power cut (even seeds) or uncommitted process death (odd seeds).
            let snap_pre_fault = store0.commit_for_body_reads().map_err(|e| Broke::cli("commit pre-fault", e))?;
            let deps_fault = DependencyFiles::with_plant(heap, plant);
            let f4 = fixtures[4];
            let m0 = deps_fault.lookup_slab_or_cas(&snap_pre_fault, f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, None).map_err(|_| "f4 lookup 0")?;
            let m1 = deps_fault.lookup_slab_or_cas(&snap_pre_fault, f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, None).map_err(|_| "f4 lookup 1")?;
            if m0.is_some() || m1.is_some() {
                return Err(Broke::oracle("f4 should be cold before fault phase"));
            }
            let o0 = deps_fault.outline_cold_entry(f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, bump).map_err(|_| "f4 outline 0")?;
            let o1 = deps_fault.outline_cold_entry(f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, bump).map_err(|_| "f4 outline 1")?;
            let _ = deps_fault.publish_cold_entry(&snap_pre_fault, f4.text, f4.surface, o1, bump).map_err(|_| "f4 publish 1")?;
            let _ = deps_fault.publish_cold_entry(&snap_pre_fault, f4.text, f4.surface, o0, bump).map_err(|_| "f4 publish 0")?;
            let mut fault_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
            deps_fault.persist(&cx, &mut store0, &mut fault_rows, heap).map_err(|e| Broke::cli("persist f4", e))?;
            drop(snap_pre_fault);

            if durable {
                let fail_dir = blaze_core::FileName::new("h").ok_or("fail_dir")?;
                io.with_sim(|sim| sim.fail_syncs(fail_dir));
                // A failed sync is the plain store's own error (`LentError::Store`); any other
                // refusal is not the fault this phase plants.
                match lent0.commit() {
                    Ok(_) => return Err(Broke::oracle("durable commit under fail_syncs unexpectedly succeeded")),
                    Err(blaze_cas::plain::LentError::Store { .. }) => {}
                    Err(other) => return Err(Broke::lent("durable commit under fail_syncs refused for another reason than the store's", other)),
                }
                drop(store0);
                drop(lent0);
                if !io.crash() {
                    return Err(Broke::oracle("io.crash failed"));
                }
                boot += 1;
            } else {
                // Drop without committing `f4`, then simulate abrupt process death.
                drop(store0);
                drop(lent0);
                io.with_sim(|sim| sim.processes_died());
            }

            // Phase 3: fresh-open recovery oracle after crash/sync-fault.
            nonce += 1;
            let lent_rec = open_store(boot, nonce)?;
            let mut store_rec = CommandStore::new(&cx, &lent_rec, false, 0, None, io.need_clock().map_err(|_| "clock rec")?, &err, alloc)
                .map_err(|e| Broke::cli("store_rec", e))?;
            let snap_rec = store_rec.commit_for_body_reads().map_err(|e| Broke::cli("snap_rec", e))?;

            // Oracle Check 2: committed fixtures (0, 3) MUST survive crash intact and serve
            // zero-copy `CachedDepData::Snapshot` hits; fixture 1 MUST still be absent; fixture 2
            // MUST still fail loudly with `FileItemsSurfaceConflict`.
            if snap_rec.get(fixtures[1].key).map_err(|e| Broke::snapshot("snap_rec get f1", e))?.is_some() {
                return Err(Broke::oracle("post-crash CAS unexpectedly contains mismatched-only fixture 1"));
            }
            let deps_rec = DependencyFiles::with_plant(heap, plant);
            for idx in [0usize, 3] {
                let f = fixtures[idx];
                let got = deps_rec
                    .get_or_outline(&snap_rec, f.world_at, f.index, f.text, Some(f.digest), f.surface, ed, f.pin, bump)
                    .map_err(|_| "post-crash committed fixture failed to open")?;
                if got.surface != f.surface || got.view.file() != f.digest || got.view.len() != f.items_len {
                    return Err(Broke::oracle("post-crash committed fixture corrupted"));
                }
            }
            let snap_hits = deps_rec
                .small
                .get()
                .map_or(0, |slab| {
                    slab.iter()
                        .filter_map(|slot| slot.get())
                        .filter(|entry| matches!(entry.data, CachedDepData::Snapshot))
                        .count()
                });
            if snap_hits != 2 {
                return Err(Broke::oracle("post-crash committed fixtures did not reuse zero-copy Snapshot slots"));
            }
            match deps_rec.get_or_outline(&snap_rec, fixtures[2].world_at, fixtures[2].index, fixtures[2].text, Some(fixtures[2].digest), fixtures[2].surface, ed, fixtures[2].pin, bump) {
                Err(ItemsRecordError::FileItemsSurfaceConflict { file: 0, expected, found })
                    if expected == fixtures[2].surface && found == bogus_surface => {}
                Ok(_) | Err(_) => return Err(Broke::oracle("post-crash conflicting CAS entry did not return FileItemsSurfaceConflict")),
            }

            // Fixture 4 (from the failed-sync / uncommitted crash phase) must recover cleanly
            // without corruption and persist cleanly in Phase 3.
            let got4 = deps_rec
                .get_or_outline(&snap_rec, f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, bump)
                .map_err(|_| "post-crash f4 recovery failed")?;
            if got4.surface != f4.surface || got4.view.file() != f4.digest || got4.view.len() != f4.items_len {
                return Err(Broke::oracle("post-crash f4 recovery mismatched oracle"));
            }
            let mut rec_rows: Option<Vec<Key, blaze_own::Alloc<'static>>> = None;
            deps_rec.persist(&cx, &mut store_rec, &mut rec_rows, heap).map_err(|e| Broke::cli("post-crash persist f4", e))?;
            drop(snap_rec);
            lent_rec.commit().map_err(|e| Broke::lent("durable commit final", e))?;
            let snap_final = store_rec.commit_for_body_reads().map_err(|e| Broke::cli("commit final", e))?;
            let deps_final = DependencyFiles::with_plant(heap, plant);
            let final4 = deps_final
                .get_or_outline(&snap_final, f4.world_at, f4.index, f4.text, Some(f4.digest), f4.surface, ed, f4.pin, bump)
                .map_err(|_| "final zero-copy f4 hit failed")?;
            if final4.surface != f4.surface || final4.view.len() != f4.items_len {
                return Err(Broke::oracle("final zero-copy f4 mismatched oracle"));
            }
            Ok(())
        };

        for seed in 1..=24u64 {
            run_schedule(seed, DepFilesPlant::None)
                .unwrap_or_else(|why| panic!("DST invariant violated on seed {seed}: {why:?}"));
        }

        // Planted-bug controls (Rules 23, 43): every planted bug MUST be caught by the oracle.
        assert!(
            run_schedule(2, DepFilesPlant::PublishMismatchedSurface).is_err(),
            "control failed: oracle did not catch PublishMismatchedSurface"
        );
        assert!(
            run_schedule(2, DepFilesPlant::SkipSlotSurfaceCheck).is_err(),
            "control failed: oracle did not catch SkipSlotSurfaceCheck"
        );
        assert!(
            run_schedule(2, DepFilesPlant::SilentCasConflictFallback).is_err(),
            "control failed: oracle did not catch SilentCasConflictFallback"
        );
    }

    #[test]
    fn members_out_reuses_content_stable_key_with_zero_puts_and_caches_open_once() {
        use crate::engine_members_record as rec;
        use crate::store::{CommandStore, Facts, Home};
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(89, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("stderr: {e:?}"));
        let home = Home::of(&cx, &io.need_fs().unwrap_or_else(|e| panic!("files: {e:?}")), Some(crate::store::HomeRoot::UserHome("/h"))).unwrap_or_else(|e| panic!("test home: {e:?}"));
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 89 }, alloc).unwrap_or_else(|e| panic!("store: {e:?}"));
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}")), &err, alloc).unwrap_or_else(|e| panic!("command store: {e:?}"));

        let header = rec::Header {
            graph_out: ContentId([7; 32]),
            tool: blaze_drive::Tool(ContentId([8; 32])),
            made_at: rec::CONTENT_STABLE_SERIAL,
        };
        let make_member = |at: u32, test: bool, row_byte: u8| {
            let mut held = Covariant::new(CapVec::new(), alloc);
            with alloc = alloc {
                held.push(rec::Held {
                    file: 0,
                    slot: Name::file(b"src/lib.rs"),
                    path: b"src/lib.rs",
                    entries: ContentId([row_byte; 32]),
                });
            }
            rec::Member {
                at,
                unit: crate::engine_body_plan::Unit {
                    name: Name::new(Kind::CrateScope, ContentId([u8::try_from(at + 1).unwrap_or_else(|e| panic!("small: {e:?}")); 32])),
                    prefix: [u8::try_from(at + 1).unwrap_or_else(|e| panic!("small: {e:?}")); 8],
                    test,
                },
                state: rec::MemberState::Held(rec::HeldMember {
                    names: Name::new(Kind::CrateScope, ContentId([u8::try_from(at + 1).unwrap_or_else(|e| panic!("small: {e:?}")); 32])),
                    names_out: ContentId([row_byte.wrapping_add(1); 32]),
                    row: Key(ContentId([row_byte; 32])),
                    uncovered: 0,
                    named: Covariant::new(CapVec::new(), alloc),
                    held,
                }),
                not_held: with alloc = alloc { Scratch::new() },
            }
        };

        // Initial write puts content-stable BLZMEMB.
        let m0 = make_member(0, false, 11);
        let m1 = make_member(1, true, 22);
        let mut out1 = MembersOut::new(header, None, alloc);
        out1.member(&m0);
        out1.member(&m1);
        let (k1, did_put1) = out1.finish_and_put(&cx, &mut store).unwrap_or_else(|e| panic!("initial put: {e:?}"));
        assert!(did_put1, "initial write must put BLZMEMB");

        // BodiesStage::open_members caches the decoded View across plan_reach / ready_reads / groups.
        let mut stage = BodiesStage::new(crate::engine_scope_reads::ScopeReadsAs::Cells);
        stage.members_from(Some(k1), 42);
        let v1 = stage.open_members(&cx, &mut store, alloc).unwrap_or_else(|e| panic!("first open: {e:?}")).unwrap_or_else(|| panic!("present")).unwrap_or_else(|e| panic!("valid: {e:?}"));
        let v2 = stage.open_members(&cx, &mut store, alloc).unwrap_or_else(|e| panic!("second open: {e:?}")).unwrap_or_else(|| panic!("present")).unwrap_or_else(|e| panic!("valid: {e:?}"));
        assert!(core::ptr::eq(&*v1, &*v2), "open_members must reuse the single cached Rc<View>");
        assert_eq!(v1.len(), 2);
        assert_eq!(v1.header.made_at, rec::CONTENT_STABLE_SERIAL);

        // Unchanged body edit: both members stand -> 0 bytes encoded, 0 bytes hashed, 0 store.put.
        let mut out2 = MembersOut::new(header, Some((k1, &v1)), alloc);
        out2.stood(v1.member(0).unwrap_or_else(|| panic!("member 0")));
        out2.stood(v1.member(1).unwrap_or_else(|| panic!("member 1")));
        let (k2, did_put2) = out2.finish_and_put(&cx, &mut store).unwrap_or_else(|e| panic!("reused finish: {e:?}"));
        assert_eq!(k2, k1, "unchanged members reuse exact prior key");
        assert!(!did_put2, "unchanged members must perform 0 BLZMEMB puts");

        // Control 1: member 0 stands, member 1 changes -> flushes member 0 and puts new key.
        let m1_changed = make_member(1, true, 99);
        let mut out3 = MembersOut::new(header, Some((k1, &v1)), alloc);
        out3.stood(v1.member(0).unwrap_or_else(|| panic!("member 0")));
        out3.member(&m1_changed);
        let (k3, did_put3) = out3.finish_and_put(&cx, &mut store).unwrap_or_else(|e| panic!("changed put: {e:?}"));
        assert!(did_put3 && k3 != k1, "changed member must put a fresh BLZMEMB");
        stage.members_from(Some(k3), 43);
        let v3 = stage.open_members(&cx, &mut store, alloc).unwrap_or_else(|e| panic!("open k3: {e:?}")).unwrap_or_else(|| panic!("present")).unwrap_or_else(|e| panic!("valid: {e:?}"));
        assert_eq!(v3.len(), 2);
        assert!(v3.member(0).is_some() && v3.member(1).is_some());

        // Control 2: narrowed scope (only 1 of 2 prior members stood) -> puts new 1-member record.
        let mut out4 = MembersOut::new(header, Some((k1, &v1)), alloc);
        out4.stood(v1.member(0).unwrap_or_else(|| panic!("member 0")));
        let (k4, did_put4) = out4.finish_and_put(&cx, &mut store).unwrap_or_else(|e| panic!("narrowed put: {e:?}"));
        assert!(did_put4 && k4 != k1, "narrowed member set must not reuse 2-member key");
        stage.members_from(Some(k4), 44);
        let v4 = stage.open_members(&cx, &mut store, alloc).unwrap_or_else(|e| panic!("open k4: {e:?}")).unwrap_or_else(|| panic!("present")).unwrap_or_else(|e| panic!("valid: {e:?}"));
        assert_eq!(v4.len(), 1);
    }

    #[test]
    fn local_body_mem_merges_deterministically_across_orders_ties_and_empty_workers() {
        let make_name = |byte: u8| Name::new(Kind::BodyCheck, ContentId([byte; 32]));
        let make_mem = |recorded: u64, scratch: u64, row: u64| BodyMem {
            row,
            row_floor: row,
            recorded,
            distinct: recorded,
            placed_all: true,
            body_offers: recorded.saturating_mul(2),
            before: recorded,
            after: recorded,
            scratch,
            ..BodyMem::default()
        };

        // Worker 0: empty (must be a clean no-op).
        let w0 = LocalBodyMem::default();

        // Worker 1: 4 bodies (evicts its own 4th body, includes a tie on `recorded = 500`
        // and slice 1 of duplicate name `make_name(2)`).
        let mut w1 = LocalBodyMem::default();
        w1.record(&make_mem(100, 1000, 128), make_name(9), b"src/low.rs", "low");
        w1.record(&make_mem(500, 4000, 256), make_name(5), b"src/tie_hi.rs", "tie_hi");
        w1.record(&make_mem(500, 2000, 256), make_name(3), b"src/tie_lo.rs", "tie_lo");
        w1.record(&make_mem(800, 3000, 512), make_name(2), b"src/dup.rs", "dup_item");

        // Worker 2: higher `recorded = 900`, tied `recorded = 500` with smallest `Name(1)`,
        // and slice 2 of duplicate name `make_name(2)` with same `recorded = 800` but larger `scratch = 7000`.
        let mut w2 = LocalBodyMem::default();
        w2.record(&make_mem(900, 6000, 1024), make_name(8), b"src/top.rs", "top_item");
        w2.record(&make_mem(500, 1500, 256), make_name(1), b"src/tie_smallest.rs", "tie_smallest");
        w2.record(&make_mem(800, 7000, 512), make_name(2), b"src/dup.rs", "dup_item");

        // Worker 3: smaller bodies that should not enter top-3, plus an even higher recorded count
        // for an existing duplicate name? No, keep separate to check sum/max aggregation.
        let mut w3 = LocalBodyMem::default();
        w3.record(&make_mem(50, 500, 64), make_name(10), b"src/tiny.rs", "tiny");

        let heap = blaze_own::testing::heap();
        let run_order = |order: [&LocalBodyMem<'_, '_>; 4]| -> blaze_own::FixedString<2048> {
            let live = BodyMemLive::new();
            live.prepare_with_caps(64, 64, heap.shared()).unwrap_or_else(|e| panic!("prepare largest slots: {e:?}"));
            for local in order {
                live.merge(local);
            }
            assert_eq!(live.bodies(), 8, "all bodies counted across non-empty workers");
            let mut out = blaze_own::FixedString::<2048>::new();
            live.line(&mut out).unwrap_or_else(|e| panic!("line fits: {e:?}"));
            out
        };

        let fwd = run_order([&w0, &w1, &w2, &w3]);
        let rev = run_order([&w3, &w2, &w1, &w0]);
        let rot = run_order([&w2, &w0, &w3, &w1]);

        assert_eq!(fwd.as_str(), rev.as_str(), "merge must be order-independent (fwd vs rev)");
        assert_eq!(fwd.as_str(), rot.as_str(), "merge must be order-independent (fwd vs rot)");

        let line = fwd.as_str();
        assert!(line.contains("bodies memory: 8 bodies"), "{line}");
        assert!(line.contains("· #1 `src/top.rs` item `top_item`: 900 reads recorded"), "{line}");
        assert!(
            line.contains("· #2 `src/dup.rs` item `dup_item`: 800 reads recorded, 800 distinct ids, 7000 scratch bytes"),
            "duplicate Name must appear once with deterministic max-scratch winner:\n{line}"
        );
        assert!(
            line.contains("· #3 `src/tie_smallest.rs` item `tie_smallest`: 500 reads recorded"),
            "equal recorded counts must tie-break by smallest stable Name:\n{line}"
        );
        assert_eq!(line.matches("dup_item").count(), 1, "duplicate Name never listed twice:\n{line}");

        // Control: MergeBodyMem RAII guard flushes once on drop.
        let guard_live = BodyMemLive::new();
        guard_live.prepare_with_caps(32, 32, heap.shared()).unwrap_or_else(|e| panic!("prepare: {e:?}"));
        {
            let mut guard = MergeBodyMem::new(&guard_live);
            guard.local.record(&make_mem(42, 128, 64), make_name(4), b"src/g.rs", "guarded");
            assert_eq!(guard_live.bodies(), 0, "not flushed until worker exits");
        }
        assert_eq!(guard_live.bodies(), 1, "flushed once on guard drop");
        let mut gline = blaze_own::FixedString::<1024>::new();
        guard_live.line(&mut gline).unwrap_or_else(|e| panic!("fits: {e:?}"));
        assert!(gline.as_str().contains("· #1 `src/g.rs` item `guarded`: 42 reads recorded"), "{}", gline.as_str());
    }

    #[test]
    fn rows_index_written_index_outlined_index_and_member_took_buf_match_oracles() {
        let heap = blaze_own::testing::heap();
        let g = heap.alloc();
        let shared = heap.shared();

        // 1. `RowsIndex` (`has_reach = true`) matches brute-force `rows.iter().filter(...)`.
        let file_a = Name::file(b"src/a.rs");
        let file_b = Name::file(b"src/b.rs");
        let file_c = Name::file(b"src/c.rs");
        let body = |b: u8| Name::new(Kind::BodyCheck, ContentId([b; 32]));
        let mk_row = |name: u8, base: u8, file: Name, rank: u32| TaskRow {
            name: body(name),
            base: body(base),
            file,
            rank,
            at: 0,
            cut: crate::engine_plan_cfg::Cut::HOLDS,
            rows: 1,
        };
        let rows = [
            mk_row(10, 5, file_b, 2),
            mk_row(11, 2, file_a, 0),
            mk_row(12, 9, file_a, 0),
            mk_row(13, 2, file_a, 0), // duplicate base for (0, file_a)
            mk_row(14, 7, file_a, 1),
            mk_row(15, 1, file_b, 2),
        ];
        let rows_idx = RowsIndex::build(&rows, &[], true, shared);
        for rank in 0..4u32 {
            for file in [file_a, file_b, file_c] {
                let mut brute: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
                brute.extend(rows.iter().filter(|r| r.file == file && r.rank == rank).map(|r| r.base));
                brute.sort_unstable();
                brute.dedup();
                let mut got: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
                got.extend(rows_idx.bases_for_rank_file(rank, file).iter().map(|&(_, _, base)| base));
                assert_eq!(got.as_slice(), brute.as_slice(), "RowsIndex rank/file mismatch for rank {rank}");
                assert_eq!(rows_idx.has_rank_file(rank, file), !brute.is_empty());
            }
        }

        // 2. `RowsIndex` (`has_reach = false`) matches brute-force `tasks.iter().filter(...)`.
        let mk_task = |name: u8, file: Name| Task {
            planned: Planned { name: body(name), phase: Phase::new(Stage::Bodies, 0), source: ContentId([name; 32]), file },
            key: Key(ContentId([name; 32])),
        };
        let tasks = [mk_task(4, file_b), mk_task(1, file_a), mk_task(3, file_a), mk_task(1, file_a)];
        let tasks_idx = RowsIndex::build(&[], &tasks, false, shared);
        for file in [file_a, file_b, file_c] {
            let mut brute: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
            brute.extend(tasks.iter().filter(|t| t.planned.file == file).map(|t| t.planned.name));
            brute.sort_unstable();
            brute.dedup();
            let mut got: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
            got.extend(tasks_idx.bases_for_file(file).iter().map(|&(_, name)| name));
            assert_eq!(got.as_slice(), brute.as_slice(), "RowsIndex file mismatch");
        }

        // 3. `outline_at_path_indexed` matches `engine_body_plan::outline_at_path` (including
        //    multi-outline paths, data files, and reach priority).
        let mk_outline = |slot: &[u8], real: &[u8], edition: u8| {
            let name = Name::file(slot);
            let mut path = blaze_engine::SVec::new_in(shared);
            path.extend_from_slice(real);
            Outlined {
                name,
                path,
                source: ContentId::of("test outline src", slot),
                outline_source: ContentId::of("test outline", slot),
                edition,
                made: Ok(work::Record::new_in(name, shared)),
            }
        };
        let mut outlined: Vec<Outlined<'_>, blaze_own::Alloc<'static>> = Vec::new_in(g);
        outlined.push(mk_outline(b"a/src/config.rs", b"a/src/config/mod.rs", 3));
        outlined.push(mk_outline(b"a/src/config/mod.rs", b"a/src/config/mod.rs", 3));
        outlined.push(mk_outline(b"a/src/data.txt", b"a/src/data.txt", blaze_drive::record::DATA_FILE));
        outlined.push(mk_outline(b"a/src/lib.rs", b"a/src/lib.rs", 3));
        outlined.sort_unstable_by_key(|one| one.name);
        let by_path = build_outlined_by_path(&outlined, g);
        for path in [b"a/src/config/mod.rs".as_slice(), b"a/src/data.txt".as_slice(), b"a/src/lib.rs".as_slice(), b"a/src/missing.rs".as_slice()] {
            for reach_idx in [None, Some(0usize), Some(1), Some(2), Some(3)] {
                let mut reach: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
                if let Some(i) = reach_idx {
                    reach.push(outlined[i].name);
                }
                assert_eq!(
                    outline_at_path_indexed(&outlined, &by_path, path, &reach),
                    crate::engine_body_plan::outline_at_path(&outlined, path, &reach),
                    "outline_at_path_indexed diverged for path {:?}",
                    core::str::from_utf8(path),
                );
            }
        }

        // 4. `WrittenIndex` matches brute-force `MemberRow::written_in` + `find`/`filter`/`any`.
        let ik = |v: u8| ItemKey(ContentId([v; 32]));
        let mut written = Covariant::new(CapVec::new(), g);
        with alloc = g {
            written.push(crate::engine_member_rows::Written { top: (1, blaze_surface::ItemIndex(4)), key: Some(ik(1)), by: "m1", label: "l1" });
            written.push(crate::engine_member_rows::Written { top: (0, blaze_surface::ItemIndex(2)), key: Some(ik(2)), by: "m0", label: "l0" });
            written.push(crate::engine_member_rows::Written { top: (1, blaze_surface::ItemIndex(4)), key: Some(ik(3)), by: "m2", label: "l2" });
        }
        let row = crate::engine_member_rows::MemberRow {
            uncovered: 0,
            named: Covariant::new(CapVec::new(), g),
            written,
            blocks: Ok(Covariant::new(CapVec::new(), g)),
            block_locals: Covariant::new(CapVec::new(), g),
        };
        let widx = row.written_index(g);
        for file in 0..3u32 {
            let mut brute_file: Vec<crate::engine_member_rows::Written<'_>, blaze_own::Alloc<'static>> = Vec::new_in(g);
            brute_file.extend(row.written.iter().filter(|w| w.top.0 == file).copied());
            let fslice = widx.for_file(file);
            for entry in 0..6u32 {
                let top = (file, blaze_surface::ItemIndex(entry));
                assert_eq!(
                    fslice.at_entry(entry).first().map(|e| e.3.by),
                    brute_file.iter().find(|w| w.top == top).map(|w| w.by),
                );
                assert_eq!(fslice.has_entry(entry), brute_file.iter().any(|w| w.top == top));
            }
        }

        // 5. LPT work order starts heaviest members first, and slot reassembly restores exact
        //    ascending member order `0..N` regardless of worker completion order (rule 25).
        let owed_counts = [1u64, 12, 3, 12, 0, 7];
        let order = crate::engine_heads::ready_order(owed_counts.iter().map(|&count| (count, false)), g).unwrap_or_else(|e| panic!("member setup order: {e:?}"));
        assert_eq!(order.as_slice(), &[1, 3, 5, 2, 0, 4], "LPT descending with ascending index tie-break");
        let mut slots: Vec<Option<usize>, blaze_own::Alloc<'static>> = Vec::with_capacity_in(owed_counts.len(), g);
        slots.resize(owed_counts.len(), None);
        for &job_idx in order.iter().rev() {
            slots[job_idx] = Some(job_idx);
        }
        let reassembled: Vec<usize, blaze_own::Alloc<'static>> = {
            let mut v = Vec::with_capacity_in(owed_counts.len(), g);
            v.extend(slots.into_iter().flatten());
            v
        };
        assert_eq!(reassembled.as_slice(), &[0, 1, 2, 3, 4, 5], "reassembled member slots stay in exact ascending order");

        // 6. `MemberTookBuf::materialize_into_frame` packs labels, keys, unplaced slots, costs,
        //    and asked keys into `Frame` with zero `.leak_static()`.
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let mut buf = MemberTookBuf::new(shared);
        let (lbl_from, lbl_to) = buf.push_str("alpha::beta");
        let (unp_from, unp_to) = buf.push_str("{the expansion of `m!`}::gen");
        buf.keys.push(ik(7));
        buf.keys.push(ik(8));
        buf.written.push(RawUnplaced::None);
        buf.written.push(RawUnplaced::Text { from: unp_from, to: unp_to, words: crate::body_types::covered::WRITTEN_UNPLACED });
        buf.costs.push(512);
        buf.costs.push(256);
        buf.asked.push(blaze_typeck::ItemKey(0xAA));
        buf.entries.push(RawTook {
            name: body(1),
            label: RawLabel::Text { from: lbl_from, to: lbl_to },
            item: Ok((3, 0, 2)),
            chain: 42,
            file: 9,
            range: blaze_surface::Range { start: 10, end: 50 },
            written_from: 0,
            written_to: 2,
            unit: 2,
            costs_from: 0,
            costs_to: 2,
            asked_from: 0,
            asked_to: 1,
        });
        buf.entries.push(RawTook {
            name: body(2),
            label: RawLabel::Static("{a macro call}"),
            item: Err("refused reason"),
            chain: 99,
            file: 9,
            range: blaze_surface::Range { start: 60, end: 80 },
            written_from: 2,
            written_to: 2,
            unit: 2,
            costs_from: 2,
            costs_to: 2,
            asked_from: 1,
            asked_to: 1,
        });
        let mut took: Vec<Took<'_>, blaze_own::Alloc<'static>> = Vec::new_in(g);
        buf.materialize_into_frame(&frame, &mut took).unwrap_or_else(|e| panic!("materialize succeeds: {e:?}"));
        assert_eq!(took.len(), 2);
        assert_eq!(took[0].label, "alpha::beta");
        let Ok((grp, keys)) = took[0].item else { panic!("expected Ok item") };
        assert_eq!(grp, 3);
        assert_eq!(keys, &[ik(7), ik(8)]);
        assert_eq!(took[0].costs, &[512, 256]);
        assert_eq!(took[0].asked, &[blaze_typeck::ItemKey(0xAA)]);
        assert!(took[0].place.written[0].is_none());
        assert_eq!(took[0].place.written[1].unwrap_or_else(|| panic!("unplaced")).label, "{the expansion of `m!`}::gen");
        assert_eq!(took[1].label, "{a macro call}");
        assert_eq!(took[1].item, Err("refused reason"));
    }

    #[test]
    fn retained_body_cells_preserve_kind_subject_and_cell() {
        for kind in Kind::ALL {
            let id = CellId { of: Name::new(kind, ContentId([0x84; 32])), cell: Cell([0x13; 16]) };
            assert!(matches!(retained_cell_id(placed_cell_of(id)), Ok(decoded) if decoded == id));
        }
        for kind in [0, 22, u8::MAX] {
            let placed = PlacedCell { kind, subject: [0; 32], cell: [0; 16] };
            assert!(matches!(retained_cell_id(placed), Err(EvalReadError::InvalidKind(tag)) if tag == kind));
        }
    }

    #[test]
    fn mod_blooms_collect_union_and_clear_between_bodies() {
        use blaze_ladder::front2::tables::recorder::{ReadSink, Recorder, RecorderOpts};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::names_cells::{InterfaceCell, name_bloom_bits};
        use blaze_scope::resolve::{CrateInput, SourceTexts, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_surface::Namespace;

        struct MemTexts(&'static str);
        impl<'a> SourceTexts<'a> for MemTexts {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Nameres).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let krate_key = blaze_id::CrateItemKey(ContentId::of("bloom-test-crate", b"demo"));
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
        let texts = MemTexts("#![no_core]\npub struct A;\npub fn f() {}\n");
        let names = resolve_crates(&[input], Sysroot::default(), &texts, &Serial, bump).unwrap_or_else(|e| panic!("resolve_crates: {e:?}"));
        let root_mod = names.krate(0).root;
        let scope_name = blaze_drive::key::crate_scope_name(&krate_key);
        let mod_names_id = CellId { of: scope_name, cell: Cell(InterfaceCell::ModNames { module: root_mod }.key()) };
        let mod_exports_id = CellId { of: scope_name, cell: Cell(InterfaceCell::ModExports { module: root_mod }.key()) };

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let sc = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("scratch: {e:?}"));
        let recorder = Recorder::new(RecorderOpts { alloc });

        // Body 1 reads `A` in `Types` of its own crate -> emits exact 1x `ModNames`.
        recorder.binding(root_mod, Namespace::Types, "A");
        let body1_blooms = {
            let raw = recorder.mod_blooms();
            collect_mod_blooms(&names, krate_key.prefix(), &raw, None, &sc)
        };
        let bit_a = blaze_engine::ModBloom(name_bloom_bits(Namespace::Types, "A"));
        assert_eq!(body1_blooms.len(), 1);
        assert!(body1_blooms.contains(&(mod_names_id, bit_a)));

        let structural = (root_mod, 0);
        let exact = (root_mod, bit_a.0);
        let own = krate_key.prefix();
        let structural_only = collect_mod_blooms(&names, own, &[structural], None, &sc);
        assert_eq!(structural_only.as_slice(), &[(mod_names_id, blaze_engine::ModBloom(0))]);
        for raw in [[structural, exact], [exact, structural]] {
            let merged = collect_mod_blooms(&names, own, &raw, None, &sc);
            assert_eq!(merged.as_slice(), body1_blooms.as_slice());
        }

        // Reset between bodies prevents Body 1 bits from leaking into Body 2.
        recorder.clear_mod_blooms();
        assert!(recorder.mod_blooms().is_empty());

        // Body 2 from a foreign crate reads `f` in `Values` -> emits exact 1x `ModExports`.
        let foreign_prefix = [0xFF; 8];
        recorder.binding(root_mod, Namespace::Values, "f");
        let body2_blooms = {
            let raw = recorder.mod_blooms();
            collect_mod_blooms(&names, foreign_prefix, &raw, None, &sc)
        };
        let bit_f = blaze_engine::ModBloom(name_bloom_bits(Namespace::Values, "f"));
        assert_eq!(body2_blooms.len(), 1);
        assert!(body2_blooms.contains(&(mod_exports_id, bit_f)));

        // `union_reader_blooms` is order-independent and preserves `ModBloom::ALL`.
        let r1 = Name::new(Kind::BodyCheck, ContentId([1; 32]));
        let r2 = Name::new(Kind::BodyCheck, ContentId([2; 32]));
        let mut fwd = std::vec::Vec::new_in(alloc);
        fwd.push((mod_names_id, r1, bit_a));
        fwd.push((mod_names_id, r2, bit_f));
        fwd.push((mod_names_id, r1, bit_f));
        fwd.push((mod_exports_id, r2, blaze_engine::ModBloom::ALL));
        fwd.push((mod_exports_id, r2, bit_a));

        let mut rev = std::vec::Vec::new_in(alloc);
        rev.extend(fwd.iter().rev().copied());

        crate::engine_scope_reads::union_reader_blooms(&mut fwd);
        crate::engine_scope_reads::union_reader_blooms(&mut rev);
        assert_eq!(fwd.as_slice(), rev.as_slice(), "union_reader_blooms must be order-independent");
        assert_eq!(fwd.len(), 3);
        let at_r1 = fwd.iter().find(|&&(c, r, _)| c == mod_names_id && r == r1).unwrap_or_else(|| panic!("r1 edge"));
        assert_eq!(at_r1.2, blaze_engine::ModBloom(bit_a.0 | bit_f.0));
        let at_r2_exp = fwd.iter().find(|&&(c, r, _)| c == mod_exports_id && r == r2).unwrap_or_else(|| panic!("r2 exports edge"));
        assert_eq!(at_r2_exp.2, blaze_engine::ModBloom::ALL);
    }

    #[test]
    fn air_body_batch_put_and_facts_round_trip() {
        use crate::engine_body_facts::{Class as FactsClass, read as read_facts, write_with_body_ir};
        use crate::engine_body_record::{body_ir_key, open_body_ir, test_air_body};
        use crate::store::{CommandStore, Facts, Home, Store};
        use bstd::io::{Io, Limits, SimWorld};

        let io = Io::simulated(SimWorld::new(91, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("root context: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("stderr: {e:?}"));
        let home = Home::of(&cx, &io.need_fs().unwrap_or_else(|e| panic!("files: {e:?}")), Some(crate::store::HomeRoot::UserHome("/h"))).unwrap_or_else(|e| panic!("test home: {e:?}"));
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), Facts { boot: Some(1), nonce: 91 }, alloc).unwrap_or_else(|e| panic!("store: {e:?}"));
        let mut store = CommandStore::new(&cx, &lent, false, 0, None, io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}")), &err, alloc).unwrap_or_else(|e| panic!("command store: {e:?}"));

        let bytes = test_air_body(42, alloc);
        let body_name = Name::new(Kind::BodyCheck, ContentId([0x42; 32]));
        let owner_key = Key(ContentId([0x43; 32]));
        let cas_key = body_ir_key(bytes.as_slice());
        let drive_key = Key(cas_key.0);
        let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
        let crc = blaze_cas::plain::record_crc(&cas_key.0, tag, bytes.as_slice());
        store.put_local_batch_with_crc(&cx, &[(drive_key, tag, bytes.as_slice(), crc)]).unwrap_or_else(|e| panic!("put AIR batch: {e:?}"));
        store.index_beside(&cx, owner_key, &[drive_key]).unwrap_or_else(|e| panic!("index AIR beside body: {e:?}"));
        let held = store.get(&cx, drive_key).unwrap_or_else(|e| panic!("read AIR key: {e:?}")).unwrap_or_else(|| panic!("stored AIR"));
        let opened = open_body_ir(body_name, cas_key, held.bytes).unwrap_or_else(|e| panic!("open AIR: {e:?}"));
        assert!(matches!(opened.consts().next().unwrap_or_else(|| panic!("constant")).kind, blaze_typeck::typed_body::ConstKind::Scalar { bits: 42 }));

        let mut facts_with = Vec::new_in(alloc);
        write_with_body_ir(FactsClass::Clean, &[], None, Some(cas_key), None, &mut facts_with).unwrap_or_else(|e| panic!("write Form 5: {e:?}"));
        let decoded_with = read_facts(facts_with.as_slice()).unwrap_or_else(|e| panic!("read Form 5: {e:?}"));
        assert_eq!(decoded_with.class, FactsClass::Clean);
        assert_eq!(decoded_with.typed, None);
        assert_eq!(decoded_with.body_ir, Some(cas_key));

        // Facts can also describe a checked body with no persisted AIR.
        let mut facts_none = Vec::new_in(alloc);
        write_with_body_ir(FactsClass::Clean, &[], None, None, None, &mut facts_none).unwrap_or_else(|e| panic!("write Form 5 None: {e:?}"));
        let decoded_none = read_facts(facts_none.as_slice()).unwrap_or_else(|e| panic!("read Form 5 None: {e:?}"));
        assert_eq!(decoded_none.class, FactsClass::Clean);
        assert_eq!(decoded_none.body_ir, None);
    }

    #[test]
    fn record_body_scopes_resolves_file_body_with_local_macro_rules() {
        use blaze_ladder::front2::locals::{BodyScopes, NoBodyScope};
        use blaze_scope::graph::Sysroot;
        use blaze_scope::held_bodies_record::write as write_held_bodies;
        use blaze_scope::names_record::{NamesRecord, Verified as VerifiedNames, encode as encode_names};
        use blaze_scope::resolve::{BodyDeps, CrateInput, RecordHost, SourceTexts, aligned, resolve_crates};
        use blaze_surface::Namespace;
        use crate::engine_names::BodiesPar;

        struct MemTexts(&'static str);
        impl<'a> SourceTexts<'a> for MemTexts {
            fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Nameres).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let erased = blaze_own::Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let krate_key = blaze_id::CrateItemKey(ContentId::of("rbs-test-crate", b"demo"));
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
        let texts = MemTexts(
            "#![no_core]\npub fn outer() {
                macro_rules! round { () => { struct Local; } }
                macro_rules! step { () => { round!(); } }
                step!();
                let _ = Local;
            }\n",
        );
        let names = resolve_crates(&[input], Sysroot::default(), &texts, &BodiesPar, bump).unwrap_or_else(|e| panic!("resolve_crates: {e:?}"));
        let c = names.krate(0);
        assert!(!c.bodies.is_empty());

        let hb_bytes = write_held_bodies(c, alloc).unwrap_or_else(|e| panic!("write BZHB v2: {e:?}"));
        let parts = crate::engine_body_plan::CrateD189Parts {
            held_bodies: Key(ContentId::of("rbs-hb", &hb_bytes)),
            held_count: u32::try_from(c.bodies.len()).unwrap_or_else(|e| panic!("fits u32: {e:?}")),
            tree_record: Key(ContentId::of("rbs-tree", c.tree_record)),
            effect_items: None,
        };
        let opened = crate::engine_body_plan::OpenedHeldBodies::open_bytes(parts, &hb_bytes, c.tree_record, bump)
            .unwrap_or_else(|e| panic!("open_bytes: {e:?}"));

        let names_bytes = encode_names(blaze_own::Arena::of(bump), c).unwrap_or_else(|e| panic!("encode NamesRecord: {e:?}"));
        let names_rec = NamesRecord::open(VerifiedNames::check(aligned(&names_bytes, bump)).unwrap_or_else(|e| panic!("check NamesRecord: {e:?}")));
        let files_slice: &[_] = &*bump.alloc_slice_copy(c.files.as_slice());
        let items_bytes = blaze_scope::items_record::encode(c, alloc).unwrap_or_else(|e| panic!("encode ItemsRecord: {e:?}"));
        let items_rec = blaze_scope::items_record::ItemsRecord::open_with_files(
            aligned(&items_bytes, bump),
            alloc,
            move |index, _, _, _, _| {
                let Some(&file) = usize::try_from(index).ok().and_then(|i| files_slice.get(i)) else {
                    return Ok(None);
                };
                blaze_scope::items_record::CurrentFile::from_outline(index, file.text, &file.outline, bump).map(Some)
            },
        )
        .unwrap_or_else(|e| panic!("open ItemsRecord: {e:?}"));
        let host = bump.alloc_val(
            RecordHost::new(names_rec, items_rec, opened.tree_bytes(), c, files_slice, bump)
                .unwrap_or_else(|e| panic!("RecordHost::new: {e:?}")),
        );
        let deps = bump.alloc_val(BodyDeps::of_names(&names, 0, alloc));
        let texts_ref = bump.alloc_val(texts);
        let stretch = StretchBump::from_stretch(bump);
        let prepares = PreparedStretch::new(stretch).as_prepares();

        let scopes = RecordBodyScopes::new(
            opened,
            host,
            deps,
            input.into(),
            0,
            texts_ref,
            prepares,
            stretch,
        );

        let held_key = c.bodies[0].src.key;
        assert!(matches!(
            scopes.held.held_body(held_key).unwrap_or_else(|| panic!("held body row")).source,
            blaze_scope::held_bodies_record::HeldBodySource::File(_)
        ));
        let view1 = scopes.of(held_key).unwrap_or_else(|e| panic!("BodyScopes::of held body: {e:?}"));
        assert!(view1.binding_at(0, Namespace::Types, "Local").flatten().is_some(), "block 0 must bind Local");
        let retained = frame.used();
        let view2 = scopes.of(held_key).unwrap_or_else(|e| panic!("memoized BodyScopes::of: {e:?}"));
        assert!(core::ptr::eq(view1, view2), "second call must return memoized BodyScopeView");
        assert_eq!(frame.used(), retained, "memo hits retain no additional scope data");
        assert_eq!(scopes.refusals(), 0);

        let absent = ItemKey(ContentId([0xDD; 32]));
        assert_eq!(scopes.of(absent).err(), Some(NoBodyScope::NotHeld));
    }

    struct StubLoad;

    impl<'n> blaze_ladder::front2::source::Load<'n> for StubLoad {
        fn names(&self, _krate: usize) -> Option<&'n [u8]> {
            None
        }

        fn items(&self, _krate: usize) -> Option<&'n [u8]> {
            None
        }

        fn file(&self, _krate: usize, _path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> {
            None
        }

        fn expansion(&self, _krate: usize, _call: ItemKey) -> Option<blaze_ladder::front2::source::LoadedExpansion<'n>> {
            None
        }
    }

    fn item_in_crate(crate_key: blaze_id::CrateItemKey, seq: u32) -> ItemKey {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&crate_key.prefix());
        bytes[8..12].copy_from_slice(&seq.to_le_bytes());
        bytes[31] = u8::try_from(seq & 0xff).unwrap_or(0);
        ItemKey(ContentId(bytes))
    }

    fn head_in_crate(crate_key: blaze_id::CrateItemKey, seq: u32) -> [u8; 16] {
        let mut bytes = [0u8; 16];
        bytes[..8].copy_from_slice(&crate_key.prefix());
        bytes[8..12].copy_from_slice(&seq.to_le_bytes());
        bytes
    }

    fn krate16(crate_key: blaze_id::CrateItemKey) -> [u8; 16] {
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(&crate_key.0.0[..16]);
        bytes
    }

    fn bucket16(seq: u32) -> [u8; 16] {
        let mut bytes = [0u8; 16];
        bytes[..4].copy_from_slice(&seq.to_le_bytes());
        bytes[15] = 0x5a;
        bytes
    }

    fn record_with_keyer(
        keyer: &BodyReadKeyer<'_, '_, '_, '_, '_, '_, '_>,
        tables: Tables<'_, '_>,
        recorder: &Recorder<'_>,
        read: TableRead,
    ) -> Result<Option<PlacedCell>, TaskError> {
        use blaze_ladder::front2::tables::recorder::ReadSink;
        let placed = keyer.key(tables, read)?;
        match placed {
            Some(cell) => recorder.read_cell(read, cell),
            None => recorder.read(read),
        }
        Ok(placed)
    }

    /// 10,000 fine-grained reads (`Impls`, `Head`, `Binding`, `Item`, `Members`, `Beginning`,
    /// `Root`) targeting an immutable frozen crate collapse via O(1) bitset short-circuiting to
    /// exactly 1 `Graph(crate_cell)` read with 0 `ReadIds` allocations/hashes.
    #[test]
    fn frozen_crate_ten_thousand_reads_collapse_to_one_graph_cell() {
        use blaze_scope::cell_key::CellKey;
        use blaze_scope::names_cells::NameCell;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let frozen_key = blaze_id::CrateItemKey(ContentId([0x11; 32]));
        let member_key = blaze_id::CrateItemKey(ContentId([0x22; 32]));
        let keys = [member_key, frozen_key];
        let names = ["app", "core"];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "test frame reservation");
        let Ok(frame) = frame_res else { return };
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let frozen_cell = crate::engine_units::crate_cell_id(&frozen_key);
        let grains = ReadGrains::for_test_frozen(&[(frozen_key, frozen_cell, true)], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);
        assert_eq!(frozen_scope.len_u32(), 1);

        let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), alloc);
        let mut ids = ReadIds::new(tables, alloc);
        let recorder = Recorder::new(RecorderOpts { alloc });
        let frozen_k16 = krate16(frozen_key);
        let frozen_prefix = frozen_key.prefix();
        let expected_placed = placed_cell_of(frozen_cell);

        {
            let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids);
            assert!(!keyer.keeps_item_keys(), "frozen scope must intercept Head/source reads too");

            // 1 Root read (first touch: sets bit 0, frozen_collapsed stays 0).
            let r0 = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Root { krate: frozen_prefix }));
            assert_eq!(r0.ok(), Some(Some(expected_placed)));
            assert_eq!(frozen_seen.count_ones(), 1);
            assert_eq!(keyer.frozen_collapsed(), 0);

            // 4,000 Impls bucket reads.
            for seq in 0..4_000u32 {
                let res = record_with_keyer(&keyer, tables, &recorder, TableRead::Impls { krate: frozen_k16, bucket: bucket16(seq) });
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }
            // 2,500 Head reads.
            for seq in 0..2_500u32 {
                let res = record_with_keyer(&keyer, tables, &recorder, TableRead::Head { item: head_in_crate(frozen_key, seq), part: 0 });
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }
            // 1,500 Binding reads.
            for seq in 0..1_500u32 {
                let mut name_bytes = [0u8; 16];
                name_bytes[..4].copy_from_slice(&seq.to_le_bytes());
                let res = record_with_keyer(
                    &keyer,
                    tables,
                    &recorder,
                    TableRead::Names(NameCell::Binding { module: item_in_crate(frozen_key, 1), name: CellKey(name_bytes) }),
                );
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }
            // 1,000 Item reads.
            for seq in 0..1_000u32 {
                let res = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Item { key: item_in_crate(frozen_key, seq) }));
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }
            // 500 Members reads.
            for seq in 0..500u32 {
                let res = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Members { owner: item_in_crate(frozen_key, seq) }));
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }
            // 499 Beginning reads.
            for seq in 0..499u32 {
                let res = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Beginning { first: head_in_crate(frozen_key, seq) }));
                assert_eq!(res.ok(), Some(Some(expected_placed)));
            }

            assert_eq!(keyer.frozen_collapsed(), 9_999, "reads 2..10,000 must hit O(1) bitset");
        }

        // Zero IDs allocated or hashed in ReadIds across all 10,000 frozen reads.
        assert_eq!(ids.counts(), (0, 0), "frozen-crate reads must not pollute ReadIds");

        let finished = recorder.finish_tallied();
        assert!(finished.is_ok(), "recorder within bound");
        let Ok((kept, tally)) = finished else { return };
        assert_eq!(tally.offered, 10_000);
        assert_eq!(kept.len(), 1, "10,000 fine-grained frozen reads must collapse to exactly 1 kept read");

        // Even placing the single surviving read resolves directly to `Graph(crate_cell)` with 0 ReadIds work.
        let placed = EvalReadError::place(kept[0], &mut ids, records, &[], &frozen_scope, false, None);
        assert_eq!(placed.ok(), Some(Some(frozen_cell)));
        assert_eq!(ids.counts(), (0, 0));
    }

    /// Reads targeting a workspace member crate keep full fine-grained per-item / per-impl /
    /// per-head recording (zero over-coarsening), while `fine_buckets` and `!tables_frozen` keep
    /// their exact soundness semantics.
    #[test]
    fn member_crate_reads_keep_full_fine_grained_recording() {
        use blaze_scope::cell_key::CellKey;
        use blaze_scope::names_cells::NameCell;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let member_key = blaze_id::CrateItemKey(ContentId([0x22; 32]));
        let frozen_key = blaze_id::CrateItemKey(ContentId([0x11; 32]));
        let no_tables_key = blaze_id::CrateItemKey(ContentId([0x33; 32]));
        let keys = [member_key, frozen_key, no_tables_key];
        let names = ["app", "core", "failed_tables"];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "test frame reservation");
        let Ok(frame) = frame_res else { return };
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let frozen_cell = crate::engine_units::crate_cell_id(&frozen_key);
        let no_tables_cell = crate::engine_units::crate_cell_id(&no_tables_key);
        let grains = ReadGrains::for_test_frozen(
            &[(frozen_key, frozen_cell, true), (no_tables_key, no_tables_cell, false)],
            graph,
            heap.shared(),
        );
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);
        let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), alloc);
        let mut ids = ReadIds::new(tables, alloc);
        let recorder = Recorder::new(RecorderOpts { alloc });
        let member_k16 = krate16(member_key);

        let expected_member_reads = 20u32 + 15u32 + 10u32 + 10u32 + 1u32;
        {
            let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids);
            // 20 distinct Impls buckets in workspace member `app`.
            for seq in 0..20u32 {
                let placed = record_with_keyer(&keyer, tables, &recorder, TableRead::Impls { krate: member_k16, bucket: bucket16(seq) });
                assert!(matches!(placed, Ok(Some(cell)) if cell.kind == Kind::ImplBucket.wire_byte()));
            }
            // 15 distinct Head reads in workspace member `app`: must return `Ok(None)` so raw item
            // keys stay intact for `Owners::place`.
            for seq in 0..15u32 {
                let placed = record_with_keyer(&keyer, tables, &recorder, TableRead::Head { item: head_in_crate(member_key, seq), part: 0 });
                assert_eq!(placed.ok(), Some(None), "member Head read must keep raw key");
            }
            // 10 distinct Binding reads in workspace member `app`.
            for seq in 0..10u32 {
                let mut name_bytes = [0u8; 16];
                name_bytes[..4].copy_from_slice(&seq.to_le_bytes());
                let placed = record_with_keyer(
                    &keyer,
                    tables,
                    &recorder,
                    TableRead::Names(NameCell::Binding { module: item_in_crate(member_key, 1), name: CellKey(name_bytes) }),
                );
                assert!(matches!(placed, Ok(Some(cell)) if cell.kind == Kind::CrateScope.wire_byte()));
            }
            // 10 distinct Item reads in workspace member `app`.
            for seq in 0..10u32 {
                let placed = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Item { key: item_in_crate(member_key, seq) }));
                assert!(matches!(placed, Ok(Some(cell)) if cell.kind == Kind::CrateScope.wire_byte()));
            }
            // 1 Root read in workspace member `app`.
            let placed = record_with_keyer(&keyer, tables, &recorder, TableRead::Names(NameCell::Root { krate: member_key.prefix() }));
            assert!(matches!(placed, Ok(Some(cell)) if cell.kind == Kind::CrateScope.wire_byte()));

            assert_eq!(frozen_seen.count_ones(), 0, "member reads must never touch frozen_seen");
            assert_eq!(keyer.frozen_collapsed(), 0, "member reads must never collapse");

            // A frozen crate whose `ImplBucket` failed (`tables_frozen == false`) must NOT collapse
            // `Impls` to `Graph(crate_cell)`: it widens to `ImplBucket::WHOLE` instead.
            let nt_impl = keyer.key(tables, TableRead::Impls { krate: krate16(no_tables_key), bucket: bucket16(7) });
            assert_eq!(
                nt_impl.ok(),
                Some(Some(placed_cell_of(CellId {
                    of: blaze_ladder::front2::buckets::impl_tables_name(no_tables_key),
                    cell: WHOLE,
                }))),
            );
        }

        let finished = recorder.finish();
        assert!(finished.is_ok(), "recorder within bound");
        let Ok(kept) = finished else { return };
        assert_eq!(
            kept.len(),
            usize::try_from(expected_member_reads).unwrap_or(0),
            "every fine-grained member read must be retained individually",
        );

        // With `fine_buckets = true` (`PLANT_FINE_BUCKETS`), frozen `Impls` must stay per-bucket.
        let fine_seen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), alloc);
        let fine_keyer = BodyReadKeyer::new(&grains, &frozen_scope, &fine_seen, true, &mut ids);
        let b1 = bucket16(1);
        let b2 = bucket16(2);
        let p1 = fine_keyer.key(tables, TableRead::Impls { krate: krate16(frozen_key), bucket: b1 });
        let p2 = fine_keyer.key(tables, TableRead::Impls { krate: krate16(frozen_key), bucket: b2 });
        assert_ne!(p1.ok(), p2.ok(), "fine_buckets plant must preserve per-bucket impl cells");
        assert_eq!(fine_seen.count_ones(), 0);
    }

    /// Changing a frozen crate's `Graph(crate_cell)` digest (toolchain or lockfile update)
    /// cleanly invalidates bodies that read that frozen crate while leaving bodies reading only
    /// other frozen crates standing.
    #[test]
    fn frozen_crate_graph_cell_digest_change_invalidates_body_reads() {
        use blaze_scope::names_cells::NameCell;

        struct StubDigests {
            entries: [(CellId, ContentId); 2],
        }

        impl CellDigests for StubDigests {
            fn cell(&self, id: &CellId) -> ContentId {
                for &(cell, digest) in &self.entries {
                    if cell == *id {
                        return digest;
                    }
                }
                ABSENT
            }

            fn row_failed(&self, _name: Name) -> Option<bool> {
                Some(false)
            }

            fn hit(&self, _name: Name, _key: Key) -> Option<blaze_engine::RowFacts> {
                None
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let member_key = blaze_id::CrateItemKey(ContentId([0x22; 32]));
        let dep_a = blaze_id::CrateItemKey(ContentId([0x41; 32]));
        let dep_b = blaze_id::CrateItemKey(ContentId([0x42; 32]));
        let keys = [member_key, dep_a, dep_b];
        let names = ["app", "dep_a", "dep_b"];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "test frame reservation");
        let Ok(frame) = frame_res else { return };
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let cell_a = crate::engine_units::crate_cell_id(&dep_a);
        let cell_b = crate::engine_units::crate_cell_id(&dep_b);
        let grains = ReadGrains::for_test_frozen(&[(dep_a, cell_a, true), (dep_b, cell_b, true)], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);
        let mut ids = ReadIds::new(tables, alloc);

        let record_body_against = |dep: blaze_id::CrateItemKey, expected_cell: CellId, ids: &mut ReadIds<'_, '_, '_>| -> Option<CellId> {
            let seen = crate::engine_scope_reads::FrozenCrateBitset::new(frozen_scope.len_u32(), alloc);
            let rec = Recorder::new(RecorderOpts { alloc });
            let expected_placed = placed_cell_of(expected_cell);
            {
                let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &seen, false, ids);
                assert_eq!(record_with_keyer(&keyer, tables, &rec, TableRead::Head { item: head_in_crate(dep, 1), part: 0 }).ok(), Some(Some(expected_placed)));
                assert_eq!(record_with_keyer(&keyer, tables, &rec, TableRead::Impls { krate: krate16(dep), bucket: bucket16(9) }).ok(), Some(Some(expected_placed)));
                assert_eq!(record_with_keyer(&keyer, tables, &rec, TableRead::Names(NameCell::Item { key: item_in_crate(dep, 3) })).ok(), Some(Some(expected_placed)));
                assert_eq!(seen.count_ones(), 1);
                assert_eq!(keyer.frozen_collapsed(), 2);
            }
            let finished = rec.finish();
            assert!(finished.is_ok(), "recorder within bound");
            let Ok(kept) = finished else { return None };
            assert_eq!(kept.len(), 1);
            EvalReadError::place(kept[0], ids, records, &[], &frozen_scope, false, None).ok().flatten()
        };

        let body1_opt = record_body_against(dep_a, cell_a, &mut ids);
        let body2_opt = record_body_against(dep_b, cell_b, &mut ids);
        assert_eq!(body1_opt, Some(cell_a));
        assert_eq!(body2_opt, Some(cell_b));
        let (Some(body1_cell), Some(body2_cell)) = (body1_opt, body2_opt) else { return };

        let digest_a_v1 = ContentId::of("dep_a graph cell", b"1.0.0");
        let digest_a_v2 = ContentId::of("dep_a graph cell", b"1.0.1");
        let digest_b_v1 = ContentId::of("dep_b graph cell", b"2.0.0");

        let v1 = StubDigests { entries: [(cell_a, digest_a_v1), (cell_b, digest_b_v1)] };
        let body1_row = (body1_cell, v1.cell(&body1_cell));
        let body2_row = (body2_cell, v1.cell(&body2_cell));

        // Lockfile/toolchain update bumps `dep_a` only (`digest_a_v1` -> `digest_a_v2`).
        let v2 = StubDigests { entries: [(cell_a, digest_a_v2), (cell_b, digest_b_v1)] };
        assert_ne!(v2.cell(&body1_row.0), body1_row.1, "body reading dep_a must invalidate cleanly");
        assert_eq!(v2.cell(&body2_row.0), body2_row.1, "body reading only unchanged dep_b stays valid");
    }

    /// `collect_mod_blooms` skips modules in immutable frozen crates (which define no `InterfaceCell`
    /// bloom tables) while preserving exact `ModNames`/`ModExports` blooms for workspace members.
    #[test]
    fn collect_mod_blooms_skips_frozen_crates_and_keeps_members() {
        use blaze_scope::names_cells::{InterfaceCell, name_bloom_bits};
        use blaze_surface::Namespace;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let member_key = blaze_id::CrateItemKey(ContentId([0x22; 32]));
        let frozen_key = blaze_id::CrateItemKey(ContentId([0x11; 32]));
        let keys = [member_key, frozen_key];
        let names = ["app", "core"];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "test frame reservation");
        let Ok(frame) = frame_res else { return };
        let sc_res = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other);
        assert!(sc_res.is_ok(), "scratch frame reservation");
        let Ok(sc) = sc_res else { return };
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let frozen_cell = crate::engine_units::crate_cell_id(&frozen_key);
        let grains = ReadGrains::for_test_frozen(&[(frozen_key, frozen_cell, true)], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);

        let member_mod = item_in_crate(member_key, 1);
        let frozen_mod = item_in_crate(frozen_key, 1);
        let mask_m = name_bloom_bits(Namespace::Types, "MyStruct");
        let mask_f = name_bloom_bits(Namespace::Types, "Option");
        let raw = [(frozen_mod, mask_f), (member_mod, mask_m)];

        let collected = collect_mod_blooms(records, member_key.prefix(), &raw, Some(&frozen_scope), &sc);
        let member_scope = blaze_drive::key::crate_scope_name(&member_key);
        let want_names = CellId { of: member_scope, cell: Cell(InterfaceCell::ModNames { module: member_mod }.key()) };
        assert_eq!(collected.len(), 1, "only own workspace member ModNames bloom should be emitted");
        assert!(collected.contains(&(want_names, blaze_engine::ModBloom(mask_m))));
    }

    /// Recording 10,000 `TableRead::Impls` reads across 50 non-frozen workspace member crates
    /// (200 distinct traits/buckets per crate) collapses via `ImplBucketWidener` at recording time
    /// and in widening to exactly 50 `ImplBucket::WHOLE` cells (`200x` reduction) with strictly
    /// bounded scratch memory, while preserving fine-grained cells below threshold and under
    /// `fine_buckets = true` (`PLANT_FINE_BUCKETS`).
    #[test]
    fn non_frozen_workspace_ten_thousand_impl_reads_collapse_and_bound_scratch() {
        const CRATES: usize = 50;
        const BUCKETS_PER_CRATE: u32 = 200;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let keys: [blaze_id::CrateItemKey; CRATES] = core::array::from_fn(|i| {
            blaze_id::CrateItemKey(ContentId::of("non_frozen_workspace_10k_crate", &u32::try_from(i).unwrap_or_else(|e| panic!("test index fits u32: {e:?}")).to_le_bytes()))
        });
        let names = ["member"; CRATES];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "records frame reservation");
        let Ok(frame) = frame_res else { return };
        let scratch_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(scratch_res.is_ok(), "scratch frame reservation");
        let Ok(scratch) = scratch_res else { return };
        let erased = blaze_own::Erased::new(&scratch);
        let w = erased.handle();

        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let grains = ReadGrains::for_test_frozen(&[], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);
        assert!(frozen_scope.is_empty(), "all 50 workspace crates are non-frozen");
        let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(0, w);
        let own_tables = blaze_ladder::front2::buckets::impl_tables_name(keys[0]);
        let widener = core::cell::RefCell::new(ImplBucketWidener::new(Some(own_tables), w));
        let mut ids = ReadIds::new(tables, alloc);
        let recorder = Recorder::new(RecorderOpts { alloc: w });

        {
            let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids)
                .with_impl_widener(&widener);

            // Bulk-cache widen probe advertises exact active limits when `!fine_buckets`.
            let probe = keyer.bulk_key(tables, TableRead::Impls { krate: [0; 16], bucket: ImplShelf::WIDEN_PROBE });
            assert_eq!(
                probe.ok().flatten().and_then(ImplShelf::decode_widen_limits),
                Some((Kind::ImplBucket.wire_byte(), FOREIGN_IMPL_WIDEN_THRESHOLD, OWN_IMPL_WIDEN_THRESHOLD)),
            );

            // 200 distinct impl buckets x 50 non-frozen workspace crates = 10,000 offers.
            for seq in 0..BUCKETS_PER_CRATE {
                let b = bucket16(seq);
                for key in keys.iter() {
                    let placed = record_with_keyer(&keyer, tables, &recorder, TableRead::Impls { krate: krate16(*key), bucket: b });
                    assert!(matches!(placed, Ok(Some(cell)) if cell.kind == Kind::ImplBucket.wire_byte()));
                }
            }
        }

        let finished = recorder.finish_tallied();
        assert!(finished.is_ok(), "recorder within bound");
        let Ok((kept, tally)) = finished else { return };
        assert_eq!(tally.offered, u64::try_from(CRATES).unwrap_or(0) * u64::from(BUCKETS_PER_CRATE));
        let max_recorder_kept = (CRATES - 1) * (bstd::int::idx(FOREIGN_IMPL_WIDEN_THRESHOLD) + 1) + (bstd::int::idx(OWN_IMPL_WIDEN_THRESHOLD) + 1);
        assert!(
            kept.len() <= max_recorder_kept,
            "recording-time widening must bound Recorder::reads to <= {max_recorder_kept}, got {}",
            kept.len(),
        );

        // Place and widen kept reads (mirroring `run_stretch_with` + `widen`).
        let mut final_widener = ImplBucketWidener::new(Some(own_tables), w);
        for &key in kept.iter() {
            let placed = EvalReadError::place(key, &mut ids, records, &[], &frozen_scope, false, None);
            assert!(matches!(placed, Ok(Some(_))));
            if let Ok(Some(mut id)) = placed {
                if widener.borrow().is_widened(id.of) {
                    id.cell = WHOLE;
                }
                let _ = final_widener.observe(id.of, id.cell.0);
            }
        }
        let mut wide = DistinctIds::new_in(w);
        let mut mem = BodyMem::default();
        final_widener.emit_into(&mut wide, &mut mem);

        // 10,000 non-frozen impl reads collapse to 50 WHOLE cells (200x reduction).
        assert_eq!(wide.len(), CRATES, "10,000 impl reads across {CRATES} crates must collapse to {CRATES} WHOLE cells");
        for key in keys.iter() {
            let expected = CellId { of: blaze_ladder::front2::buckets::impl_tables_name(*key), cell: WHOLE };
            assert!(wide.contains(&expected), "missing WHOLE ImplBucket cell for crate {key:?}");
        }
        assert!(
            scratch.used() < 256 * 1024,
            "scratch memory must stay bounded (< 256 KiB) for 10,000 impl reads, used {} bytes",
            scratch.used(),
        );

        // Below-threshold precision: <= FOREIGN_IMPL_WIDEN_THRESHOLD on a foreign crate and
        // <= OWN_IMPL_WIDEN_THRESHOLD on own crate stay fine-grained (never widened to WHOLE).
        let fine_widener = core::cell::RefCell::new(ImplBucketWidener::new(Some(own_tables), w));
        let fine_rec = Recorder::new(RecorderOpts { alloc: w });
        {
            let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids)
                .with_impl_widener(&fine_widener);
            for seq in 0..FOREIGN_IMPL_WIDEN_THRESHOLD {
                let res = record_with_keyer(&keyer, tables, &fine_rec, TableRead::Impls { krate: krate16(keys[1]), bucket: bucket16(seq) });
                assert!(matches!(res, Ok(Some(cell)) if cell.cell != WHOLE.0));
            }
            for seq in 0..20u32 {
                let res = record_with_keyer(&keyer, tables, &fine_rec, TableRead::Impls { krate: krate16(keys[0]), bucket: bucket16(seq) });
                assert!(matches!(res, Ok(Some(cell)) if cell.cell != WHOLE.0));
            }
        }
        assert!(!fine_widener.borrow().is_widened(own_tables));
        assert!(!fine_widener.borrow().is_widened(blaze_ladder::front2::buckets::impl_tables_name(keys[1])));

        // `fine_buckets = true` (`PLANT_FINE_BUCKETS`) disables bulk widening probe and adaptive collapse.
        let plant_keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, true, &mut ids)
            .with_impl_widener(&fine_widener);
        let plant_probe = plant_keyer.bulk_key(tables, TableRead::Impls { krate: [0; 16], bucket: ImplShelf::WIDEN_PROBE });
        assert_eq!(plant_probe.ok(), Some(None), "fine_buckets plant must disable bulk widen probe");
    }

    /// Rule 21 soundness + Rule 23 planted-bug control:
    /// After collapsing 1,600 `TableRead::Impls` reads across 16 non-frozen workspace crates,
    /// adding or modifying an impl in ANY crate (even for a bucket #99 dropped during recording)
    /// moves that crate's `ImplBucket::WHOLE` digest and invalidates the body's row, while an
    /// unrelated body stays valid.
    ///
    /// PLANTED CONTROL: skipping the `WHOLE` canonicalization after recording-time collapsing
    /// leaves only the first `K+1` fine buckets (`b_0..b_2`) in the row, missing an impl added to
    /// bucket `#99` — proving canonicalization to `WHOLE` is load-bearing.
    #[test]
    fn non_frozen_impl_widening_invalidates_on_any_crate_impl_change_with_planted_control() {
        const CRATES: usize = 16;
        const BUCKETS_PER_CRATE: u32 = 100;

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let keys: [blaze_id::CrateItemKey; CRATES] = core::array::from_fn(|i| {
            blaze_id::CrateItemKey(ContentId::of("non_frozen_soundness_crate", &u32::try_from(i).unwrap_or_else(|e| panic!("test index fits u32: {e:?}")).to_le_bytes()))
        });
        let table_names: [Name; CRATES] = core::array::from_fn(|i| blaze_ladder::front2::buckets::impl_tables_name(keys[i]));
        let names = ["member"; CRATES];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "records frame reservation");
        let Ok(frame) = frame_res else { return };

        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });

        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let grains = ReadGrains::for_test_frozen(&[], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);
        let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(0, alloc);
        let widener = core::cell::RefCell::new(ImplBucketWidener::new(Some(table_names[0]), alloc));
        let mut ids = ReadIds::new(tables, alloc);
        let recorder = Recorder::new(RecorderOpts { alloc });

        {
            let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids)
                .with_impl_widener(&widener);
            for c in 0..CRATES {
                for seq in 0..BUCKETS_PER_CRATE {
                    let res = record_with_keyer(
                        &keyer,
                        tables,
                        &recorder,
                        TableRead::Impls { krate: krate16(keys[c]), bucket: bucket16(seq) },
                    );
                    assert!(res.is_ok());
                }
            }
        }
        let finished = recorder.finish();
        assert!(finished.is_ok(), "recorder within bound");
        let Ok(kept) = finished else { return };

        // Build both: (a) real canonicalized row (widened to `WHOLE`), and (b) planted-bug row
        // that omits `WHOLE` canonicalization after recording-time collapsing.
        let mut final_widener = ImplBucketWidener::new(Some(table_names[0]), alloc);
        let mut planted_row_ids: Scratch<'_, CellId> = with alloc = alloc { Scratch::new() };
        for &key in kept.iter() {
            let placed = EvalReadError::place(key, &mut ids, records, &[], &frozen_scope, false, None);
            assert!(matches!(placed, Ok(Some(_))));
            if let Ok(Some(mut id)) = placed {
                with alloc = alloc { planted_row_ids.push(id); }
                if widener.borrow().is_widened(id.of) {
                    id.cell = WHOLE;
                }
                let _ = final_widener.observe(id.of, id.cell.0);
            }
        }
        let mut wide = DistinctIds::new_in(alloc);
        let mut mem = BodyMem::default();
        final_widener.emit_into(&mut wide, &mut mem);
        assert_eq!(wide.len(), CRATES);

        // Digest model: each crate `c` starts with empty tables (every bucket cell = `ABSENT`,
        // `WHOLE` = `v1(c)`). Adding an impl in crate `edited` for bucket `#99` moves BOTH
        // `bucket(#99)` (`ABSENT` -> `TRAIT_HELD`) AND `WHOLE` (`v1(edited)` -> `v2(edited)`).
        let digest_of = |id: &CellId, edited: Option<usize>| -> ContentId {
            let Some(c) = table_names.iter().position(|&of| of == id.of) else {
                return ABSENT;
            };
            if id.cell == WHOLE {
                let tag = if edited == Some(c) { b"v2" } else { b"v1" };
                let mut input = [0u8; 6];
                input[..4].copy_from_slice(&u32::try_from(c).unwrap_or_else(|e| panic!("test index fits u32: {e:?}")).to_le_bytes());
                input[4..6].copy_from_slice(tag);
                ContentId::of("test impl tables whole", &input)
            } else if edited == Some(c) && id.cell == Cell(bucket16(BUCKETS_PER_CRATE - 1)) {
                blaze_ladder::front2::buckets::TRAIT_HELD
            } else {
                ABSENT
            }
        };

        let mut real_row: Scratch<'_, (CellId, ContentId)> = with alloc = alloc { Scratch::with_capacity(wide.len()) };
        for &id in wide.iter() {
            with alloc = alloc { real_row.push((id, digest_of(&id, None))); }
        }
        let mut planted_row: Scratch<'_, (CellId, ContentId)> = with alloc = alloc { Scratch::with_capacity(planted_row_ids.len()) };
        for &id in planted_row_ids.iter() {
            with alloc = alloc { planted_row.push((id, digest_of(&id, None))); }
        }

        // Real soundness check: adding an impl to bucket #99 of ANY crate invalidates `real_row`.
        for edited in 0..CRATES {
            let invalidated = real_row.iter().any(|&(id, saw)| digest_of(&id, Some(edited)) != saw);
            assert!(invalidated, "Rule 21: adding an impl in crate {edited} bucket #99 must invalidate widened row");
        }
        // Unrelated body that only read crate 0 stays valid when crate 5 is edited.
        let own_only = (CellId { of: table_names[0], cell: WHOLE }, digest_of(&CellId { of: table_names[0], cell: WHOLE }, None));
        assert_eq!(digest_of(&own_only.0, Some(5)), own_only.1, "body not reading crate 5 must stay valid");

        // Planted-bug control: without `WHOLE` canonicalization, bucket #99 was dropped during
        // recording so adding an impl in foreign crate 1 bucket #99 is silently missed!
        let planted_invalidated = planted_row.iter().any(|&(id, saw)| digest_of(&id, Some(1)) != saw);
        assert!(
            !planted_invalidated,
            "PLANTED CONTROL: omitting WHOLE canonicalization must miss bucket #99 in crate 1",
        );
    }

    /// Rule 25 determinism: `ImplBucketWidener` produces the exact same sorted `CellId` set
    /// regardless of the order in which `TableRead::Impls` reads arrive.
    #[test]
    fn non_frozen_impl_widening_is_order_independent() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let keys: [blaze_id::CrateItemKey; 4] = core::array::from_fn(|i| {
            blaze_id::CrateItemKey(ContentId::of("non_frozen_order_crate", &u32::try_from(i).unwrap_or_else(|e| panic!("test index fits u32: {e:?}")).to_le_bytes()))
        });
        let own_tables = blaze_ladder::front2::buckets::impl_tables_name(keys[0]);
        let names = ["own", "dep_fine", "dep_wide", "dep_whole"];
        let load = StubLoad;
        let frame_res = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other);
        assert!(frame_res.is_ok(), "records frame reservation");
        let Ok(frame) = frame_res else { return };

        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });
        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let grains = ReadGrains::for_test_frozen(&[], graph, heap.shared());
        let frozen_scope = FrozenScope::new(records, &grains, &[], alloc);

        let mut tape: Scratch<'_, TableRead> = with alloc = alloc { Scratch::new() };
        // Own crate: 5 fine buckets (<= OWN_IMPL_WIDEN_THRESHOLD)
        for seq in 0..5u32 {
            with alloc = alloc { tape.push(TableRead::Impls { krate: krate16(keys[0]), bucket: bucket16(seq) }); }
        }
        // dep_fine: 2 fine buckets (<= FOREIGN_IMPL_WIDEN_THRESHOLD)
        for seq in 0..2u32 {
            with alloc = alloc { tape.push(TableRead::Impls { krate: krate16(keys[1]), bucket: bucket16(seq) }); }
        }
        // dep_wide: 10 buckets (> FOREIGN_IMPL_WIDEN_THRESHOLD -> WHOLE)
        for seq in 0..10u32 {
            with alloc = alloc { tape.push(TableRead::Impls { krate: krate16(keys[2]), bucket: bucket16(seq) }); }
        }
        // dep_whole: explicit WHOLE_BUCKET + 1 fine bucket -> WHOLE
        with alloc = alloc { tape.push(TableRead::Impls { krate: krate16(keys[3]), bucket: bucket16(42) }); }
        with alloc = alloc { tape.push(TableRead::Impls { krate: krate16(keys[3]), bucket: ImplShelf::WHOLE_BUCKET }); }

        let run_order = |reversed: bool| -> Scratch<'_, CellId> {
            let mut ids = ReadIds::new(tables, alloc);
            let frozen_seen = crate::engine_scope_reads::FrozenCrateBitset::new(0, alloc);
            let widener = core::cell::RefCell::new(ImplBucketWidener::new(Some(own_tables), alloc));
            let rec = Recorder::new(RecorderOpts { alloc });
            {
                let keyer = BodyReadKeyer::new(&grains, &frozen_scope, &frozen_seen, false, &mut ids)
                    .with_impl_widener(&widener);
                if reversed {
                    for &read in tape.iter().rev() {
                        assert!(record_with_keyer(&keyer, tables, &rec, read).is_ok());
                    }
                } else {
                    for &read in tape.iter() {
                        assert!(record_with_keyer(&keyer, tables, &rec, read).is_ok());
                    }
                }
            }
            let finished = rec.finish();
            assert!(finished.is_ok(), "recorder within bound");
            let Ok(kept) = finished else { return with alloc = alloc { Scratch::new() } };
            let mut final_widener = ImplBucketWidener::new(Some(own_tables), alloc);
            for &key in kept.iter() {
                if let Ok(Some(mut id)) = EvalReadError::place(key, &mut ids, records, &[], &frozen_scope, false, None) {
                    if widener.borrow().is_widened(id.of) {
                        id.cell = WHOLE;
                    }
                    let _ = final_widener.observe(id.of, id.cell.0);
                }
            }
            let mut wide = DistinctIds::new_in(alloc);
            let mut mem = BodyMem::default();
            final_widener.emit_into(&mut wide, &mut mem);
            let mut out: Scratch<'_, CellId> = with alloc = alloc { Scratch::with_capacity(wide.len()) };
            with alloc = alloc { out.extend_from_iter(wide.into_iter()); }
            out.sort_unstable();
            out
        };

        let fwd = run_order(false);
        let rev = run_order(true);
        assert_eq!(fwd.as_slice(), rev.as_slice(), "Rule 25: widened CellId set must be order-independent");
        assert_eq!(fwd.len(), 5 + 2 + 1 + 1, "5 own + 2 dep_fine + 1 dep_wide(WHOLE) + 1 dep_whole(WHOLE)");
    }

    fn dispatch_run(group: u32, cost: u64, key: u8, at: usize, reachable: bool) -> RunPriority {
        RunPriority { group, cost, key: Some(ItemKey(ContentId([key; 32]))), at, reachable }
    }

    #[test]
    fn all_dispatch_is_heaviest_first_across_groups() {
        let heap = blaze_own::testing::heap();
        let mut keyed = [
            dispatch_run(0, 50_000, 4, 0, false),
            dispatch_run(0, 300, 1, 1, false),
            dispatch_run(1, 10_000, 9, 2, false),
            dispatch_run(1, 800, 2, 3, false),
            dispatch_run(2, 600, 3, 4, false),
        ];
        let queues = RunQueues::new(&mut keyed, heap.alloc(), heap.shared()).unwrap_or_else(|e| panic!("body dispatch: {e:?}"));
        assert_eq!(queues.claim_priority(), Some((0, 0)));
        assert_eq!(queues.next_in_group(0), None);
        assert_eq!(queues.claim_priority(), Some((1, 2)));
        assert_eq!(queues.next_in_group(1), Some(3));
        assert_eq!(queues.next_in_group(0), None);
        assert_eq!(queues.claim_priority(), Some((2, 4)));
        assert_eq!(queues.claim_priority(), Some((0, 1)));
        assert_eq!(queues.claim_priority(), None);
    }

    #[test]
    fn all_dispatch_breaks_equal_cost_ties_by_canonical_identity() {
        let heap = blaze_own::testing::heap();
        let mut keyed = [
            dispatch_run(1, 512, 1, 0, false),
            dispatch_run(0, 512, 9, 1, false),
            dispatch_run(0, 512, 2, 3, false),
            dispatch_run(0, 512, 2, 2, false),
        ];
        for _ in 0..2 {
            let queues = RunQueues::new(&mut keyed, heap.alloc(), heap.shared()).unwrap_or_else(|e| panic!("body dispatch: {e:?}"));
            assert_eq!(queues.priority.as_slice(), &[(0, 2), (0, 3), (0, 1), (1, 0)]);
            keyed.reverse();
        }
    }

    #[test]
    fn reachable_dispatch_precedes_heavier_cold_runs() {
        let heap = blaze_own::testing::heap();
        let mut keyed = [
            dispatch_run(0, 50_000, 4, 0, false),
            dispatch_run(1, 256, 1, 1, true),
            dispatch_run(0, 512, 2, 2, true),
            dispatch_run(1, 800, 3, 3, false),
        ];
        let queues = RunQueues::new(&mut keyed, heap.alloc(), heap.shared()).unwrap_or_else(|e| panic!("body dispatch: {e:?}"));
        assert_eq!(queues.claim_priority(), Some((0, 2)));
        assert_eq!(queues.next_in_group(0), None);
        assert_eq!(queues.claim_priority(), Some((1, 1)));
        assert_eq!(queues.next_in_group(1), None);
        assert_eq!(queues.claim_priority(), Some((0, 0)));
        assert_eq!(queues.claim_priority(), Some((1, 3)));
        assert_eq!(queues.claim_priority(), None);
    }

    #[test]
    fn tiny_batches_do_not_cross_demand_classes() {
        let bodies = [(0, false, 256), (0, false, 256), (0, true, 256), (0, false, 256), (1, false, 256)];
        assert_eq!(batch_len(bodies.iter().copied(), TINY_BATCH_MAX), 2);
        assert_eq!(batch_len(bodies[2..].iter().copied(), TINY_BATCH_MAX), 1);
        assert_eq!(batch_len(bodies[3..].iter().copied(), TINY_BATCH_MAX), 1);
        assert_eq!(batch_len(bodies.iter().copied(), 1), 1);
    }

    #[test]
    fn lpt_body_dispatch_orders_heaviest_first_with_deterministic_item_key_tiebreak() {
        let heap = blaze_own::testing::heap();
        let mut keyed = [
            dispatch_run(0, 50_000, 4, 10, false),
            dispatch_run(0, 2_048, 1, 11, false),
            dispatch_run(1, 10_000, 9, 20, false),
            dispatch_run(1, 10_000, 2, 21, false),
            dispatch_run(1, 200, 3, 22, false),
            dispatch_run(2, 100, 1, 30, false),
            dispatch_run(2, 50, 2, 31, true),
        ];
        let queues = RunQueues::new(&mut keyed, heap.alloc(), heap.shared()).unwrap_or_else(|e| panic!("body dispatch: {e:?}"));
        assert_eq!(queues.claim_priority(), Some((2, 31)));
        assert_eq!(queues.next_in_group(2), None);
        assert_eq!(queues.claim_priority(), Some((0, 10)));
        assert_eq!(queues.claim_priority(), Some((1, 21)));
        assert_eq!(queues.next_in_group(1), Some(20));
        assert_eq!(queues.claim_priority(), Some((0, 11)));
        assert_eq!(queues.claim_priority(), Some((1, 22)));
        assert_eq!(queues.claim_priority(), Some((2, 30)));
        assert_eq!(queues.claim_priority(), None);

        // LPT tail telemetry flags single-core straggler dominance cleanly.
        let workers = NonZeroU32::new(18).unwrap_or_else(|| panic!("non-zero"));
        let stats = lpt_tail_stats(36_000_000_000, 180_000_000_000, 40_000_000_000, workers);
        assert!((stats.bodies_max_single_ms - 36_000.0).abs() < 1e-6);
        assert!((stats.bodies_lpt_tail_ratio - 0.9).abs() < 1e-6);
        assert!((stats.wall_over_ideal - 4.0).abs() < 1e-6);
    }

    #[test]
    fn body_findings_follow_the_file_name_across_found_file_reconciliation() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Query).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let shared = blaze_own::testing::heap().shared();
        let outline = |slot: u8, bytes: &[u8], edition: u8| {
            let name = Name::new(Kind::FileItems, ContentId([slot; 32]));
            let mut path = SVec::new_in(shared);
            path.extend_from_slice(bytes);
            Outlined {
                name,
                path,
                source: ContentId::of("test source", bytes),
                outline_source: ContentId::of("test outline", bytes),
                edition,
                made: Ok(work::Record::new_in(name, shared)),
            }
        };
        let body = Name::new(Kind::BodyCheck, ContentId([3; 32]));
        let initial = [outline(2, b"src/lib.rs", blaze_surface::Edition::E2024.byte())];
        let mut stage = BodiesStage::new(crate::engine_scope_reads::ScopeReadsAs::Cells);
        stage.ran.push(Ran {
            origin: Some((42, blaze_surface::Edition::E2021)),
            found: FindingRange { start: 0, len: 1 },
            ..Ran::without_check(body, "run", initial[0].name)
        });
        let mut findings = Vec::new_in(&frame);
        findings.push(BodyFinding { rule: 1, at: FoundAt::Start, message: b"diagnostic" });
        stage.findings = Some(findings);

        let [source] = initial;
        let mut reconciled = [outline(1, b"data.txt", blaze_drive::record::DATA_FILE), source];
        assert!(reconciled[0].name < reconciled[1].name);
        assert_eq!(reconciled[0].edition, 0xD0);
        let mut lines = crate::engine_lines::Lines::new_in(shared);
        stage.lines(body, &reconciled, &mut lines, &frame).unwrap_or_else(|e| panic!("place the source finding: {e:?}"));
        let (name, block) = lines.blocks().next().unwrap_or_else(|| panic!("placed finding"));
        assert_eq!(name, body);
        assert!(block.windows(b"src/lib.rs".len()).any(|bytes| bytes == b"src/lib.rs"));
        // The checking member used 2021, even though the reconciled source was planned as 2024.
        let mut expected = crate::engine_lines::Lines::new_in(shared);
        expected.placed(body, 1, 0, 0, b"src/lib.rs", 42, blaze_surface::Edition::E2021, b"diagnostic");
        assert_eq!(block, expected.blocks().next().unwrap_or_else(|| panic!("member finding")).1);

        reconciled.reverse();
        assert_eq!(reported_path(&reconciled, stage.ran[0].file), "src/lib.rs");
        reconciled.reverse();

        // Filtering out the original file must not redirect the finding to its old slot.
        let missing = reported_path(&reconciled[..1], reconciled[1].name);
        assert!(missing.contains("missing outline") && missing.contains(std::format!("{:?}", reconciled[1].name).as_str()));
        let invalid = [outline(2, b"src/\xff", blaze_surface::Edition::E2024.byte())];
        let path = reported_path(&invalid, invalid[0].name);
        assert!(path.contains("invalid UTF-8") && path.contains(std::format!("{:?}", invalid[0].name).as_str()));
        let mut rejected = crate::engine_lines::Lines::new_in(shared);
        assert!(matches!(stage.lines(body, &reconciled[..1], &mut rejected, &frame), Err(EngineCheckError::Unplaced { .. })));
        stage.ran[0].file = reconciled[0].name;
        let Err(EngineCheckError::Unplaced { body: failed, what }) = stage.lines(body, &reconciled, &mut rejected, &frame) else {
            panic!("expected an unplaced body for a data file");
        };
        assert_eq!(failed, body);
        assert!(what.contains("0xD0") && what.contains("data.txt") && what.contains(std::format!("{:?}", reconciled[0].name).as_str()), "{what}");
        assert!(rejected.blocks().next().is_none());
    }

    /// Regression test: re-entering a body in a later `Bodies` wave must replace its earlier failed
    /// `Ran` entry instead of leaving a stale duplicate that poisons `BodiesStage::whole()` with
    /// `NOT checked: types` (`exit_code: 3`) despite zero findings.
    #[test]
    fn merge_ran_replaces_stale_failed_entry_on_reentry_and_restores_whole() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Query).unwrap_or_else(|e| panic!("test frame: {e:?}"));
        let body_a = Name::new(Kind::BodyCheck, ContentId([1u8; 32]));
        let body_b = Name::new(Kind::BodyCheck, ContentId([2u8; 32]));
        let note = frame.alloc(BodyNote {
            said: Said::Unchecked { why: "unfrozen head in wave 1", calls: &[] },
            head_failed: None,
        });

        let mut stage = BodiesStage::new(crate::engine_scope_reads::ScopeReadsAs::Cells);
        let mut wave1: Vec<Ran<'_>, Global> = Vec::new_in(Global);
        wave1.push(Ran { note: Some(note), ..Ran::without_check(body_b, "b", Name::file(b"src/lib.rs")) });
        wave1.push(Ran::without_check(body_a, "a", Name::file(b"src/lib.rs")));
        stage.merge_ran(&mut wave1);
        assert_eq!(stage.ran.len(), 2);
        assert!(!stage.whole(), "failed wave-1 entry must mark stage not whole");
        assert!(stage.not_checked(body_b));

        // Wave 2 re-runs `body_b` cleanly: `merge_ran` replaces the stale failed row.
        let mut wave2: Vec<Ran<'_>, Global> = Vec::new_in(Global);
        wave2.push(Ran::without_check(body_b, "b", Name::file(b"src/lib.rs")));
        stage.merge_ran(&mut wave2);
        assert_eq!(stage.ran.len(), 2, "re-entered body must replace prior Ran entry, not duplicate");
        assert!(stage.whole(), "clean re-entry must restore BodiesStage::whole()");
        assert!(!stage.not_checked(body_b), "clean re-entry must clear not_checked(body_b)");
    }

    #[test]
    fn scope_whole_requires_a_nonmember_signature_certificate_and_keeps_impl_whole_separate() {
        use blaze_world::crate_list::{CrateList, FLAGS_AT, HEADER_LEN, ROW, VERSION};
        use blaze_scope::names_cells::NameCell;

        struct NoCells;
        impl CellDigests for NoCells {
            fn cell(&self, _: &CellId) -> ContentId { ABSENT }
            fn row_failed(&self, _: Name) -> Option<bool> { None }
            fn hit(&self, _: Name, _: Key) -> Option<blaze_engine::RowFacts> { None }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let keys = [0x11, 0x22, 0x33, 0x44].map(|b| blaze_id::CrateItemKey(ContentId([b; 32])));
        let [own, member, outlined, dep] = keys;
        // Empty string heap, no deps or packs. All scopes lack CELLS, including
        // the member. Deliberately omit MEMBER for own and outlined to check
        // that each independent exclusion still prevents early placement.
        let mut bytes = [0u8; HEADER_LEN + 4 * (ROW + 4)];
        bytes[..4].copy_from_slice(b"BZCL");
        bytes[4..6].copy_from_slice(&VERSION.to_le_bytes());
        bytes[8..12].copy_from_slice(&4u32.to_le_bytes());
        bytes[20..40].fill(0xff);
        for (i, key) in keys.iter().enumerate() {
            let row = HEADER_LEN + i * ROW;
            bytes[row..row + 32].copy_from_slice(&key.0.0);
            let at = HEADER_LEN + keys.len() * ROW + i * 4;
            bytes[at..at + 4].copy_from_slice(&u32::try_from(i).unwrap_or_else(|e| panic!("test index fits u32: {e:?}")).to_le_bytes());
        }
        bytes[HEADER_LEN + ROW + FLAGS_AT] = 4; // MEMBER
        let list = CrateList::open(&bytes).unwrap_or_else(|e| panic!("scope-only crate list: {e:?}"));
        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let grains = ReadGrains::new(list, graph, &NoCells, crate::engine_scope_reads::GrainsIn {
            graph_out: ABSENT, stored: None, last_serial: 0, entered: &[], rebuilt: false,
        }, heap.shared()).grains;
        assert_eq!(grains.frozen_count(), 0);
        let subjects = [crate::engine_heads::Subject {
            prefix: outlined.prefix(), file: 0, slot: Name::file(b"lib.rs"),
            signature_file: crate::engine_heads::SubjectFile::Path(b"lib.rs"), entries: ABSENT,
        }];
        let names = ["own", "member", "outlined", "dep"];
        let load = StubLoad;
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("records frame: {e:?}"));
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });
        let scope = FrozenScope::for_stretch(records, &grains, &subjects, Some(own.prefix()), alloc).unwrap_or_else(|e| panic!("test scope fits u32: {e:?}"));
        assert_eq!(scope.len_u32(), 2);
        let seen = crate::engine_scope_reads::FrozenCrateBitset::new(scope.len_u32(), alloc);
        let mut ids = ReadIds::new(tables, alloc);
        let keyer = BodyReadKeyer::new(&grains, &scope, &seen, false, &mut ids);
        assert!(!keyer.keeps_item_keys());
        let item_reads = |key| [
            TableRead::Head { item: head_in_crate(key, 1), part: 0 },
            TableRead::Signature { key: item_in_crate(key, 2) },
            TableRead::Text { key: item_in_crate(key, 3) },
            TableRead::File { krate: key.prefix(), file: 4 },
        ];
        for key in [own, member, outlined] {
            for read in item_reads(key) {
                assert_eq!(keyer.coarse_key(read), None);
                assert_eq!(keyer.key(tables, read).ok(), Some(None));
            }
        }
        let root = TableRead::Names(NameCell::Root { krate: dep.prefix() });
        let names = keyer.coarse_key(root).unwrap_or_else(|| panic!("certified scope"));
        assert_eq!(names.placed, placed_cell_of(CellId { of: blaze_drive::key::crate_scope_name(&dep), cell: WHOLE }));
        for read in item_reads(dep) {
            assert_eq!(keyer.coarse_key(read), Some(names));
        }
        let tables_read = TableRead::Impls { krate: krate16(dep), bucket: bucket16(7) };
        let impls = keyer.coarse_key(tables_read).unwrap_or_else(|| panic!("certified tables"));
        assert_ne!(impls.slot, names.slot);
        assert_eq!(impls.placed, placed_cell_of(CellId { of: blaze_ladder::front2::buckets::impl_tables_name(dep), cell: WHOLE }));
        assert!(scope.place_cell(tables_read, true).is_none());
        assert_eq!(ids.counts(), (0, 0));
    }

    #[test]
    fn graph_whole_shares_an_ordinal_only_after_rejecting_ambiguous_and_builtin_prefixes() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let [own, a, b, ambiguous] = [0x11, 0x22, 0x33, 0x44].map(|byte| blaze_id::CrateItemKey(ContentId([byte; 32])));
        let mut alias = ambiguous;
        alias.0.0[8] ^= 1;
        let mut builtin = blaze_id::CrateItemKey(ContentId([0; 32]));
        builtin.0.0[..8].copy_from_slice(&blaze_scope::BUILTIN_PREFIX);
        let keys = [own, a, b, ambiguous, alias, builtin];
        let names = ["own", "a", "b", "ambiguous", "alias", "builtin"];
        let load = StubLoad;
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("records frame: {e:?}"));
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&names, alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        // Plant certificates even for invalid prefixes. The stretch must
        // independently reject them before interning the shared graph cell.
        let frozen = [own, a, b, ambiguous, builtin].map(|key| (key, graph, true));
        let grains = ReadGrains::for_test_frozen(&frozen, graph, heap.shared());
        let scope = FrozenScope::for_stretch(records, &grains, &[], Some(own.prefix()), alloc).unwrap_or_else(|e| panic!("test scope fits u32: {e:?}"));
        let head = |key| TableRead::Head { item: head_in_crate(key, 1), part: 0 };
        for key in [own, ambiguous, alias, builtin] {
            assert_eq!(scope.place_cell(head(key), false), None);
        }
        assert_eq!(scope.len_u32(), 1);
        for key in [a, b] {
            let entry = scope.entry_for_read(head(key), false).unwrap_or_else(|| panic!("verified graph target"));
            assert_eq!(entry.slot, 0);
            assert_eq!(entry.cell, graph);
        }
    }

    #[test]
    fn bulk_impl_placement_ignores_entry_history_and_never_contributes_to_it() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let member = blaze_id::CrateItemKey(ContentId([0x11; 32]));
        let dep = blaze_id::CrateItemKey(ContentId([0x22; 32]));
        let keys = [member, dep];
        let load = StubLoad;
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("records frame: {e:?}"));
        let log = &*frame.alloc(blaze_ladder::front2::source::Log::new(&["member", "dep"], alloc));
        let records = &*frame.alloc(blaze_ladder::front2::source::Records::new(&keys, &load, log, &frame, alloc));
        let unused = Recorder::new(RecorderOpts { alloc });
        let tables = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });
        let graph = CellId { of: Name::unit_graph(), cell: WHOLE };
        let grains = ReadGrains::for_test_frozen(&[(dep, graph, false)], graph, heap.shared());
        let scope = FrozenScope::new(records, &grains, &[], alloc);
        let seen = crate::engine_scope_reads::FrozenCrateBitset::new(scope.len_u32(), alloc);
        let mut ids = ReadIds::new(tables, alloc);
        let widener = core::cell::RefCell::new(ImplBucketWidener::new(None, alloc));
        let keyer = BodyReadKeyer::new(&grains, &scope, &seen, false, &mut ids);
        let probe = TableRead::Impls { krate: [0; 16], bucket: ImplShelf::WIDEN_PROBE };
        let policy = ImplShelf::encode_widen_limits(Kind::ImplBucket.wire_byte(), FOREIGN_IMPL_WIDEN_THRESHOLD, OWN_IMPL_WIDEN_THRESHOLD);
        assert_eq!(keyer.bulk_key(tables, probe).ok(), Some(Some(policy)));
        let keyer = keyer.with_impl_widener(&widener);
        assert_eq!(keyer.bulk_key(tables, probe).ok(), Some(Some(policy)));
        // A live global bucket is a real dependency even if its bytes match the probe.
        let global = CellId { of: Name::new(Kind::ImplBucket, ABSENT), cell: Cell(ImplShelf::WIDEN_PROBE) };
        assert_eq!(keyer.key(tables, probe).ok(), Some(Some(placed_cell_of(global))));
        let frozen = TableRead::Head { item: head_in_crate(dep, 3), part: 0 };
        assert_eq!(keyer.bulk_key(tables, frozen).ok(), Some(Some(placed_cell_of(graph))));
        assert_eq!(seen.count_ones(), 0);
        assert!(keyer.coarse_key(TableRead::Impls { krate: krate16(dep), bucket: bucket16(1) }).is_none());
        let read = |n| TableRead::Impls { krate: krate16(member), bucket: bucket16(n) };
        let expected = placed_cell_of(CellId { of: blaze_ladder::front2::buckets::impl_tables_name(member), cell: Cell(bucket16(7)) });
        assert_eq!(keyer.bulk_key(tables, read(7)).ok(), Some(Some(expected)));
        assert_eq!(widener.borrow().entry_count(), 0);
        for n in 0..=FOREIGN_IMPL_WIDEN_THRESHOLD {
            assert!(keyer.key(tables, read(n)).is_ok());
        }
        assert!(widener.borrow().is_widened(blaze_ladder::front2::buckets::impl_tables_name(member)));
        assert_eq!(keyer.bulk_key(tables, read(7)).ok(), Some(Some(expected)));
    }
}
