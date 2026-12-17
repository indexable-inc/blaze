//! `blaze why [<file or file::item> | --top [N] | --wasted [N]]` (end-state.md D157):
//! agent-first causal provenance query over `.blaze/causal.parquet` (`blaze-causal`), falling back
//! cleanly to the stored answer's `Kept` cause walk (`explain`) when asking about an item untouched
//! in the latest run or when no `.blaze/causal.parquet` exists yet.
//!
//! - `blaze why` (no target): compact LLM-first `blaze-tab` summary (`render_summary_tab`: top
//!   root causes by subtree CPU & fanout, per-stage early-cutoff efficiency, and overbroad cells).
//! - `blaze why --top [N]`: top `N` causal roots (`render_top_roots_tab`).
//! - `blaze why --wasted [N]`: per-stage wasted work & overbroad cells (`render_wasted_tab`).
//! - `blaze why <file[::item]>`: exact shortest causal path (`render_path_tab` + structured hops
//!   with `cell_kind`, `was_digest -> now_digest`, `dur_ns`, `identical`) and root attribution when
//!   present in `.blaze/causal.parquet`, otherwise the stored `Kept` chain back to the edit.
//!
//! Nothing is written: `.blaze/causal.parquet` is read directly, and the store fallback is opened,
//! read and closed read-only.

use blaze_drive::{Kind, Name};
use blaze_engine::pages::Kept;
use blaze_engine::{Cause, CellId};
use bstd::entry::Status;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;
use bstd::Cx;

use crate::engine_check::Opts;
use crate::phases::Phases;
use crate::sweep::Leaves;
use crate::{CliError, work};

/// Query mode for `blaze why` against `.blaze/causal.parquet`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WhyQuery<'a> {
    /// `blaze why` (no target): compact LLM-first summary (`blaze_causal::render_summary_tab_with_limit`).
    Summary { limit: usize },
    /// `blaze why --top [N]`: top root causes by subtree CPU & fanout (`blaze_causal::render_top_roots_tab`).
    Top { limit: usize },
    /// `blaze why --wasted [N]`: per-stage early-cutoff & overbroad cells (`blaze_causal::render_wasted_tab`).
    Wasted { limit: usize },
    /// `blaze why <file[::item]>`: shortest causal path + root attribution for one task.
    Target(&'a str),
}

/// Answers `query` from `<checkout>/.blaze/causal.parquet` via `blaze-causal`.
///
/// Returns `Ok(None)` ONLY for [`WhyQuery::Target`] when `.blaze/causal.parquet` is absent or the
/// target was untouched in the latest run, so the caller can fall back cleanly to [`explain`]
/// over the stored `Kept` answer.
pub(crate) fn query_causal(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    query: WhyQuery<'_>,
    out: &Out,
) -> Result<Option<Status>, CliError> {
    let frame = cx.frame();
    let mut bytes = Bytes::new_in(frame, "causal provenance parquet");
    match root.read_all_confined(cx, &Path::new(crate::engine_check::CAUSAL)?, &mut bytes) {
        Ok(_) => {}
        Err(err) if matches!(err.kind, bstd::fs::FsKind::NotFound) => {
            return match query {
                WhyQuery::Target(_) => Ok(None),
                WhyQuery::Summary { .. } | WhyQuery::Top { .. } | WhyQuery::Wasted { .. } => {
                    out.line(
                        cx,
                        format_args!(
                            "no causal provenance recorded yet ({} not found): run `blaze check` first",
                            crate::engine_check::CAUSAL
                        ),
                    )?;
                    Ok(Some(Status::FAILED))
                }
            };
        }
        Err(err) => return Err(err.into()),
    }

    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let (meta, graph) = blaze_causal::read_causal_parquet(bytes.as_slice(), alloc)
        .map_err(crate::engine_check::EngineCheckError::Causal)?;

    let mut text = blaze_own::String::new_in(frame);
    match query {
        WhyQuery::Summary { limit } => {
            let tab = blaze_causal::render_summary_tab_with_limit(&graph, &meta, limit, alloc)
                .map_err(|_| CliError::Text { what: "cannot format causal summary as blaze-tab" })?;
            text.push_str(tab.as_str());
            if !tab.as_str().ends_with('\n') {
                text.push('\n');
            }
        }
        WhyQuery::Top { limit } => {
            let tab = blaze_causal::render_top_roots_tab(&graph, limit, alloc)
                .map_err(|_| CliError::Text { what: "cannot format top causal roots as blaze-tab" })?;
            text.push_str(tab.as_str());
            if !tab.as_str().ends_with('\n') {
                text.push('\n');
            }
        }
        WhyQuery::Wasted { limit } => {
            let tab = blaze_causal::render_wasted_tab(&graph, limit, alloc)
                .map_err(|_| CliError::Text { what: "cannot format wasted causal work as blaze-tab" })?;
            text.push_str(tab.as_str());
            if !tab.as_str().ends_with('\n') {
                text.push('\n');
            }
        }
        WhyQuery::Target(target) => {
            let Some(row) = find_target_row(&graph, target) else {
                return Ok(None);
            };
            format_target_causal(&graph, &meta, row, alloc, &mut text)?;
        }
    }
    out.write_all(cx, text.as_bytes())?;
    Ok(Some(Status::OK))
}

/// Locates the task row matching `target` (`<file>`, `<file>::<item>`, or bare crate name).
fn find_target_row<'g, A: core::alloc::Allocator>(
    graph: &'g blaze_causal::CausalGraph<A>,
    target: &str,
) -> Option<&'g blaze_causal::CausalRow<A>> {
    let norm = target.strip_prefix("./").unwrap_or(target);
    // 1. Exact label match (e.g. `a/src/lib.rs`, `b/src/lib.rs::h`, `unit-graph`).
    if let Some(row) = graph.rows().iter().find(|r| r.label.as_str() == norm) {
        return Some(row);
    }
    // 2. Prefix match for suffixed labels (`b/src/lib.rs::h (bodies ...)` or `a/src/lib.rs::f (head)`).
    if norm.contains("::") {
        if let Some(row) = graph.rows().iter().find(|r| {
            r.label.as_str().strip_prefix(norm).map_or(false, |rest| rest.starts_with(' '))
        }) {
            return Some(row);
        }
        // 2b. Nested item chain (`path::mod::item`) matched uniquely against `path::item`.
        if let Some((path, leaf)) = norm.split_once("::")
            .and_then(|(path, chain)| chain.rsplit_once("::").map(|(_, leaf)| (path, leaf)))
        {
            let mut matched = None;
            let mut count = 0usize;
            for row in graph.rows().iter() {
                if row.label.as_str().strip_prefix(path)
                    .and_then(|rest| rest.strip_prefix("::"))
                    .map_or(false, |item| item == leaf || item.strip_prefix(leaf).map_or(false, |tail| tail.starts_with(' ')))
                {
                    matched = Some(row);
                    count += 1;
                }
            }
            if count == 1 {
                return matched;
            }
        }
    }
    // 3. Bare crate name (`blaze why my_crate`) matched against its `Names` row.
    if !norm.contains('/') && !norm.contains("::") {
        if let Some(row) = graph
            .rows()
            .iter()
            .find(|r| r.stage == blaze_causal::StageKind::Names && r.crate_name.as_str() == norm)
        {
            return Some(row);
        }
    }
    None
}

/// Formats target attribution, root cause, structured causal hops, and compact `blaze-tab` path.
fn format_target_causal<A: core::alloc::Allocator + Copy>(
    graph: &blaze_causal::CausalGraph<A>,
    meta: &blaze_causal::CausalMeta,
    row: &blaze_causal::CausalRow<A>,
    alloc: blaze_own::Alloc<'_>,
    text: &mut blaze_own::String<&Frame>,
) -> Result<(), CliError> {
    line(
        text,
        format_args!(
            "target: {} (request {}, stage={}, crate={}, depth={}, dur_ns={}, subtree_dur_ns={}, identical={}, failed={})",
            row.label.as_str(),
            meta.request_gen,
            row.stage.as_str(),
            row.crate_name.as_str(),
            row.depth,
            row.dur_ns,
            row.subtree_dur_ns,
            row.identical,
            row.failed,
        ),
    );
    if let Some(root_row) = graph.row(row.root_idx) {
        line(
            text,
            format_args!(
                "root: {} (root_idx={}, stage={}, cause={}, fanout_total={}, wasted_descendants={}, subtree_dur_ns={})",
                root_row.label.as_str(),
                root_row.task_idx,
                root_row.stage.as_str(),
                root_row.cause_kind.as_str(),
                root_row.fanout_total,
                root_row.wasted_descendants,
                root_row.subtree_dur_ns,
            ),
        );
    } else {
        line(text, format_args!("root: {} (root_idx={})", row.root_label.as_str(), row.root_idx));
    }
    let hops = graph.shortest_path_to(row.task_idx);
    line(text, format_args!("hops ({}):", hops.len()));
    for hop in hops.iter() {
        if hop.definer_label.is_empty() && hop.cell_kind.is_empty() {
            line(
                text,
                format_args!(
                    "  {}: {} [{}] {} (dur_ns={}, identical={})",
                    hop.depth,
                    hop.label.as_str(),
                    hop.stage.as_str(),
                    hop.cause_kind.as_str(),
                    hop.dur_ns,
                    hop.identical,
                ),
            );
        } else {
            line(
                text,
                format_args!(
                    "  {}: {} [{}] {} via {} [{}] {:016x} -> {:016x} (dur_ns={}, identical={})",
                    hop.depth,
                    hop.label.as_str(),
                    hop.stage.as_str(),
                    hop.cause_kind.as_str(),
                    hop.definer_label.as_str(),
                    hop.cell_kind.as_str(),
                    hop.was_digest,
                    hop.now_digest,
                    hop.dur_ns,
                    hop.identical,
                ),
            );
        }
    }
    let tab = blaze_causal::render_path_tab(graph, row.task_idx, alloc)
        .map_err(|_| CliError::Text { what: "cannot format causal path as blaze-tab" })?;
    text.push_str(tab.as_str());
    if !tab.as_str().ends_with('\n') {
        text.push('\n');
    }
    Ok(())
}

/// The explanation of `target` from the checkout's stored answer, printed to `out`.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one handle of it")]
pub(crate) fn explain(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    root: &Dir<ReadWrite>,
    opts: &Opts<'_>,
    target: &str,
    phases: &mut Phases,
    out: &Out,
    err: &Out,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let place = &opts.place;
    let opened = crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, opts.heap)?;
    let mut store = crate::store::CommandStore::new(cx, &opened.lent, false, opened.open_ns, None, phases.clock().clone(), err, erased.handle())?;
    let answer_root = crate::engine_answer::root_name(place.checkout, frame);
    let mut text = blaze_own::String::new_in(frame);
    let status = match crate::engine_answer::load_pointer(cx, &mut store, &answer_root)? {
        None => {
            line(&mut text, format_args!("no stored answer here: run `blaze engine-check` first"));
            Status::FAILED
        }
        Some(Err(why)) => {
            line(&mut text, format_args!("{why}"));
            Status::FAILED
        }
        Some(Ok(pointer)) => match crate::engine_answer::load_answer(cx, &mut store, pointer.root, opts.heap.shared())? {
            Err(why) => {
                line(&mut text, format_args!("{why}"));
                Status::FAILED
            }
            // A file is outlined under its crate's edition, from the stored unit graph (plan row
            // D2): a graph that does not read is said where an edition is needed, never an
            // edition chosen in its place.
            Ok((kept, _)) => {
                let editions = crate::engine_units::stored_editions(cx, &mut store, &kept.records, frame)?;
                let mut names = Names {
                    cx, root, leaves: &pointer.leaves, kept: &kept, editions: &editions, frame,
                    paths: blaze_hash::HashMap::new_in(frame), next_leaf: 0,
                    outlined: blaze_hash::HashSet::new_in(frame), chains: blaze_hash::HashMap::new_in(frame),
                };
                walk(&mut names, target, &mut text, || crate::engine_answer::load_lines(cx, &mut store, pointer.lines, opts.heap.shared()))?
            }
        },
    };
    out.write_all(cx, text.as_bytes())?;
    crate::store::Store::after_answer(&mut store, cx, &mut blaze_drive::profile::Profile::default())?;
    drop(store);
    crate::store::after_answer_printed(cx, opened.lent, &opened.home, false, phases.clock(), err)?;
    Ok(status)
}

/// One line into `text` (a full frame cuts the explanation short where it stood).
fn line(text: &mut blaze_own::String<&Frame>, args: core::fmt::Arguments<'_>) {
    use core::fmt::Write as _;
    let _ = text.write_fmt(args);
    text.push('\n');
}

/// What names a task as a path: the leaf table's paths, the answer's rows, the checkout's files.
struct Names<'n, 'm, 'a> {
    cx: &'n Cx,
    root: &'n Dir<ReadWrite>,
    leaves: &'n Leaves<'m>,
    paths: blaze_hash::HashMap<Name, &'m str, &'n Frame>,
    next_leaf: usize,
    outlined: blaze_hash::HashSet<Name, &'n Frame>,
    chains: blaze_hash::HashMap<Name, blaze_own::String<&'n Frame>, &'n Frame>,
    kept: &'n Kept<'a>,
    /// Each member crate's edition, from the stored unit graph, or why that graph did not read.
    editions: &'n Result<crate::engine_units::Editions<'n>, crate::engine_units::BackRefused>,
    frame: &'n Frame,
}

impl<'n, 'm> Names<'n, 'm, '_> {
    /// The edition `path` is outlined under: its crate's, from the stored unit graph. `Err`
    /// says why there is none (rule 3).
    fn edition_of(&self, path: &str) -> Result<blaze_surface::Edition, blaze_own::String<&'n Frame>> {
        let mut why = blaze_own::String::new_in(self.frame);
        match self.editions {
            Ok(editions) => match editions.of(path) {
                Some(edition) => return Ok(edition),
                None => line_into(&mut why, format_args!("`{path}` is a file of no member crate of the stored unit graph, so no edition reads it")),
            },
            Err(refused) => line_into(&mut why, format_args!("`{path}` has no edition to be read under: {refused}")),
        }
        Err(why)
    }

    /// Index the leaf table lazily. A long cause chain hashes each path at most once.
    fn path_of(&mut self, file: Name) -> Option<&'m str> {
        if let Some(&path) = self.paths.get(&file) {
            return Some(path);
        }
        while self.next_leaf < self.leaves.len() {
            let path = self.leaves.path(self.next_leaf);
            self.next_leaf += 1;
            let name = Name::file(path.as_bytes());
            self.paths.entry(name).or_insert(path);
            if name == file {
                return Some(path);
            }
        }
        None
    }

    /// Index names once per source file. The initial target lookup also needs the
    /// first body in source order matching the requested chain.
    fn index_bodies(&mut self, path: &str, edition: blaze_surface::Edition, target: Option<&str>) -> Result<Option<Name>, CliError> {
        let file = Name::file(path.as_bytes());
        if target.is_none() && self.outlined.contains(&file) {
            return Ok(None);
        }
        let mut bytes = Bytes::new_in(self.frame, "a source file `blaze why` names an item in");
        self.root.read_all_confined(self.cx, &Path::new(path)?, &mut bytes)?;
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text { what: "a source file is not UTF-8" })?;
        let erased = blaze_own::Erased::new(self.frame);
        let outline = blaze_zir::file_items::outline(text, edition, erased.handle());
        let mut found = None;
        for item in outline.items().iter() {
            let mut chain = blaze_own::String::new_in(self.frame);
            let mut at = Some(item);
            let erased = blaze_own::Erased::new(self.frame);
            let mut names = with alloc = erased.handle() { crate::guarded::Scratch::new() };
            while let Some(entry) = at {
                with alloc = erased.handle() { names.push(entry.name.map_or("_", |range| entry.text(text, range))); }
                at = entry.parent.map(|up| outline.item(up));
            }
            for (i, name) in names.iter().rev().enumerate() {
                if i > 0 {
                    chain.push_str("::");
                }
                chain.push_str(name);
            }
            let name = work::body_name(file, &outline, item, text);
            if found.is_none() && target == Some(chain.as_str()) {
                found = Some(name);
            }
            self.chains.entry(name).or_insert(chain);
        }
        self.outlined.insert(file);
        Ok(found)
    }

    /// `name` as a path: a file's, a body's `file::item`, or its kind and subject.
    fn label(&mut self, name: Name) -> Result<blaze_own::String<&'n Frame>, CliError> {
        let mut shown = blaze_own::String::new_in(self.frame);
        let file = self.kept.answer.rows.get(&name).map_or(name, |row| row.file);
        let path = match name.kind {
            Kind::FileItems | Kind::BodyCheck => self.path_of(if name.kind == Kind::FileItems { name } else { file }),
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group
            | Kind::Expansion | Kind::Signature | Kind::ImplBucket | Kind::Code | Kind::Test
            | Kind::CrateScope | Kind::MacroModule | Kind::Surface | Kind::Owners | Kind::Script
            | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => None,
        };
        match (name.kind, path) {
            (Kind::FileItems, Some(path)) => line_into(&mut shown, format_args!("`{path}`'s outline")),
            (Kind::BodyCheck, Some(path)) => match self.edition_of(path) {
                Ok(edition) => {
                    let _target = self.index_bodies(path, edition, None)?;
                    match self.chains.get(&name) {
                        Some(chain) => line_into(&mut shown, format_args!("the body of `{path}::{chain}` (read as edition {edition}, its crate's in the stored unit graph)")),
                        None => line_into(&mut shown, format_args!("a body in `{path}` no item of its text names today (read as edition {edition})")),
                    }
                }
                Err(why) => line_into(&mut shown, format_args!("a body in `{path}` ({why})")),
            },
            (kind, _) => {
                line_into(&mut shown, format_args!("{} ", kind.name()));
                for byte in &name.subject.0[..4] {
                    line_into(&mut shown, format_args!("{byte:02x}"));
                }
            }
        }
        Ok(shown)
    }
}

fn line_into(text: &mut blaze_own::String<&Frame>, args: core::fmt::Arguments<'_>) {
    use core::fmt::Write as _;
    let _ = text.write_fmt(args);
}

/// The cell's words: an outline's whole record or its surface, or its first bytes.
fn cell_words(id: &CellId, into: &mut blaze_own::String<&Frame>) {
    if id.cell == crate::engine_tasks::WHOLE {
        into.push_str("whole record");
    } else if id.cell == crate::engine_tasks::SURFACE {
        into.push_str("surface (what names read of the file)");
    } else {
        into.push_str("cell ");
        for byte in &id.cell.0[..4] {
            line_into(into, format_args!("{byte:02x}"));
        }
    }
}

/// The task `target` names, then each step of why it was entered, into `text`.
fn walk<'m, 'a>(
    names: &mut Names<'_, '_, '_>,
    target: &str,
    text: &mut blaze_own::String<&Frame>,
    load_lines: impl FnOnce() -> Result<Result<crate::engine_lines::Last<'m, 'a>, crate::engine_answer::Unreadable>, CliError>,
) -> Result<Status, CliError> {
    let target = target.strip_prefix("./").unwrap_or(target);
    let (path, item) = match target.split_once("::") {
        Some((path, item)) => (path, Some(item)),
        None => (target, None),
    };
    let file = Name::file(path.as_bytes());
    let start = match item {
        None => file,
        Some(item) => {
            let edition = match names.edition_of(path) {
                Ok(edition) => edition,
                Err(why) => {
                    line(text, format_args!("{why}"));
                    return Ok(Status::FAILED);
                }
            };
            match names.index_bodies(path, edition, Some(item))? {
                Some(body) => body,
                None => {
                    line(text, format_args!("`{path}` has no item `{item}` with a body today"));
                    return Ok(Status::FAILED);
                }
            }
        }
    };
    let kept = names.kept;
    let Some(row) = kept.answer.rows.get(&start) else {
        line(text, format_args!("{} is no task of the stored answer (request {})", names.label(start)?, kept.answer.serial.0));
        return Ok(Status::FAILED);
    };
    // A refused body that stands on its reads (FR1): its stored refusal, and the first read
    // whose move would enter it again. A failed body whose refusal is not stored is an error.
    if start.kind == Kind::BodyCheck
        && !kept.answer.owed_tasks.contains_key(&start)
        && row.reads.iter().all(|(id, saw)| kept.answer.cell(id) == *saw)
    {
        let refusal = load_lines()?.and_then(|lines| lines.body_refusal(start).map_err(crate::engine_answer::Unreadable::Lines));
        match refusal {
            Ok(Some(cause)) => {
                let mut trigger = blaze_own::String::new_in(names.frame);
                if let Some((id, _)) = row.reads.first() {
                    line_into(&mut trigger, format_args!("{}'s ", names.label(id.of)?));
                    cell_words(id, &mut trigger);
                } else {
                    trigger.push_str("its own key");
                }
                line(text, format_args!("stands refused: {cause}; reads {}; would be entered if {trigger} moved", row.reads.len()));
            }
            Ok(None) if row.failed => {
                line(text, format_args!("{}: the failed body's stored refusal is missing", names.label(start)?));
                return Ok(Status::FAILED);
            }
            Ok(None) => {}
            Err(why) => {
                line(text, format_args!("{why}"));
                return Ok(Status::FAILED);
            }
        }
    }
    // One step a task, each task once: the chain ends at the edit, or at a task seen already.
    let mut at = start;
    let mut seen = blaze_hash::HashSet::new_in(names.frame);
    loop {
        let label = names.label(at)?;
        let Some(&(request, cause)) = kept.causes.get(&at) else {
            line(text, format_args!("{label}: never entered by a request this answer holds; it stands from the first"));
            break;
        };
        let latest = if request == kept.answer.serial { " (the last request)" } else { "" };
        let n = request.0;
        match cause {
            Cause::New => line(text, format_args!("{label}: entered in request {n}{latest}: new (no row of it before)")),
            Cause::KeyMoved => line(text, format_args!("{label}: entered in request {n}{latest}: its key moved (its own text, or its tool)")),
            Cause::Owed => line(text, format_args!("{label}: entered in request {n}{latest}: owed by an earlier request that did not run it")),
            Cause::Inline => line(text, format_args!("{label}: entered in request {n}{latest}: made inline by another task")),
            Cause::ReadMoved { read, was, now } => {
                let mut cell = blaze_own::String::new_in(names.frame);
                cell_words(&read, &mut cell);
                let definer = names.label(read.of)?;
                line(text, format_args!("{label}: entered in request {n}{latest}: a read moved: {definer}'s {cell} ({was:x} to {now:x})"));
            }
        }
        seen.insert(at);
        match cause {
            Cause::ReadMoved { read, .. } if !seen.contains(&read.of) => at = read.of,
            Cause::ReadMoved { .. } | Cause::New | Cause::KeyMoved | Cause::Owed | Cause::Inline => break,
        }
    }
    Ok(Status::OK)
}

/// The checkout's stored answer handed to `with`, opened as [`explain`] opens it (`None`: none
/// stored, or one that does not read): what a command-level test asks of the rows' read lists
/// and definitions (engine_check_tests.rs `names_reads_of_bodies`). Nothing is written.
#[cfg(test)]
#[expect(clippy::too_many_arguments, reason = "the test's edge: each argument one specific capability or handle")]
pub(crate) fn with_kept<R>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    root: &Dir<ReadWrite>,
    opts: &Opts<'_>,
    phases: &mut Phases,
    err: &Out,
    with: impl FnOnce(&Kept<'_>) -> R,
) -> Result<Option<R>, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let place = &opts.place;
    let opened = crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, opts.heap)?;
    let mut store = crate::store::CommandStore::new(cx, &opened.lent, false, opened.open_ns, None, phases.clock().clone(), err, erased.handle())?;
    let answer_root = crate::engine_answer::root_name(place.checkout, frame);
    let got = match crate::engine_answer::load_pointer(cx, &mut store, &answer_root)? {
        Some(Ok(pointer)) => match crate::engine_answer::load_answer(cx, &mut store, pointer.root, opts.heap.shared())? {
            Ok((kept, _)) => Some(with(&kept)),
            Err(_) => None,
        },
        Some(Err(_)) | None => None,
    };
    crate::store::Store::after_answer(&mut store, cx, &mut blaze_drive::profile::Profile::default())?;
    drop(store);
    crate::store::after_answer_printed(cx, opened.lent, &opened.home, false, phases.clock(), err)?;
    Ok(got)
}

#[cfg(test)]
mod tests {
    use blaze_causal::{
        CausalMeta, CauseKind, DEFAULT_SUMMARY_TOP, StageKind, TaskInput, attribute_causal_forest,
        write_causal_parquet,
    };
    use bstd::entry::Status;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{WhyQuery, query_causal};

    fn sample_world_with_causal_parquet() -> Io {
        let io = Io::simulated(SimWorld::new(23, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let root = io.need_fs().expect("fs").root();
        root.make_dir(&cx, &Path::new(crate::clean::CHECKOUT_STATE).expect("state path"), Durable::No)
            .expect("make .blaze dir");

        let alloc = blaze_own::testing::heap().alloc();
        let inputs = [
            TaskInput {
                task_id: 1,
                label: "a/src/lib.rs",
                crate_name: "a",
                stage: StageKind::Outlines,
                wave: 0,
                cause_kind: CauseKind::KeyMoved,
                parent_idx: -1,
                definer_label: "",
                cell_kind: "",
                was_digest: 0,
                now_digest: 0,
                identical: false,
                cells_moved: 2,
                start_ns: 0,
                dur_ns: 250_000,
                worker_id: 0,
                failed: false,
            },
            TaskInput {
                task_id: 2,
                label: "a (names)",
                crate_name: "a",
                stage: StageKind::Names,
                wave: 0,
                cause_kind: CauseKind::ReadMoved,
                parent_idx: 0,
                definer_label: "a/src/lib.rs",
                cell_kind: "surface",
                was_digest: 0x0000_0000_0000_1111,
                now_digest: 0x0000_0000_0000_2222,
                identical: false,
                cells_moved: 1,
                start_ns: 0,
                dur_ns: 500_000,
                worker_id: 0,
                failed: false,
            },
            TaskInput {
                task_id: 3,
                label: "b/src/lib.rs::h",
                crate_name: "b",
                stage: StageKind::Bodies,
                wave: 0,
                cause_kind: CauseKind::ReadMoved,
                parent_idx: 1,
                definer_label: "a (names)",
                cell_kind: "names cell",
                was_digest: 0x0000_0000_0000_3333,
                now_digest: 0x0000_0000_0000_4444,
                identical: false,
                cells_moved: 0,
                start_ns: 0,
                dur_ns: 450_000,
                worker_id: 0,
                failed: false,
            },
            TaskInput {
                task_id: 4,
                label: "b/src/lib.rs::unchanged",
                crate_name: "b",
                stage: StageKind::Bodies,
                wave: 0,
                cause_kind: CauseKind::ReadMoved,
                parent_idx: 1,
                definer_label: "a (names)",
                cell_kind: "names cell",
                was_digest: 0x0000_0000_0000_3333,
                now_digest: 0x0000_0000_0000_4444,
                identical: true,
                cells_moved: 0,
                start_ns: 0,
                dur_ns: 300_000,
                worker_id: 0,
                failed: false,
            },
        ];
        let graph = attribute_causal_forest(&inputs, alloc);
        let meta = CausalMeta::new(7, 1_500_000, 4, false);
        let bytes = write_causal_parquet(&graph, &meta, alloc).expect("encode causal parquet");
        root.publish(
            &cx,
            &Path::new(crate::engine_check::CAUSAL).expect("causal path"),
            Content::bytes(bytes.as_slice()),
            Durable::No,
        )
        .expect("write .blaze/causal.parquet");
        io
    }

    fn run_query(io: &Io, query: WhyQuery<'_>) -> (Option<Status>, crate::guarded::Guarded<'static, blaze_own::cap::String>) {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let root = io.need_fs().expect("fs").root();
        let out = io.need_out().expect("out");
        let before = io.script(|host| host.out.len()).expect("simulated world");
        let status = query_causal(&cx, &root, query, &out).expect("query_causal succeeds");
        let alloc = blaze_own::testing::heap().alloc();
        let said = io
            .script(|host| {
                let text = core::str::from_utf8(&host.out[before..]).expect("utf8 stdout");
                with alloc = alloc {
                    crate::guarded::guard(blaze_own::cap::String::from_str(text), alloc)
                }
            })
            .expect("simulated world");
        (status, said)
    }

    #[test]
    fn causal_why_summary_top_and_wasted_render_from_parquet() {
        let io = sample_world_with_causal_parquet();

        let (status, summary) = run_query(&io, WhyQuery::Summary { limit: DEFAULT_SUMMARY_TOP });
        assert_eq!(status, Some(Status::OK));
        let s = summary.0.as_str();
        assert!(s.contains("causal.v1"), "summary names schema: {s}");
        assert!(s.contains("a/src/lib.rs"), "summary names top root: {s}");
        assert!(s.contains("top_roots"), "summary includes top_roots section: {s}");
        assert!(s.contains("stages"), "summary includes stages section: {s}");
        assert!(s.contains("overbroad_cells"), "summary includes overbroad_cells section: {s}");
        assert!(s.contains("names cell"), "summary names overbroad cell kind: {s}");

        let (top_status, top) = run_query(&io, WhyQuery::Top { limit: 5 });
        assert_eq!(top_status, Some(Status::OK));
        assert!(top.0.as_str().contains("a/src/lib.rs"), "top roots includes root: {}", top.0.as_str());
        assert!(top.0.as_str().contains("fanout_total"), "top roots includes fanout_total column: {}", top.0.as_str());

        let (wasted_status, wasted) = run_query(&io, WhyQuery::Wasted { limit: 5 });
        assert_eq!(wasted_status, Some(Status::OK));
        assert!(wasted.0.as_str().contains("overbroad_cells"), "wasted includes overbroad_cells: {}", wasted.0.as_str());
        assert!(wasted.0.as_str().contains("names cell"), "wasted identifies overbroad names cell: {}", wasted.0.as_str());
    }

    #[test]
    fn causal_why_target_renders_path_and_falls_back_on_untouched() {
        let io = sample_world_with_causal_parquet();

        let (status, path_out) = run_query(&io, WhyQuery::Target("b/src/lib.rs::h"));
        assert_eq!(status, Some(Status::OK));
        let text = path_out.0.as_str();
        assert!(text.contains("target: b/src/lib.rs::h"), "names target: {text}");
        assert!(text.contains("root: a/src/lib.rs"), "attributes root: {text}");
        assert!(text.contains("surface"), "names surface cell kind: {text}");
        assert!(text.contains("names cell"), "names names cell kind: {text}");
        assert!(text.contains("0000000000003333 -> 0000000000004444"), "shows moved digest pair: {text}");
        assert!(text.contains("dur_ns=450000"), "shows task duration: {text}");
        assert!(text.contains("identical=false"), "shows identical flag: {text}");
        assert!(text.contains("was_digest"), "includes blaze-tab path table: {text}");

        // Leading `./` is normalized cleanly.
        let (dot_status, dot_out) = run_query(&io, WhyQuery::Target("./a/src/lib.rs"));
        assert_eq!(dot_status, Some(Status::OK));
        assert!(dot_out.0.as_str().contains("target: a/src/lib.rs"), "matches ./ prefix: {}", dot_out.0.as_str());

        // An item untouched in the latest run returns `None` so caller falls back to `Kept`.
        let (untouched_status, untouched_out) = run_query(&io, WhyQuery::Target("c/src/lib.rs::untouched"));
        assert_eq!(untouched_status, None);
        assert!(untouched_out.0.is_empty(), "no output on fallback: {}", untouched_out.0.as_str());
    }

    #[test]
    fn causal_why_missing_parquet_fails_summary_and_falls_back_target() {
        let io = Io::simulated(SimWorld::new(29, Limits::USUAL));

        let (summary_status, summary_out) = run_query(&io, WhyQuery::Summary { limit: DEFAULT_SUMMARY_TOP });
        assert_eq!(summary_status, Some(Status::FAILED));
        assert!(
            summary_out.0.as_str().contains("no causal provenance recorded yet"),
            "missing parquet explains how to generate it: {}",
            summary_out.0.as_str()
        );

        let (target_status, target_out) = run_query(&io, WhyQuery::Target("a/src/lib.rs"));
        assert_eq!(target_status, None);
        assert!(target_out.0.is_empty());
    }
}
