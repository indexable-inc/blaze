//! Checkout, item identity, driver records and fixes for the CLI lint pass.

use blaze_cli_lint::lints;
use blaze_drive::Part;
use blaze_ids::ContentId;
use blaze_lint::{Findings, RootMarks, Rule, RuleSet, Scope, Span, TestBits};
use blaze_own::{Alloc, Vec};

pub(crate) use blaze_cli_lint::lints::{
    AskedUnit, Keyed, LintCounts, Lints, Splitting, UnitKey, effective_rules,
    file_lints_name, file_part, file_scope, is_lint, level_in, lint_units_sparse,
    marks_of, number_of, own_to_item, reads_own_heads, rule_of, unit_name_of,
};

#[expect(unused_imports, reason = "keep the lint record codec and planning API available through crate::lints")]
pub(crate) use blaze_cli_lint::lints::{
    COST_BYTES, FileIn, LINT_BASE, SparseFound, SparseLintError, SparseUnit, cost_of,
    file_scope_in, fixes_of, marks_in, unit_name,
};

#[cfg(test)]
pub(crate) use blaze_cli_lint::lints::{Batched, ByOffsets, Serial, Split, Structural};
#[cfg(test)]
use blaze_drive::{Name, Why};
#[cfg(test)]
use crate::work::Record;
use std::alloc::Global;

pub(crate) type StepError = lints::StepError<blaze_own::String<Global>>;

pub(crate) fn lints_of(manifest: &str) -> Result<Lints, StepError> {
    lints::lints_of(manifest, Global)
}

/// What the checkout at `root` lints with: its root `Cargo.toml` read (in `frame`) and
/// [`lints_of`] it. The one reading of the step for `check` and `engine-check` alike.
pub(crate) fn of_root(cx: &bstd::Cx, root: &bstd::fs::Dir<bstd::fs::ReadWrite>, frame: &bstd::mem::Frame) -> Result<Lints, crate::CliError> {
    let mut manifest = bstd::mem::Bytes::new_in(frame, "the root manifest, for its lint step");
    let root_manifest = crate::units::active_root_manifest(frame);
    crate::sweep::read_checkout_file(cx, root, root_manifest, &mut manifest)?;
    let text = core::str::from_utf8(manifest.as_slice()).map_err(|_| crate::CliError::Text { what: "the root `Cargo.toml` is not UTF-8" })?;
    Ok(lints_of(text)?)
}

/// Marks available to a file task, including its package's edition.
pub(crate) fn marks_for_file(edition: crate::work::FileEdition, text: &str) -> RootMarks {
    lints::marks_for_file(edition.blaze.is_some(), text)
}

#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; its one caller is the outline job")]
pub(crate) fn parts_in<A: core::alloc::Allocator + Copy>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: impl Into<lints::LintFile>,
    marks: RootMarks,
    rules: &RuleSet,
    alloc: Alloc<'_>,
    parts: &mut Vec<Part, A>,
) -> Result<(), &'static str> {
    lints::parts_in(outline, text, path, file, marks, rules, alloc, parts, crate::work::item_chain)
}

#[cfg(test)]
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named")]
pub(crate) fn parts_with<K: UnitKey, A: core::alloc::Allocator + Copy>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: ContentId,
    marks: RootMarks,
    rules: &RuleSet,
    alloc: Alloc<'_>,
    parts: &mut Vec<Part, A>,
) -> Result<(), &'static str> {
    lints::parts_with::<K, A>(outline, text, path, file, marks, rules, alloc, parts, crate::work::item_chain)
}

#[expect(clippy::too_many_arguments, reason = "one file's facts, each named")]
pub(crate) fn parts_with_bindings<K: UnitKey>(
    outline: &blaze_zir::file_items::Outline<'_>,
    text: &str,
    path: &str,
    file: ContentId,
    marks: RootMarks,
    rules: &RuleSet,
    base_bindings: blaze_lint::ModuleBindings,
    alloc: Alloc<'_>,
    push: impl FnMut(Part),
) -> Result<(), &'static str> {
    lints::parts_with_bindings::<K>(outline, text, path, file, marks, rules, base_bindings, alloc, push, crate::work::item_chain)
}

// The CLI's lint hole tests compare complete driver records across batch sizes.
#[cfg(test)]
impl lints::RecordSink<Global> for Record<Global> {
    fn new(name: Name, alloc: Global) -> Self {
        Record::new_in(name, alloc)
    }

    fn finding(&mut self, rule: u16, range: (u32, u32), words: &str) {
        self.find(rule, range, &[words]);
    }

    fn fields(&mut self) -> (&mut Vec<u8, Global>, &[u8], &mut ContentId) {
        (&mut self.payload, &self.messages, &mut self.out)
    }
}

#[cfg(test)]
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; a struct would be built at its one caller")]
pub(crate) fn lint_units_in<S: Split>(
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
    counts: &mut LintCounts,
    did: &mut Vec<Result<(usize, Record<Global>), Why>, Global>,
) -> Result<(), &'static str> {
    lints::lint_units_in::<S, _, _>(cx, items, chain_of, text, path, file, asked, rules, marks, alloc, Global, counts, did)
}

/// Mechanical single-edit fix for a lint finding at file-relative `start..end`, copied into
/// `frame`. Runs only on files that actually produced an auto-fixable lint finding, keeping
/// clean checks at zero cost.
pub(crate) fn fix_at<'f>(
    rule: Rule,
    text: &str,
    start: u32,
    end: u32,
    frame: &'f bstd::mem::Frame,
    scratch: &bstd::mem::Frame,
) -> Result<Option<crate::fix::Change<'f>>, blaze_lint::LintError> {
    if !matches!(rule, Rule::UnusedImport | Rule::UnusedMut | Rule::Renamed | Rule::VariantCount) {
        return Ok(None);
    }
    let erased = blaze_own::Erased::new(scratch);
    let alloc = erased.handle();
    let mut findings = Findings::new_in(alloc);
    let scope = Scope::file(TestBits::NONE, false, false);
    if rule == Rule::UnusedImport {
        blaze_lint::lint_file_imports(text, scope, alloc, &mut findings)?;
    }
    let only = RuleSet::only(&[rule]);
    blaze_lint::lint(&only, &blaze_lint::Unit { text, holes: &[], scope }, alloc, &mut findings)?;
    let want = Span::new(start, end);
    let Some(finding) = findings.list.iter().find(|f| f.range == want) else { return Ok(None) };
    let Some(fix) = findings.fixes_of(finding).first() else { return Ok(None) };
    let edits = findings.edits_of(fix);
    let [edit] = edits else { return Ok(None) };
    let insert = if edit.text.is_empty() {
        ""
    } else {
        frame.alloc_str(findings.text_of(edit))
    };
    Ok(Some(crate::fix::Change {
        start: edit.range.start,
        end: edit.range.end,
        insert,
        reason: blaze_report::frame::words::HelpKind::LintFix,
        args: [rule.name(), ""],
        given: 1,
    }))
}
