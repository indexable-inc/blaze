//! Causal and planted-control checks through source lowering and persisted item records.

#![feature(register_tool)]
#![register_tool(blaze)]

mod support;

use support::guarded;
use core::fmt::{self, Write};

use blaze_own::{Alloc, FixedString, Int};
use blaze_sim::{Broken, Config, Planted, Tape, controls, plants};
use blaze_surface::FileItemsView;
use blaze_zir::fingerprint::{
    LeakAbsoluteSpanPolicy, OmitInlineBodyFromSigPolicy, verify_early_cutoff,
    verify_early_cutoff_with, verify_file_items_cutoff,
};
use blaze_zir::{
    Bodies, CutoffPlan, EarlyCutoffStats, Edition, ItemCutoff, ItemDecision, ItemSpan, SpanMap,
    MAGIC, ZirFile, ZirRecord, ZirView, outline_auto_extensions,
};

fn parse(
    text: &str, alloc: Alloc<'static>,
) -> Result<impl core::ops::Deref<Target = ZirFile>, CutoffFailure> {
    let file = outline_auto_extensions(text, Edition::Edition2024, Bodies::Parsed, alloc)
        .map_err(|_| CutoffFailure::Source)?;
    let file = guarded(file, alloc);
    if file.view().outline().errors().next().is_some() {
        return Err(CutoffFailure::Source);
    }
    Ok(file)
}

fn prefix<const N: usize>(source: &mut FixedString<N>, lines: u64) -> fmt::Result {
    source.write_str("// Added above every item.\n")?;
    for _ in 1..lines {
        source.write_char('\n')?;
    }
    Ok(())
}

fn flags_match(decision: &ItemDecision, verdict: ItemCutoff) -> bool {
    let (green, recheck, propagate) = match verdict {
        ItemCutoff::Unchanged => (true, false, false),
        ItemCutoff::BodyOnly => (true, true, false),
        ItemCutoff::SignatureChanged | ItemCutoff::Added => (false, true, true),
        ItemCutoff::Removed => (false, false, true),
    };
    decision.verdict == verdict
        && decision.head_green == green
        && decision.needs_body_recheck == recheck
        && decision.propagates_to_dependents == propagate
}

fn unchanged(count: u64) -> EarlyCutoffStats {
    EarlyCutoffStats { zir_cutoff_unchanged_items: count, ..EarlyCutoffStats::default() }
}

fn stored_items(view: ZirView<'_>) -> Result<FileItemsView<'_>, String> {
    let bytes = view.outline().to_file_items().ok_or("missing source FileItems record")?;
    FileItemsView::read(bytes).map_err(|e| format!("decoding FileItems record: {e:?}"))
}

fn causal_source(edit: Option<(&str, &str, &str)>) -> Result<FixedString<32768>, fmt::Error> {
    let mut source = FixedString::new();
    for number in 0..496 {
        if let (250, Some(("f_250", head, body))) = (number, edit) {
            writeln!(&mut source, "{head} {{ {body} }}")?;
        } else {
            writeln!(&mut source, "pub fn f_{number}() -> usize {{ {number} }}")?;
        }
    }
    for (name, head, body) in [
        ("inlined", "#[inline] pub fn inlined() -> usize", "7"),
        ("computed", "pub const fn computed() -> usize", "8"),
        ("generic_id", "pub fn generic_id<T>(x: T) -> T", "x"),
    ] {
        let (head, body) = match edit {
            Some((target, head, body)) if target == name => (head, body),
            Some(_) | None => (head, body),
        };
        writeln!(&mut source, "{head} {{ {body} }}")?;
    }
    let value = match edit {
        Some(("LIMIT", _, value)) => value,
        Some(_) | None => "42",
    };
    writeln!(&mut source, "pub const LIMIT: usize = {value};")?;
    Ok(source)
}

#[test]
fn causal_500_item_file_line1_edit_and_body_only_and_exported_sig() -> Result<(), String> {
    let alloc = blaze_own::testing::heap().alloc();
    let source = causal_source(None).map_err(|e| format!("formatting source: {e}"))?;
    let old = parse(&source, alloc).map_err(|e| format!("expected 500 valid items: {e}"))?;
    let old_bytes = blaze_format::to_bytes(&*old, blaze_format::Own(alloc));
    let old = old.view();
    assert_eq!(old.item_kind.len(), 500);

    let mut moved_source = FixedString::<32768>::new();
    prefix(&mut moved_source, 100).map_err(|e| format!("formatting prefix: {e}"))?;
    moved_source.write_str(&source).map_err(|e| format!("shifting source: {e}"))?;
    let moved = parse(&moved_source, alloc).map_err(|e| format!("expected valid shifted source: {e}"))?;
    let moved_bytes = blaze_format::to_bytes(&*moved, blaze_format::Own(alloc));
    let moved = moved.view();
    let plan = guarded(with alloc = alloc { verify_early_cutoff(old, moved) }, alloc);
    assert_eq!(plan.stats, unchanged(500));
    assert_eq!(plan.decisions.len(), 500);
    for decision in plan.decisions.iter() {
        assert!(flags_match(decision, ItemCutoff::Unchanged));
        let before = old.span_map()
            .resolve_line_col(decision.old_item.ok_or("missing old item")?, 0)
            .ok_or("missing old location")?;
        let after = moved.span_map()
            .resolve_line_col(decision.new_item.ok_or("missing new item")?, 0)
            .ok_or("missing moved location")?;
        assert_eq!(after, (before.0 + 100, before.1));
    }

    let stored_old = stored_items(
        ZirView::read(&old_bytes).map_err(|e| format!("reading old record: {e:?}"))?,
    )?;
    let stored_moved = stored_items(
        ZirView::read(&moved_bytes).map_err(|e| format!("reading moved record: {e:?}"))?,
    )?;
    let surface = with alloc = alloc { verify_file_items_cutoff(stored_old, stored_moved) };
    assert_eq!(surface, unchanged(500));

    for (name, head, body, verdict) in [
        ("f_250", "pub fn f_250() -> usize", "251", ItemCutoff::BodyOnly),
        ("inlined", "#[inline] pub fn inlined() -> usize", "18", ItemCutoff::SignatureChanged),
        ("computed", "pub const fn computed() -> usize", "19", ItemCutoff::SignatureChanged),
        ("generic_id", "pub fn generic_id<T>(x: T) -> T", "{ x }", ItemCutoff::SignatureChanged),
        ("LIMIT", "", "43", ItemCutoff::SignatureChanged),
        ("f_250", "pub fn f_250() -> u64", "250", ItemCutoff::SignatureChanged),
    ] {
        let edited = causal_source(Some((name, head, body))).map_err(|e| format!("formatting source: {e}"))?;
        let file = parse(&edited, alloc).map_err(|e| format!("expected a valid edit: {e}"))?;
        let new = file.view();
        let plan = guarded(with alloc = alloc { verify_early_cutoff(old, new) }, alloc);
        let mut expected = unchanged(499);
        if verdict == ItemCutoff::BodyOnly {
            expected.zir_cutoff_body_only_items = 1;
        } else {
            expected.zir_cutoff_sig_changed_items = 1;
        }
        assert_eq!(plan.stats, expected, "edit to {name}");
        assert_eq!(plan.decisions.len(), 500);
        for decision in plan.decisions.iter() {
            let item = decision.new_item.ok_or("missing new item")?;
            let expected = if new.item_name_text(item.0.widen_to::<usize>()) == name {
                verdict
            } else {
                ItemCutoff::Unchanged
            };
            assert!(flags_match(decision, expected), "{decision:?} for edit to {name}");
        }
    }
    Ok(())
}

#[derive(Debug)]
enum CutoffFailure {
    Fixture(fmt::Error),
    Source,
    Record,
    SpanLeakedIntoSig,
    MissedExportedBodyPropagation,
    SpanMap,
    Identity,
    UnexpectedDecision,
    ExportsBody,
}

impl fmt::Display for CutoffFailure {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Fixture(error) = self {
            return write!(out, "formatting cutoff fixture: {error}");
        }
        write!(out, "{self:?}")
    }
}

plants! {
    enum CutoffPlant breaks CutoffFailure {
        None,
        LeakAbsoluteSpan => CutoffFailure::SpanLeakedIntoSig,
        OmitInlineBodyFromSig => CutoffFailure::MissedExportedBodyPropagation,
    }
}

struct Fixture {
    name: &'static str,
    head: &'static str,
    exports: bool,
}

const FUNCTIONS: &[Fixture] = &[
    Fixture { name: "ordinary", head: "fn ordinary() -> u32", exports: false },
    Fixture { name: "inlined", head: "#[inline] fn inlined() -> u32", exports: true },
    Fixture { name: "forced", head: "#[inline(always)] fn forced() -> u32", exports: true },
    Fixture { name: "never", head: "#[inline(never)] fn never() -> u32", exports: false },
    Fixture { name: "computed", head: "const fn computed() -> u32", exports: true },
    Fixture { name: "generic", head: "fn generic<T>() -> u32", exports: true },
    Fixture { name: "maybe", head: "#[cfg_attr(unix, inline(always))] fn maybe() -> u32", exports: true },
    Fixture { name: "nested_cfg", head: "#[cfg_attr(unix, cfg_attr(target_pointer_width = \"64\", inline))] fn nested_cfg() -> u32", exports: true },
    Fixture { name: "maybe_never", head: "#[cfg_attr(unix, inline(never))] fn maybe_never() -> u32", exports: false },
    Fixture { name: "argument", head: "fn argument(_: impl Copy) -> u32", exports: true },
];

const OTHER_TARGETS: &[(&str, bool)] = &[
    ("inherited", true), ("concrete", false), ("provided", true), ("LIMIT", true),
];

fn generated(
    value: u64, lines: u64, gap: &str, rotate: usize, edit: Option<&str>,
) -> Result<FixedString<4096>, fmt::Error> {
    let mut source = FixedString::new();
    if lines != 0 {
        prefix(&mut source, lines)?;
    }
    for n in 0..FUNCTIONS.len() {
        let fixture = &FUNCTIONS[(n + rotate) % FUNCTIONS.len()];
        let number = value + u64::from(edit == Some(fixture.name));
        writeln!(&mut source, "{} {{{gap}{number}{gap}}}", fixture.head)?;
    }
    let edit_value = |name| value + u64::from(edit == Some(name));
    writeln!(&mut source, "struct S<T>(T); enum E {{ A = 0, B = 2 }}")?;
    writeln!(&mut source, "const LIMIT: u32 = {};", edit_value("LIMIT"))?;
    writeln!(&mut source, "impl<T> S<T> {{ fn inherited(&self) -> u32 {{ {} }} }}", edit_value("inherited"))?;
    writeln!(&mut source, "impl S<u32> {{ fn concrete(&self) -> u32 {{ {} }} }}", edit_value("concrete"))?;
    writeln!(&mut source, "trait Defaulted {{ fn provided(&self) -> u32 {{ {} }} }}", edit_value("provided"))?;
    Ok(source)
}

fn record_roundtrip(file: &ZirFile, alloc: Alloc<'static>) -> Result<(), CutoffFailure> {
    let bytes = blaze_format::to_bytes(file, blaze_format::Own(alloc));
    let root = blaze_format::open::<ZirRecord>(&bytes).map_err(|_| CutoffFailure::Record)?;
    let view = ZirView::read(&bytes).map_err(|_| CutoffFailure::Record)?;
    let rebuilt = parse(view.outline().source(), alloc)?;
    let encoded = blaze_format::to_bytes(&*rebuilt, blaze_format::Own(alloc));
    if root.magic != MAGIC || view != file.view() || &encoded[..] != &bytes[..] {
        return Err(CutoffFailure::Record);
    }
    Ok(())
}

fn raw_line_col(text: &str, byte: u32) -> (u32, u32) {
    let before = &text.as_bytes()[..byte.widen_to::<usize>()];
    // Both counts are bounded by the u32 byte offset.
    let line = before.iter().filter(|&&b| b == b'\n').count().narrow_or_stop::<u32>() + 1;
    let column = before.iter().rev().take_while(|&&b| b != b'\n').count().narrow_or_stop::<u32>() + 1;
    (line, column)
}

fn check_spans(view: ZirView<'_>, alloc: Alloc<'static>) -> Result<(), CutoffFailure> {
    let borrowed = view.span_map();
    let owned = guarded(with alloc = alloc { SpanMap::from_view(view) }, alloc);
    let outline = view.outline();
    let text = outline.source();
    for item in outline.items() {
        let idx = item.idx();
        let range = item.range();
        let len = range.len();
        if borrowed.item_file_start(idx) != Some(range.start)
            || owned.item_file_start(idx) != Some(range.start)
            || borrowed.item_byte_range(idx) != Some(range)
            || owned.item_byte_range(idx) != Some(range)
            || borrowed.resolve_item_span(idx, ItemSpan { lo: 0, hi: len })
                != Some(ItemSpan { lo: range.start, hi: range.end })
            || owned.resolve_item_span(idx, ItemSpan { lo: 0, hi: len })
                != Some(ItemSpan { lo: range.start, hi: range.end })
        {
            return Err(CutoffFailure::SpanMap);
        }
        for relative in [0, len / 2, len] {
            let abs = range.start + relative;
            let expected = raw_line_col(text, abs);
            if borrowed.line_column(abs) != expected || owned.line_column(abs) != expected
                || borrowed.resolve_line_col(idx, relative) != Some(expected)
                || owned.resolve_line_col(idx, relative) != Some(expected)
            {
                return Err(CutoffFailure::SpanMap);
            }
        }
        let expected = (raw_line_col(text, range.start).0, raw_line_col(text, range.end).0);
        if borrowed.item_line_range(idx) != Some(expected) || owned.item_line_range(idx) != Some(expected) {
            return Err(CutoffFailure::SpanMap);
        }
        // Item-relative spans must never silently escape past the item's own byte range.
        let past_end = len.saturating_add(1);
        if borrowed.resolve_item_span(idx, ItemSpan { lo: 0, hi: past_end }).is_some()
            || owned.resolve_item_span(idx, ItemSpan { lo: 0, hi: past_end }).is_some()
            || borrowed.resolve_line_col(idx, past_end).is_some()
            || owned.resolve_line_col(idx, past_end).is_some()
        {
            return Err(CutoffFailure::SpanMap);
        }
    }
    Ok(())
}

fn decision_items<'a>(
    old: ZirView<'_>, new: ZirView<'a>, decision: &ItemDecision,
) -> Result<&'a str, CutoffFailure> {
    let old_item = decision.old_item.ok_or(CutoffFailure::Identity)?.0.widen_to::<usize>();
    let new_item = decision.new_item.ok_or(CutoffFailure::Identity)?.0.widen_to::<usize>();
    let old_name = old.item_name_text(old_item);
    let new_name = new.item_name_text(new_item);
    if old_name != new_name || old.item_kind[old_item] != new.item_kind[new_item]
        || old.item_identity_key(old_item) != decision.identity
        || new.item_identity_key(new_item) != decision.identity
    {
        return Err(CutoffFailure::Identity);
    }
    Ok(new_name)
}

fn edited_decisions(
    base: ZirView<'_>, edited: ZirView<'_>, plan: &CutoffPlan, name: &str, exports: bool,
) -> Result<(), CutoffFailure> {
    let target_item = (0..edited.item_kind.len())
        .find(|&i| edited.item_name_text(i) == name)
        .ok_or(CutoffFailure::Source)?;
    let is_ancestor = |candidate: usize| {
        let mut parent = edited.item_parent[target_item];
        while parent != blaze_zir::NONE {
            if parent.widen_to::<usize>() == candidate {
                return true;
            }
            parent = edited.item_parent[parent.widen_to::<usize>()];
        }
        false
    };
    let mut expected = EarlyCutoffStats::default();
    let target_verdict = if exports {
        ItemCutoff::SignatureChanged
    } else {
        ItemCutoff::BodyOnly
    };
    for decision in plan.decisions.iter() {
        let _ = decision_items(base, edited, decision)?;
        let new_idx = decision.new_item.ok_or(CutoffFailure::Identity)?.0.widen_to::<usize>();
        let verdict = if new_idx == target_item {
            target_verdict
        } else if is_ancestor(new_idx) {
            // An enclosing `impl`/`trait` container's body range encloses the edited method,
            // while its exported head/signature remains green (no dependent propagation).
            ItemCutoff::BodyOnly
        } else {
            ItemCutoff::Unchanged
        };
        match verdict {
            ItemCutoff::Unchanged => expected.zir_cutoff_unchanged_items += 1,
            ItemCutoff::BodyOnly => expected.zir_cutoff_body_only_items += 1,
            ItemCutoff::SignatureChanged => expected.zir_cutoff_sig_changed_items += 1,
            ItemCutoff::Added => expected.zir_cutoff_added_items += 1,
            ItemCutoff::Removed => expected.zir_cutoff_removed_items += 1,
        }
        if !flags_match(decision, verdict) {
            return Err(if verdict == ItemCutoff::SignatureChanged && decision.head_green {
                CutoffFailure::MissedExportedBodyPropagation
            } else {
                CutoffFailure::UnexpectedDecision
            });
        }
    }
    if plan.stats != expected || plan.decisions.len() != base.item_kind.len() {
        return Err(CutoffFailure::UnexpectedDecision);
    }
    Ok(())
}

fn case(tape: &Tape, plant: impl Planted<CutoffPlant>) -> Result<(), CutoffFailure> {
    let alloc = blaze_own::testing::heap().alloc();
    let value = tape.below(1000, "initial value");
    let lines = tape.below(100, "prefix lines") + 1;
    let gap = *tape.one_of(&[" ", "\n\t", " /* café */ ", " // moved\n"], "body token gap");
    // The tape draws below the fixture count, which fits in usize.
    let rotate = tape.below(FUNCTIONS.len().widen_to::<u64>(), "sibling rotation").narrow_or_stop::<usize>();
    let old = generated(value, 0, " ", 0, None).map_err(CutoffFailure::Fixture)?;
    let old = parse(&old, alloc)?;
    let moved = generated(value, lines, gap, rotate, None).map_err(CutoffFailure::Fixture)?;
    let moved = parse(&moved, alloc)?;
    for file in [&*old, &*moved] {
        record_roundtrip(file, alloc)?;
        check_spans(file.view(), alloc)?;
    }
    let old = old.view();
    let moved = moved.view();
    let plan = guarded(with alloc = alloc {
        if plant.has(CutoffPlant::LeakAbsoluteSpan) {
            verify_early_cutoff_with::<LeakAbsoluteSpanPolicy>(old, moved)
        } else {
            verify_early_cutoff(old, moved)
        }
    }, alloc);
    if plan.decisions.len() != old.item_kind.len() {
        return Err(CutoffFailure::Identity);
    }
    for decision in plan.decisions.iter() {
        decision_items(old, moved, decision)?;
        if !flags_match(decision, ItemCutoff::Unchanged) {
            return Err(CutoffFailure::SpanLeakedIntoSig);
        }
    }
    if plan.stats != unchanged(old.item_kind.len().widen_to::<u64>()) {
        return Err(CutoffFailure::SpanLeakedIntoSig);
    }

    for fixture in FUNCTIONS {
        let item = moved.outline().items().find(|row| row.name() == Some(fixture.name))
            .ok_or(CutoffFailure::Source)?;
        if item.exports_body() != fixture.exports {
            return Err(CutoffFailure::ExportsBody);
        }
    }
    for (name, exports) in OTHER_TARGETS.iter().copied().chain([("S", true), ("E", true)]) {
        let item = moved.outline().items().find(|row| row.name() == Some(name))
            .ok_or(CutoffFailure::Source)?;
        if item.exports_body() != exports {
            return Err(CutoffFailure::ExportsBody);
        }
    }
    // The draw indexes the combined fixture table.
    let target = tape.below((FUNCTIONS.len() + OTHER_TARGETS.len()).widen_to::<u64>(), "body to edit").narrow_or_stop::<usize>();
    let (name, exports) = if let Some(fixture) = FUNCTIONS.get(target) {
        (fixture.name, fixture.exports)
    } else {
        OTHER_TARGETS[target - FUNCTIONS.len()]
    };
    let edited = generated(value, lines, gap, rotate, Some(name)).map_err(CutoffFailure::Fixture)?;
    let edited = parse(&edited, alloc)?;
    record_roundtrip(&edited, alloc)?;
    let edited = edited.view();
    check_spans(edited, alloc)?;
    let plan = guarded(with alloc = alloc {
        if plant.has(CutoffPlant::OmitInlineBodyFromSig) {
            verify_early_cutoff_with::<OmitInlineBodyFromSigPolicy>(moved, edited)
        } else {
            verify_early_cutoff(moved, edited)
        }
    }, alloc);
    edited_decisions(moved, edited, &plan, name, exports)
}

#[test]
fn blaze_sim_fingerprint_cutoff_dst_with_planted_controls() {
    controls(Config::cases(128), |tape, plant: CutoffPlant| case(tape, plant).map_err(Broken::Oracle));
}
