//! A file's lint units, from its outline (docs/plan/design/lints-stage.md, "The task"):
//! unit 0 is the file, with its top-level items as holes; unit `i + 1` is the outline's entry
//! `i`, with its direct children as holes. A driver plans a file once, then lints each unit in
//! pre-order with the scope its parent's pass gave it ([`Units::lint_all`] does that in one
//! call, for a caller that has no per-unit records yet).

//!
//! A unit is linted as its OWN text ([`Units::own`]): its bytes with each child's bytes replaced
//! by [`HOLE_MARK`], so what a pass reads is exactly what the unit is, never a child's bytes or
//! length. Its findings' places are places of that own text ([`own_place`]); a printer makes them
//! places of the unit's text today by giving each child before them its length again
//! ([`real_place`], from today's outline), so a child that grows moves no stored place (rule 71).

use blaze_own::{Alloc, DropWith, cap::{String, Vec}};
use blaze_surface::Item;
use blaze_zir::{ItemKind, ZirView};

use crate::{Findings, LintError, LintOutput, Rule, Run, RuleSet, Scope, Scratch, Span, TestBits, Unit, Variants, count, lint_in_scratch};
use crate::engine::{ZirTokens, run_with_zir};

/// What a child item is in its parent's own text ([`Units::own`]): two bytes that are no token
/// of Rust's (the lex skips a hole) and end a line's code with `}` as a child's own last line
/// does, with no newline, so the walks up a unit's lines (comment marks above a site) see the
/// line a child ends on as they saw its `}` before: a line of code that stops them. A child's
/// kind is not marked: no rule reads it (a pass sees a hole as one token, `K::Hole`).
pub const HOLE_MARK: &str = "{}";

/// [`HOLE_MARK`]'s length.
pub const HOLE_MARK_LEN: u32 = crate::low_u32(HOLE_MARK.len());

/// One unit's own text ([`Units::own`]): its bytes, each child's replaced by [`HOLE_MARK`], and
/// the marks' places in it (own-relative, in order). What its key hashes and its pass reads.
pub type OwnUnit<'a> = LintOutput<'a, UnitText>;

#[blaze::linear]
pub struct UnitText {
    pub text: String,
    pub holes: Vec<Span>,
}

impl<'a> DropWith<Alloc<'a>> for UnitText {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { text, holes } = self;
        text.drop_with(alloc);
        holes.drop_with(alloc);
    }
}

impl OwnUnit<'_> {
    /// The unit to lint, in `scope`.
    pub fn unit(&self, scope: Scope) -> Unit<'_> {
        Unit { text: self.text.as_str(), holes: &self.holes, scope }
    }
}

/// `real`, a place of a unit's text (unit-relative) outside its children `holes` (unit-relative,
/// in order), as a place of its own text: each child before it is [`HOLE_MARK_LEN`] bytes. The
/// one map from a unit's text to its own (rule 30): `variant-count`'s sites use it.
pub fn own_place(holes: &[Span], real: u32) -> u32 {
    own_places(holes)(real)
}

/// Map ordered sites in one pass over their unit's child holes.
pub(crate) fn own_places(holes: &[Span]) -> impl FnMut(u32) -> u32 + '_ {
    let mut remaining = holes.iter().peekable();
    let (mut cut, mut marks) = (0u32, 0u32);
    move |real| {
        while let Some(hole) = remaining.next_if(|hole| hole.end <= real) {
            cut = cut.saturating_add(hole.end.saturating_sub(hole.start));
            marks = marks.saturating_add(HOLE_MARK_LEN);
        }
        real.saturating_sub(cut).saturating_add(marks)
    }
}

/// `own`, a place of a unit's own text ([`Units::own`]), as a place of the unit's text whose
/// children are `holes` (unit-relative, in order: today's, from today's outline): each child's
/// mark before it its length again. A place inside a mark is the child's end. `None` when the
/// place is past what a `u32` counts (a stale place, never clamped: rule 3). [`own_place`]'s
/// inverse: `real_place(h, own_place(h, r)) == Some(r)` for every `r` outside the holes.
pub fn real_place(holes: impl IntoIterator<Item = Span>, own: u32) -> Option<u32> {
    let own = i64::from(own);
    // Today's place minus the own place, for the marks passed so far.
    let mut shift = 0i64;
    for hole in holes {
        let width = hole.end.checked_sub(hole.start)?;
        let mark = i64::from(hole.start).checked_sub(shift)?;
        if own >= mark.checked_add(i64::from(HOLE_MARK_LEN))? {
            shift = shift.checked_add(i64::from(width) - i64::from(HOLE_MARK_LEN))?;
            continue;
        }
        if own > mark {
            return Some(hole.end);
        }
        break;
    }
    u32::try_from(own.checked_add(shift)?).ok()
}

/// [`real_place`] of both ends of `own`.
pub fn real_range(holes: &[Span], own: Span) -> Option<Span> {
    Some(Span::new(real_place(holes.iter().copied(), own.start)?, real_place(holes.iter().copied(), own.end)?))
}

/// The direct children of one unit of a file's outline entries `items` (in pre-order, each
/// `end` one past its last descendant): each child's entry index and its range relative to the
/// unit's start, in order. The one walk [`Units::plan`] plans a unit's holes by, and the one a
/// printer gives a stored own place its children's lengths by ([`real_place`]) without planning
/// every unit. An entry out of order stops the walk and is kept in [`ChildHoles::bad`]: the
/// caller refuses it by name (rule 3), never takes the holes before it as all of them.
pub struct ChildHoles<'i> {
    items: &'i [Item],
    base: u32,
    next: usize,
    stop: usize,
    /// Why the walk stopped early, if it did.
    pub bad: Option<LintError>,
}

impl<'i> ChildHoles<'i> {
    /// Unit `unit`'s children (unit 0 the file's top-level entries, unit `i + 1` entry `i`'s).
    /// A unit past the entries has none.
    pub fn of(items: &'i [Item], unit: usize) -> ChildHoles<'i> {
        let (base, next, stop) = match unit.checked_sub(1) {
            None => (0, 0, items.len()),
            Some(entry) => match items.get(entry) {
                Some(item) => (item.range.start, unit, item.end.at().min(items.len())),
                None => (0, 0, 0),
            },
        };
        ChildHoles { items, base, next, stop, bad: None }
    }
}

impl Iterator for ChildHoles<'_> {
    type Item = (usize, Span);

    fn next(&mut self) -> Option<(usize, Span)> {
        if self.next >= self.stop || self.bad.is_some() {
            return None;
        }
        let at = self.next;
        let child = &self.items[at];
        let (Some(start), Some(finish)) = (child.range.start.checked_sub(self.base), child.range.end.checked_sub(self.base)) else {
            self.bad = Some(LintError::BadHole { index: at, hole: Span::new(child.range.start, child.range.end) });
            return None;
        };
        // An entry's `end` is past itself; one that is not would loop, so it is refused.
        let after = child.end.at();
        if after <= at || after > self.stop || finish < start {
            self.bad = Some(LintError::BadHole { index: at, hole: Span::new(start, finish) });
            return None;
        }
        self.next = after;
        Some((at, Span::new(start, finish)))
    }
}

/// One unit: its range of the file, and its children (in [`Units::holes`] and
/// [`Units::children`], the same run of both).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitPlan {
    pub base: u32,
    pub end: u32,
    pub children: Run,
}

/// Every unit of one file, as columns in the caller's allocator.
pub struct Units<'a> {
    pub list: LintOutput<'a, Vec<UnitPlan>>,
    /// Each unit's children's ranges, relative to the unit's `base`, in order.
    // blaze-cli moves this column into PreparedUnits independently of the plan.
    pub holes: LintOutput<'a, Vec<Span>>,
    /// Each unit's children's unit numbers, beside [`Units::holes`].
    pub children: LintOutput<'a, Vec<u32>>,
}

/// What [`Units::lint_all`] tells of one unit as it goes.
#[derive(Clone, Copy, Debug)]
pub struct UnitLinted {
    pub unit: usize,
    pub scope: Scope,
    /// The unit's findings, in the [`Findings`] given.
    pub findings: Run,
    /// The test code the unit's last byte is in.
    pub test_at_end: TestBits,
}

impl<'a> Units<'a> {
    fn try_with_capacity(items: usize) -> Result<Self, LintError> using alloc: Alloc<'a> {
        let units = items.checked_add(1).ok_or(LintError::TooMany)?;
        Ok(Self {
            list: LintOutput::keep(Vec::try_with_capacity(units)?, alloc),
            holes: LintOutput::keep(Vec::try_with_capacity(items)?, alloc),
            children: LintOutput::keep(Vec::try_with_capacity(items)?, alloc),
        })
    }

    /// The units of a file of `len` bytes whose outline's entries are `items` (in pre-order,
    /// each `end` one past its last descendant).
    pub fn plan(items: &[Item], len: usize, alloc: Alloc<'a>) -> Result<Units<'a>, LintError> {
        let Ok(len) = u32::try_from(len) else { return Err(LintError::TooLong { len }) };
        with alloc = alloc {
            let mut units = Self::try_with_capacity(items.len())?;
            // Unit 0 walks the top-level entries; unit `i + 1` the entries from `i + 1` to its
            // `end`, stepping over each child's descendants. Every entry is visited once as a
            // child, so the walks together are bounded by the number of entries.
            let ranges = items.iter().map(|item| (item.range.start, item.range.end));
            for (unit, (base, end)) in core::iter::once((0, len)).chain(ranges).enumerate() {
                let from = count(units.holes.len())?;
                let mut children = ChildHoles::of(items, unit);
                let width = end.checked_sub(base)
                    .ok_or(LintError::BadHole { index: unit, hole: Span::new(base, end) })?;
                let mut previous_end = 0;
                for (entry, hole) in children.by_ref() {
                    if hole.start < previous_end || hole.end > width {
                        return Err(LintError::BadHole { index: entry, hole });
                    }
                    previous_end = hole.end;
                    units.holes.columns_mut().try_push(hole)?;
                    units.children.columns_mut().try_push(count(entry + 1)?)?;
                }
                if let Some(bad) = children.bad {
                    return Err(bad);
                }
                let to = count(units.holes.len())?;
                units.list.columns_mut().try_push(UnitPlan { base, end, children: Run { from, to } })?;
            }
            Ok(units)
        }
    }

    /// Plan file root and item units from a published ZIR forest. ZIR admission
    /// establishes the private topology. Each direct child contributes one hole.
    pub fn plan_zir(view: ZirView<'_>, alloc: Alloc<'a>) -> Result<Self, LintError> {
        let tree = view.item_bp_tree();
        let len = crate::index(tree.len());
        with alloc = alloc {
            let mut units = Self::try_with_capacity(len)?;
            for unit in 0..=len {
                let range = zir_unit_span(view, unit)?;
                let mut child = match unit.checked_sub(1) {
                    None => (!tree.is_empty()).then_some(0),
                    Some(item) => tree.first_child(count(item)?),
                };
                let from = count(units.holes.len())?;
                let mut previous_end = range.start;
                while let Some(item) = child {
                    let child_unit = crate::index(item) + 1;
                    let hole = zir_unit_span(view, child_unit)?;
                    if hole.start < previous_end || hole.end > range.end {
                        return Err(LintError::BadHole { index: child_unit, hole });
                    }
                    units.holes.columns_mut().try_push(Span::new(hole.start - range.start, hole.end - range.start))?;
                    units.children.columns_mut().try_push(count(child_unit)?)?;
                    previous_end = hole.end;
                    child = tree.next_sibling(item);
                }
                let to = count(units.holes.len())?;
                units.list.columns_mut().try_push(UnitPlan { base: range.start, end: range.end, children: Run { from, to } })?;
            }
            Ok(units)
        }
    }

    /// Missing units or stale column ranges have no readable holes.
    pub fn holes_of(&self, unit: usize) -> &[Span] {
        self.list.get(unit).map_or(&[], |plan| holes_in(*plan, &self.holes))
    }

    /// Missing units or stale column ranges have no readable children.
    pub fn children_of(&self, unit: usize) -> &[u32] {
        self.list.get(unit).and_then(|plan| self.children.get(plan.children.range())).unwrap_or(&[])
    }

    /// Unit `at` of `text` (the file the units were planned from), in `scope`.
    pub fn unit<'t>(&'t self, at: usize, text: &'t str, scope: Scope) -> Result<Unit<'t>, LintError> {
        let bad = LintError::BadZirUnit { unit: at };
        let plan = self.list.get(at).ok_or(bad)?;
        Ok(Unit {
            text: text.get(crate::index(plan.base)..crate::index(plan.end)).ok_or(bad)?,
            holes: self.holes.get(plan.children.range()).ok_or(bad)?,
            scope,
        })
    }

    /// Unit `at`'s own text ([`OwnUnit`]) of `text` (the file the units were planned from), in
    /// `alloc`: its bytes between its children, each child one [`HOLE_MARK`]. A hole out of
    /// order, past the unit or inside a character is refused by name (rule 3).
    pub fn own<'b>(&self, at: usize, text: &str, alloc: Alloc<'b>) -> Result<OwnUnit<'b>, LintError> {
        let bad = LintError::BadZirUnit { unit: at };
        let plan = *self.list.get(at).ok_or(bad)?;
        let holes = self.holes.get(plan.children.range()).ok_or(bad)?;
        own_text(plan, holes, text, alloc)
    }

    /// Unit `at`'s parent unit: `None` for the file's (unit 0). From the outline's entries the
    /// units were planned from (`items`).
    pub fn parent_of(items: &[Item], at: usize) -> Option<usize> {
        match at.checked_sub(1) {
            None => None,
            Some(entry) => match items.get(entry)?.parent {
                None => Some(0),
                Some(up) => up.at().checked_add(1),
            },
        }
    }
}

fn zir_unit_span(view: ZirView<'_>, unit: usize) -> Result<Span, LintError> {
    let Some(item) = unit.checked_sub(1) else {
        return Ok(Span::new(0, view.source_len));
    };
    let bad = LintError::BadZirUnit { unit };
    let start = *view.item_file_starts.get(item).ok_or(bad)?;
    let range = view.item_tokens.get(item).ok_or(bad)?;
    if range.start >= range.end {
        return Err(bad);
    }
    let end = view.token_ranges.get(crate::index(range.end) - 1).ok_or(bad)?.end;
    if start > end || end > view.source_len {
        return Err(bad);
    }
    Ok(Span::new(start, end))
}

/// The children of the unit `plan` among a file's units' `holes` ([`Units::holes`]): what
/// [`Units::holes_of`] answers, from the columns alone (borrowed slices a worker can share).
pub fn holes_in<'h>(plan: UnitPlan, holes: &'h [Span]) -> &'h [Span] {
    holes.get(plan.children.range()).unwrap_or(&[])
}

/// The own text ([`OwnUnit`]) of the unit `plan` of `text` with children `holes`
/// ([`holes_in`]), in `alloc`: [`Units::own`] from the columns alone.
pub fn own_text<'b>(plan: UnitPlan, holes: &[Span], text: &str, alloc: Alloc<'b>) -> Result<OwnUnit<'b>, LintError> {
    let whole = text.get(crate::index(plan.base)..crate::index(plan.end)).ok_or(LintError::BadHole { index: 0, hole: Span::new(plan.base, plan.end) })?;
    // Validate before reserving. Disjoint holes cut at most whole.len() bytes.
    let mut cut = 0usize;
    let mut previous = 0;
    for (index, &hole) in holes.iter().enumerate() {
        if hole.start < previous || whole.get(crate::index(hole.start)..crate::index(hole.end)).is_none() {
            return Err(LintError::BadHole { index, hole });
        }
        cut += crate::index(hole.end - hole.start);
        previous = hole.end;
    }
    let size = holes.len().checked_mul(HOLE_MARK.len())
        .and_then(|marks| (whole.len() - cut).checked_add(marks))
        .ok_or(LintError::TooMany)?;
    count(size)?;
    with alloc = alloc {
        let mut result = LintOutput::keep(UnitText { text: String::new(), holes: Vec::new() }, alloc);
        let UnitText { text: own, holes: marks } = result.columns_mut();
        own.try_reserve(size)?;
        marks.try_reserve(holes.len())?;
        let mut from = 0usize;
        for (index, hole) in holes.iter().enumerate() {
            let piece = whole.get(from..crate::index(hole.start)).ok_or(LintError::BadHole { index, hole: *hole })?;
            own.try_push_str(piece)?;
            let start = count(own.len())?;
            own.try_push_str(HOLE_MARK)?;
            marks.try_push(Span::new(start, count(own.len())?))?;
            from = crate::index(hole.end);
        }
        let rest = whole.get(from..).ok_or(LintError::BadHole { index: holes.len(), hole: Span::new(count(from)?, count(whole.len())?) })?;
        own.try_push_str(rest)?;
        count(own.len())?;
        Ok(result)
    }
}

impl<'a> Units<'a> {
    /// Lints every unit of `text` in pre-order, the root in `file`'s scope and each child in the
    /// scope its parent's pass gave it; `each` sees every unit as it is done. The scopes are
    /// kept in `scratch` (emptied first), in `alloc` as the passes' own scratch is.
    pub fn lint_all<'f>(
        &self,
        rules: &RuleSet,
        text: &str,
        file: Scope,
        alloc: Alloc<'f>,
        out: &mut Findings<'f>,
        scratch: &mut Vec<Scope>,
        each: impl FnMut(UnitLinted),
    ) -> Result<(), LintError> {
        self.lint_all_from(rules, text, file, alloc, out, scratch, each, None)
    }

    /// Lint each unit from the prelexed source and items of the ZIR used to plan it. The same
    /// token DFA and rule walk run as in [`Self::lint_all`], with item-relative findings.
    /// Use a published view with the topology and packed token words validated by ZIR.
    /// Here we check the column lengths and source ranges used with this independent plan.
    pub fn lint_all_zir<'f>(
        &self,
        rules: &RuleSet,
        view: ZirView<'_>,
        file: Scope,
        alloc: Alloc<'f>,
        out: &mut Findings<'f>,
        scratch: &mut Vec<Scope>,
        each: impl FnMut(UnitLinted),
    ) -> Result<(), LintError> {
        let bad = LintError::BadZirUnit { unit: 0 };
        let bytes = view.strings.get(..crate::index(view.source_len)).ok_or(bad)?;
        let text = core::str::from_utf8(bytes).map_err(|error| {
            // Plans are in preorder. The last enclosing unit owns the
            // malformed byte, including when it lies in a nested item.
            let offset = error.valid_up_to();
            let unit = self.list.iter().rposition(|plan| {
                crate::index(plan.base) <= offset && offset < crate::index(plan.end)
            }).unwrap_or(0);
            LintError::BadZirUtf8 { unit, cause: error }
        })?;
        let items = view.item_tokens.len();
        if self.list.len() != items + 1 || view.item_parent.len() != items
            || view.item_file_starts.len() != items || view.item_kind.len() != items
            || view.item_sig_tokens.len() != items || view.raw_tokens.len() != view.token_ranges.len()
        {
            return Err(bad);
        }
        self.lint_all_from(rules, text, file, alloc, out, scratch, each, Some(view))
    }

    fn lint_all_from<'f>(
        &self,
        rules: &RuleSet,
        text: &str,
        file: Scope,
        alloc: Alloc<'f>,
        out: &mut Findings<'f>,
        scratch: &mut Vec<Scope>,
        mut each: impl FnMut(UnitLinted),
        view: Option<ZirView<'_>>,
    ) -> Result<(), LintError> {
        let root = self.list.first().ok_or(LintError::BadZirUnit { unit: 0 })?;
        if root.base != 0 || crate::index(root.end) != text.len() {
            return Err(LintError::BadZirUnit { unit: 0 });
        }
        with alloc = alloc {
            scratch.clear();
            scratch.try_resize(self.list.len(), file)?;
        }
        // The file's one fact `variant-count` reads, gathered once for all its units.
        let variants = match rules.runs(Rule::VariantCount) {
            true => Variants::gather(text, alloc)?,
            false => Variants::new_in(alloc),
        };
        let mut pass_scratch = Scratch::new_in(alloc);
        for (at, plan) in self.list.iter().enumerate() {
            let bad = LintError::BadZirUnit { unit: at };
            let mut unit = self.unit(at, text, *scratch.get(at).ok_or(bad)?)?;
            let children = self.children.get(plan.children.range()).ok_or(bad)?;
            let done = if let Some(view) = view {
                if zir_unit_span(view, at)? != Span::new(plan.base, plan.end) {
                    return Err(LintError::BadZirUnit { unit: at });
                }
                if rules.reads_module_bindings()
                    && unit.scope.test == TestBits::NONE
                    && (at == 0 || view.item_kind.get(at - 1) == Some(&ItemKind::Mod.byte()))
                {
                    let bound = crate::module_bindings_zir(view, at);
                    unit.scope = unit.scope.with_module_bindings(bound, at != 0);
                }
                let tokens = ZirTokens::new(view, at, plan.base)?;
                let mut done = with alloc = alloc {
                    run_with_zir(rules, &unit, &mut pass_scratch, out, tokens)?
                };
                crate::finish_scratch(rules, &unit, &variants, plan.base, out, &mut done)?;
                done
            } else {
                if rules.reads_module_bindings() && unit.scope.test == TestBits::NONE && !unit.holes.is_empty() {
                    unit.scope = crate::ModuleBindings::text_scope(unit, at == 0)?;
                }
                lint_in_scratch(rules, &unit, &variants, plan.base, &mut pass_scratch, out)?
            };
            if children.len() != pass_scratch.children().len() {
                return Err(bad);
            }
            for (&child, &given) in children.iter().zip(pass_scratch.children()) {
                *scratch.as_mut_slice().get_mut(crate::index(child)).ok_or(bad)? = given;
            }
            each(UnitLinted { unit: at, scope: unit.scope, findings: done.findings, test_at_end: done.test_at_end });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec;

    use super::{UnitPlan, Units, own_text, real_place};
    use crate::{Findings, LintError, RuleSet, Run, Scope, Span, TestBits};

    #[test]
    fn unit_plan_and_own_text_preserve_allocation_refusal() {
        let empty = blaze_own::Inline::<0>::new();
        let provider = blaze_own::Erased::new(&empty);
        let alloc = provider.handle();
        assert!(matches!(
            Units::plan(&[], 1, alloc),
            Err(LintError::Refused(blaze_own::AllocFailure::Refused { .. }))
        ));
        let plan = UnitPlan { base: 0, end: 1, children: Run { from: 0, to: 0 } };
        assert!(matches!(
            own_text(plan, &[], "x", alloc),
            Err(LintError::Refused(blaze_own::AllocFailure::Refused { .. }))
        ));
    }

    #[test]
    fn stale_plan_rejects_split_utf8_and_unplanned_suffix() {
        let alloc = blaze_own::testing::heap().alloc();
        let units = match Units::plan(&[], 1, alloc) {
            Ok(units) => units,
            Err(error) => panic!("plan single byte: {error:?}"),
        };
        let file = Scope::file(TestBits::NONE, false, false);
        assert!(matches!(units.unit(0, "π", file), Err(LintError::BadZirUnit { unit: 0 })));
        assert!(matches!(units.unit(1, "x", file), Err(LintError::BadZirUnit { unit: 1 })));
        assert!(units.holes_of(usize::MAX).is_empty());
        assert!(units.children_of(usize::MAX).is_empty());
        assert_eq!(Units::parent_of(&[], usize::MAX), None);
        assert_eq!(real_place([Span::new(2, 1)], 5), None);
        let mut out = Findings::new_in(alloc);
        let mut scratch = Vec::new();
        for text in ["π", "ab", ""] {
            let linted = units.lint_all(&RuleSet::ALL, text, file, alloc, &mut out, &mut scratch, |_| {});
            assert_eq!(linted, Err(LintError::BadZirUnit { unit: 0 }));
        }
        with alloc = alloc { scratch.free(); }
        assert!(matches!(units.own(1, "x", alloc), Err(LintError::BadZirUnit { unit: 1 })));
    }

    #[test]
    fn invalid_source_identifies_the_owning_item() {
        let alloc = blaze_own::testing::heap().alloc();
        let zir = crate::tests::parsed_zir("fn a() {} fn b() {}", alloc);
        let mut view = zir.view();
        let units = match Units::plan_zir(view, alloc) {
            Ok(units) => units,
            Err(error) => panic!("plan siblings: {error:?}"),
        };
        view.strings = b"fn a() {} fn \xff() {}";
        let mut out = Findings::new_in(alloc);
        let mut scratch = Vec::new();
        let file = Scope::file(TestBits::NONE, false, false);
        let linted = units.lint_all_zir(&RuleSet::ALL, view, file, alloc, &mut out, &mut scratch, |_| {});
        with alloc = alloc { scratch.free(); }
        let Err(LintError::BadZirUtf8 { unit: 2, cause }) = linted else {
            panic!("expected invalid source in the second item");
        };
        assert_eq!(cause.valid_up_to(), "fn a() {} fn ".len());
        assert_eq!(cause.error_len(), Some(1));
    }

    #[test]
    fn reject_missing_zir_item_column_before_module_scan() {
        let alloc = blaze_own::testing::heap().alloc();
        let zir = crate::tests::parsed_zir("mod μ {}", alloc);
        let mut view = zir.view();
        let units = match Units::plan_zir(view, alloc) {
            Ok(units) => units,
            Err(error) => panic!("plan module: {error:?}"),
        };
        view.item_kind = &[];
        let mut out = Findings::new_in(alloc);
        let mut scratch = Vec::new();
        let file = Scope::file(TestBits::NONE, false, false);
        let linted = units.lint_all_zir(&RuleSet::ALL, view, file, alloc, &mut out, &mut scratch, |_| {});
        with alloc = alloc { scratch.free(); }
        assert_eq!(linted, Err(LintError::BadZirUnit { unit: 0 }));
    }

    #[test]
    fn reject_reversed_hole_before_copying_text() {
        let alloc = blaze_own::testing::heap().alloc();
        let plan = UnitPlan { base: 0, end: 3, children: Run { from: 0, to: 1 } };
        let hole = Span::new(2, 1);
        assert!(matches!(own_text(plan, &[hole], "abc", alloc),
            Err(LintError::BadHole { index: 0, hole: rejected }) if rejected == hole));
    }
}
