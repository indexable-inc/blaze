//! Stage-1 projection of blaze-effects' MarksReader. That crate is outside the
//! bootstrap graph. Keep the declared bound separate from the caller's default.
use blaze_surface::Range;
use blaze_ty::effect_ty::{EffectRow, EffectSet, EffectVar};
use blaze_typeck::zir::Refused;
use blaze_zir::body::machine::CapabilityWord;
use blaze_zir::body::{AttrMeta, DiagKind, EffectEntryKind, EffectRowRef, RowIdx, ZirBodyView, head};

pub(crate) struct Declaration {
    pub effective: EffectRow,
    pub declared: Option<EffectSet>,
}

// Declaration order follows blaze_effects::marks::MarkError::code.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum MarkError {
    ExpectNeedsList,
    UnknownWord,
    RepeatedWord,
    ExpectTwice,
    MarkWithArgs,
    ExactWithBound,
    DeviceHostEffect,
    PureWithEffects,
    CapabilityEffectInRow,
    NestedPointerBound,
}

impl MarkError {
    fn refused(self, range: Range) -> Refused {
        let what = match self {
            Self::ExpectNeedsList => "expect requires a parenthesized list",
            Self::UnknownWord => "unknown effect word",
            Self::RepeatedWord => "repeated effect word",
            Self::ExpectTwice => "repeated exact effect row",
            Self::MarkWithArgs => "invalid arguments to effect bound",
            Self::ExactWithBound => "exact effect row combined with bound",
            Self::DeviceHostEffect => "device declaration includes host-only effects",
            Self::PureWithEffects => "pure fn requires the empty effect row",
            Self::CapabilityEffectInRow => "capabilities belong in using, not in the effect row",
            Self::NestedPointerBound => "nested function pointer effect bounds are unsupported",
        };
        Refused::Form { what, range }
    }
}

#[derive(Default)]
pub(crate) struct Marks {
    error: Option<(MarkError, Range)>,
}

impl Marks {
    // Alias lowering defers some type errors but must never defer a lost contract.
    pub(crate) fn nested_pointer_bound(&mut self, range: Range) -> Refused {
        self.fail(MarkError::NestedPointerBound, range);
        MarkError::NestedPointerBound.refused(range)
    }

    fn fail(&mut self, error: MarkError, range: Range) {
        if self.error.is_none_or(|(prior, _)| error < prior) {
            self.error = Some((error, range));
        }
    }

    pub(crate) fn finish(self) -> Result<(), Refused> {
        match self.error {
            Some((error, range)) => Err(error.refused(range)),
            None => Ok(()),
        }
    }

    pub(crate) fn pointer(
        &mut self,
        view: &ZirBodyView<'_>,
        explicit: bool,
        pure: bool,
        effects: Option<RowIdx>,
    ) -> Result<Option<EffectSet>, Refused> {
        // Stage 2 submits only the first malformed pointer to the item reader.
        if self.error.is_some() {
            return Ok(None);
        }
        let Some(row) = effects else { return Ok(pure.then_some(EffectSet::PURE)) };
        let range = view.site(view.row_range(row.0)?)?;
        let bound = clause(self, view, explicit, pure, Some(view.effect_row(row)?), range)?.0;
        Ok(bound.filter(|_| self.error.is_none()))
    }
}

fn clause(
    marks: &mut Marks,
    view: &ZirBodyView<'_>,
    explicit: bool,
    pure: bool,
    row: Option<EffectRowRef>,
    range: Range,
) -> Result<(Option<EffectSet>, Option<EffectSet>), Refused> {
    let Some(row) = row else { return Ok((pure.then_some(EffectSet::PURE), None)) };
    let mut base = EffectSet::PURE;
    let mut open = row.is_var;
    for &node in view.rows(row.entries)? {
        let entry = view.effect_entry(node)?;
        match entry.kind {
            EffectEntryKind::RowVar => open = true,
            EffectEntryKind::Concrete => {
                let word = view.name_text(entry.name)?.trim();
                let bit = match CapabilityWord::parse(word) {
                    Some(CapabilityWord::Alloc) => Some(EffectSet::ALLOC),
                    Some(CapabilityWord::Fs) => Some(EffectSet::FS),
                    Some(CapabilityWord::Net) => Some(EffectSet::NET),
                    None => EffectSet::from_row_word(word),
                };
                let Some(bit) = bit else {
                    marks.fail(MarkError::UnknownWord, range);
                    return Ok((None, None));
                };
                if base.contains(bit) {
                    marks.fail(MarkError::RepeatedWord, range);
                    return Ok((None, None));
                }
                base = base.union(bit);
            }
        }
    }
    if explicit && base.has_legacy_capability_bits() {
        marks.fail(MarkError::CapabilityEffectInRow, range);
    } else if !base.device_violations().is_pure() {
        marks.fail(MarkError::DeviceHostEffect, range);
    } else if pure && (open || !base.is_pure()) {
        marks.fail(MarkError::PureWithEffects, range);
    }
    if !open {
        return Ok((Some(base), None));
    }
    let bound = if !explicit {
        None
    } else if base.contains(EffectSet::DEVICE) {
        Some(EffectSet::INTRINSIC_MASK.difference(EffectSet::DEVICE_FORBIDDEN))
    } else {
        Some(EffectSet::INTRINSIC_HOST_ALL.union(base))
    };
    Ok((bound, Some(base)))
}

pub(crate) fn pointer(
    view: &ZirBodyView<'_>,
    explicit: bool,
    pure: bool,
    effects: Option<RowIdx>,
) -> Result<Option<EffectSet>, Refused> {
    let mut marks = Marks::default();
    let bound = marks.pointer(view, explicit, pure, effects)?;
    marks.finish()?;
    Ok(bound)
}

fn trusted(text: &str) -> bool {
    let Some(inner) = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return false;
    };
    let inner = inner.trim();
    let Some((key, value)) = inner.strip_suffix(',').unwrap_or(inner).split_once('=') else {
        return false;
    };
    let mut bytes = value.trim().bytes();
    if key.trim() != "trusted" || bytes.next() != Some(b'"') {
        return false;
    }
    let mut nonempty = false;
    while let Some(byte) = bytes.next() {
        match byte {
            b'\\' => {
                if bytes.next().is_none() { return false; }
                nonempty = true;
            }
            b'"' => return nonempty && bytes.next().is_none(),
            b => nonempty |= !b.is_ascii_whitespace(),
        }
    }
    false
}

fn exact_row(text: &str) -> Result<EffectSet, MarkError> {
    let inner = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')'))
        .ok_or(MarkError::ExpectNeedsList)?;
    let mut row = EffectSet::PURE;
    let mut repeated = false;
    let mut words = inner.split(',').map(str::trim).peekable();
    while let Some(word) = words.next() {
        if word.is_empty() && words.peek().is_none() { break; }
        let bit = EffectSet::from_word(word).ok_or(MarkError::UnknownWord)?;
        repeated |= row.contains(bit);
        row = row.union(bit);
    }
    if repeated { return Err(MarkError::RepeatedWord); }
    if !row.device_violations().is_pure() { return Err(MarkError::DeviceHostEffect); }
    Ok(row)
}

pub(crate) fn declaration(
    view: &ZirBodyView<'_>,
    explicit: bool,
    pure: bool,
    mut marks: Marks,
) -> Result<Declaration, Refused> {
    if explicit {
        for diagnostic in view.diags() {
            let diagnostic = diagnostic?;
            if diagnostic.kind == DiagKind::CapabilityInEffectRow {
                marks.fail(MarkError::CapabilityEffectInRow, view.site(diagnostic.range)?);
            }
        }
    }
    let mut range = match view.head_opt(head::EFFECT_ROW) {
        Some(row) => view.site(view.row_range(row)?)?,
        None => Default::default(),
    };
    let (mut bound, open) = clause(&mut marks, view, explicit, pure, view.fn_effect_row()?, range)?;
    let mut exact = None;
    let mut exemptions = EffectSet::PURE;
    for &node in view.rows(view.list(head::ATTRS))? {
        let attr = view.attr(node)?;
        let Some((tool, name)) = view.text_at(attr.path)?.split_once("::") else { continue };
        if tool.trim() != "blaze" { continue; }
        let forbidden = match name.trim() {
            "pure" => EffectSet::HOST_ALL.difference(EffectSet::PURE_BOUND),
            "nopanic" => EffectSet::PANIC,
            "noalloc" => EffectSet::ALLOC,
            "nonblocking" => EffectSet::BLOCK,
            "expect" => {
                range = view.site(attr.path)?;
                let row = match attr.meta {
                    AttrMeta::Tokens => exact_row(view.text_at(attr.args)?),
                    AttrMeta::Path | AttrMeta::KeyValue | AttrMeta::Unsafe => Err(MarkError::ExpectNeedsList),
                };
                match row {
                    Err(error) => marks.fail(error, range),
                    Ok(_) if exact.is_some() => marks.fail(MarkError::ExpectTwice, range),
                    Ok(row) => exact = Some(row),
                }
                continue;
            }
            _ => continue,
        };
        range = view.site(attr.path)?;
        match attr.meta {
            AttrMeta::Path => {}
            AttrMeta::Tokens if trusted(view.text_at(attr.args)?) => exemptions = exemptions.union(forbidden),
            AttrMeta::Tokens | AttrMeta::KeyValue | AttrMeta::Unsafe =>
                marks.fail(MarkError::MarkWithArgs, range),
        }
        let base = bound.unwrap_or(EffectSet::HOST_ALL).difference(forbidden);
        bound = Some(if explicit { base.intrinsic_only() } else { base });
    }
    // MarksReader::finish gives read errors priority over conflicts between valid marks.
    marks.finish()?;
    if exact.is_some() && bound.is_some() {
        return Err(MarkError::ExactWithBound.refused(range));
    }
    let declared = exact.or(bound);
    if let Some(row) = declared {
        if explicit && row.has_legacy_capability_bits() {
            return Err(MarkError::CapabilityEffectInRow.refused(range));
        }
        if !row.union(exemptions).device_violations().is_pure() {
            return Err(MarkError::DeviceHostEffect.refused(range));
        }
    }
    let default = if explicit { EffectSet::EDITION_2026_11_DEFAULT } else { EffectSet::HOST_ALL };
    let effective = match open {
        Some(base) => EffectRow::poly(base, EffectVar(0)),
        None => EffectRow::concrete(declared.unwrap_or(default)),
    };
    Ok(Declaration { effective, declared })
}
