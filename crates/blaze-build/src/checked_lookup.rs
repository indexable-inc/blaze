//! Borrow sparse rows from the checker's expression-sorted columns.

use blaze_own::blaze_int::idx;
use blaze_typeck::{AdjustKind, Checked, Def, ExprId, PTy};

/// Check the exclusive end in the source table’s u32 index space before slicing.
pub(crate) fn list<T>(rows: &[T], span: blaze_typeck::List) -> Option<&[T]> {
    let end = span.start.checked_add(span.len)?;
    rows.get(idx(span.start)..idx(end))
}

#[derive(Clone, Copy)]
pub(crate) struct Adjustments<'a> {
    kinds: &'a [AdjustKind],
    targets: &'a [PTy],
}

pub(crate) fn adjustments<'a>(checked: &'a Checked<'_>, expr: ExprId) -> Adjustments<'a> {
    let rows = checked.adjusts.column::<0>();
    let start = rows.partition_point(|&row| row < expr);
    let mut end = start;
    while rows.get(end) == Some(&expr) {
        end += 1;
    }
    Adjustments {
        kinds: checked.adjusts.column::<1>(),
        targets: checked.adjusts.column::<2>(),
    }.prefix(end).suffix(start)
}

impl<'a> Adjustments<'a> {
    pub(crate) fn is_empty(self) -> bool {
        self.kinds.is_empty()
    }

    pub(crate) fn kinds(self) -> &'a [AdjustKind] {
        self.kinds
    }

    pub(crate) fn iter(self) -> impl DoubleEndedIterator<Item = (AdjustKind, PTy)> + 'a {
        self.kinds.iter().copied().zip(self.targets.iter().copied())
    }

    pub(crate) fn first(self) -> Option<(AdjustKind, PTy)> {
        self.iter().next()
    }

    pub(crate) fn last(self) -> Option<(AdjustKind, PTy)> {
        self.iter().next_back()
    }

    pub(crate) fn prefix(self, end: usize) -> Self {
        let end = end.min(self.kinds.len()).min(self.targets.len());
        Self { kinds: self.kinds.split_at(end).0, targets: self.targets.split_at(end).0 }
    }

    pub(crate) fn suffix(self, start: usize) -> Self {
        let start = start.min(self.kinds.len()).min(self.targets.len());
        Self { kinds: self.kinds.split_at(start).1, targets: self.targets.split_at(start).1 }
    }
}

pub(crate) fn expr_def(checked: &Checked<'_>, expr: ExprId) -> Option<Def> {
    let rows = checked.expr_defs.column::<0>();
    let at = rows.partition_point(|&row| row < expr);
    if rows.get(at) != Some(&expr) {
        return None;
    }
    checked.expr_defs.column::<1>().get(at).copied()
}
