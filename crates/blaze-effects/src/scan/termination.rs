//! A header bound can justify only one arithmetic update or slice trim
//! per traversal. Further updates need their own checks.
#![blaze::sans_io]

use blaze_air::{
    AirBodyView, BinOp, Local, Operand, PlaceId, Proj, Statement, StmtKind, UnOp, Unwind, Value,
};
use blaze_own::{Alloc, cap::Vec};

use super::air::{LocalSummary, length_root, local, rows, scalar, shrink_amount, unsigned_width, writes};
use super::loops::Graph;
use super::{EffectFacts, Exit, Step, append, guard, iterator};

fn place(op: Operand) -> Option<PlaceId> {
    match op {
        Operand::Copy(p) | Operand::Move(p) => Some(p),
        Operand::Const(_) => None,
    }
}

fn definition<'a>(
    body: AirBodyView<'_>, before: &'a [Statement], v: Local, summary: &[LocalSummary],
) -> Option<(&'a [Statement], Value)> {
    let slot = summary.get(v.index())?;
    if slot.addresses != 0 || !slot.written {
        return None;
    }
    let i = before.iter().rposition(|s| writes(body, s.kind, v))?;
    let stmt = before.get(i)?.kind;
    let (dest, val) = if let StmtKind::BorrowPlace { dest, place, .. } = stmt {
        (dest, Value::RawAddress { place, mutable: false })
    } else {
        let Ok(Some(pair)) = super::assignment::<(), ()>(body, stmt) else { return None };
        pair
    };
    (local(body, Operand::Copy(dest)) == Some(v)).then_some((before.get(..i)?, val))
}

#[derive(Clone, Copy)]
struct Rank {
    v: Local,
    slice: bool,
    ascending: bool,
    strict: bool,
    bound: Option<u128>,
    width: u32,
}

fn guard_rank<F: EffectFacts>(
    body: AirBodyView<'_>, facts: &F, header: usize, members: &[usize], inside: &[bool],
    summary: &[LocalSummary],
) -> Option<Rank> {
    let (term, mut prefix) = rows(body, header)?.split_last()?;
    let (mut on, mut positive) = if let StmtKind::SwitchInt { on, cases, otherwise } = term.kind {
        let cases = body.cases.get(cases.range())?;
        let target = |value| cases.iter().find(|c| c.value == value).map_or(otherwise, |c| c.target);
        // A direct integer switch also supplies a lower bound when zero exits.
        let input = local(body, on)?;
        let zero_inside = *inside.get(target(0).index())?;
        if !zero_inside && !prefix.iter().any(|s| writes(body, s.kind, input)) {
            let width = unsigned_width(body, facts, input)?;
            return Some(Rank {
                v: input, slice: false, ascending: false, strict: true, bound: Some(0), width,
            });
        }
        let positive = *inside.get(target(1).index())?;
        if positive == zero_inside {
            return None;
        }
        (on, positive)
    } else if let StmtKind::Assert { cond, expected, next, unwind, .. } = term.kind {
        if !*inside.get(next.index())? || matches!(unwind, Unwind::Cleanup(to) if *inside.get(to.index())?) {
            return None;
        }
        (cond, expected)
    } else {
        return None;
    };
    let (op, lhs, rhs) = loop {
        let (earlier, value) = definition(body, prefix, local(body, on)?, summary)?;
        prefix = earlier;
        if let Value::Binary { op, lhs, rhs } = value {
            break (op, lhs, rhs);
        }
        if let Value::Unary { op: UnOp::Not, operand } = value {
            on = operand;
            positive = !positive;
        } else if let Value::Use(inner) = value {
            on = inner;
        } else {
            return None;
        }
    };
    let invariant = |v: Local| {
        let Some(slot) = summary.get(v.index()) else { return false };
        slot.addresses == 0 && (!slot.written || members.iter().all(|&b| {
            rows(body, b).is_some_and(|r| !r.iter().any(|s| writes(body, s.kind, v)))
        }))
    };
    for (arg, limit, reversed) in [(lhs, rhs, false), (rhs, lhs, true)] {
        let Some(mut v) = local(body, arg) else { continue };
        let bound = scalar(body, limit);
        if bound.is_none() {
            // Per-update assertions must provide a concrete length. Keep
            // whole-loop invariance queries confined to the header switch.
            if matches!(term.kind, StmtKind::Assert { .. }) {
                return None;
            }
            let Some(l) = local(body, limit) else { continue };
            if !invariant(l) {
                let Some((_, Value::Len(p))) = definition(body, prefix, l, summary) else { continue };
                if !invariant(length_root(body, p)?) {
                    continue;
                }
            }
        }
        let mut slice = false;
        if let Some((_, value)) = definition(body, prefix, v, summary) {
            if let Value::Len(p) = value {
                v = length_root(body, p)?;
            } else if let Value::Unary { op: UnOp::PtrMetadata, operand } = value {
                v = local(body, operand)?;
            } else {
                continue;
            }
            slice = true;
        }
        if rows(body, header)?.iter().any(|s| writes(body, s.kind, v)) {
            continue;
        }
        let width = if slice { 0 } else { unsigned_width(body, facts, v)? };
        let (ascending, strict) = if matches!((op, positive), (BinOp::Ne, true) | (BinOp::Eq, false))
            && bound == Some(0)
        {
            (false, true)
        } else if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            (matches!(op, BinOp::Lt | BinOp::Le) ^ reversed ^ !positive,
             matches!(op, BinOp::Lt | BinOp::Gt) == positive)
        } else {
            return None;
        };
        if slice && (ascending || (!strict && !bound.is_some_and(|k| k > 0))) {
            continue;
        }
        return Some(Rank { v, slice, ascending, strict, bound, width });
    }
    None
}

impl Rank {
    fn minimum(self) -> u128 {
        self.bound.unwrap_or(0).saturating_add(u128::from(self.strict))
    }

    fn arithmetic(self, body: AirBodyView<'_>, value: Value, trapped: bool) -> Option<bool> {
        let (Value::Binary { op, lhs, rhs } | Value::CheckedBinary { op, lhs, rhs }) = value
            else { return None };
        if local(body, lhs) != Some(self.v) || self.slice {
            return None;
        }
        let k = scalar(body, rhs)?;
        let max = u128::MAX.checked_shr(u128::BITS.checked_sub(self.width)?)?;
        if k == 0 || k > max {
            return None;
        }
        // Trapping arithmetic makes progress whenever it returns. Only suppress
        // PANIC when the comparison proves the trap impossible.
        let safe = if self.ascending && op == BinOp::Add {
            (self.strict && k == 1) || self.bound.is_some_and(|upper| {
                upper.saturating_sub(u128::from(self.strict)) <= max.strict_sub(k)
            })
        } else if !self.ascending {
            let minimum = self.minimum();
            if op == BinOp::Sub {
                minimum >= k
            } else if minimum > 0 && ((op == BinOp::Shr && k < u128::from(self.width))
                || (op == BinOp::Div && k >= 2))
            {
                true
            } else {
                return None;
            }
        } else {
            return None;
        };
        (safe || trapped).then_some(safe)
    }
}

fn field(body: AirBodyView<'_>, op: Operand, n: u32) -> Option<Local> {
    let p = body.places.get(place(op)?.index())?;
    if p.projection != Some(Proj::Field(n)) {
        return None;
    }
    local(body, Operand::Copy(p.parent?))
}

// An asserted tuple may cross a block boundary only on its normal edge.
// Require a unique predecessor so a bypass cannot reuse an earlier result.
fn checked(
    body: AirBodyView<'_>, rank: Rank, tuple: Local, b: usize, prefix: &[Statement],
    inside: &[bool], graph: &Graph, summary: &[LocalSummary],
) -> Option<Progress> {
    if prefix.iter().any(|s| writes(body, s.kind, tuple)) {
        return None;
    }
    let &[pred] = graph.preds.get(b)?.as_slice() else { return None };
    let (term, earlier) = rows(body, pred)?.split_last()?;
    let StmtKind::Assert { cond, expected: false, next, unwind, .. } = term.kind else {
        return None;
    };
    if next.index() != b || field(body, cond, 1)? != tuple
        || earlier.iter().any(|s| writes(body, s.kind, rank.v))
        || matches!(unwind, Unwind::Cleanup(to) if *inside.get(to.index())?)
    {
        return None;
    }
    let (_, value @ Value::CheckedBinary { .. }) = definition(body, earlier, tuple, summary)? else {
        return None;
    };
    let safe = rank.arithmetic(body, value, true)?;
    Some(Progress::Checked { pred, safe })
}

enum Progress {
    Guarded,
    Shrink(u64),
    Checked { pred: usize, safe: bool },
}

fn step(
    body: AirBodyView<'_>, rank: Rank, b: usize, mut before: Option<&[Statement]>, stmt: StmtKind,
    inside: &[bool], graph: &Graph, summary: &[LocalSummary],
) -> Option<Progress> {
    let (dest, mut value) = if let StmtKind::BorrowPlace { dest, place, .. } = stmt {
        (dest, Value::RawAddress { place, mutable: false })
    } else {
        let Ok(Some(pair)) = super::assignment::<(), ()>(body, stmt) else { return None };
        pair
    };
    if local(body, Operand::Copy(dest)) != Some(rank.v) {
        return None;
    }
    while let Value::Use(op) = value {
        let prefix = before?;
        if let Some(tuple) = field(body, op, 0) {
            if let Some((_, pair @ Value::CheckedBinary { .. })) =
                definition(body, prefix, tuple, summary)
            {
                rank.arithmetic(body, pair, false)?;
                return Some(Progress::Guarded);
            }
            return checked(body, rank, tuple, b, prefix, inside, graph, summary);
        }
        let source = local(body, op)?;
        let Some((earlier, inner)) = definition(body, prefix, source, summary) else {
            return checked(body, rank, source, b, prefix, inside, graph, summary);
        };
        before = Some(earlier);
        value = inner;
    }
    if let Value::RawAddress { place, .. } = value {
        return rank.slice.then_some(Progress::Shrink(shrink_amount(body, place, rank.v)?));
    }
    rank.arithmetic(body, value, false)?;
    Some(Progress::Guarded)
}

pub(super) fn bounded<F: EffectFacts>(
    body: AirBodyView<'_>, facts: &F, header: usize, members: &[usize],
    inside: &[bool], graph: &Graph, incoming: &mut [[bool; 2]], safe: &mut [bool],
    summary: &[LocalSummary],
) -> Step<bool, F> using alloc: Alloc<'_> {
    if iterator::bounded(body, facts, header, members, inside, summary) {
        return Ok(true);
    }
    let Some(rank) = guard_rank(body, facts, header, members, inside, summary) else { return Ok(false) };
    let slot = summary.get(rank.v.index()).ok_or(Exit::LIMIT)?;
    if slot.addresses != 0 && !(rank.slice && slot.only_shrinks) {
        return Ok(false);
    }
    // Visit each block in both possible states. A checked update is still
    // strict after a previous update, but can no longer use the entry bound
    // to discharge its overflow check.
    for &b in members {
        *incoming.get_mut(b).ok_or(Exit::LIMIT)? = [false; 2];
    }
    let mut work = guard(Vec::new(), alloc);
    let mut checks = guard(Vec::new(), alloc);
    append(&mut work, (header, false))?;
    while let Some((b, mut advanced)) = work.pop() {
        let statements = rows(body, b).ok_or(Exit::LIMIT)?;
        // Only the first update can safely follow temporaries. A later one
        // might restore an old value, and would rescan the same prefix.
        let mut first = true;
        for (i, s) in statements.iter().enumerate() {
            if writes(body, s.kind, rank.v) {
                let prefix = if first { statements.get(..i) } else { None };
                first = false;
                let Some(progress) = step(body, rank, b, prefix, s.kind, inside, graph, summary) else {
                    return Ok(false);
                };
                match progress {
                    Progress::Guarded if advanced => return Ok(false),
                    Progress::Shrink(amount) if advanced || u128::from(amount) > rank.minimum() => {
                        // The header bound is too weak or already spent. Require
                        // a fresh assertion whose normal edge is the only way in.
                        if prefix.is_none() {
                            return Ok(false);
                        }
                        let &[pred] = graph.preds.get(b).ok_or(Exit::LIMIT)?.as_slice() else {
                            return Ok(false);
                        };
                        let term = rows(body, pred).and_then(|r| r.last()).ok_or(Exit::LIMIT)?;
                        if !matches!(term.kind, StmtKind::Assert { next, .. } if next.index() == b)
                            || !guard_rank(body, facts, pred, members, inside, summary)
                                .is_some_and(|r| {
                                    r.slice && r.v == rank.v && r.minimum() >= u128::from(amount)
                                })
                        {
                            return Ok(false);
                        }
                    }
                    Progress::Guarded | Progress::Shrink(_) => {}
                    Progress::Checked { pred, safe } => {
                        if safe {
                            append(&mut checks, (b, pred))?;
                        }
                    }
                }
                advanced = true;
            }
        }
        for &to in graph.succs.get(b).ok_or(Exit::LIMIT)?.iter() {
            if !*inside.get(to).ok_or(Exit::LIMIT)? {
                continue;
            }
            if to == header {
                if !advanced {
                    return Ok(false);
                }
            } else {
                let seen = incoming.get_mut(to).and_then(|states| states.get_mut(usize::from(advanced)))
                    .ok_or(Exit::LIMIT)?;
                if !*seen {
                    *seen = true;
                    append(&mut work, (to, advanced))?;
                }
            }
        }
    }
    // Commit only after every path, including every latch, passed.
    for &(b, pred) in checks.iter() {
        if let Some([true, false]) = incoming.get(b) {
            *safe.get_mut(pred).ok_or(Exit::LIMIT)? = true;
        }
    }
    Ok(true)
}
