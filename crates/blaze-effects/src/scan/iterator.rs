//! A certified finite iterator decreases its remaining yield count on every
//! successful next. None and unwind must leave the loop before another call.
#![blaze::sans_io]

use blaze_air::{
    AirBodyView, BorrowKind, CastKind, ConstKind, Local, Operand, PlaceId, Range, StmtKind, Unwind,
    Value,
};

use super::air::{LocalSummary, local, rows, writes};
use super::EffectFacts;

pub(super) fn bounded<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    header: usize,
    members: &[usize],
    inside: &[bool],
    summary: &[LocalSummary],
) -> bool {
    let Some((call, prefix)) = rows(body, header).and_then(|block| block.split_last()) else {
        return false;
    };
    let StmtKind::CallPoly {
        callee, witness_args, using_args, args, dest: Some(result), next: Some(next), unwind,
    } = call.kind else {
        return false;
    };
    let in_loop = |b: usize| inside.get(b) == Some(&true);
    if !in_loop(next.index()) || matches!(unwind, Unwind::Cleanup(b) if in_loop(b.index()))
        || !witness_args.is_empty() || !using_args.is_empty()
        || !body.callees.get(callee.index()).is_some_and(|&c| facts.is_iterator_next(c))
    {
        return false;
    }
    let Some(&[arg]) = body.operands.get(args.range()) else { return false };
    let Some(receiver) = local(body, arg) else { return false };
    let Some(option) = local(body, Operand::Copy(result)) else { return false };
    let Some(borrow) = prefix.iter().rev().find(|row| {
        !matches!(row.kind, StmtKind::Nop | StmtKind::TwoPhaseActivate(_))
    }) else {
        return false;
    };
    let StmtKind::BorrowPlace { dest, place, kind: BorrowKind::Mut | BorrowKind::TwoPhase, .. }
        = borrow.kind else {
        return false;
    };
    let Some(iter) = local(body, Operand::Copy(place)) else { return false };
    if local(body, Operand::Copy(dest)) != Some(receiver) || receiver == iter
        || option == iter || option == receiver
        || !body.locals.get(iter.index()).is_some_and(|decl| facts.is_finite_iterator(decl.ty))
        // This borrow accounts for exactly one address. Even a pre-loop
        // alias of the iterator or its receiver could reset progress.
        || summary.get(iter.index()).map(|s| s.addresses) != Some(1)
        || summary.get(receiver.index()).map(|s| s.addresses) != Some(0)
    {
        return false;
    }

    for &b in members {
        let Some(block) = rows(body, b) else { return false };
        for row in block {
            if b == header && (core::ptr::eq(row, call) || core::ptr::eq(row, borrow)) {
                continue;
            }
            if invalidates(body, row.kind, iter, receiver) {
                return false;
            }
        }
    }

    let Some((switch, before)) = rows(body, next.index()).and_then(|block| block.split_last()) else {
        return false;
    };
    let StmtKind::SwitchInt { on, cases, otherwise } = switch.kind else { return false };
    let Some(tag) = local(body, on) else { return false };
    let mut ready = tag == option;
    for row in before {
        if let StmtKind::Assign { dest, value: Value::Discriminant(p) } = row.kind {
            if !ready && local(body, Operand::Copy(dest)) == Some(tag)
                && local(body, Operand::Copy(p)) == Some(option)
            {
                ready = true;
                continue;
            }
        }
        // No indirect store can change the returned option or its tag
        // between next and the branch.
        if !matches!(row.kind, StmtKind::Nop | StmtKind::FakeRead(_)
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_))
            || writes(body, row.kind, option) || (ready && writes(body, row.kind, tag))
        {
            return false;
        }
    }
    let Some(cases) = body.cases.get(cases.range()) else { return false };
    let target = |value| cases.iter().find(|c| c.value == value).map_or(otherwise, |c| c.target);
    ready && !in_loop(target(0).index()) && in_loop(target(1).index())
}

// Other work may use ordinary locals. Reject projected writes, opaque effects
// and casts that could produce SharedToMut even through an unrelated local.
fn invalidates(body: AirBodyView<'_>, stmt: StmtKind, iter: Local, receiver: Local) -> bool {
    let protected = |v: Local| v == iter || v == receiver;
    let place = |p: PlaceId| body.places.get(p.index()).is_none_or(|p| protected(p.local));
    let write = |p| local(body, Operand::Copy(p)).is_none_or(protected);
    let operand = |op| match op {
        Operand::Copy(p) | Operand::Move(p) => place(p),
        Operand::Const(id) => body.consts.get(id.index())
            .is_none_or(|c| matches!(c.kind, ConstKind::StaticAddr(_))),
    };
    let operands = |r: Range| body.operands.get(r.range()).is_none_or(|ops| {
        ops.iter().copied().any(operand)
    });
    match stmt {
        StmtKind::Assign { dest, value } => write(dest) || match value {
            Value::Cast { kind: CastKind::PtrToPtr | CastKind::Transmute
                | CastKind::FromExposedAddr, .. } | Value::ThreadLocalAddr(_) => true,
            Value::Use(op) | Value::Unary { operand: op, .. } | Value::Cast { operand: op, .. }
            | Value::Repeat { operand: op, .. } => operand(op),
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                operand(lhs) || operand(rhs)
            }
            Value::Aggregate { operands: args, .. } | Value::FormatArgs { args, .. } => operands(args),
            Value::RawAddress { place: p, .. } | Value::Len(p) | Value::Discriminant(p) => place(p),
            Value::AlignOf(_) | Value::SizeOf(_) | Value::OffsetOf { .. } => false,
        },
        StmtKind::LoadPlace { dest, place: p } | StmtKind::MovePlace { dest, place: p }
        | StmtKind::BorrowPlace { dest, place: p, .. } => write(dest) || place(p),
        StmtKind::StorePlace { place: p, value } => write(p) || operand(value),
        StmtKind::SetDiscriminant { place: p, .. } | StmtKind::Deinit(p) => write(p),
        StmtKind::MakeClosure { dest, captures, .. } => write(dest) || operands(captures),
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => l == iter,
        StmtKind::CallPoly { .. } | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
        | StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. } | StmtKind::TailCall { .. }
        | StmtKind::Suspend { .. } | StmtKind::Defer(_) => true,
        StmtKind::Assert { msg, cond, .. } => operands(msg) || operand(cond),
        StmtKind::Assume(op) | StmtKind::SwitchInt { on: op, .. }
        | StmtKind::RefineCheck { cond: op, .. } => operand(op),
        StmtKind::Nop | StmtKind::TwoPhaseActivate(_)
        | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume | StmtKind::Unreachable
        | StmtKind::Cancelled | StmtKind::Terminate | StmtKind::FakeRead(_) => false,
    }
}
