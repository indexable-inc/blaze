//! Shared AIR queries for loop and recursive ranking arguments.
#![blaze::sans_io]

use blaze_air::{
    AirBodyView, ConstKind, Local, Operand, PlaceId, PortableTy, Proj, Statement, StmtKind, SuspendKind,
    Value,
};

use blaze_own::{Alloc, LinearGuard, cap::Vec};

use super::{EffectFacts, Exit, Step};
use crate::guard;

pub(super) fn rows<'a>(body: AirBodyView<'a>, block: usize) -> Option<&'a [Statement]> {
    body.statements.get(body.blocks.get(block)?.stmts.range())
}

/// Projections are not interchangeable with the local they are rooted in.
pub(super) fn local(body: AirBodyView<'_>, op: Operand) -> Option<Local> {
    let (Operand::Copy(p) | Operand::Move(p)) = op else { return None };
    let place = body.places.get(p.index())?;
    place.parent.is_none().then_some(place.local)
}

fn portable_width(ty: PortableTy) -> Option<u32> {
    if ty == PortableTy::U8 {
        Some(8)
    } else if ty == PortableTy::U16 {
        Some(16)
    } else if matches!(ty, PortableTy::U32 | PortableTy::Usize) {
        // A shift by 32 can leave a usize unchanged on a 32-bit target.
        Some(32)
    } else if ty == PortableTy::U64 {
        Some(64)
    } else if ty == PortableTy::U128 {
        Some(128)
    } else if let PortableTy::BitInt { signed: false, bits: n @ 1..=128 } = ty {
        Some(u32::from(n))
    } else {
        None
    }
}

pub(super) fn unsigned_width<F: EffectFacts>(
    body: AirBodyView<'_>, _facts: &F, root: Local,
) -> Option<u32> {
    const MAX_CHAIN: usize = 8;
    let mut ty = body.tys.get(body.locals.get(root.index())?.ty)?;
    for _ in 0..MAX_CHAIN {
        let PortableTy::Pattern { base, .. } = ty else { break };
        ty = body.tys.get(base)?;
    }
    // Host widths cannot prove a portable decrease for usize or unresolved types.
    portable_width(ty)
}

pub(super) fn scalar(body: AirBodyView<'_>, op: Operand) -> Option<u128> {
    let Operand::Const(id) = op else { return None };
    let c = body.consts.get(id.index())?;
    let ConstKind::Scalar { bits } = c.kind else { return None };
    if let Some(width) = portable_width(body.tys.get(c.ty)?) {
        if width < 128 && bits >= (1u128 << width) {
            return None;
        }
    }
    Some(bits)
}

pub(super) fn length_root(body: AirBodyView<'_>, id: PlaceId) -> Option<Local> {
    let p = body.places.get(id.index())?;
    if p.parent.is_none() || (p.projection == Some(Proj::Deref)
        && local(body, Operand::Copy(p.parent?)) == Some(p.local))
    {
        return Some(p.local);
    }
    None
}

pub(super) fn shrink_amount(body: AirBodyView<'_>, p: PlaceId, v: Local) -> Option<u64> {
    let sub = body.places.get(p.index())?;
    let Proj::Subslice { from, to, from_end: true } = sub.projection? else { return None };
    ((from > 0 || to > 0) && length_root(body, sub.parent?)? == v)
        .then_some(u64::from(from).checked_add(u64::from(to))?)
}

/// Whole-body facts, including aliases formed before a loop or on another path.
#[derive(Clone, Copy)]
pub(super) struct LocalSummary {
    /// Zero, one, or multiple address-taking sites.
    pub(super) addresses: u8,
    pub(super) only_shrinks: bool,
    pub(super) written: bool,
    pub(super) escaped: bool,
    /// Source of a single, unaliased whole-local borrow definition.
    pub(super) borrow: Option<PlaceId>,
}

pub(super) fn summarize<F: EffectFacts>(
    body: AirBodyView<'_>,
) -> Step<Vec<LocalSummary>, F> using alloc: Alloc<'_> {
    let initial = LocalSummary {
        addresses: 0, only_shrinks: true, written: false, escaped: false, borrow: None,
    };
    let Ok(table) = Vec::try_from_elem(initial, body.locals.len()) else {
        return Err(Exit::LIMIT);
    };
    let mut table = guard(table, alloc);
    for row in body.statements {
        let borrow = if let StmtKind::BorrowPlace { dest, place, .. }
            | StmtKind::Assign { dest, value: Value::RawAddress { place, .. } } = row.kind
        {
            let source = body.places.get(place.index()).ok_or(Exit::LIMIT)?;
            let info = table.get_mut(source.local.index()).ok_or(Exit::LIMIT)?;
            info.addresses = info.addresses.saturating_add(1).min(2);
            info.only_shrinks &= shrink_amount(body, place, source.local).is_some();
            // A subslice exposes elements without exposing the parameter's length.
            if !matches!(source.projection, Some(Proj::Subslice { .. })) {
                info.escaped = true;
                info.borrow = None;
            }
            body.places.get(dest.index()).ok_or(Exit::LIMIT)?.parent.is_none().then_some(place)
        } else {
            None
        };
        visit_writes(body, row.kind, |root| {
            let info = table.get_mut(root.index())?;
            info.borrow = if info.written || info.escaped { None } else { borrow };
            info.written = true;
            Some(())
        }).ok_or(Exit::LIMIT)?;
    }
    Ok(LinearGuard::dismiss(table))
}

pub(super) fn writes(body: AirBodyView<'_>, stmt: StmtKind, root: Local) -> bool {
    let mut found = false;
    visit_writes(body, stmt, |dest| {
        found |= dest == root;
        Some(())
    }).is_none() || found
}

/// Include partial stores, destruction, and replacement of the storage itself.
fn visit_writes(
    body: AirBodyView<'_>, stmt: StmtKind, mut visit: impl FnMut(Local) -> Option<()>,
) -> Option<()> {
    let root = |p: PlaceId| body.places.get(p.index()).map(|place| place.local);
    let mut record = |dest: Local| body.locals.get(dest.index()).and_then(|_| visit(dest));
    match stmt {
        StmtKind::Assign { dest, .. } | StmtKind::BorrowPlace { dest, .. }
        | StmtKind::LoadPlace { dest, .. } | StmtKind::MovePlace { dest, .. }
        | StmtKind::StorePlace { place: dest, .. } | StmtKind::MakeClosure { dest, .. }
        | StmtKind::Suspend { kind: SuspendKind::Do { dest, .. }, .. }
        | StmtKind::SetDiscriminant { place: dest, .. } | StmtKind::DropPlace { place: dest, .. }
        | StmtKind::Deinit(dest) => record(root(dest)?)?,
        StmtKind::DropWith { place, ctx, .. } => {
            record(root(place)?)?;
            record(ctx)?;
        }
        StmtKind::CallPoly { dest, .. } | StmtKind::Intrinsic { dest, .. } => {
            if let Some(p) = dest {
                record(root(p)?)?;
            }
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => record(l)?,
        StmtKind::InlineAsm { outputs, .. } => {
            for &p in body.asm_outputs.get(outputs.range())?.iter().flatten() {
                record(root(p)?)?;
            }
        }
        StmtKind::Nop | StmtKind::TwoPhaseActivate(_) | StmtKind::SwitchInt { .. }
        | StmtKind::Suspend { kind: SuspendKind::Await, .. } | StmtKind::Goto(_)
        | StmtKind::Return | StmtKind::Resume | StmtKind::Unreachable | StmtKind::Assert { .. }
        | StmtKind::Assume(_) | StmtKind::RefineCheck { .. } | StmtKind::Cancelled
        | StmtKind::Terminate | StmtKind::FakeRead(_) | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => {}
    }
    Some(())
}
