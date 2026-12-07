use alloc::vec;
use alloc::vec::Vec;

use crate::{AirFunc, Error, Op, Ty};

fn is_ref(ty: Ty) -> bool {
    matches!(ty, Ty::SharedRef | Ty::MutRef)
}

fn produces(op: Op) -> bool {
    op.binary()
        || matches!(
            op,
            Op::Const
                | Op::Param
                | Op::Neg
                | Op::Not
                | Op::Load
                | Op::LoadPlace
                | Op::Take
                | Op::MovePlace
                | Op::Address
                | Op::BorrowPlace
                | Op::Read
        )
}

fn uses(op: Op, args: &[u32]) -> &[u32] {
    if op.binary() {
        return args;
    }
    match op {
        Op::Neg | Op::Not | Op::Read | Op::Return | Op::Branch => &args[..1],
        Op::Store | Op::StorePlace => &args[1..],
        Op::Write => args,
        _ => &[],
    }
}

pub(crate) fn successors<S>(f: &AirFunc<S>, inst: usize) -> Vec<usize> {
    let a = f.operands(inst);
    match f.ops[inst] {
        Op::Return => Vec::new(),
        Op::Jump => vec![a[0] as usize],
        Op::Branch => vec![a[1] as usize, a[2] as usize],
        _ => vec![inst + 1],
    }
}

pub(crate) fn structure<S>(f: &AirFunc<S>, stage_a: bool) -> Result<(), Error> {
    let n = f.ops.len();
    if n == 0
        || f.flags.len() != n
        || f.tys.len() != n
        || f.data.len() != n
        || f.attrs.len() != n
        || f.locs.len() != n
        || f.block_starts.first() != Some(&0)
        || f.block_starts.len() != f.block_kinds.len()
        || f.block_kinds.iter().any(|kind| *kind > 3)
    {
        return Err(Error::Columns);
    }
    if is_ref(f.return_ty) || f.params.iter().any(|ty| is_ref(*ty) || *ty == Ty::Unit) {
        return Err(Error::Type { inst: 0 });
    }
    let mut offset = 0usize;
    for (i, op) in f.ops.iter().copied().enumerate() {
        if !stage_a && (op as u8) >= 0x80 {
            return Err(Error::Stage { inst: i });
        }
        if f.data[i] as usize != offset {
            return Err(Error::Operand { inst: i });
        }
        offset = offset.checked_add(op.arity()).ok_or(Error::Operand { inst: i })?;
        if offset > f.extra.len() {
            return Err(Error::Operand { inst: i });
        }
        if f.attrs[i] != 0 || f.flags[i] != 0 {
            return Err(Error::Operand { inst: i });
        }
    }
    if offset != f.extra.len() {
        return Err(Error::Columns);
    }
    let mut block_of = vec![0; n];
    for (block, start) in f.block_starts.iter().copied().enumerate() {
        let start = start as usize;
        let end = f.block_starts.get(block + 1).copied().map_or(n, |i| i as usize);
        if start >= end || end > n {
            return Err(Error::Block { inst: start });
        }
        for i in start..end {
            block_of[i] = block;
            if f.ops[i].terminator() != (i == end - 1) {
                return Err(Error::Block { inst: i });
            }
        }
    }
    let nb = f.block_starts.len();
    let mut preds = vec![Vec::new(); nb];
    for block in 0..nb {
        let end = f.block_starts.get(block + 1).copied().map_or(n, |i| i as usize);
        for dest in successors(f, end - 1) {
            if dest >= n || f.block_starts[block_of[dest]] as usize != dest {
                return Err(Error::Block { inst: end - 1 });
            }
            preds[block_of[dest]].push(block);
        }
    }
    // Reachability first: an unreachable predecessor must not make a definition
    // appear to dominate executable code, nor hide malformed dead instructions.
    let mut reachable = vec![false; nb];
    reachable[0] = true;
    loop {
        let mut changed = false;
        for block in 1..nb {
            if !reachable[block] && preds[block].iter().any(|p| reachable[*p]) {
                reachable[block] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut dom = vec![vec![true; nb]; nb];
    dom[0].fill(false);
    dom[0][0] = true;
    loop {
        let mut changed = false;
        for block in 1..nb {
            let mut row = vec![false; nb];
            if reachable[block] {
                row.fill(true);
                for pred in preds[block].iter().copied().filter(|p| reachable[*p]) {
                    for j in 0..nb {
                        row[j] &= dom[pred][j];
                    }
                }
            }
            row[block] = true;
            if dom[block] != row {
                dom[block] = row;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for i in 0..n {
        let op = f.ops[i];
        let a = f.operands(i);
        for v in uses(op, a) {
            let v_usize = *v as usize;
            if v_usize >= n || !produces(f.ops[v_usize]) {
                return Err(Error::Operand { inst: i });
            }
            if !dom[block_of[i]][block_of[v_usize]]
                || (block_of[i] == block_of[v_usize] && v_usize >= i)
            {
                return Err(Error::Dominance { inst: i, value: *v });
            }
        }
        let bad_type = || Error::Type { inst: i };
        if op.binary() {
            let lhs = f.tys[a[0] as usize];
            let rhs = f.tys[a[1] as usize];
            let comparison = matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge);
            let boolean = matches!(op, Op::Eq | Op::Ne | Op::BitAnd | Op::BitOr | Op::BitXor);
            if lhs != rhs
                || (!matches!(lhs, Ty::I64 | Ty::U64) && !(boolean && lhs == Ty::Bool))
                || f.tys[i] != if comparison { Ty::Bool } else { lhs }
            {
                return Err(bad_type());
            }
            continue;
        }
        match op {
            Op::Const => {
                let bits = u64::from(a[0]) | (u64::from(a[1]) << 32);
                if !matches!(f.tys[i], Ty::I64 | Ty::U64)
                    && !(f.tys[i] == Ty::Bool && bits <= 1)
                    && !(f.tys[i] == Ty::Unit && bits == 0)
                {
                    return Err(bad_type());
                }
            }
            Op::Param => {
                if f.params.get(a[0] as usize) != Some(&f.tys[i]) {
                    return Err(bad_type());
                }
            }
            Op::Neg => {
                if f.tys[i] != Ty::I64 || f.tys[a[0] as usize] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::Not => {
                if !matches!(f.tys[i], Ty::Bool | Ty::I64 | Ty::U64) || f.tys[a[0] as usize] != f.tys[i] {
                    return Err(bad_type());
                }
            }
            Op::Load
            | Op::LoadPlace
            | Op::Take
            | Op::MovePlace
            | Op::Store
            | Op::StorePlace
            | Op::Address
            | Op::BorrowPlace
            | Op::Drop
            | Op::DropPlace
            | Op::Live
            | Op::StorageLive
            | Op::Dead
            | Op::StorageDead => {
                let place = f.places.get(a[0] as usize).ok_or(Error::Operand { inst: i })?;
                match op {
                    Op::Load | Op::LoadPlace | Op::Take | Op::MovePlace => {
                        if f.tys[i] != place.ty {
                            return Err(bad_type());
                        }
                    }
                    Op::Store | Op::StorePlace => {
                        if f.tys[i] != Ty::Unit || f.tys[a[1] as usize] != place.ty {
                            return Err(bad_type());
                        }
                    }
                    Op::Address | Op::BorrowPlace => {
                        if !is_ref(f.tys[i]) || place.ty != Ty::I64 {
                            return Err(bad_type());
                        }
                    }
                    _ => {
                        if f.tys[i] != Ty::Unit {
                            return Err(bad_type());
                        }
                    }
                }
            }
            Op::Read => {
                if !is_ref(f.tys[a[0] as usize]) || f.tys[i] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::Write => {
                if f.tys[a[0] as usize] != Ty::MutRef
                    || f.tys[a[1] as usize] != Ty::I64
                    || f.tys[i] != Ty::Unit
                {
                    return Err(bad_type());
                }
            }
            Op::Branch => {
                if f.tys[a[0] as usize] != Ty::Bool || f.tys[i] != Ty::Unit {
                    return Err(bad_type());
                }
            }
            Op::Return => {
                if f.tys[a[0] as usize] != f.return_ty || f.tys[i] != Ty::Unit {
                    return Err(bad_type());
                }
            }
            Op::Nop | Op::Jump => {
                if f.tys[i] != Ty::Unit {
                    return Err(bad_type());
                }
            }
            _ => return Err(Error::Stage { inst: i }),
        }
    }
    Ok(())
}

#[derive(Clone, PartialEq, Eq)]
struct State {
    initialized: Vec<bool>,
    assigned: Vec<bool>,
}

/// Definite initialization is an intersection; assignment is a union. The
/// latter catches an immutable binding assigned again only on a back edge.
pub(crate) fn ownership<S>(f: &AirFunc<S>) -> Result<(), Error> {
    // Reference origins propagate through immutable local reference bindings.
    // A reference with multiple possible origins is deliberately rejected in
    // this rung rather than interpreted using an unverified pointer.
    let n = f.ops.len();
    let mut origins = vec![None; n];
    let mut slot_origins = vec![None; f.places.len()];
    loop {
        let mut changed = false;
        for i in 0..n {
            let a = f.operands(i);
            let origin = match f.ops[i] {
                Op::Address | Op::BorrowPlace => Some(i),
                Op::Load | Op::LoadPlace | Op::Take | Op::MovePlace if is_ref(f.tys[i]) => {
                    slot_origins[a[0] as usize]
                }
                _ => None,
            };
            if origin.is_some() && origins[i] != origin {
                origins[i] = origin;
                changed = true;
            }
            if matches!(f.ops[i], Op::Store | Op::StorePlace) && is_ref(f.tys[a[1] as usize]) {
                if let Some(origin) = origins[a[1] as usize] {
                    let slot = &mut slot_origins[a[0] as usize];
                    if slot.is_some() && *slot != Some(origin) {
                        return Err(Error::Type { inst: i });
                    }
                    if slot.is_none() {
                        *slot = Some(origin);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Backward reference liveness includes local slots, so taking a reference
    // and reading it after a write keeps the loan live across that write.
    let width = n + f.places.len();
    let mut live = vec![vec![false; width]; n];
    loop {
        let mut changed = false;
        for i in (0..n).rev() {
            let mut set = vec![false; width];
            for dest in successors(f, i) {
                for j in 0..width {
                    set[j] |= live[dest][j];
                }
            }
            let a = f.operands(i);
            set[i] = false;
            if matches!(
                f.ops[i],
                Op::Store
                    | Op::StorePlace
                    | Op::Dead
                    | Op::StorageDead
                    | Op::Drop
                    | Op::DropPlace
                    | Op::Live
                    | Op::StorageLive
                    | Op::Take
                    | Op::MovePlace
            ) {
                set[n + a[0] as usize] = false;
            }
            for v in uses(f.ops[i], a) {
                if is_ref(f.tys[*v as usize]) {
                    set[*v as usize] = true;
                }
            }
            if matches!(f.ops[i], Op::Load | Op::LoadPlace | Op::Take | Op::MovePlace)
                && is_ref(f.tys[i])
            {
                set[n + a[0] as usize] = true;
            }
            if set != live[i] {
                live[i] = set;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut states: Vec<Option<State>> = vec![None; n];
    states[0] = Some(State {
        initialized: vec![false; f.places.len()],
        assigned: vec![false; f.places.len()],
    });
    let mut pending = vec![0usize];
    while let Some(i) = pending.pop() {
        let mut state = states[i].clone().ok_or(Error::Operand { inst: i })?;
        let a = f.operands(i);
        let op = f.ops[i];
        let mut loans = Vec::new();
        for (index, active) in live[i].iter().copied().enumerate() {
            if active {
                let origin = if index < n { origins[index] } else { slot_origins[index - n] };
                if let Some(origin) = origin {
                    if !loans.contains(&origin) {
                        loans.push(origin);
                    }
                } else {
                    return Err(Error::Operand { inst: i });
                }
            }
        }
        let access = match op {
            Op::Load | Op::LoadPlace => Some((a[0], false, None)),
            Op::Take | Op::MovePlace => Some((a[0], true, None)),
            Op::Store | Op::StorePlace | Op::Drop | Op::DropPlace | Op::Dead | Op::StorageDead => {
                Some((a[0], true, None))
            }
            Op::Address | Op::BorrowPlace => Some((a[0], f.tys[i] == Ty::MutRef, None)),
            Op::Read | Op::Write => {
                let origin = origins[a[0] as usize].ok_or(Error::Operand { inst: i })?;
                Some((f.operands(origin)[0], op == Op::Write, Some(origin)))
            }
            _ => None,
        };
        if let Some((place, exclusive, own_loan)) = access {
            for loan in loans {
                if Some(loan) != own_loan
                    && f.operands(loan)[0] == place
                    && (exclusive || f.tys[loan] == Ty::MutRef)
                {
                    return Err(Error::BorrowConflict { inst: i, place });
                }
            }
            if matches!(
                op,
                Op::Load
                    | Op::LoadPlace
                    | Op::Take
                    | Op::MovePlace
                    | Op::Address
                    | Op::BorrowPlace
                    | Op::Read
                    | Op::Write
            ) && !state.initialized[place as usize]
            {
                return Err(Error::Uninitialized { inst: i, place });
            }
            if (matches!(op, Op::Address | Op::BorrowPlace) && f.tys[i] == Ty::MutRef)
                || (matches!(op, Op::Store | Op::StorePlace) && state.assigned[place as usize])
            {
                if !f.places[place as usize].mutable {
                    return Err(Error::Immutable { inst: i, place });
                }
            }
        }
        match op {
            Op::Store | Op::StorePlace => {
                state.initialized[a[0] as usize] = true;
                state.assigned[a[0] as usize] = true;
            }
            Op::Live | Op::StorageLive => {
                state.initialized[a[0] as usize] = false;
                state.assigned[a[0] as usize] = false;
            }
            Op::Drop | Op::DropPlace | Op::Dead | Op::StorageDead | Op::Take | Op::MovePlace => {
                state.initialized[a[0] as usize] = false
            }
            _ => (),
        }
        for dest in successors(f, i) {
            match &mut states[dest] {
                None => {
                    states[dest] = Some(state.clone());
                    pending.push(dest);
                }
                Some(old) => {
                    let before = old.clone();
                    for p in 0..f.places.len() {
                        old.initialized[p] &= state.initialized[p];
                        old.assigned[p] |= state.assigned[p];
                    }
                    if *old != before {
                        pending.push(dest);
                    }
                }
            }
        }
    }
    Ok(())
}
