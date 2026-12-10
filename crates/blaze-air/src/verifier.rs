use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::{AirFunc, Error, Op, Ty};

fn is_ref(ty: Ty) -> bool {
    ty.capability()
}

pub(super) fn produces(op: Op) -> bool {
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
                | Op::RawRead
                | Op::RawAddress
                | Op::RefToRaw
                | Op::ArrayEmpty
                | Op::ArrayAppend
                | Op::ArrayRepeat
                | Op::Index
                | Op::Slice
                | Op::Len
                | Op::EnumStart
                | Op::EnumAppend
                | Op::Discriminant
                | Op::Payload
                | Op::CallArg
                | Op::CapabilityValue
                | Op::NewtypePack
                | Op::NewtypeField
        )
}

pub(super) fn uses(op: Op, args: &[u32]) -> &[u32] {
    match op {
        Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Div
        | Op::Rem
        | Op::Eq
        | Op::Ne
        | Op::Lt
        | Op::Le
        | Op::Gt
        | Op::Ge
        | Op::BitAnd
        | Op::BitOr
        | Op::BitXor
        | Op::Shl
        | Op::Shr
        | Op::Write
        | Op::RawWrite
        | Op::ArrayAppend
        | Op::EnumAppend => args,
        Op::Neg
        | Op::Not
        | Op::Read
        | Op::RawRead
        | Op::RefToRaw
        | Op::Return
        | Op::Branch
        | Op::ArrayRepeat
        | Op::Discriminant
        | Op::Payload
        | Op::CapabilityValue
        | Op::NewtypePack
        | Op::NewtypeField => &args[..1],
        Op::Store | Op::StorePlace | Op::Index | Op::SetIndex | Op::Slice => &args[1..],
        Op::CallArg => &args[2..],
        Op::Nop
        | Op::Const
        | Op::Param
        | Op::Load
        | Op::Address
        | Op::Jump
        | Op::Drop
        | Op::Live
        | Op::Dead
        | Op::Take
        | Op::ArrayEmpty
        | Op::Len
        | Op::RawAddress
        | Op::UnsafeEnter
        | Op::UnsafeExit
        | Op::EnumStart
        | Op::LoadPlace
        | Op::BorrowPlace
        | Op::DropPlace
        | Op::StorageLive
        | Op::StorageDead
        | Op::MovePlace => &[],
    }
}

fn successors<S>(f: &AirFunc<S>, inst: usize) -> impl Iterator<Item = usize> {
    let a = f.operands(inst);
    let (first, second) = match f.ops[inst] {
        Op::Return => (None, None),
        Op::Jump => (Some(a[0] as usize), None),
        Op::Branch => (Some(a[1] as usize), Some(a[2] as usize)),
        Op::Nop
        | Op::Const
        | Op::Param
        | Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Div
        | Op::Rem
        | Op::Eq
        | Op::Ne
        | Op::Lt
        | Op::Le
        | Op::Gt
        | Op::Ge
        | Op::BitAnd
        | Op::BitOr
        | Op::BitXor
        | Op::Shl
        | Op::Shr
        | Op::Neg
        | Op::Not
        | Op::Load
        | Op::Store
        | Op::Address
        | Op::Read
        | Op::Write
        | Op::Drop
        | Op::Live
        | Op::Dead
        | Op::Take
        | Op::ArrayEmpty
        | Op::ArrayAppend
        | Op::ArrayRepeat
        | Op::Index
        | Op::SetIndex
        | Op::Slice
        | Op::Len
        | Op::RawAddress
        | Op::RefToRaw
        | Op::RawRead
        | Op::RawWrite
        | Op::UnsafeEnter
        | Op::UnsafeExit
        | Op::EnumStart
        | Op::EnumAppend
        | Op::Discriminant
        | Op::Payload
        | Op::CallArg
        | Op::CapabilityValue
        | Op::NewtypePack
        | Op::NewtypeField
        | Op::LoadPlace
        | Op::StorePlace
        | Op::BorrowPlace
        | Op::DropPlace
        | Op::StorageLive
        | Op::StorageDead
        | Op::MovePlace => (Some(inst + 1), None),
    };
    first.into_iter().chain(second)
}

fn scratch<'a, T>(
    #[blaze::consumes] values: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + use<'a, T>> {
    LinearGuard::new(values, move |values| values.drop_with(alloc))
}

pub(crate) fn structure<S>(f: &AirFunc<S>, stage_a: bool) -> Result<(), Error>
using alloc: Alloc<'_> {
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
    if is_ref(f.return_ty) {
        return Err(Error::EscapingReference { inst: 0 });
    }
    if !(f.return_ty.scalar() || matches!(f.return_ty, Ty::Unit | Ty::Enum(_) | Ty::Newtype(_)))
        || f.params.iter().any(|ty| !ty.scalar() && !matches!(ty, Ty::Capability(_) | Ty::Newtype(_))) {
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
        offset = offset.checked_add(op.arity()).ok_or_else(|| Error::Operand { inst: i })?;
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
    let mut block_of = scratch(Vec::from_elem(0, n), alloc);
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
    let mut preds = LinearGuard::new(
        Vec::with_capacity(nb),
        move |preds: Vec<Vec<usize>>| preds.drop_with_alloc_elems(alloc),
    );
    for _ in 0..nb {
        preds.push(Vec::new());
    }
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
    let mut reachable = scratch(Vec::from_elem(false, nb), alloc);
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
    let cells = nb.checked_mul(nb).ok_or_else(|| Error::Columns)?;
    let mut dom = scratch(Vec::from_elem(true, cells), alloc);
    dom[..nb].fill(false);
    dom[0] = true;
    let mut row = scratch(Vec::from_elem(false, nb), alloc);
    loop {
        let mut changed = false;
        for block in 1..nb {
            row.fill(reachable[block]);
            if reachable[block] {
                for pred in preds[block].iter().copied().filter(|p| reachable[*p]) {
                    for j in 0..nb {
                        row[j] &= dom[pred * nb + j];
                    }
                }
            }
            row[block] = true;
            let current = &mut dom[block * nb..(block + 1) * nb];
            if &*current != row.as_slice() {
                current.copy_from_slice(row.as_slice());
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
            if !dom[block_of[i] * nb + block_of[v_usize]]
                || (block_of[i] == block_of[v_usize] && v_usize >= i)
            {
                return Err(Error::Dominance { inst: i, value: *v });
            }
        }
        let bad_type = || Error::Type { inst: i };
        match op {
            Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Div
            | Op::Rem
            | Op::Eq
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::Shl
            | Op::Shr => {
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
            }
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
            Op::EnumStart => {
                if !matches!(f.tys[i], Ty::Enum(_)) { return Err(bad_type()); }
            }
            Op::EnumAppend => {
                if !matches!(f.tys[i], Ty::Enum(_))
                    || f.tys[a[0] as usize] != f.tys[i]
                    || !(f.tys[a[1] as usize].scalar() || f.tys[a[1] as usize] == Ty::Unit)
                {
                    return Err(bad_type());
                }
            }
            Op::Discriminant | Op::Payload => {
                if !matches!(f.tys[a[0] as usize], Ty::Enum(_))
                    || if op == Op::Discriminant {
                        f.tys[i] != Ty::I64
                    } else {
                        !(f.tys[i].scalar() || f.tys[i] == Ty::Unit)
                    }
                {
                    return Err(bad_type());
                }
            }
            Op::CallArg => {
                let source = f.tys[a[2] as usize];
                let target = f.tys[i];
                if source != target && !matches!((source, target),
                    (Ty::MutNewtypeRef(from), Ty::SharedNewtypeRef(to)) if from == to) {
                    return Err(bad_type());
                }
            }
            Op::CapabilityValue => {
                if !matches!(f.tys[a[0] as usize], Ty::Capability(_)) || f.tys[i] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::NewtypePack => {
                if !matches!(f.tys[i], Ty::Newtype(_)) || f.tys[a[0] as usize] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::NewtypeField => {
                if !matches!(f.tys[a[0] as usize], Ty::Newtype(_)) || f.tys[i] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::ArrayEmpty => {
                if f.tys[i] != Ty::Array(0) { return Err(bad_type()); }
            }
            Op::ArrayAppend => {
                let Ty::Array(len) = f.tys[a[0] as usize] else { return Err(bad_type()); };
                if len.checked_add(1).map(Ty::Array) != Some(f.tys[i]) || f.tys[a[1] as usize] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::ArrayRepeat => {
                if f.tys[i] != Ty::Array(a[1]) || f.tys[a[0] as usize] != Ty::I64 { return Err(bad_type()); }
            }
            Op::Index | Op::SetIndex | Op::Slice | Op::Len => {
                let place = f.places.get(a[0] as usize).ok_or_else(|| Error::Operand { inst: i })?;
                if !matches!(place.ty, Ty::Array(_) | Ty::Slice | Ty::MutSlice) { return Err(bad_type()); }
                for value in if op == Op::Len { &a[1..1] } else if op == Op::Slice { &a[1..] } else { &a[1..2] } {
                    if !matches!(f.tys[*value as usize], Ty::I64 | Ty::U64) { return Err(bad_type()); }
                }
                if (op == Op::Index && f.tys[i] != Ty::I64)
                    || (op == Op::SetIndex && (f.tys[i] != Ty::Unit || f.tys[a[2] as usize] != Ty::I64 || place.ty == Ty::Slice))
                    || (op == Op::Slice && (!matches!(place.ty, Ty::Array(_)) || !matches!(f.tys[i], Ty::Slice | Ty::MutSlice)))
                    || (op == Op::Len && f.tys[i] != Ty::U64)
                {
                    return Err(bad_type());
                }
            }
            Op::RefToRaw => {
                if !matches!((f.tys[a[0] as usize], f.tys[i]),
                    (Ty::SharedRef | Ty::MutRef, Ty::RawConst) | (Ty::MutRef, Ty::RawMut)) {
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
            Op::Load | Op::LoadPlace | Op::Take | Op::MovePlace => {
                let place = f.places.get(a[0] as usize).ok_or_else(|| Error::Operand { inst: i })?;
                if f.tys[i] != place.ty {
                    return Err(bad_type());
                }
            }
            Op::Store | Op::StorePlace => {
                let place = f.places.get(a[0] as usize).ok_or_else(|| Error::Operand { inst: i })?;
                if f.tys[i] != Ty::Unit || f.tys[a[1] as usize] != place.ty {
                    return Err(bad_type());
                }
            }
            Op::Address | Op::BorrowPlace | Op::RawAddress => {
                let place = f.places.get(a[0] as usize).ok_or_else(|| Error::Operand { inst: i })?;
                let correct = if op == Op::RawAddress {
                    place.ty == Ty::I64 && matches!(f.tys[i], Ty::RawConst | Ty::RawMut)
                } else {
                    match (place.ty, f.tys[i]) {
                        (Ty::I64, Ty::SharedRef | Ty::MutRef) => true,
                        (Ty::Newtype(base), Ty::SharedNewtypeRef(id) | Ty::MutNewtypeRef(id)) => base == id,
                        _ => false,
                    }
                };
                if !correct {
                    return Err(bad_type());
                }
            }
            Op::Drop | Op::DropPlace | Op::Live | Op::StorageLive | Op::Dead | Op::StorageDead => {
                let _place = f.places.get(a[0] as usize).ok_or_else(|| Error::Operand { inst: i })?;
                if f.tys[i] != Ty::Unit {
                    return Err(bad_type());
                }
            }
            Op::Read | Op::RawRead => {
                let correct = if op == Op::RawRead { matches!(f.tys[a[0] as usize], Ty::RawConst | Ty::RawMut) }
                    else { matches!(f.tys[a[0] as usize], Ty::SharedRef | Ty::MutRef | Ty::SharedNewtypeRef(_) | Ty::MutNewtypeRef(_)) };
                if !correct || f.tys[i] != Ty::I64 {
                    return Err(bad_type());
                }
            }
            Op::Write | Op::RawWrite => {
                let correct = if op == Op::RawWrite { f.tys[a[0] as usize] == Ty::RawMut }
                    else { matches!(f.tys[a[0] as usize], Ty::MutRef | Ty::MutNewtypeRef(_)) };
                if !correct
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
            Op::Nop | Op::Jump | Op::UnsafeEnter | Op::UnsafeExit => {
                if f.tys[i] != Ty::Unit {
                    return Err(bad_type());
                }
            }
        }
    }
    Ok(())
}

struct State {
    initialized: Vec<bool>,
    assigned: Vec<bool>,
    unsafe_depth: u32,
}

impl State {
    fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            initialized: self.initialized.clone_in(),
            assigned: self.assigned.clone_in(),
            unsafe_depth: self.unsafe_depth,
        }
    }

    fn merge(&mut self, incoming: &Self) -> bool {
        let mut changed = false;
        for i in 0..self.initialized.len() {
            let initialized = self.initialized[i] & incoming.initialized[i];
            let assigned = self.assigned[i] | incoming.assigned[i];
            changed |= self.initialized[i] != initialized || self.assigned[i] != assigned;
            self.initialized[i] = initialized;
            self.assigned[i] = assigned;
        }
        changed
    }
}

impl DropWith<Alloc<'_>> for State {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.initialized.drop_with(alloc);
        self.assigned.drop_with(alloc);
    }
}

/// Definite initialization is an intersection; assignment is a union. The
/// latter catches an immutable binding assigned again only on a back edge.
pub(crate) fn ownership<S>(f: &AirFunc<S>) -> Result<(), Error> using alloc: Alloc<'_> {
    // Reference origins propagate through immutable local reference bindings.
    // A reference with multiple possible origins is deliberately rejected in
    // this rung rather than interpreted using an unverified pointer.
    let n = f.ops.len();
    let mut origins = scratch(Vec::from_elem(None, n), alloc);
    let mut slot_origins = scratch(Vec::from_elem(None, f.places.len()), alloc);
    loop {
        let mut changed = false;
        for i in 0..n {
            let a = f.operands(i);
            let origin = match f.ops[i] {
                Op::Address | Op::BorrowPlace | Op::RawAddress | Op::Slice => Some(i),
                Op::RefToRaw => origins[a[0] as usize],
                Op::CallArg if is_ref(f.tys[i]) => origins[a[2] as usize],
                Op::Load | Op::LoadPlace | Op::Take | Op::MovePlace if is_ref(f.tys[i]) => {
                    slot_origins[a[0] as usize]
                }
                Op::Load
                | Op::LoadPlace
                | Op::Take
                | Op::MovePlace
                | Op::CallArg
                | Op::Nop
                | Op::Const
                | Op::Param
                | Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Div
                | Op::Rem
                | Op::Eq
                | Op::Ne
                | Op::Lt
                | Op::Le
                | Op::Gt
                | Op::Ge
                | Op::BitAnd
                | Op::BitOr
                | Op::BitXor
                | Op::Shl
                | Op::Shr
                | Op::Neg
                | Op::Not
                | Op::Store
                | Op::StorePlace
                | Op::Read
                | Op::Write
                | Op::Jump
                | Op::Branch
                | Op::Return
                | Op::Drop
                | Op::DropPlace
                | Op::Live
                | Op::StorageLive
                | Op::Dead
                | Op::StorageDead
                | Op::ArrayEmpty
                | Op::ArrayAppend
                | Op::ArrayRepeat
                | Op::Index
                | Op::SetIndex
                | Op::Len
                | Op::RawRead
                | Op::RawWrite
                | Op::UnsafeEnter
                | Op::UnsafeExit
                | Op::EnumStart
                | Op::EnumAppend
                | Op::Discriminant
                | Op::Payload
                | Op::CapabilityValue
                | Op::NewtypePack
                | Op::NewtypeField => None,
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
    let width = n.checked_add(f.places.len()).ok_or_else(|| Error::Columns)?;
    let cells = n.checked_mul(width).ok_or_else(|| Error::Columns)?;
    let mut live = scratch(Vec::from_elem(false, cells), alloc);
    let mut set = scratch(Vec::from_elem(false, width), alloc);
    loop {
        let mut changed = false;
        for i in (0..n).rev() {
            set.fill(false);
            for dest in successors(f, i) {
                for j in 0..width {
                    set[j] |= live[dest * width + j];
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
            if matches!(f.ops[i], Op::Index | Op::SetIndex | Op::Len)
                && is_ref(f.places[a[0] as usize].ty)
            {
                set[n + a[0] as usize] = true;
            }
            let current = &mut live[i * width..(i + 1) * width];
            if &*current != set.as_slice() {
                current.copy_from_slice(set.as_slice());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut states = LinearGuard::new(Vec::with_capacity(n), move |states: Vec<Option<State>>| {
        states.drop_with_fn(alloc, |state| {
            if let Some(state) = state {
                state.drop_with(alloc);
            }
        });
    });
    states.push(Some(State {
        initialized: Vec::from_elem(false, f.places.len()),
        assigned: Vec::from_elem(false, f.places.len()),
        unsafe_depth: 0,
    }));
    for _ in 1..n {
        states.push(None);
    }
    let mut pending = scratch(Vec::from_slice(&[0usize]), alloc);
    let mut loans = scratch(Vec::with_capacity(n), alloc);
    while let Some(i) = pending.pop() {
        let mut state = LinearGuard::new(
            states[i].as_ref().ok_or_else(|| Error::Operand { inst: i })?.clone_in(),
            move |state: State| state.drop_with(alloc),
        );
        let a = f.operands(i);
        let op = f.ops[i];
        match op {
            Op::UnsafeEnter => {
                state.unsafe_depth = state.unsafe_depth.checked_add(1).filter(|depth| *depth as usize <= n)
                    .ok_or_else(|| Error::Unsafe { inst: i })?;
            }
            Op::UnsafeExit => {
                state.unsafe_depth = state.unsafe_depth.checked_sub(1).ok_or_else(|| Error::Unsafe { inst: i })?;
            }
            Op::RawRead | Op::RawWrite if state.unsafe_depth == 0 => return Err(Error::Unsafe { inst: i }),
            Op::RawRead
            | Op::RawWrite
            | Op::Nop
            | Op::Const
            | Op::Param
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Div
            | Op::Rem
            | Op::Eq
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::Shl
            | Op::Shr
            | Op::Neg
            | Op::Not
            | Op::Load
            | Op::Store
            | Op::Address
            | Op::Read
            | Op::Write
            | Op::Jump
            | Op::Branch
            | Op::Return
            | Op::Drop
            | Op::Live
            | Op::Dead
            | Op::Take
            | Op::ArrayEmpty
            | Op::ArrayAppend
            | Op::ArrayRepeat
            | Op::Index
            | Op::SetIndex
            | Op::Slice
            | Op::Len
            | Op::RawAddress
            | Op::RefToRaw
            | Op::EnumStart
            | Op::EnumAppend
            | Op::Discriminant
            | Op::Payload
            | Op::CallArg
            | Op::CapabilityValue
            | Op::NewtypePack
            | Op::NewtypeField
            | Op::LoadPlace
            | Op::StorePlace
            | Op::BorrowPlace
            | Op::DropPlace
            | Op::StorageLive
            | Op::StorageDead
            | Op::MovePlace => (),
        }
        loans.clear();
        for (index, active) in live[i * width..(i + 1) * width].iter().copied().enumerate() {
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
            Op::Store | Op::StorePlace | Op::Drop | Op::DropPlace | Op::Dead | Op::StorageDead | Op::Live | Op::StorageLive => {
                Some((a[0], true, None))
            }
            Op::Address | Op::BorrowPlace | Op::RawAddress | Op::Slice => Some((a[0], f.tys[i].exclusive(), None)),
            Op::Read | Op::Write | Op::RawRead | Op::RawWrite => {
                let origin = origins[a[0] as usize].ok_or_else(|| Error::Operand { inst: i })?;
                Some((f.operands(origin)[0], matches!(op, Op::Write | Op::RawWrite), Some(origin)))
            }
            Op::Index | Op::SetIndex | Op::Len => {
                let place = a[0] as usize;
                if !state.initialized[place] { return Err(Error::Uninitialized { inst: i, place: a[0] }); }
                if is_ref(f.places[place].ty) {
                    let origin = slot_origins[place].ok_or_else(|| Error::Operand { inst: i })?;
                    Some((f.operands(origin)[0], op == Op::SetIndex, Some(origin)))
                } else { Some((a[0], op == Op::SetIndex, None)) }
            }
            Op::Nop
            | Op::Const
            | Op::Param
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Div
            | Op::Rem
            | Op::Eq
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::Shl
            | Op::Shr
            | Op::Neg
            | Op::Not
            | Op::Jump
            | Op::Branch
            | Op::Return
            | Op::ArrayEmpty
            | Op::ArrayAppend
            | Op::ArrayRepeat
            | Op::RefToRaw
            | Op::UnsafeEnter
            | Op::UnsafeExit
            | Op::EnumStart
            | Op::EnumAppend
            | Op::Discriminant
            | Op::Payload
            | Op::CallArg
            | Op::CapabilityValue
            | Op::NewtypePack
            | Op::NewtypeField => None,
        };
        if let Some((place, exclusive, own_loan)) = access {
            for loan in loans.iter().copied() {
                if Some(loan) != own_loan
                    && f.operands(loan)[0] == place
                    && (exclusive || f.tys[loan].exclusive())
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
                    | Op::RawAddress
                    | Op::Slice
                    | Op::Read
                    | Op::Write
                    | Op::RawRead
                    | Op::RawWrite
                    | Op::Index
                    | Op::SetIndex
                    | Op::Len
            ) && !state.initialized[place as usize]
            {
                return Err(Error::Uninitialized { inst: i, place });
            }
            if (matches!(op, Op::Address | Op::BorrowPlace | Op::RawAddress | Op::Slice) && f.tys[i].exclusive())
                || matches!(op, Op::Write | Op::RawWrite | Op::SetIndex)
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
            Op::Nop
            | Op::Const
            | Op::Param
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Div
            | Op::Rem
            | Op::Eq
            | Op::Ne
            | Op::Lt
            | Op::Le
            | Op::Gt
            | Op::Ge
            | Op::BitAnd
            | Op::BitOr
            | Op::BitXor
            | Op::Shl
            | Op::Shr
            | Op::Neg
            | Op::Not
            | Op::Load
            | Op::LoadPlace
            | Op::Address
            | Op::BorrowPlace
            | Op::Read
            | Op::Write
            | Op::Jump
            | Op::Branch
            | Op::Return
            | Op::ArrayEmpty
            | Op::ArrayAppend
            | Op::ArrayRepeat
            | Op::Index
            | Op::SetIndex
            | Op::Slice
            | Op::Len
            | Op::RawAddress
            | Op::RefToRaw
            | Op::RawRead
            | Op::RawWrite
            | Op::UnsafeEnter
            | Op::UnsafeExit
            | Op::EnumStart
            | Op::EnumAppend
            | Op::Discriminant
            | Op::Payload
            | Op::CallArg
            | Op::CapabilityValue
            | Op::NewtypePack
            | Op::NewtypeField => (),
        }
        for dest in successors(f, i) {
            let slot = &mut states[dest];
            match slot {
                None => {
                    if let Some(old) = blaze_own::replace_linear(slot, Some(state.clone_in())) {
                        old.drop_with(alloc);
                    }
                    pending.push(dest);
                }
                Some(old) => {
                    if old.unsafe_depth != state.unsafe_depth { return Err(Error::Unsafe { inst: dest }); }
                    if old.merge(&state) {
                        pending.push(dest);
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{StageB, compiler::fixture};

    const SOURCE: &str = "fn f() -> i64 { let mut a = [1, 2]; let b = [3; 2]; a[0] = b[1]; { let s = &mut a[..]; s[0] = 4; } let mut x = a[0]; let p = (&mut x) as *mut i64; unsafe { *p = 5; *p } }";

    fn reject(f: &AirFunc<crate::StageB>, alloc: Alloc<'_>) -> Error {
        let result = with alloc = alloc { f.verify() };
        match result {
            Err(error) => error,
            Ok(_) => panic!("expected verification to fail"),
        }
    }

    fn stage_b<'a>(
        alloc: Alloc<'a>,
    ) -> LinearGuard<AirFunc<StageB>, impl FnOnce(AirFunc<StageB>) + use<'a>> {
        let func = with alloc = alloc {
            fixture(SOURCE).expect("source compiles").lower().expect("source lowers")
        };
        LinearGuard::new(func, move |func| func.drop_with(alloc))
    }

    #[test]
    fn every_new_value_operand_is_structurally_checked() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (op, operand) in [
                (Op::ArrayAppend, 0),
                (Op::ArrayAppend, 1),
                (Op::ArrayRepeat, 0),
                (Op::Index, 1),
                (Op::SetIndex, 1),
                (Op::SetIndex, 2),
                (Op::Slice, 1),
                (Op::Slice, 2),
                (Op::RefToRaw, 0),
                (Op::RawRead, 0),
                (Op::RawWrite, 0),
                (Op::RawWrite, 1),
            ] {
                let mut f = stage_b(alloc);
                let outcome = f.verify()
                    .expect("baseline verifies")
                    .evaluate(&[])
                    .expect("baseline executes");
                let value = outcome.value;
                outcome.drop_with(alloc);
                assert_eq!(value, 5);
                let i = f.ops.iter().position(|candidate| *candidate == op)
                    .expect("operation exists");
                let start = f.data[i] as usize;
                f.extra[start + operand] = u32::MAX;
                assert!(
                    reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Operand { .. })),
                    "{op:?} operand {operand}"
                );
            }
            for op in [
                Op::ArrayAppend, Op::ArrayRepeat, Op::Index, Op::SetIndex,
                Op::Slice, Op::RefToRaw, Op::RawRead, Op::RawWrite,
            ] {
                let mut f = stage_b(alloc);
                let i = f.ops.iter().position(|candidate| *candidate == op)
                    .expect("operation exists");
                let operand = match op {
                    Op::Index | Op::SetIndex | Op::Slice => 1,
                    _ => 0,
                };
                let start = f.data[i] as usize;
                f.extra[start + operand] = i as u32;
                assert!(
                    reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Dominance { .. } | Error::Operand { .. })),
                    "{op:?}"
                );
            }
        }
    }

    #[test]
    fn aggregate_lengths_elements_places_and_mutability_are_checked() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for op in [Op::ArrayEmpty, Op::ArrayAppend, Op::ArrayRepeat] {
                let mut f = stage_b(alloc);
                let i = f.ops.iter().position(|candidate| *candidate == op)
                    .expect("operation exists");
                f.tys[i] = Ty::Array(99);
                assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Type { .. })), "{op:?}");
            }
            for op in [Op::Index, Op::SetIndex, Op::Slice] {
                let mut f = stage_b(alloc);
                let i = f.ops.iter().position(|candidate| *candidate == op)
                    .expect("operation exists");
                let start = f.data[i] as usize;
                f.extra[start] = u32::MAX;
                assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Operand { .. })), "{op:?}");
            }
            let mut f = stage_b(alloc);
            let i = f.ops.iter().position(|op| *op == Op::SetIndex).expect("indexed write");
            let place = f.operands(i)[0] as usize;
            f.places[place].mutable = false;
            assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Immutable { .. })));

            let mut f = stage_b(alloc);
            let i = f.ops.iter().position(|op| *op == Op::ArrayAppend).expect("append");
            let element = f.operands(i)[1] as usize;
            f.tys[element] = Ty::U64;
            assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Type { .. })));
        }
    }

    #[test]
    fn unsafe_scope_and_local_capability_lifetimes_are_verified() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut f = stage_b(alloc);
            let enter = f.ops.iter().position(|op| *op == Op::UnsafeEnter).expect("unsafe entry");
            f.ops[enter] = Op::Nop;
            assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Unsafe { .. })));

            let mut f = stage_b(alloc);
            let read = f.ops.iter().position(|op| *op == Op::RawRead).expect("raw read");
            f.ops[read] = Op::Read;
            assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Type { .. })));

            let mut f = stage_b(alloc);
            let slice = f.ops.iter().position(|op| *op == Op::Slice).expect("slice");
            f.tys[slice] = Ty::Slice;
            for place in f.places.iter_mut() {
                if place.ty == Ty::MutSlice {
                    place.ty = Ty::Slice;
                }
            }
            assert!(reject(&f, alloc).describe(alloc, |error| matches!(error, Error::Type { .. })));

            for source in [
                "fn f() -> i64 { let p: *const i64; { let x = 1; p = &raw const x; } unsafe { *p } }",
                "fn f() -> i64 { let s: &[i64]; { let a = [1]; s = &a[..]; } s[0] }",
                "fn f() -> i64 { let x = 1; let y = 2; let mut p = &raw const x; p = &raw const y; unsafe { *p } }",
            ] {
                let a = fixture(source).expect("lifetime source compiles");
                let error = match a.lower() {
                    Err(error) => error,
                    Ok(stage_b) => {
                        stage_b.drop_with(alloc);
                        panic!("{source}: expected lowering to fail");
                    }
                };
                assert!(error.describe(alloc, |error| matches!(
                    error,
                    Error::BorrowConflict { .. } | Error::Uninitialized { .. } | Error::Type { .. }
                )), "{source}");
            }
        }
    }
}
