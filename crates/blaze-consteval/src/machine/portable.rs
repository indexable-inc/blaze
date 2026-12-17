//! Import only the reachable ground DAG. Ground indices live as long as Codes,
//! but neither an index nor a list offset is part of a pool key.

use core::alloc::Allocator;

use blaze_hash::HashMap;
use blaze_own::{Alloc, AllocFailure, Erased, cap};

use super::{scratch_failure, scratch_vec};
use blaze_ty::unified::{ConstValId, InternPool, MonoKeyId, PoolTyId};
use blaze_typeck::infer::item_key;
use blaze_typeck::{FloatTy, IntTy, ItemKey, List, Mutbl, PNode, PTy, PTys, UintTy};

use crate::Limits;
use crate::error::Refusal;

type Result<T> = core::result::Result<T, Refusal<'static>>;

pub(super) type Imports<A> = HashMap<PTy, PoolTyId, A>;

pub(super) fn node(tys: PTys<'_>, t: PTy) -> Result<PNode> {
    node_and_cost(tys, t).map(|(n, _)| n)
}

fn node_and_cost(tys: PTys<'_>, t: PTy) -> Result<(PNode, u64)> {
    let n = tys.get(t).copied().ok_or(Refusal::Malformed { what: "a type past the ground table" })?;
    // Flat tables can bypass the width constructors. The code adds 128 in u8.
    if let PNode::Int(IntTy::Bits(w)) = n {
        if !IntTy::is_arbitrary_width(w.get()) {
            return Err(Refusal::Malformed { what: "an invalid signed ground integer width" });
        }
    }
    if let PNode::Uint(UintTy::Bits(w)) = n {
        if !UintTy::is_arbitrary_width(w.get()) {
            return Err(Refusal::Malformed { what: "an invalid unsigned ground integer width" });
        }
    }
    // Fixed arity is at most two. Charge the variable part before
    // children_of copies it, including when many nodes share a list.
    let mut cost = 2u64;
    if let PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::Pat(_, l)
    | PNode::Adt(_, l) | PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Opaque(_, l)
    | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. }
    | PNode::Alias { args: l, .. } | PNode::Dynamic(l) | PNode::ExTrait(_, l)
    | PNode::ExProj { args: l, .. } = n {
        if tys.list_at(check_range(l)?).is_none() {
            return Err(Refusal::Malformed { what: "a type list past the ground table" });
        }
        cost += u64::from(l.len);
    }
    Ok((n, cost))
}

// Match PTys::list's 32-bit bound even on hosts with wider indices.
pub(super) fn list_range(list: List) -> Option<core::ops::Range<usize>> {
    let end = list.start.checked_add(list.len)?;
    Some(crate::host_index(list.start)..crate::host_index(end))
}

pub(crate) fn type_list<'t>(tys: PTys<'t>, list: List) -> Option<&'t [PTy]> {
    tys.list_at(list_range(list)?)
}

fn check_range(list: List) -> Result<core::ops::Range<usize>> {
    list_range(list).ok_or(Refusal::Malformed { what: "a ground type list range overflow" })
}

pub(super) enum ValueKind {
    Bool,
    Float,
    FnDef(ItemKey, List),
    Array,
    Tuple,
    Struct,
    Other,
}

pub(super) fn value_kind(node: PNode) -> ValueKind {
    match node {
        PNode::Bool => ValueKind::Bool,
        PNode::Float(_) => ValueKind::Float,
        PNode::FnDef(item, args) => ValueKind::FnDef(item, args),
        PNode::Array(_, _) => ValueKind::Array,
        PNode::Tuple(_) => ValueKind::Tuple,
        PNode::Record(_, _) | PNode::Union(_) | PNode::Adt(_, _) => ValueKind::Struct,
        PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Str | PNode::Never
        | PNode::Ref(_, _) | PNode::OutRef(_) | PNode::Ptr(_, _) | PNode::Slice(_)
        | PNode::Pat(_, _) | PNode::FnPtr(_, _) | PNode::Closure { .. } | PNode::Future(_, _, _)
        | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(_, _)
        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::ExTrait(_, _) | PNode::ExProj { .. } | PNode::ExAuto(_)
        | PNode::Foreign(_) => ValueKind::Other,
    }
}

pub(super) fn intern_bits<A: Allocator + Copy>(
    pool: &mut InternPool<A>, ty: PoolTyId, node: PNode, bits: u128,
) -> ConstValId {
    match value_kind(node) {
        ValueKind::Bool if bits <= 1 => pool.intern_bool(ty, bits != 0),
        ValueKind::Float => pool.intern_float(ty, bits),
        // Invalid bool bit patterns must survive until the evaluator checks them.
        ValueKind::Bool | ValueKind::FnDef(_, _) | ValueKind::Array | ValueKind::Tuple
        | ValueKind::Struct | ValueKind::Other => pool.intern_int(ty, bits),
    }
}

pub(super) fn intern_portable_args<A: Allocator + Copy>(
    pool: &mut InternPool<A>, tys: PTys<'_>, item: ItemKey, args: List, imports: &mut Imports<A>,
) -> Result<MonoKeyId> {
    let range = check_range(args)?;
    // Pool imports run outside the instruction loop. Share one work budget
    // over the argument roots and every child list expanded on their behalf.
    let mut fuel = Limits::DEFAULT.steps.checked_sub(u64::from(args.len))
        .ok_or(Refusal::StepLimit { limit: Limits::DEFAULT.steps })?;
    let args = tys.list_at(range).ok_or(Refusal::Malformed { what: "arguments past the ground table" })?;
    let storage = Erased::new(*imports.allocator());
    let alloc = storage.handle();
    let mut types = scratch_vec(alloc);
    let mut values = scratch_vec(alloc);
    let mut order = scratch_vec(alloc);
    for (i, &arg) in args.iter().enumerate() {
        let value = match node(tys, arg)? {
            PNode::ConstValue { ty, bits } => {
                if ty >= arg {
                    return Err(Refusal::Malformed { what: "a ground type child out of order" });
                }
                let id = import_ty(pool, tys, ty, imports, &mut fuel)?;
                intern_bits(pool, id, node(tys, ty)?, bits)
            }
            // A symbolic argument has no bits. Its typed leaf carries the parameter index.
            PNode::ConstParam(_) => {
                let id = import_ty(pool, tys, arg, imports, &mut fuel)?;
                pool.intern_zst(id)
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(_, _) | PNode::Union(_)
            | PNode::Ref(_, _) | PNode::OutRef(_) | PNode::Ptr(_, _) | PNode::Array(_, _)
            | PNode::Slice(_) | PNode::Pat(_, _) | PNode::Adt(_, _) | PNode::FnDef(_, _)
            | PNode::FnPtr(_, _) | PNode::Closure { .. } | PNode::Future(_, _, _)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(_, _)
            | PNode::Infer | PNode::Error | PNode::Dynamic(_) | PNode::ExTrait(_, _)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {
                let id = import_ty(pool, tys, arg, imports, &mut fuel)?;
                with alloc = alloc { types.try_push(id).map_err(|error| scratch_failure(error.why))?; }
                continue;
            }
        };
        if order.is_empty() {
            let words = args.len() / 32 + usize::from(args.len() % 32 != 0);
            with alloc = alloc { order.try_resize(words, 0u32).map_err(scratch_failure)?; }
        }
        let word = order.get_mut(i / 32).ok_or(Refusal::Malformed { what: "a short argument order bitmap" })?;
        *word |= 1u32 << (i % 32);
        with alloc = alloc { values.try_push(value).map_err(|error| scratch_failure(error.why))?; }
    }
    Ok(pool.intern_mono_key_pooled(item_key(item.0), &types, &values, &order))
}

pub(super) fn intern_portable_ty<A: Allocator + Copy>(
    pool: &mut InternPool<A>, tys: PTys<'_>, t: PTy, imports: &mut Imports<A>,
) -> Result<PoolTyId> {
    let mut fuel = Limits::DEFAULT.steps;
    import_ty(pool, tys, t, imports, &mut fuel)
}

fn import_ty<A: Allocator + Copy>(
    pool: &mut InternPool<A>, tys: PTys<'_>, t: PTy, imports: &mut Imports<A>, fuel: &mut u64,
) -> Result<PoolTyId> {
    if let Some(&id) = imports.get(&t) {
        return Ok(id);
    }
    // children_of provides an infallible Extend sink. Queue edges directly
    // on the traversal stack, retaining any initial allocation refusal.
    struct Children<'a, 'b> {
        stack: &'b mut cap::Vec<(PTy, Option<usize>)>,
        alloc: Alloc<'a>,
        status: core::result::Result<(), AllocFailure>,
    }
    impl Extend<PTy> for Children<'_, '_> {
        fn extend<I: IntoIterator<Item = PTy>>(&mut self, items: I) {
            if self.status.is_ok() {
                self.status = with alloc = self.alloc {
                    self.stack.try_extend_from_iter(items.into_iter().map(|child| (child, None)))
                };
            }
        }
    }
    let storage = Erased::new(*imports.allocator());
    let alloc = storage.handle();
    let mut stack = scratch_vec::<(PTy, Option<usize>)>(alloc);
    let mut ids = scratch_vec::<PoolTyId>(alloc);
    // A finish task replaces its ordered child results by the parent's ID.
    with alloc = alloc { stack.try_push((t, None)).map_err(|error| scratch_failure(error.why))?; }
    while let Some((current, finish)) = stack.pop() {
        if let Some(&id) = imports.get(&current) {
            with alloc = alloc { ids.try_push(id).map_err(|error| scratch_failure(error.why))?; }
            continue;
        }
        let (n, cost) = node_and_cost(tys, current)?;
        let first = if let Some(first) = finish {
            first
        } else {
            *fuel = fuel.checked_sub(cost).ok_or(Refusal::StepLimit { limit: Limits::DEFAULT.steps })?;
            let start = stack.len();
            let mut children = Children { stack: &mut stack, alloc, status: Ok(()) };
            tys.children_of(n, &mut children).map_err(super::ground_failure)?;
            children.status.map_err(scratch_failure)?;
            if stack.len() != start {
                with alloc = alloc {
                    stack.try_push((current, Some(ids.len()))).map_err(|error| scratch_failure(error.why))?;
                }
                let pending = stack.get_mut(start..).ok_or(Refusal::Malformed { what: "missing ground type children" })?;
                if pending.iter().any(|&(child, finish)| finish.is_none() && child >= current) {
                    return Err(Refusal::Malformed { what: "a ground type child out of order" });
                }
                // Pop children in descriptor order before the parent's finish task.
                pending.reverse();
                continue;
            }
            ids.len()
        };
        let args = ids.get(first..).ok_or(Refusal::Malformed { what: "a missing ground type child" })?;
        let id = intern_node(pool, tys, current, n, args);
        if imports.insert(current, id).is_some() {
            return Err(Refusal::Malformed { what: "a ground type imported twice" });
        }
        ids.truncate(first);
        with alloc = alloc { ids.try_push(id).map_err(|error| scratch_failure(error.why))?; }
    }
    match ids.as_slice() {
        [root] => Ok(*root),
        [] | [_, _, ..] => Err(Refusal::Malformed { what: "a ground type without a unique root" }),
    }
}

// Kind numbers follow portable::hash_node. All edges use remappable pool
// handles, including the item of a nominal node. Enum tags fit in one word.
// The byte conversions extract successive low-to-high words, retaining every
// bit of the u64 names, schema hashes and defaults tags and u128 constants.
fn intern_node<A: Allocator + Copy>(
    pool: &mut InternPool<A>, tys: PTys<'_>, t: PTy, n: PNode, children: &[PoolTyId],
) -> PoolTyId {
    fn nominal<A: Allocator + Copy>(
        pool: &mut InternPool<A>, kind: u32, item: ItemKey, args: &[PoolTyId], data: &[u32],
    ) -> PoolTyId {
        let item = pool.intern_ty_item(item_key(item.0), args);
        pool.intern_ty_node(kind, &[item], data)
    }
    let mutability = |m| match m { Mutbl::Not => 0, Mutbl::Mut => 1 };
    let words = |value: u64| {
        let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
        [u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g, h])]
    };
    match n {
        PNode::Bool => pool.intern_ty_primitive(0),
        PNode::Char => pool.intern_ty_primitive(1),
        PNode::Int(i) => pool.intern_ty_node(2, children, &[i.code()]),
        PNode::Uint(u) => pool.intern_ty_node(3, children, &[u.code()]),
        PNode::Float(f) => pool.intern_ty_node(4, children, &[match f {
            FloatTy::F16 => 0,
            FloatTy::F32 => 1,
            FloatTy::F64 => 2,
            FloatTy::F128 => 3,
        }]),
        PNode::Str => pool.intern_ty_primitive(5),
        PNode::Never => pool.intern_ty_primitive(6),
        PNode::Tuple(_) => pool.intern_ty_node(7, children, &[]),
        PNode::Ref(m, _) => pool.intern_ty_node(8, children, &[mutability(m)]),
        PNode::Ptr(m, _) => pool.intern_ty_node(9, children, &[mutability(m)]),
        PNode::Array(_, _) => pool.intern_ty_node(10, children, &[]),
        PNode::Slice(_) => pool.intern_ty_node(11, children, &[]),
        PNode::Adt(k, _) => nominal(pool, 12, k, children, &[]),
        PNode::FnDef(k, _) => nominal(pool, 13, k, children, &[]),
        PNode::FnPtr(_, header) => pool.intern_ty_node(14, children, &[u32::from(header.bits())]),
        PNode::Closure { owner, ordinal, args: _ } => nominal(pool, 15, owner, children, &[ordinal]),
        PNode::Param(i) => pool.intern_ty_node(16, children, &[i]),
        PNode::Alias { trait_, name, args: _ } => nominal(pool, 17, trait_, children, &words(name.0)),
        PNode::Opaque(k, _) => nominal(pool, 18, k, children, &[]),
        PNode::Infer => pool.intern_ty_primitive(19),
        PNode::Error => pool.intern_ty_primitive(20),
        PNode::Future(e, _, _) => pool.intern_ty_node(21, children, &[e.0]),
        PNode::ConstValue { ty: _, bits } => {
            let (lo, hi) = super::scalar_words(bits);
            let [a, b] = words(lo);
            let [c, d] = words(hi);
            pool.intern_ty_node(22, children, &[a, b, c, d])
        }
        PNode::ConstParam(i) => pool.intern_ty_node(23, children, &[i]),
        PNode::Pat(_, _) => pool.intern_ty_node(24, children, &[]),
        PNode::Dynamic(_) => pool.intern_ty_node(25, children, &[]),
        PNode::ExTrait(k, _) => nominal(pool, 26, k, children, &[]),
        PNode::ExProj { trait_, name, args: _, term: _ } => nominal(pool, 27, trait_, children, &words(name.0)),
        PNode::ExAuto(k) => nominal(pool, 28, k, children, &[]),
        PNode::Coroutine { owner, ordinal, args: _ } => nominal(pool, 29, owner, children, &[ordinal]),
        PNode::Foreign(k) => nominal(pool, 30, k, children, &[]),
        PNode::Record(schema, _) => {
            let tag = tys.record_defaults_tag(t);
            let [a, b] = words(schema.0);
            let [c, d] = words(tag);
            pool.intern_ty_node(31, children, &[a, b, c, d])
        }
        PNode::Union(_) => pool.intern_ty_node(32, children, &[]),
        PNode::OutRef(_) => pool.intern_ty_node(33, children, &[]),
    }
}

#[cfg(test)]
mod tests {
    use super::{Imports, Result, intern_portable_args, intern_portable_ty};
    use blaze_ty::unified::InternPool;
    use blaze_typeck::{IntTy, ItemKey, List, PNode, PTy, PTys, PortableTys, RecordSchema, UintTy};

    #[test]
    fn malformed_arbitrary_widths_cannot_alias_standard_integers() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let mut imports = Imports::new_in(alloc);
        for bits in [8, 16, 32, 64, 128, 129, 255] {
            let Some(w) = core::num::NonZeroU8::new(bits) else { panic!("zero fixture width") };
            let nodes = [PNode::Int(IntTy::Bits(w)), PNode::Uint(UintTy::Bits(w))];
            let tys = PTys::flat(&nodes, &[]);
            assert!(intern_portable_ty(&mut pool, tys, PTy(0), &mut imports).is_err());
            assert!(intern_portable_ty(&mut pool, tys, PTy(1), &mut imports).is_err());
        }
        assert!(pool.is_empty());
        assert!(imports.is_empty());
    }

    #[test]
    fn malformed_spans_and_forward_const_edges_are_refused_before_interning() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let mut imports = Imports::new_in(alloc);
        let overflow = List { start: u32::MAX, len: 1 };
        let nodes = [
            PNode::Tuple(overflow),
            PNode::ConstValue { ty: PTy(2), bits: 0 },
            PNode::Bool,
        ];
        let lists = [PTy(1)];
        let tys = PTys::flat(&nodes, &lists);
        let args = List { start: 0, len: 1 };
        assert!(intern_portable_args(&mut pool, tys, ItemKey(1), overflow, &mut imports).is_err());
        assert!(intern_portable_ty(&mut pool, tys, PTy(0), &mut imports).is_err());
        assert!(intern_portable_args(&mut pool, tys, ItemKey(1), args, &mut imports).is_err());
        assert!(pool.is_empty());
        assert!(imports.is_empty());
    }

    #[test]
    fn mono_keys_ignore_offsets_and_retain_order_and_high_bits() -> Result<()> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let mut imports = Imports::new_in(alloc);
        let nodes = [
            PNode::Uint(UintTy::U128),
            PNode::ConstValue { ty: PTy(0), bits: 1 },
            PNode::ConstValue { ty: PTy(0), bits: 1 | (1 << 127) },
        ];
        let lists = [PTy(0), PTy(1), PTy(0), PTy(1), PTy(0), PTy(2)];
        let tys = PTys::flat(&nodes, &lists);
        let mut key = |item, start| {
            intern_portable_args(&mut pool, tys, ItemKey(item), List { start, len: 2 }, &mut imports)
        };
        let a = key(1, 0)?;
        assert_eq!(a, key(1, 2)?);
        let reversed = key(1, 1)?;
        assert_ne!(a, reversed);
        assert_ne!(a, key(1, 4)?);
        assert_ne!(a, key(1 | (1 << 127), 0)?);
        assert!(pool.mono_key(a).arg_order_bits.is_empty());
        assert_eq!(pool.mono_key(reversed).arg_order_bits.get(0), Some(1));
        Ok(())
    }

    #[test]
    fn nested_types_distinguish_defaults_and_owner_kinds() -> core::result::Result<(), alloc::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut pool = InternPool::new_in(alloc);
        let mut imports = Imports::new_in(alloc);
        let mut tys = PortableTys::new_in(alloc);
        let setup = |err: blaze_typeck::CheckError| alloc::format!("{err:?}");
        let a = tys.intern_record_with_defaults(RecordSchema::EMPTY, List::EMPTY, 1).map_err(setup)?;
        let b = tys.intern_record_with_defaults(RecordSchema::EMPTY, List::EMPTY, 1 | (1 << 63)).map_err(setup)?;
        let args = tys.intern_list(&[a, b, a]).map_err(setup)?;
        let other = tys.intern_list(&[b, a, a]).map_err(setup)?;
        let owner = ItemKey(9);
        let closure = tys.intern(PNode::Closure { owner, ordinal: 0, args }).map_err(setup)?;
        let coroutine = tys.intern(PNode::Coroutine { owner, ordinal: 0, args }).map_err(setup)?;
        let swapped = tys.intern(PNode::Closure { owner, ordinal: 0, args: other }).map_err(setup)?;
        let mut import = |t| intern_portable_ty(&mut pool, tys.view(), t, &mut imports).map_err(|err| alloc::format!("{err:?}"));
        let first = import(closure)?;
        assert_ne!(first, import(coroutine)?);
        assert_ne!(first, import(swapped)?);
        assert_eq!(first, import(closure)?);
        Ok(())
    }
}
