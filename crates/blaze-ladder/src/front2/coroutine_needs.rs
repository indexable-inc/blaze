//! Coroutine layouts as DEMANDED records (ASYNC.md D-A8, prompt P8): before an instance is
//! built, the coroutines its ground types hold BY VALUE are listed, and their states are made
//! first, in dependency order, so the build never meets a state that is not made yet (no
//! "Missing, build, build again").
//!
//! - [`held_coroutines`]: a work list over ground types, through what a value holds inline
//!   (tuple fields, array elements, an ADT's fields of every variant (a union's too), a
//!   closure's environment, a pattern type's base), never through a pointer, a reference, a
//!   slice or a trait object (their pointee is not part of the value). A coroutine met is
//!   listed and NOT entered: what its own state holds is [`layout_order`]'s question, asked of
//!   that coroutine's own types.
//! - [`layout_order`]: the coroutines one instance demands, each after every coroutine its
//!   state holds, by a stack (no recursion). A coroutine reached again while it is still on the
//!   stack holds itself by value: the Reference, "Async functions", and rustc's E0733
//!   ("recursion in an async fn requires boxing"); refused by name, never laid out.
//!
//! Layout of coroutines is not specified by the Reference; that a state holds every future it
//! keeps across an `.await` by value is ("Async blocks": the future is "roughly equivalent to
//! an enum with one variant per await point", each variant holding what is live there).

use blaze_build::layout::LayoutFacts;
use blaze_build::{BuildError, CoroutineOf, coroutine_of};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::Alloc;
use crate::guarded::OwnedVec;
use blaze_typeck::{ItemKey, List, PNode, PTy, PortableTys};

#[inline]
fn coro_key(of: CoroutineOf) -> (ItemKey, List, u32) {
    (of.owner, of.owner_args, of.ordinal)
}

/// The refusal of a coroutine whose state holds itself by value.
pub(crate) const HOLDS_ITSELF: &str = "a coroutine whose state holds itself (E0733: recursion in an async fn requires boxing)";

/// The deepest chain of coroutines held one inside another by value that one demand lays out,
/// and the most coroutines it lists (rule 18): past it the demand is refused by name.
pub(crate) const MOST_HELD: usize = 4096;

/// Each coroutine type `roots` (types of `ground`) hold by value, deduplicated, in first-met
/// order. ADT fields and closure environments are read through `facts` and grounded into
/// `ground` at the type's own arguments (`blaze_build::ground`, the one grounding, which also
/// normalizes a field's projection). An ADT whose row is not made is `BuildError::NoAdt` (a
/// need the lazy program fills, then the instance is built again). Refused by name: a closure
/// whose facts the world does not answer, and a node a ground type never holds (a parameter, a hole, an
/// alias, an opaque type, a future still named by its expression).
pub(crate) fn held_coroutines<'a>(
    ground: &mut PortableTys<'_>,
    roots: &[PTy],
    facts: &dyn LayoutFacts,
    alloc: Alloc<'a>,
) -> Result<OwnedVec<'a, CoroutineOf>, BuildError> {
    collect_coroutines(ground, roots, facts, false, alloc)
}

/// Each coroutine type `roots` hold by value OR reference through pointers, references, slices,
/// fn items/pointers, trait objects, or generic type arguments, deduplicated, in first-met order.
///
/// Used when collecting an instance's root coroutines before building (`roots_of_instance`) and
/// before constant evaluation (`const_at::pull`), where functions like `size_of_val_raw::<C>`,
/// `Pin<&mut Timeout<C>>::project`, `MaybeDone::<C>::output_mut`, or `drop_in_place::<Wrapper<C>>`
/// query `C`'s layout even though `C` is behind a pointer/reference or only in type arguments.
/// [`held_coroutines`] remains strictly by-value for [`layout_order`]'s E0733 cycle check.
pub(crate) fn referenced_coroutines<'a>(
    ground: &mut PortableTys<'_>,
    roots: &[PTy],
    facts: &dyn LayoutFacts,
    alloc: Alloc<'a>,
) -> Result<OwnedVec<'a, CoroutineOf>, BuildError> {
    collect_coroutines(ground, roots, facts, true, alloc)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Walk {
    /// Syntactic-only scan of type constructors and generic arguments (never calls `facts.adt`
    /// or `facts.closure`, guaranteeing termination on recursive pointer ADTs and avoiding huge
    /// transitive `Arc<...>` / `Box<...>` / `Vec<...>` / `&Provider` graph walks).
    Syntactic = 0,
    /// By-value traversal from the root types.
    Inline = 1,
}

fn is_askable_need(err: &BuildError) -> bool {
    matches!(
        err,
        BuildError::NoAdt { .. }
            | BuildError::MissingRecord { .. }
            | BuildError::Select(blaze_typeck::ResolveError::Missing(_))
    )
}

fn is_lazy_need(err: &BuildError) -> bool {
    is_askable_need(err)
        || matches!(
            err,
            BuildError::OpaqueOwnerUnchecked { .. }
                | BuildError::ClosureOwnerUnchecked { .. }
                | BuildError::CoroutineOwnerUnchecked { .. }
        )
}

/// Fast local check on an ADT's type table: returns `true` if `ty` directly mentions an
/// `Opaque`, `Coroutine`, or `Future` node, or the local stack fills.
/// Used so `Walk::Syntactic` behind `&T`/`*mut T` still catches non-generic
/// TAIT coroutine fields without expanding arbitrary `Provider`/`ArcInner`/`BTreeNode` structs.
fn adt_field_mentions_opaque_or_coro(types: blaze_typeck::PTys<'_>, ty: PTy) -> bool {
    let mut stack = [ty; 32];
    let mut len = 1usize;
    while len > 0 {
        len -= 1;
        let Some(&cur) = stack.get(len) else { return true };
        let Ok(node) = types.node(cur) else { continue };
        match node {
            PNode::Opaque(..) | PNode::Coroutine { .. } | PNode::Future(..) => return true,
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::Closure { args: l, .. }
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => {
                if let Ok(elems) = types.list(l) {
                    for &e in elems {
                        // On overflow, let the full walk decide instead of dropping a field.
                        let Some(slot) = stack.get_mut(len) else { return true };
                        *slot = e;
                        len += 1;
                    }
                }
            }
            PNode::Array(inner, _) | PNode::Pat(inner, _) | PNode::Ref(_, inner) | PNode::Ptr(_, inner) | PNode::Slice(inner) => {
                let Some(slot) = stack.get_mut(len) else { return true };
                *slot = inner;
                len += 1;
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::OutRef(_) | PNode::Param(_) | PNode::Alias { .. }
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
    false
}

fn collect_coroutines<'a>(
    ground: &mut PortableTys<'_>,
    roots: &[PTy],
    facts: &dyn LayoutFacts,
    through_ptrs: bool,
    alloc: Alloc<'a>,
) -> Result<OwnedVec<'a, CoroutineOf>, BuildError> {
    let past = |_| BuildError::Malformed { what: "a type past the ground table (held_coroutines)" };
    let mut out: OwnedVec<'a, CoroutineOf> = OwnedVec::new_in(alloc);
    let mut todo: OwnedVec<'a, (PTy, Walk)> = OwnedVec::with_capacity_in(roots.len(), alloc);
    for &r in roots {
        todo.push_in((r, Walk::Inline));
    }
    // Every ground type entered, storing the strongest `Walk` mode already run (O(1) per type).
    let mut seen: Map<PTy, Walk, FixedState, Alloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    let mut out_seen: Set<(ItemKey, List, u32), FixedState, Alloc<'a>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    let mut args: OwnedVec<'a, PTy> = OwnedVec::new_in(alloc);
    // Batch all missing ADT / askable needs across the reachable frontier in one traversal so
    // lazy front ends materialize the entire level in a single `make_asked` round (`O(depth)`
    // rounds instead of `O(N_adts)` rounds for wide error enums).
    let mut first_askable: Option<BuildError> = None;
    while let Some((t, mode)) = todo.pop() {
        match seen.get_mut(&t) {
            Some(prev) => {
                if *prev >= mode {
                    continue;
                }
                *prev = mode;
            }
            None => {
                seen.insert(t, mode);
            }
        }
        let node = ground.view().node(t).map_err(past)?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::ExAuto(_)
            // An extern type: no fields, and never held by value (it has no size).
            | PNode::Foreign(_)
            | PNode::ConstValue { .. } => {}
            PNode::Ref(_, inner) | PNode::OutRef(inner) | PNode::Ptr(_, inner) | PNode::Slice(inner) => {
                if through_ptrs {
                    todo.push_in((inner, Walk::Syntactic));
                    // For a direct pointer/reference to a non-generic ADT holding a TAIT
                    // (`Opaque`) coroutine field (e.g. `Pin<&mut ConcreteHolder>`), ground ONLY
                    // fields whose own ADT definition mentions `Opaque`/`Coroutine`/`Future`.
                    // Ordinary data structs (`Provider`, `ArcInner`, `BTreeNode`, `Timeout<F>`)
                    // never pay any `blaze_build::ground` or trait-solver cost here.
                    if mode == Walk::Inline {
                        if let Ok(PNode::Adt(key, l)) = ground.view().node(inner) {
                            let Some(adt) = facts.adt(key) else {
                                first_askable.get_or_insert(BuildError::NoAdt { adt: key });
                                continue;
                            };
                            args.clear();
                            args.extend_from_slice_in(ground.view().list(l).map_err(past)?);
                            for field in adt.fields {
                                if !adt_field_mentions_opaque_or_coro(adt.types, field.ty) {
                                    continue;
                                }
                                match blaze_build::ground(adt.types, field.ty, &args, ground, alloc, facts) {
                                    Ok(g) => todo.push_in((g, Walk::Syntactic)),
                                    Err(e) if is_askable_need(&e) => {
                                        first_askable.get_or_insert(e);
                                    }
                                    Err(e) if !is_lazy_need(&e) => {}
                                    Err(e) => return Err(e),
                                }
                            }
                        }
                    }
                }
            }
            PNode::FnDef(_, l) | PNode::FnPtr(l, _) | PNode::Dynamic(l) | PNode::ExTrait(_, l) => {
                if through_ptrs {
                    for &elem in ground.view().list(l).map_err(past)? {
                        todo.push_in((elem, Walk::Syntactic));
                    }
                }
            }
            PNode::ExProj { args: l, term, .. } => {
                if through_ptrs {
                    todo.push_in((term, Walk::Syntactic));
                    for &elem in ground.view().list(l).map_err(past)? {
                        todo.push_in((elem, Walk::Syntactic));
                    }
                }
            }
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                for &elem in ground.view().list(l).map_err(past)? {
                    todo.push_in((elem, mode));
                }
            }
            // The element; the length is a constant.
            PNode::Array(element, _) => todo.push_in((element, mode)),
            // A pattern type is held as its base.
            PNode::Pat(base, _) => todo.push_in((base, mode)),
            PNode::Adt(key, l) => {
                args.clear();
                args.extend_from_slice_in(ground.view().list(l).map_err(past)?);
                if through_ptrs {
                    for &arg in args.iter() {
                        todo.push_in((arg, Walk::Syntactic));
                    }
                }
                if mode == Walk::Syntactic {
                    continue;
                }
                // An ADT whose row is not made is the build's `NoAdt`, the one form of that
                // need: a lazy program makes the row and the instance is built again.
                let Some(adt) = facts.adt(key) else {
                    first_askable.get_or_insert(BuildError::NoAdt { adt: key });
                    continue;
                };
                // `Adt::fields` holds every variant's fields: an enum holds each by value in
                // its variant, a union each in its one place.
                for field in adt.fields {
                    // Fast-path primitive fields, direct generic parameters, and pointers when
                    // `!through_ptrs` without allocating or invoking `blaze_build::ground`.
                    match adt.types.node(field.ty) {
                        Ok(
                            PNode::Bool
                            | PNode::Char
                            | PNode::Int(_)
                            | PNode::Uint(_)
                            | PNode::Float(_)
                            | PNode::Str
                            | PNode::Never
                            | PNode::ExAuto(_)
                            | PNode::Foreign(_)
                            | PNode::ConstValue { .. },
                        ) => continue,
                        Ok(PNode::Ref(..) | PNode::Ptr(..) | PNode::Slice(_)) if !through_ptrs => continue,
                        Ok(PNode::Param(idx)) => {
                            if let Some(&arg) = usize::try_from(idx).ok().and_then(|i| args.as_slice().get(i)) {
                                todo.push_in((arg, mode));
                                continue;
                            }
                        }
                        Ok(
                            PNode::Ref(..) | PNode::Ptr(..) | PNode::Slice(_) | PNode::OutRef(_)
                            | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Array(..)
                            | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                            | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. },
                        ) | Err(_) => {}
                    }
                    match blaze_build::ground(adt.types, field.ty, &args, ground, alloc, facts) {
                        Ok(g) => todo.push_in((g, mode)),
                        Err(e) if is_askable_need(&e) => {
                            first_askable.get_or_insert(e);
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
            PNode::Closure { owner, ordinal, args: l } => {
                args.clear();
                args.extend_from_slice_in(ground.view().list(l).map_err(past)?);
                if through_ptrs {
                    for &arg in args.iter() {
                        todo.push_in((arg, Walk::Syntactic));
                    }
                }
                if mode == Walk::Syntactic {
                    continue;
                }
                let Some(closure) = facts.closure(owner, ordinal) else {
                    return Err(BuildError::ClosureOwnerUnchecked { owner, ordinal });
                };
                match blaze_build::ground(closure.types, closure.env, &args, ground, alloc, facts) {
                    Ok(env) => todo.push_in((env, mode)),
                    Err(e) if is_askable_need(&e) => {
                        first_askable.get_or_insert(e);
                    }
                    Err(e) => return Err(e),
                }
            }
            PNode::Coroutine { args: l, .. } => {
                let of = coroutine_of(ground.view(), t).ok_or(BuildError::Malformed {
                    what: "a coroutine node `coroutine_of` does not read (held_coroutines)",
                })?;
                let key = coro_key(of);
                if !out_seen.contains(&key) {
                    if out.len() >= MOST_HELD {
                        return Err(BuildError::UnsupportedSig { what: "a value holding more than 4096 coroutines by value" });
                    }
                    out_seen.insert(key);
                    out.push_in(of);
                }
                if through_ptrs {
                    for &arg in ground.view().list(l).map_err(past)? {
                        todo.push_in((arg, Walk::Syntactic));
                    }
                }
            }
            PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Future(..)
            | PNode::Infer
            | PNode::Error => {
                if mode != Walk::Inline {
                    continue;
                }
                return Err(BuildError::Malformed {
                    what: "a parameter, alias, opaque type, hole or future named by its expression in a ground type (held_coroutines)",
                });
            }
        }
    }
    if let Some(err) = first_askable {
        return Err(err);
    }
    Ok(out)
}

/// One coroutine on [`layout_order`]'s stack: what its state holds, and the next of those to
/// visit.
struct Frame<'a> {
    of: CoroutineOf,
    held: OwnedVec<'a, CoroutineOf>,
    next: usize,
}

/// The coroutines whose states must be made before an instance is built, in dependency order
/// (a state that holds another comes after it), each once: `roots` are the coroutines the
/// instance's own types hold by value ([`held_coroutines`]; a coroutine instance lists ITSELF
/// first, so a state holding itself is found). `held_by` lists the coroutines one coroutine's
/// state holds by value, from that coroutine's own types, or answers `None` when its state is
/// made already (it is then neither listed nor entered). Refused by name: a coroutine reached
/// while it is on the stack ([`HOLDS_ITSELF`], E0733), and a chain or a list past [`MOST_HELD`].
pub(crate) fn layout_order<'a>(
    roots: &[CoroutineOf],
    held_by: &mut dyn FnMut(CoroutineOf) -> Result<Option<OwnedVec<'a, CoroutineOf>>, BuildError>,
    alloc: Alloc<'a>,
) -> Result<OwnedVec<'a, CoroutineOf>, OrderError<'a>> {
    let mut order: OwnedVec<'a, CoroutineOf> = OwnedVec::new_in(alloc);
    let mut ordered: Set<(ItemKey, List, u32), FixedState, Alloc<'a>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    let mut on_stack: Set<(ItemKey, List, u32), FixedState, Alloc<'a>> =
        Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    let mut stack: OwnedVec<'a, Frame<'a>> = OwnedVec::new_in(alloc);
    for &root in roots {
        let root_key = coro_key(root);
        if ordered.contains(&root_key) {
            continue;
        }
        let Some(held) = held_by(root).map_err(OrderError::Build)? else { continue };
        on_stack.insert(root_key);
        stack.push_in(Frame { of: root, held, next: 0 });
        while let Some(top) = stack.last_mut() {
            let Some(&child) = top.held.as_slice().get(top.next) else {
                // Every coroutine its state holds is ordered: this one is next.
                let of = top.of;
                stack.pop();
                let of_key = coro_key(of);
                on_stack.remove(&of_key);
                if order.len() >= MOST_HELD {
                    return Err(OrderError::Build(BuildError::UnsupportedSig { what: "more than 4096 coroutine states demanded by one instance" }));
                }
                ordered.insert(of_key);
                order.push_in(of);
                continue;
            };
            top.next += 1;
            let child_key = coro_key(child);
            if on_stack.contains(&child_key) {
                if let Some(at) = stack.iter().position(|f| f.of == child) {
                    // The cycle, item by item: from the first frame that is `child` to the top,
                    // then `child` again.
                    let mut cycle: OwnedVec<'a, CoroutineOf> = OwnedVec::with_capacity_in(stack.len() - at + 1, alloc);
                    cycle.extend_in(stack.iter().skip(at).map(|f| f.of));
                    cycle.push_in(child);
                    return Err(OrderError::HoldsItself(cycle));
                }
            }
            if ordered.contains(&child_key) {
                continue;
            }
            if stack.len() >= MOST_HELD {
                return Err(OrderError::Build(BuildError::UnsupportedSig { what: "more than 4096 futures held one inside another by value" }));
            }
            let Some(held) = held_by(child).map_err(OrderError::Build)? else { continue };
            on_stack.insert(child_key);
            stack.push_in(Frame { of: child, held, next: 0 });
        }
    }
    Ok(order)
}

/// Why [`layout_order`] made no order.
pub(crate) enum OrderError<'a> {
    /// A state holds itself by value ([`HOLDS_ITSELF`], E0733): the coroutines of the cycle in
    /// the order each holds the next, the first repeated last. The caller names each by its
    /// owner fn's path.
    HoldsItself(OwnedVec<'a, CoroutineOf>),
    /// A refusal of `held_by`, or a bound past [`MOST_HELD`].
    Build(BuildError),
}

#[cfg(test)]
mod tests {
    use blaze_build::layout::{ClosureFacts, LayoutFacts, Missing, ReprAttrs, ValidRange};
    use blaze_build::{CoroutineFacts, StateShape};
    use blaze_mem::Frame as MemFrame;
    use blaze_typeck::{Adt, ItemKey, Mutbl, Name, PNode, PTy, PTys, PortableTys};

    use super::{BuildError, CoroutineOf, OwnedVec, held_coroutines, referenced_coroutines};

    struct EmptyFacts;

    impl LayoutFacts for EmptyFacts {
        fn adt(&self, _key: ItemKey) -> Option<Adt<'_>> { None }
        fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> { Err(Missing { item: key }) }
        fn discriminant(&self, adt: ItemKey, _variant: u32) -> Result<Option<i128>, Missing> { Err(Missing { item: adt }) }
        fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> { Err(Missing { item: key }) }
        fn normalize(&self, _trait_: ItemKey, _name: Name, _args: &[PTy], _ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
            Err(BuildError::Malformed { what: "unused" })
        }
        fn closure(&self, _owner: ItemKey, _ordinal: u32) -> Option<ClosureFacts<'_>> { None }
        fn coroutine(&self, _owner: ItemKey, _ordinal: u32) -> Option<CoroutineFacts<'_>> { None }
        fn coroutine_state(&self, owner: ItemKey, _ordinal: u32, _args: &[PTy], _ground: PTys<'_>) -> Result<Option<StateShape>, Missing> {
            Err(Missing { item: owner })
        }
        fn opaque_hidden(&self, _opaque: ItemKey, _args: &[PTy], _ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
            Err(BuildError::Malformed { what: "unused" })
        }
    }

    #[test]
    fn referenced_finds_coroutines_behind_ptrs_refs_and_fndefs_while_held_skips_them() {
        let Ok(frame) = MemFrame::new(blaze_mem::tag::Tag::Infer) else { unreachable!() };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut ground = PortableTys::new_in(alloc);
        let owner = ItemKey(42);
        let empty = crate::must_ok(ground.intern_list(&[]), "intern coroutine fixture type");
        let coro = crate::must_ok(ground.intern(PNode::Coroutine { owner, ordinal: 0, args: empty }), "intern coroutine fixture type");
        let raw_ptr = crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, coro)), "intern coroutine fixture type");
        let mut_ref = crate::must_ok(ground.intern(PNode::Ref(Mutbl::Mut, coro)), "intern coroutine fixture type");
        let fn_args = crate::must_ok(ground.intern_list(&[coro]), "intern coroutine fixture type");
        let fn_def = crate::must_ok(ground.intern(PNode::FnDef(ItemKey(7), fn_args)), "intern coroutine fixture type");

        let expected = CoroutineOf { owner, ordinal: 0, owner_args: empty };
        let held = held_coroutines(&mut ground, &[raw_ptr, mut_ref, fn_def], &EmptyFacts, alloc).ok();
        assert_eq!(held.as_ref().map(|rows| rows.as_slice()), Some(&[][..]));

        for root in [raw_ptr, mut_ref, fn_def] {
            let found = referenced_coroutines(&mut ground, &[root], &EmptyFacts, alloc).ok();
            assert_eq!(found.as_ref().map(|rows| rows.as_slice()), Some(&[expected][..]));
        }
    }

    #[test]
    fn held_reports_unchecked_closure_owner_instead_of_unsupported() {
        let Ok(frame) = MemFrame::new(blaze_mem::tag::Tag::Infer) else { unreachable!() };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut ground = PortableTys::new_in(alloc);
        let owner = ItemKey(99);
        let empty = crate::must_ok(ground.intern_list(&[]), "intern coroutine fixture type");
        let closure = crate::must_ok(ground.intern(PNode::Closure { owner, ordinal: 2, args: empty }), "intern coroutine fixture type");
        let err = held_coroutines(&mut ground, &[closure], &EmptyFacts, alloc);
        assert!(
            matches!(err, Err(BuildError::ClosureOwnerUnchecked { owner: o, ordinal: 2 }) if o == owner),
            "unchecked closure owner must return ClosureOwnerUnchecked so lazy makers check it and retry: {err:?}"
        );
    }

    #[test]
    fn referenced_batches_all_missing_frontier_adts_in_one_pass() {
        use core::cell::RefCell;

        struct RecordingEmptyFacts<'a> {
            asked: RefCell<OwnedVec<'a, ItemKey>>,
        }

        impl LayoutFacts for RecordingEmptyFacts<'_> {
            fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
                self.asked.borrow_mut().push_in(key);
                None
            }
            fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> { Err(Missing { item: key }) }
            fn discriminant(&self, adt: ItemKey, _variant: u32) -> Result<Option<i128>, Missing> { Err(Missing { item: adt }) }
            fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> { Err(Missing { item: key }) }
            fn normalize(&self, _trait_: ItemKey, _name: Name, _args: &[PTy], _ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
                Err(BuildError::Malformed { what: "unused" })
            }
            fn closure(&self, _owner: ItemKey, _ordinal: u32) -> Option<ClosureFacts<'_>> { None }
            fn coroutine(&self, _owner: ItemKey, _ordinal: u32) -> Option<CoroutineFacts<'_>> { None }
            fn coroutine_state(&self, owner: ItemKey, _ordinal: u32, _args: &[PTy], _ground: PTys<'_>) -> Result<Option<StateShape>, Missing> {
                Err(Missing { item: owner })
            }
            fn opaque_hidden(&self, _opaque: ItemKey, _args: &[PTy], _ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
                Err(BuildError::Malformed { what: "unused" })
            }
        }

        let Ok(frame) = MemFrame::new(blaze_mem::tag::Tag::Infer) else { unreachable!() };
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let mut ground = PortableTys::new_in(alloc);
        let empty = crate::must_ok(ground.intern_list(&[]), "intern coroutine fixture type");
        let a = crate::must_ok(ground.intern(PNode::Adt(ItemKey(101), empty)), "intern coroutine fixture type");
        let b = crate::must_ok(ground.intern(PNode::Adt(ItemKey(102), empty)), "intern coroutine fixture type");
        let c = crate::must_ok(ground.intern(PNode::Adt(ItemKey(103), empty)), "intern coroutine fixture type");
        let tup_list = crate::must_ok(ground.intern_list(&[a, b, c]), "intern coroutine fixture type");
        let tup = crate::must_ok(ground.intern(PNode::Tuple(tup_list)), "intern coroutine fixture type");

        let facts = RecordingEmptyFacts { asked: RefCell::new(OwnedVec::new_in(alloc)) };
        let err = referenced_coroutines(&mut ground, &[tup], &facts, alloc);
        assert!(matches!(err, Err(BuildError::NoAdt { adt: ItemKey(103) })), "expected first-popped missing ADT: {err:?}");
        let mut asked = facts.asked.into_inner();
        asked.sort_unstable();
        assert_eq!(asked.as_slice(), &[ItemKey(101), ItemKey(102), ItemKey(103)], "all sibling missing ADTs must be asked in one pass");
    }
}
