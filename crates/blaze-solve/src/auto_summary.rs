//! Auto traits of ADTs by a summary per (ADT, trait), once per solver (one body): what
//! `ADT<P..>: Auto` comes down to once every structural step through the ADT's fields is taken.
//!
//! The rule it shortcuts is `consider_auto_trait_candidate` (structural.rs `step_auto`): an ADT
//! with no impl of the auto trait that may apply holds it when each field type does, and a field
//! type holds it structurally in turn (a tuple when its elements do, a reference or array when
//! its element does, an inner ADT when its fields do) down to the ADT's own parameters. Before,
//! each of these steps was a goal of its own, with its own frame, imports and read list, once
//! per distinct instantiation: `N5<K0>: Send` .. `N5<K99>: Send` each walked every field of
//! every level (the busy thread's profile of tempo's check on 2026-11-17: `structural::step`
//! 21%, `builtin::adt_fields` 19%). The summary walks the ADT's portable field types once and
//! keeps, per (ADT, trait):
//!
//! - `params`: the parameters whose goals remain (`P_i: Auto`), sorted;
//! - `opaque`: the fields it could not see through, whose goals are added as before;
//! - `reads`: every fact the walk read, replayed into the goal's read list at each use (the
//!   answer is valid by them: rule 21).
//!
//! A step is taken in the summary only where the solver would take exactly it: the structural
//! candidate is the type's only candidate, which holds when no impl of the trait may apply to
//! the type's shape ([`crate::structural::possible_impl`], the same test as assembly's), the
//! goal is in `TypingMode::Analysis` (coherence adds the unknowable candidate) and no
//! where-clause of the environment names the trait (a param-env candidate would compete). The
//! caller checks the last two. Anything else (an impl that may apply, a parameterless leaf
//! with a negative impl, an alias, a closure, a pattern type, PhantomData's argument, an ADT
//! already being summarized) leaves its field opaque: its goal is solved as before, so a cycle
//! through an ADT's own fields is the search graph's coinductive cycle, as the Reference has
//! it, and polymorphic recursion overflows where it did.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::{CompactVec, SmallVec, Vec};
use blaze_own::{Alloc, DropWith};

use crate::guarded::{Guarded, guard};

use crate::assembly::Cx;
use crate::error::{Limit, SolveError, Stop};
use crate::facts::{AdtFlags, Facts, Portable};
use crate::term::{Def, Lang, List, Ty, TyKind};
use crate::tys::Tys;

/// How deep summaries nest (an ADT's field naming an ADT whose field ..): past it a field is
/// opaque (rule 18).
pub const MAX_NEST: usize = 32;

/// Exclusive ends in the append-only pools. Each summary starts at the previous
/// row's ends, with zero for the first row.
#[derive(Clone, Copy, Debug, Default)]
struct Row {
    params: u32,
    opaque: u32,
    reads: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Row>() == 12);

/// The summaries of one solver.
pub struct Summaries<'a> {
    by: Map<(Def, Def), u32, FixedState, Alloc<'a>>,
    columns: Guarded<'a, SummaryColumns>,
}

#[blaze::linear]
struct SummaryColumns {
    rows: CompactVec<Row>,
    params: CompactVec<u32>,
    opaque: CompactVec<u32>,
    reads: CompactVec<u32>,
    /// The ADTs being summarized, outermost first, bounded by MAX_NEST.
    stack: SmallVec<Def>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SummaryColumns>() == 80);

impl<'a> DropWith<Alloc<'a>> for SummaryColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rows.drop_with(alloc);
        self.params.drop_with(alloc);
        self.opaque.drop_with(alloc);
        self.reads.drop_with(alloc);
        self.stack.drop_with(alloc);
    }
}

/// A summary, borrowed: see the module doc.
pub struct Summary<'s> {
    pub params: &'s [u32],
    pub opaque: &'s [u32],
    pub reads: &'s [u32],
}

impl<'a> Summaries<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Summaries<'a> {
        Summaries {
            by: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            columns: guard(SummaryColumns {
                rows: CompactVec::new(),
                params: CompactVec::new(),
                opaque: CompactVec::new(),
                reads: CompactVec::new(),
                stack: SmallVec::new(),
            }, alloc),
        }
    }

    pub fn get(&self, row: u32) -> Option<Summary<'_>> {
        let columns = &self.columns.0;
        let i = crate::index(row);
        let end = columns.rows.get(i)?;
        let start = columns.rows.get(..i)?.last().copied().unwrap_or_default();
        Some(Summary {
            params: columns.params.get(crate::index(start.params)..crate::index(end.params))?,
            opaque: columns.opaque.get(crate::index(start.opaque)..crate::index(end.opaque))?,
            reads: columns.reads.get(crate::index(start.reads)..crate::index(end.reads))?,
        })
    }
}

/// The summary of `d: trait_`, computed on first use; `None` while `d` is being summarized
/// (a field naming its own ADT) or past [`MAX_NEST`]. The reads of the walk are in the open
/// segment of the read log either way, as if read by the caller.
pub fn summary<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, d: Def, trait_: Def) -> Result<Option<u32>, Stop> {
    if let Some(&row) = cx.scratch.auto.by.get(&(d, trait_)) {
        let lo = cx.reads.lo;
        let cached = cx.scratch.auto.get(row).ok_or_else(crate::builtin::malformed)?;
        cx.reads.seg.extend(lo, cached.reads)?;
        return Ok(Some(row));
    }
    if cx.scratch.auto.columns.0.stack.contains(&d) || cx.scratch.auto.columns.0.stack.len() >= MAX_NEST {
        return Ok(None);
    }
    // The walk's reads in a segment of their own, folded into the caller's after.
    let outer = cx.reads.lo;
    let sub = crate::error::row(cx.reads.seg.len())?;
    cx.reads.lo = sub;
    with alloc = cx.scratch.auto.columns.1 { cx.scratch.auto.columns.0.stack.push(d) };
    let mut params = guard(Vec::new(), cx.alloc);
    let mut opaque = guard(Vec::new(), cx.alloc);
    let r = walk_adt(cx, d, trait_, &mut params.0, &mut opaque.0);
    cx.scratch.auto.columns.0.stack.pop();
    let row = r.and_then(|()| {
        params.0.sort_unstable();
        params.0.dedup();
        let a = &mut cx.scratch.auto;
        let ids = cx.reads.seg.from(crate::index(sub));
        // Each addend is below u32::MAX / 2, even when the end exceeds that bound.
        let ends = Row {
            params: crate::error::row(a.columns.0.params.len())? + crate::error::row(params.0.len())?,
            opaque: crate::error::row(a.columns.0.opaque.len())? + crate::error::row(opaque.0.len())?,
            reads: crate::error::row(a.columns.0.reads.len())? + crate::error::row(ids.len())?,
        };
        let row = crate::error::row(a.columns.0.rows.len())?;
        with alloc = a.columns.1 {
            let columns = &mut a.columns.0;
            columns.params.extend_from_slice(&params.0);
            columns.opaque.extend_from_slice(&opaque.0);
            columns.reads.extend_from_slice(ids);
            columns.rows.push(ends);
        };
        a.by.insert((d, trait_), row);
        cx.scratch.stats.auto_summaries += 1;
        Ok(Some(row))
    });
    cx.reads.seg.close(outer, sub);
    cx.reads.lo = outer;
    row
}

/// Walks `d`'s fields: each field's remaining parameters into `params`, or its index into
/// `opaque`.
fn walk_adt<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    d: Def,
    trait_: Def,
    params: &mut Vec<u32>,
    opaque: &mut Vec<u32>,
) -> Result<(), Stop> {
    let adt = cx.adt(d)?;
    let lang = cx.trait_def(trait_)?.lang;
    let mut work = FieldWalk::new_in(cx.alloc);
    let mut found = guard(Vec::new(), cx.alloc);
    for (j, &f) in adt.fields.iter().enumerate() {
        cx.scratch.stats.summary_fields += 1;
        found.0.clear();
        work.field = crate::error::row(j)?;
        if walk_field(cx, adt.portable, f, trait_, lang, &mut work, &mut found.0)? {
            with alloc = cx.alloc { params.extend_from_slice(&found.0) };
        } else {
            with alloc = cx.alloc { opaque.push(work.field) };
        }
    }
    Ok(())
}

// A portable type is a DAG. Visit shared subtrees once per field, but never
// treat a back edge in the portable node table as a completed proof.
enum Visit {
    Enter(Ty),
    Exit(Ty),
}

/// Field indices come from error::row, leaving the high bit free for completion.
#[derive(Clone, Copy)]
struct State(u32);

impl State {
    const DONE: u32 = 1 << 31;
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<State>() == 4);

struct FieldWalk<'a> {
    stack: Guarded<'a, Vec<Visit>>,
    seen: Map<Ty, State, FixedState, Alloc<'a>>,
    field: u32,
    fuel: usize,
}

impl<'a> FieldWalk<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            stack: guard(Vec::new(), alloc),
            seen: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            field: 0,
            fuel: 0,
        }
    }

    fn push(&mut self, t: Ty) -> Result<(), Stop> {
        self.fuel = self.fuel.checked_sub(1).ok_or(Stop::Error(SolveError::Limit(Limit::Walk)))?;
        with alloc = self.stack.1 { self.stack.0.push(Visit::Enter(t)) };
        Ok(())
    }

    fn next_node(&mut self) -> Result<Option<Ty>, Stop> {
        while let Some(visit) = self.stack.0.pop() {
            match visit {
                Visit::Exit(t) => {
                    self.seen.insert(t, State(self.field | State::DONE));
                }
                Visit::Enter(t) => match self.seen.get(&t).copied() {
                    Some(State(j)) if j == self.field => return Err(crate::builtin::malformed()),
                    Some(State(j)) if j == (self.field | State::DONE) => {}
                    Some(_) | None => {
                        self.seen.insert(t, State(self.field));
                        with alloc = self.stack.1 { self.stack.0.push(Visit::Exit(t)) };
                        return Ok(Some(t));
                    }
                },
            }
        }
        Ok(None)
    }
}

/// Whether the portable type `root` of `p` holds `trait_` when the parameters it pushes onto
/// `found` do (`false`: the field is opaque).
fn walk_field<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    p: Portable<'_>,
    root: Ty,
    trait_: Def,
    lang: Option<Lang>,
    work: &mut FieldWalk<'_>,
    found: &mut Vec<u32>,
) -> Result<bool, Stop> {
    work.stack.0.clear();
    work.fuel = crate::fold::MAX_WALK;
    work.push(root)?;
    let node = |t: Ty| p.nodes.get(crate::index(t.0)).copied();
    let elem = |l: List, i: u32| p.lists.get(crate::index(l.start.checked_add(i)?)).copied();
    while let Some(t) = work.next_node()? {
        let Some(k) = node(t) else { return Err(crate::builtin::malformed()) };
        if let TyKind::Param(i) = k {
            with alloc = cx.alloc { found.push(i) };
            continue;
        }
        // The shape's bucket: a step is taken only where the structural candidate is the
        // only one (assembly's test).
        let first = |l: List| if l.len > 0 { elem(l, 0).and_then(node) } else { None };
        let Some(shape) = crate::object_shape::shape_with_principal(k, first) else { return Ok(false) };
        match k {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Never
            | TyKind::Str
            | TyKind::FnDef(..)
            | TyKind::FnPtr(..) => {
                if crate::structural::possible_impl(cx, trait_, shape, None)? {
                    return Ok(false);
                }
                // `str` is `[u8]`: those two shapes too.
                if k == TyKind::Str
                    && (crate::structural::possible_impl(cx, trait_, crate::term::Shape::Slice, None)?
                        || crate::structural::possible_impl(cx, trait_, crate::term::Shape::Uint(crate::term::UintTy::U8), None)?)
                {
                    return Ok(false);
                }
            }
            TyKind::Ref(_, e, _) | TyKind::OutRef(_, e) | TyKind::RawPtr(e, _) | TyKind::Array(e, _) | TyKind::Slice(e) => {
                // Summaries express only same-trait obligations. Preserve the actual
                // pointer goal for assembly's exclusions and cross-trait requirements.
                if crate::structural::pointer_rule(k, lang).is_some() {
                    return Ok(false);
                }
                if crate::structural::possible_impl(cx, trait_, shape, None)? {
                    return Ok(false);
                }
                work.push(e)?;
            }
            TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
                if crate::structural::possible_impl(cx, trait_, shape, None)? {
                    return Ok(false);
                }
                for i in 0..l.len {
                    let Some(x) = elem(l, i) else { return Err(crate::builtin::malformed()) };
                    work.push(x)?;
                }
            }
            TyKind::Adt(d2, args) => {
                if crate::structural::possible_impl(cx, trait_, shape, None)? {
                    return Ok(false);
                }
                let flags = cx.adt(d2)?.flags;
                if flags.has(AdtFlags::PHANTOM_DATA) || (flags.has(AdtFlags::IMMOVABLE) && lang == Some(Lang::Unpin)) {
                    return Ok(false);
                }
                let Some(row) = summary(cx, d2, trait_)? else { return Ok(false) };
                let s = cx.scratch.auto.get(row).ok_or_else(crate::builtin::malformed)?;
                if !s.opaque.is_empty() {
                    return Ok(false);
                }
                // Param ordinals exclude lifetimes, just as when importing the field.
                work.fuel = work.fuel.checked_sub(crate::index(args.len)).ok_or(SolveError::Limit(Limit::Walk))?;
                let start = crate::fold::region_prefix(args.len, |i| elem(args, i).and_then(node))?;
                for &i in s.params {
                    let i = start.checked_add(i).ok_or_else(crate::builtin::malformed)?;
                    if i >= args.len {
                        return Err(crate::builtin::malformed());
                    }
                    let Some(x) = elem(args, i) else { return Err(crate::builtin::malformed()) };
                    work.push(x)?;
                }
            }
            TyKind::Param(_) | TyKind::Foreign(_) | TyKind::Pat(..) | TyKind::Dynamic(..)
            | TyKind::Alias(..) | TyKind::Closure(..) | TyKind::Coroutine(..) | TyKind::Placeholder(..)
            | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error
            | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
            | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
            | TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => return Ok(false),
        }
    }
    Ok(true)
}

#[cfg(test)]
#[test]
fn field_walk_shares_completed_nodes_only() -> Result<(), Stop> {
    let mut walk = FieldWalk::new_in(blaze_own::testing::heap().alloc());
    // 30 levels of (child, child) have a billion paths but only 61 edges
    // including the synthetic root edge.
    walk.fuel = 61;
    walk.push(Ty(30))?;
    for n in (0..=30).rev() {
        assert_eq!(walk.next_node()?, Some(Ty(n)));
        if n != 0 {
            walk.push(Ty(n - 1))?;
            walk.push(Ty(n - 1))?;
        }
    }
    assert_eq!(walk.next_node()?, None);
    assert!(matches!(walk.push(Ty(0)), Err(Stop::Error(SolveError::Limit(Limit::Walk)))));
    walk.field = 1;
    walk.fuel = 2;
    walk.push(Ty(0))?;
    assert_eq!(walk.next_node()?, Some(Ty(0)));
    walk.push(Ty(0))?;
    assert!(matches!(walk.next_node(), Err(Stop::Error(SolveError::Malformed(_)))));
    Ok(())
}
