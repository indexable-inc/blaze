//! Walks over terms with an explicit stack (no recursion on a term's depth): rebuilding a term of
//! the arena with some subterms replaced, and importing a term of a portable answer into the
//! arena with its generic parameters instantiated.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, AllocFailure, DropWith, Vec, cap, replace_linear};

use crate::error::{Limit, Malformed, Met, SolveError};
use crate::facts::Portable;
use crate::guarded::{Guarded, guard};
use crate::term::{CONST_SLOT, Children, List, Ty, TyKind, VarKind, children, is_const, is_region};
use crate::tys::Tys;

/// The most nodes one walk visits (rule 18).
pub const MAX_WALK: usize = 1 << 22;

/// Reserve the complete batch before reading children. Pending siblings and
/// already processed nodes both count toward the same walk budget.
pub(crate) struct WalkFuel(pub(crate) usize);

impl WalkFuel {
    pub(crate) fn charge(&mut self, count: usize) -> Result<(), SolveError> {
        self.0 = self.0.checked_sub(count).ok_or(SolveError::Limit(Limit::Walk))?;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct MemoSlot {
    key: u64,
    val: Ty,
    generation: u32,
}

impl MemoSlot {
    const EMPTY: MemoSlot = MemoSlot { key: 0, val: Ty::NONE, generation: 0 };
}

#[inline(always)]
fn memo_key(t: Ty, depth: u32) -> u64 {
    (u64::from(depth) << 32) | u64::from(t.0)
}

#[inline(always)]
fn hash_u64(mut x: u64) -> usize {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    // A probe uses only the low, addressable bits of the mixed hash.
    blaze_own::blaze_int::Cast::<u64, usize>::truncate(x)
}

/// An O(1)-clear generation-stamped flat open-addressed hash table mapping `(Ty, u32)` to `Ty`.
/// Each slot is 16 bytes so a probe touches one cache line, and clearing between imports only
/// bumps `gen_now` without zeroing memory.
struct TermMemo<'a> {
    alloc: Alloc<'a>,
    slots: cap::Vec<MemoSlot>,
    gen_now: u32,
    len: usize,
}

impl Drop for TermMemo<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.slots, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> TermMemo<'a> {
    fn new_in(alloc: Alloc<'a>) -> TermMemo<'a> {
        TermMemo { alloc, slots: cap::Vec::new(), gen_now: 1, len: 0 }
    }

    #[inline]
    fn clear(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        self.gen_now = self.gen_now.wrapping_add(1);
        if self.gen_now == 0 {
            for s in self.slots.iter_mut() {
                s.generation = 0;
            }
            self.gen_now = 1;
        }
    }

    #[inline]
    fn get(&self, t: Ty, depth: u32) -> Option<Ty> {
        if self.len == 0 {
            return None;
        }
        let key = memo_key(t, depth);
        let mask = self.slots.len() - 1;
        let mut at = hash_u64(key) & mask;
        loop {
            let s = self.slots.get(at)?;
            if s.generation != self.gen_now {
                return None;
            }
            if s.key == key {
                return Some(s.val);
            }
            at = (at + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, t: Ty, depth: u32, val: Ty) -> Result<bool, SolveError> {
        if self.len >= self.slots.len() / 2 {
            self.grow()?;
        }
        let key = memo_key(t, depth);
        let mask = self.slots.len() - 1;
        let mut at = hash_u64(key) & mask;
        loop {
            let s = self.slots.get_mut(at).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            if s.generation != self.gen_now {
                *s = MemoSlot { key, val, generation: self.gen_now };
                self.len += 1;
                return Ok(true);
            }
            if s.key == key {
                s.val = val;
                return Ok(false);
            }
            at = (at + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) -> Result<(), SolveError> {
        let cap = self.slots.len().checked_mul(2).ok_or(SolveError::Limit(Limit::Table))?.max(64);
        let alloc = self.alloc;
        let slots = with alloc = alloc { cap::Vec::try_from_elem(MemoSlot::EMPTY, cap).map_err(SolveError::Allocation)? };
        let old = core::mem::replace(self, Self { alloc, slots, gen_now: 1, len: 0 });
        let mask = cap - 1;
        for s in old.slots.iter() {
            if s.generation != old.gen_now {
                continue;
            }
            let mut at = hash_u64(s.key) & mask;
            while let Some(slot) = self.slots.get_mut(at) {
                if slot.generation != self.gen_now {
                    *slot = MemoSlot { key: s.key, val: s.val, generation: self.gen_now };
                    self.len += 1;
                    break;
                }
                at = (at + 1) & mask;
            }
        }
        Ok(())
    }
}

/// Pair membership for DAG walks. Like the import memo, resetting a walk
/// must not scan the capacity left by a previous, much larger obligation.
pub(crate) struct VisitPairs<'a>(TermMemo<'a>);

impl<'a> VisitPairs<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self(TermMemo::new_in(alloc))
    }

    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }

    pub(crate) fn insert(&mut self, (a, b): (Ty, Ty)) -> Result<bool, SolveError> {
        self.0.insert(a, b.0, b)
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.0.len
    }
}

#[cfg(test)]
#[test]
fn visit_pairs_distinguish_both_handles_across_growth_and_reset() -> Result<(), SolveError> {
    let mut pairs = VisitPairs::new_in(blaze_own::testing::heap().alloc());
    for _ in 0..2 {
        for i in 1..128 {
            assert!(pairs.insert((Ty(0), Ty(i)))?);
            assert!(pairs.insert((Ty(i), Ty(0)))?);
        }
        for i in 1..128 {
            assert!(!pairs.insert((Ty(0), Ty(i)))?);
            assert!(!pairs.insert((Ty(i), Ty(0)))?);
        }
        assert_eq!(pairs.len(), 254);
        pairs.clear();
    }
    Ok(())
}

#[blaze::linear]
struct WalkStacks {
    work: cap::Vec<(Ty, u32, u32)>,
    out: cap::Vec<Ty>,
    /// Reused for nodes with more than eight children.
    kids: cap::Vec<Ty>,
    /// Roots collected from an impl header before its portable terms are walked.
    params_roots: cap::Vec<Ty>,
    /// Max-ordered worklist for portable-table reachability in `builtin::params_reached`.
    params_work: cap::Vec<u32>,
    prematch_work: cap::Vec<(Ty, Ty)>,
}

impl WalkStacks {
    fn new() -> Self {
        Self {
            work: cap::Vec::new(),
            out: cap::Vec::new(),
            kids: cap::Vec::new(),
            params_roots: cap::Vec::new(),
            params_work: cap::Vec::new(),
            prematch_work: cap::Vec::new(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for WalkStacks {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { work, out, kids, params_roots, params_work, prematch_work } = self;
        prematch_work.drop_with(alloc);
        params_work.drop_with(alloc);
        params_roots.drop_with(alloc);
        work.drop_with(alloc);
        out.drop_with(alloc);
        kids.drop_with(alloc);
    }
}

/// Scratch the walks reuse: term work and result stacks, plus portable-parameter buffers.
pub struct Scratch<'a> {
    /// A fresh binder starts with type variables. Each other sort gets its own
    /// variable per slot, shared across all roots opened with that binder.
    pub(crate) bound_vars: Map<(Ty, VarKind), Ty, FixedState, Alloc<'a>>,
    direct_pairs: VisitPairs<'a>,
    stacks: WalkStacks,
    /// The import's memo: a portable node and binder depth to its arena handle, for the nodes one import
    /// reaches (a record's table may hold many terms; only the root's are walked).
    memo: TermMemo<'a>,
    /// Arena terms resolved in one inference state. Independent of portable imports.
    resolved: TermMemo<'a>,
    /// Const slots and the region prefix length, by impl and header digest.
    /// Computed once per solver by coherence.rs `fresh_for_impl`.
    masks: Map<(crate::term::Def, u64), (u64, u32), FixedState, Alloc<'a>>,
    /// The solver's counters (`eval::Stats`), kept here because every walk and rule is handed
    /// this table.
    pub(crate) stats: crate::eval::Stats,
    /// The auto-trait summaries per (ADT, trait) of this solver (auto_summary.rs).
    pub(crate) auto: crate::auto_summary::Summaries<'a>,
    /// The shortcuts turned off (none but in tests).
    pub(crate) off: crate::eval::Off,
    /// On only while `Solver::why_no` runs, so a rule notes what only its chain reads (a
    /// negative impl naming the goal's type: trait_goals.rs `step_impl`). Not a shortcut.
    pub(crate) why_no: bool,
    /// Reusable per-step buffers so structural and trait-goal steps do not allocate fresh
    /// temporary `Vec`s into the body's bump frame on every solver step.
    pub(crate) structural: Guarded<'a, crate::structural::Buffers>,
}

impl Drop for Scratch<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.stacks, WalkStacks::new()).drop_with(self.memo.alloc);
    }
}

impl<'a> Scratch<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Scratch<'a> {
        Scratch {
            bound_vars: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            direct_pairs: VisitPairs::new_in(alloc),
            stacks: WalkStacks::new(),
            memo: TermMemo::new_in(alloc),
            resolved: TermMemo::new_in(alloc),
            masks: Map::new(MapOpts { hasher: FixedState, alloc: alloc, capacity: None }),
            stats: crate::eval::Stats::default(),
            auto: crate::auto_summary::Summaries::new_in(alloc),
            off: crate::eval::Off { summaries: false, prematch: false, memo: false },
            why_no: false,
            structural: guard(crate::structural::Buffers::new(), alloc),
        }
    }

    pub(crate) fn prematch_buffers(&mut self) -> (Alloc<'a>, &mut cap::Vec<(Ty, Ty)>, &mut VisitPairs<'a>) {
        (self.memo.alloc, &mut self.stacks.prematch_work, &mut self.direct_pairs)
    }

    pub(crate) fn params_buffers(&mut self) -> (Alloc<'a>, &mut cap::Vec<Ty>, &mut cap::Vec<u32>) {
        let alloc = self.memo.alloc;
        let stacks = &mut self.stacks;
        (alloc, &mut stacks.params_roots, &mut stacks.params_work)
    }

    /// The const mask and region prefix for `impl_` with the header digest `digest`.
    pub(crate) fn param_layout(&self, impl_: crate::term::Def, digest: u64) -> Option<(u64, u32)> {
        self.masks.get(&(impl_, digest)).copied()
    }

    pub(crate) fn keep_param_layout(&mut self, impl_: crate::term::Def, digest: u64, layout: (u64, u32)) -> Result<(), SolveError> {
        self.masks.try_reserve(1).map_err(SolveError::Allocation)?;
        self.masks.insert((impl_, digest), layout);
        Ok(())
    }
}

/// How many children `c` has.
pub(crate) fn arity(c: Children) -> u32 {
    match c {
        Children::None => 0,
        Children::One(_) => 1,
        Children::Two(..) => 2,
        Children::List(l) => l.len,
        Children::ListThen(l, _) => l.len.saturating_add(1),
    }
}

/// A signature and each existential predicate introduce a binder. The region on a
/// `Dynamic` node is outside those binders (blaze-ty's kind descriptors).
pub(crate) fn binder_count(k: TyKind) -> u32 {
    u32::from(matches!(k, TyKind::FnPtr(..) | TyKind::ExTrait(..) | TyKind::ExProj(..)))
}

fn child_depth(k: TyKind, depth: u32) -> Result<u32, SolveError> {
    depth.checked_add(binder_count(k)).ok_or(SolveError::Limit(Limit::Walk))
}

/// The `i`th child of `c`, reading lists with `get`.
pub(crate) fn child(c: Children, i: u32, get: impl Fn(List, u32) -> Ty) -> Ty {
    match c {
        Children::None => Ty::NONE,
        Children::One(a) => a,
        Children::Two(a, b) => {
            if i == 0 {
                a
            } else {
                b
            }
        }
        Children::List(l) => get(l, i),
        Children::ListThen(l, t) => {
            if i < l.len {
                get(l, i)
            } else {
                t
            }
        }
    }
}

/// `k` with its children replaced by `kids` (in `children` order), made in the arena.
pub fn rebuild<T: Tys>(tys: &mut T, k: TyKind, kids: &[Ty]) -> Result<Ty, SolveError> {
    let n = kids.len();
    // Fixed child positions and the trailing operand of ListThen require the
    // exact arity of the original node. A function pointer also needs an output.
    if n != crate::index(arity(children(k))) || (n == 0 && matches!(k, TyKind::FnPtr(..))) {
        return Err(SolveError::Malformed(crate::error::bad_pred()));
    }
    let malformed = || SolveError::Malformed(crate::error::bad_pred());
    let kid = |i: usize| kids.get(i).copied().ok_or_else(malformed);
    let k2 = match k {
        TyKind::Tuple(_) => TyKind::Tuple(tys.mk_list(kids)?),
        TyKind::Record(s, d, _) => TyKind::Record(s, d, tys.mk_list(kids)?),
        TyKind::Union(_) => TyKind::Union(tys.mk_list(kids)?),
        TyKind::Adt(d, _) => TyKind::Adt(d, tys.mk_list(kids)?),
        TyKind::FnDef(d, _) => TyKind::FnDef(d, tys.mk_list(kids)?),
        TyKind::FnPtr(_, h) => TyKind::FnPtr(tys.mk_list(kids)?, h),
        TyKind::Closure(d, _) => TyKind::Closure(d, tys.mk_list(kids)?),
        TyKind::Coroutine(d, _) => TyKind::Coroutine(d, tys.mk_list(kids)?),
        TyKind::Alias(r, a, d, _) => TyKind::Alias(r, a, d, tys.mk_list(kids)?),
        TyKind::ExTrait(d, _) => TyKind::ExTrait(d, tys.mk_list(kids)?),
        TyKind::Ref(_, _, m) => TyKind::Ref(kid(0)?, kid(1)?, m),
        TyKind::OutRef(..) => TyKind::OutRef(kid(0)?, kid(1)?),
        TyKind::Array(..) => TyKind::Array(kid(0)?, kid(1)?),
        TyKind::RawPtr(_, m) => TyKind::RawPtr(kid(0)?, m),
        TyKind::Slice(_) => TyKind::Slice(kid(0)?),
        TyKind::Pat(..) => {
            let (&base, ranges) = kids.split_last().ok_or_else(malformed)?;
            TyKind::Pat(base, tys.mk_list(ranges)?)
        }
        TyKind::Dynamic(..) => {
            let (&region, predicates) = kids.split_last().ok_or_else(malformed)?;
            TyKind::Dynamic(tys.mk_list(predicates)?, region)
        }
        TyKind::ExProj(d, ..) => {
            let (&term, args) = kids.split_last().ok_or_else(malformed)?;
            TyKind::ExProj(d, tys.mk_list(args)?, term)
        }
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Foreign(_) | TyKind::Param(_) | TyKind::Placeholder(..)
        | TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(_) | TyKind::Error | TyKind::ReStatic
        | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..) | TyKind::RePlaceholder(..)
        | TyKind::ConstValue(..) | TyKind::ConstParam(_) | TyKind::ExAuto(_) => k,
    };
    tys.mk(k2)
}

/// `root` with every subterm `t` for which `replace` answers `Some(r)` replaced by `r` (not
/// walked into). `replace` sees each node before its children. Unchanged subterms keep their
/// handles.
pub fn fold<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    root: Ty,
    mut replace: impl FnMut(&mut T, Ty) -> Result<Option<Ty>, SolveError>,
) -> Result<Ty, SolveError> {
    fold_at_depth(tys, s, root, |tys, _, t, _| replace(tys, t))
}

pub(crate) fn fold_at_depth<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    root: Ty,
    replace: impl FnMut(&mut T, &mut Scratch<'_>, Ty, u32) -> Result<Option<Ty>, SolveError>,
) -> Result<Ty, SolveError> {
    fold_mapped::<false, T>(tys, s, root, replace)
}

fn fold_mapped<const RESOLVE: bool, T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    root: Ty,
    mut replace: impl FnMut(&mut T, &mut Scratch<'_>, Ty, u32) -> Result<Option<Ty>, SolveError>,
) -> Result<Ty, SolveError> {
    let base_work = s.stacks.work.len();
    let base_out = s.stacks.out.len();
    let result = fold_walk::<RESOLVE, T>(tys, s, root, base_work, base_out, &mut replace);
    s.stacks.work.truncate(base_work);
    s.stacks.out.truncate(base_out);
    result
}

fn fold_walk<const RESOLVE: bool, T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    root: Ty,
    base_work: usize,
    base_out: usize,
    replace: &mut impl FnMut(&mut T, &mut Scratch<'_>, Ty, u32) -> Result<Option<Ty>, SolveError>,
) -> Result<Ty, SolveError> {
    let mut fuel = WalkFuel(MAX_WALK);
    fuel.charge(1)?;
    with alloc = s.memo.alloc { s.stacks.work.try_push((root, 0, u32::MAX)).map_err(|e| SolveError::Allocation(e.why))?; }
    while s.stacks.work.len() > base_work {
        let (t, depth, state) = *s.stacks.work.last().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if state == u32::MAX {
            let t = if RESOLVE {
                let resolved = tys.shallow_resolve(t);
                if let Some(result) = s.resolved.get(resolved, 0) {
                    s.stacks.work.pop();
                    with alloc = s.memo.alloc { s.stacks.out.try_push(result).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                resolved
            } else {
                t
            };
            if let Some(r) = replace(tys, s, t, depth)? {
                s.stacks.work.pop();
                with alloc = s.memo.alloc { s.stacks.out.try_push(r).map_err(|e| SolveError::Allocation(e.why))?; }
                continue;
            }
            let k = tys.kind(t);
            let c = children(k);
            let n = arity(c);
            fuel.charge(crate::index(n))?;
            if n == 0 {
                s.stacks.work.pop();
                with alloc = s.memo.alloc { s.stacks.out.try_push(t).map_err(|e| SolveError::Allocation(e.why))?; }
                continue;
            }
            let start = crate::error::row(s.stacks.out.len())?;
            let last = s.stacks.work.last_mut().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            *last = (t, depth, start);
            let next_depth = child_depth(k, depth)?;
            for i in (0..n).rev() {
                let ch = child(c, i, |l, j| tys.list_get(l, j));
                with alloc = s.memo.alloc { s.stacks.work.try_push((ch, next_depth, u32::MAX)).map_err(|e| SolveError::Allocation(e.why))?; }
            }
        } else {
            s.stacks.work.pop();
            let start = crate::index(state);
            let k = tys.kind(t);
            let c = children(k);
            let n = arity(c);
            let kids = s.stacks.out.get(start..).filter(|tail| tail.len() == crate::index(n))
                .ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
            let same = (0..n).zip(kids).all(|(i, &kid)| {
                kid == child(c, i, |l, j| tys.list_get(l, j))
            });
            let r = if same {
                t
            } else if let TyKind::FnPtr(_, h) = k {
                let binder = tys.fn_binder(t);
                let io = tys.mk_list(kids)?;
                tys.mk_fn_ptr(io, h, binder)?
            } else {
                rebuild(tys, k, kids)?
            };
            s.stacks.out.truncate(start);
            if RESOLVE {
                s.resolved.insert(t, 0, r)?;
            }
            with alloc = s.memo.alloc { s.stacks.out.try_push(r).map_err(|e| SolveError::Allocation(e.why))?; }
        }
    }
    s.stacks.out.get(base_out).copied().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))
}

/// How a portable term's generic parameters are instantiated.
#[derive(Clone, Copy)]
pub struct Inst<'i> {
    /// Each declaration contributes lifetimes, then type and const arguments.
    /// Trait Self occupies type slot zero. A GAT appends another declaration.
    pub args: &'i [Ty],
    /// A variable of the enclosing binder becomes `bound[i]` at any depth (empty: kept as is).
    pub bound: &'i [Ty],
}

/// The portable term `root` of `p` in the arena, its parameters instantiated by `inst`.
/// A parameter past `inst` is `Malformed::Param` naming the caller's line.
#[track_caller]
pub fn import<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, p: Portable<'_>, root: Ty, inst: Inst<'_>) -> Result<Ty, SolveError> {
    import_at(tys, s, p, root, inst, core::panic::Location::caller())
}

/// An ADT contributes a single declaration. Validate the whole block before
/// using a prefix offset, or a late lifetime can redirect a field obligation
/// to a different argument than the one selected by `import_args`.
pub(crate) fn region_prefix(len: u32, kind: impl Fn(u32) -> Option<TyKind>) -> Result<u32, SolveError> {
    if crate::index(len) > MAX_WALK {
        return Err(SolveError::Limit(Limit::Walk));
    }
    let mut regions = 0;
    for i in 0..len {
        let k = kind(i).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if is_region(k) {
            if regions != i {
                return Err(SolveError::Malformed(crate::error::bad_pred()));
            }
            regions += 1;
        }
    }
    Ok(regions)
}

/// Resolve each ordinal in constant time, even when a GAT adds another
/// lifetime block after its parent's types. Already grouped arguments borrow
/// the caller's storage. Only interleaved blocks need a stable partition.
#[derive(Clone, Copy)]
struct ImportArgs<'i> {
    regions: &'i [Ty],
    values: &'i [Ty],
    bound: &'i [Ty],
}

fn import_args<'i, T: Tys>(
    tys: &T, inst: Inst<'i>, ordered: &'i mut cap::Vec<Ty>,
) -> Result<ImportArgs<'i>, SolveError> using alloc: Alloc<'_> {
    let args = inst.args;
    if args.len() > MAX_WALK {
        return Err(SolveError::Limit(Limit::Walk));
    }
    let mut count = 0;
    let mut mixed = false;
    for (i, &arg) in args.iter().enumerate() {
        if is_region(tys.kind(arg)) {
            mixed |= count != i;
            count += 1;
        }
    }
    let grouped = if mixed {
        ordered.try_resize(args.len(), Ty::NONE).map_err(SolveError::Allocation)?;
        let (mut r, mut v) = (0, count);
        for &arg in args {
            let j = if is_region(tys.kind(arg)) { &mut r } else { &mut v };
            *ordered.get_mut(*j).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))? = arg;
            *j += 1;
        }
        ordered.as_slice()
    } else {
        args
    };
    let (regions, values) = grouped.split_at(count);
    Ok(ImportArgs { regions, values, bound: inst.bound })
}

/// Evaluates a 0-child portable node `k` at binder depth `depth`.
#[inline]
fn import_zero_arity<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    k: TyKind,
    depth: u32,
    inst: ImportArgs<'_>,
    at: &'static core::panic::Location<'static>,
) -> Result<Ty, SolveError> {
    let missing = |index, args| SolveError::Malformed(Malformed::Param {
        index, args, at, goal: None, head: None,
    });
    if matches!(k, TyKind::FnPtr(..)) {
        // This path has no children. Even a nullary signature needs an output.
        return Err(SolveError::Malformed(Malformed::Pred { at, goal: None, asked_by: None }));
    }
    if let TyKind::Param(i) | TyKind::ConstParam(i) | TyKind::ReParam(i) = k {
        let slots = if is_region(k) { inst.regions } else { inst.values };
        let arg = *slots.get(crate::index(i)).ok_or_else(|| missing(i, u32::try_from(slots.len()).unwrap_or(u32::MAX)))?;
        let actual = tys.kind(arg);
        if actual != TyKind::Error && argument_sort(actual) != argument_sort(k) {
            return Err(SolveError::Malformed(Malformed::Sort {
                term: arg.0, met: argument_sort(actual), at, goal: None,
            }));
        }
        return land(tys, s, arg, depth);
    }
    if let TyKind::Bound(d, x) | TyKind::ReBound(d, x) = k {
        if !inst.bound.is_empty() {
            if d == depth {
                let index = if is_const(k) { x & !CONST_SLOT } else { x };
                let arg = *inst.bound.get(crate::index(index)).ok_or_else(|| missing(index, u32::try_from(inst.bound.len()).unwrap_or(u32::MAX)))?;
                return land_slot(tys, s, arg, depth, k, at);
            }
            // Removing the enclosing binder moves outer variables one level closer.
            if d > depth {
                if is_region(k) {
                    return tys.mk(TyKind::ReBound(d - 1, x));
                }
                return tys.mk_slot(true, d - 1, x & !CONST_SLOT, is_const(k));
            }
        }
    }
    if let TyKind::Bound(level, slot) | TyKind::Placeholder(level, slot) = k {
        return tys.mk_slot(matches!(k, TyKind::Bound(..)), level, slot & !CONST_SLOT, is_const(k));
    }
    tys.mk(k)
}

/// Fast-path for a 0-child root at binder depth 0: resolves without touching `memo` or `work`.
#[inline]
fn import_leaf<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    k: TyKind,
    inst: ImportArgs<'_>,
    at: &'static core::panic::Location<'static>,
) -> Option<Result<Ty, SolveError>> {
    if arity(children(k)) != 0 {
        return None;
    }
    let r = import_zero_arity(tys, s, k, 0, inst, at);
    if r.is_ok() {
        s.stats.terms_imported += 1;
    }
    Some(r)
}

/// [`import`] with the line a `Malformed::Param` names given: for a helper that imports from a
/// closure (which cannot forward its caller's location) and takes `at` once, `#[track_caller]`.
pub fn import_at<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    root: Ty,
    inst: Inst<'_>,
    at: &'static core::panic::Location<'static>,
) -> Result<Ty, SolveError> {
    let k = *p.nodes.get(crate::index(root.0)).ok_or_else(|| SolveError::Malformed(Malformed::PortableIndex {
        node: root.0, len: u32::try_from(p.nodes.len()).unwrap_or(u32::MAX),
    }))?;
    let mut ordered = guard(cap::Vec::new(), s.memo.alloc);
    let inst = with alloc = s.memo.alloc { import_args(tys, inst, &mut ordered.0)? };
    if let Some(r) = import_leaf(tys, s, k, inst, at) {
        return r;
    }
    // A post-order walk of the nodes `root` reaches (a record's table may hold other terms,
    // over other parameters, that this import must not touch). A child's index is below its
    // parent's (children come first in a table), which bounds the walk on a malformed table.
    s.memo.clear();
    let wb = s.stacks.work.len();
    let r = import_walk(tys, s, p, root, inst, at);
    s.stacks.work.truncate(wb);
    s.memo.clear();
    r
}

/// Imports every portable term in `roots` into `out` sharing one `memo` generation across all
/// elements (and without touching `memo` at all when every element is a 0-child leaf).
pub fn import_slice<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    roots: &[Ty],
    inst: Inst<'_>,
    out: &mut [Ty],
    at: &'static core::panic::Location<'static>,
) -> Result<(), SolveError> {
    if roots.len() != out.len() {
        return Err(SolveError::Malformed(Malformed::PortableIndex {
            node: u32::try_from(roots.len().min(out.len())).unwrap_or(u32::MAX),
            len: u32::try_from(out.len()).unwrap_or(u32::MAX),
        }));
    }
    let wb = s.stacks.work.len();
    let mut ordered = guard(cap::Vec::new(), s.memo.alloc);
    let inst = with alloc = s.memo.alloc { import_args(tys, inst, &mut ordered.0)? };
    let mut memo_started = false;
    let r = import_slice_inner(tys, s, p, roots, inst, out, at, &mut memo_started);
    s.stacks.work.truncate(wb);
    if memo_started {
        s.memo.clear();
    }
    r
}

fn import_slice_inner<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    roots: &[Ty],
    inst: ImportArgs<'_>,
    out: &mut [Ty],
    at: &'static core::panic::Location<'static>,
    memo_started: &mut bool,
) -> Result<(), SolveError> {
    let len = u32::try_from(p.nodes.len()).unwrap_or(u32::MAX);
    for (dst, &root) in out.iter_mut().zip(roots.iter()) {
        let k = *p.nodes.get(crate::index(root.0))
            .ok_or(SolveError::Malformed(Malformed::PortableIndex { node: root.0, len }))?;
        if let Some(res) = import_leaf(tys, s, k, inst, at) {
            *dst = res?;
            continue;
        }
        if !*memo_started {
            s.memo.clear();
            *memo_started = true;
        } else if let Some(cached) = s.memo.get(root, 0) {
            *dst = cached;
            continue;
        }
        *dst = import_walk(tys, s, p, root, inst, at)?;
    }
    Ok(())
}

/// Imports the portable list `l` of `p` into an arena `List`, sharing one `memo` generation
/// across its elements and avoiding heap allocation for lists of up to 8 elements.
pub fn import_list_at<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    l: List,
    inst: Inst<'_>,
    at: &'static core::panic::Location<'static>,
) -> Result<List, SolveError> {
    if l.len == 0 {
        return tys.mk_list(&[]);
    }
    let start = crate::index(l.start);
    let len = crate::index(l.len);
    let roots = p.lists.get(start..).and_then(|tail| tail.get(..len)).ok_or_else(|| {
        let available = u32::try_from(p.lists.len()).unwrap_or(u32::MAX);
        SolveError::Malformed(Malformed::PortableIndex { node: l.start.max(available), len: available })
    })?;
    let mut buf = [Ty::NONE; 8];
    if let Some(out) = buf.get_mut(..len) {
        import_slice(tys, s, p, roots, inst, out, at)?;
        tys.mk_list(out)
    } else {
        // Walk fuel bounds each root independently, not the number of roots.
        let values = with alloc = s.memo.alloc { cap::Vec::from_elem(Ty::NONE, roots.len()) };
        let mut out = guard(values, s.memo.alloc);
        import_slice(tys, s, p, roots, inst, &mut out.0, at)?;
        tys.mk_list(&out.0)
    }
}

fn import_walk<T: Tys>(
    tys: &mut T,
    s: &mut Scratch<'_>,
    p: Portable<'_>,
    root: Ty,
    inst: ImportArgs<'_>,
    at: &'static core::panic::Location<'static>,
) -> Result<Ty, SolveError> {
    // An absent slot yields the reserved handle, rejected by the child-before-parent check.
    let get = |l: List, x: u32| {
        p.lists.get(crate::index(l.start)..).and_then(|tail| tail.get(crate::index(x))).copied().unwrap_or(Ty::NONE)
    };
    let base = s.stacks.work.len();
    let mut fuel = WalkFuel(MAX_WALK);
    fuel.charge(1)?;
    with alloc = s.memo.alloc { s.stacks.work.try_push((root, 0, 0)).map_err(|e| SolveError::Allocation(e.why))?; }
    while s.stacks.work.len() > base {
        let (t, depth, exit) = s.stacks.work.pop().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        if exit == 0 && s.memo.get(t, depth).is_some() {
            continue;
        }
        let k = *p.nodes.get(crate::index(t.0)).ok_or_else(|| SolveError::Malformed(Malformed::PortableIndex {
            node: t.0, len: u32::try_from(p.nodes.len()).unwrap_or(u32::MAX),
        }))?;
        let c = children(k);
        let n = arity(c);
        let next_depth = child_depth(k, depth)?;
        if exit == 0 {
            if let Children::List(l) | Children::ListThen(l, _) = c {
                if crate::index(l.start).checked_add(crate::index(l.len)).map_or(true, |end| end > p.lists.len()) {
                    return Err(SolveError::Malformed(Malformed::PortableIndex {
                        node: l.start,
                        len: u32::try_from(p.lists.len()).unwrap_or(u32::MAX),
                    }));
                }
            }
            if n == 0 {
                let made = import_zero_arity(tys, s, k, depth, inst, at)?;
                s.stats.terms_imported += 1;
                s.memo.insert(t, depth, made)?;
                continue;
            }
            // The exit also costs a step. Memo hits still require reading each edge.
            fuel.charge(1)?;
            fuel.charge(crate::index(n))?;
            with alloc = s.memo.alloc { s.stacks.work.try_push((t, depth, 1)).map_err(|e| SolveError::Allocation(e.why))?; }
            for j in (0..n).rev() {
                let ch = child(c, j, get);
                if ch.0 >= t.0 {
                    s.stacks.work.truncate(base);
                    return Err(SolveError::Malformed(Malformed::PortableIndex { node: ch.0, len: t.0 }));
                }
                if s.memo.get(ch, next_depth).is_none() {
                    with alloc = s.memo.alloc { s.stacks.work.try_push((ch, next_depth, 0)).map_err(|e| SolveError::Allocation(e.why))?; }
                }
            }
            continue;
        }
        // The walk is post-order over a DAG (every child is below its parent, refused above as
        // `PortableIndex` otherwise) and the memo never evicts, so every child was memoized at
        // `next_depth` before its parent's exit: a miss is a bug in this walk, not in the input.
        let memo = &s.memo;
        let memo_child = |j| {
            let ch = child(c, j, get);
            memo.get(ch, next_depth).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))
        };
        let mut buf = [Ty::NONE; 8];
        let made = if let Some(kids) = buf.get_mut(..crate::index(n)) {
            for (j, kid) in (0..n).zip(kids.iter_mut()) {
                *kid = memo_child(j)?;
            }
            rebuild(tys, k, kids)?
        } else {
            s.stacks.kids.clear();
            for j in 0..n {
                with alloc = s.memo.alloc { s.stacks.kids.try_push(memo_child(j)?).map_err(|e| SolveError::Allocation(e.why))?; }
            }
            rebuild(tys, k, &s.stacks.kids)?
        };
        s.stats.terms_imported += 1;
        s.memo.insert(t, depth, made)?;
    }
    s.memo.get(root, 0).ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))
}

/// An argument entering a binder must retain references to its own surrounding binders.
pub(crate) fn land<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, arg: Ty, depth: u32) -> Result<Ty, SolveError> {
    if depth == 0 || !tys.flags(arg).has(crate::term::Flags::HAS_BOUND) {
        return Ok(arg);
    }
    tys.shift_in(s, arg, depth)
}

fn argument_sort(k: TyKind) -> Met {
    if is_region(k) { Met::Region } else if is_const(k) { Met::Const } else { Met::Ty }
}

/// The slot's sort comes from its use. Only the generic seeds created by
/// `Cx::placeholders` and `Cx::fresh_args` may be specialized to another sort.
fn land_slot<T: Tys>(
    tys: &mut T, s: &mut Scratch<'_>, arg: Ty, depth: u32, slot: TyKind,
    at: &'static core::panic::Location<'static>,
) -> Result<Ty, SolveError> {
    let k = tys.kind(arg);
    let met = argument_sort(k);
    if met == argument_sort(slot) {
        return land(tys, s, arg, depth);
    }
    if is_region(slot) || is_const(slot) {
        if let TyKind::Placeholder(u, i) = k {
            // Solver-created placeholders are dense. Never reinterpret an
            // indirect arena row as a direct slot of a different sort.
            if i < crate::canon::MAX_VARS {
                return tys.mk(if is_region(slot) { TyKind::RePlaceholder(u, i) } else { TyKind::Placeholder(u, CONST_SLOT | i) });
            }
        }
        if let TyKind::Infer(v) = k {
            if v.kind == VarKind::Ty {
                let sort = if is_region(slot) { VarKind::Region } else { VarKind::Const };
                if let Some(&var) = s.bound_vars.get(&(arg, sort)) {
                    return Ok(var);
                }
                let var = tys.fresh(sort)?;
                let previous = s.bound_vars.insert((arg, sort), var);
                debug_assert!(previous.is_none());
                return Ok(var);
            }
        }
    }
    Err(SolveError::Malformed(Malformed::Sort { term: arg.0, met, at, goal: None }))
}

/// Minimum width of an implicit binder enclosing this root. Inner binders own
/// their own slots. A farther-out reference would escape a standalone goal.
pub(crate) fn bound_width<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, root: Ty) -> Result<u32, SolveError> {
    let mut width = 0;
    if tys.flags(root).has(crate::term::Flags::HAS_BOUND) {
        fold_at_depth(tys, s, root, |tys, _, t, depth| {
            if !tys.flags(t).has(crate::term::Flags::HAS_BOUND) {
                return Ok(Some(t));
            }
            let k = tys.kind(t);
            if let TyKind::Bound(d, slot) | TyKind::ReBound(d, slot) = k {
                if d > depth {
                    return Err(SolveError::Malformed(crate::error::bad_pred()));
                }
                if d == depth {
                    let i = if is_region(k) { slot } else { tys.slot_index(t, slot) };
                    width = width.max(i.checked_add(1).ok_or(SolveError::Limit(Limit::Arena))?);
                }
            }
            Ok(None)
        })?;
    }
    Ok(width)
}

/// Instantiates the binder enclosing an arena term, including its uses under other binders.
#[track_caller]
pub(crate) fn instantiate_bound<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, root: Ty, with: List) -> Result<Ty, SolveError> {
    if !tys.flags(root).has(crate::term::Flags::HAS_BOUND) {
        return Ok(root);
    }
    let at = core::panic::Location::caller();
    fold_at_depth(tys, s, root, |tys, s, t, depth| {
        if !tys.flags(t).has(crate::term::Flags::HAS_BOUND) {
            return Ok(Some(t));
        }
        let k = tys.kind(t);
        if let TyKind::Bound(d, slot) | TyKind::ReBound(d, slot) = k {
            if d == depth {
                let i = if is_region(k) { slot } else { tys.slot_index(t, slot) };
                if i >= with.len {
                    return Err(SolveError::Malformed(Malformed::Param {
                        index: i, args: with.len, at, goal: None, head: None,
                    }));
                }
                let arg = tys.list_get(with, i);
                return Ok(Some(land_slot(tys, s, arg, depth, k, at)?));
            }
            if d > depth {
                return Ok(Some(tys.reindex_bound(t, d - 1, slot)?));
            }
        }
        Ok(None)
    })
}

/// Term walks and canonical encoding share a single implementation across
/// caller-owned typeck/cert vectors and the solver's capability-backed scratch.
pub(crate) trait WorkBuffer<T: Copy>: core::ops::Deref<Target = [T]> {
    fn try_reserve(#[blaze::consumes] &mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_>;
    fn push(#[blaze::consumes] &mut self, item: T) using alloc: Alloc<'_>;
    fn pop(#[blaze::consumes] &mut self) -> Option<T>;
    fn truncate(#[blaze::consumes] &mut self, len: usize);
}

impl<T: Copy> WorkBuffer<T> for cap::Vec<T> {
    fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        cap::Vec::try_reserve(self, additional)
    }

    fn push(&mut self, item: T) using alloc: Alloc<'_> {
        cap::Vec::push(self, item);
    }

    fn pop(&mut self) -> Option<T> { cap::Vec::pop(self) }
    fn truncate(&mut self, len: usize) { cap::Vec::truncate(self, len); }
}

impl<T: Copy> WorkBuffer<T> for Vec<T, Alloc<'_>> {
    fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        Vec::try_reserve(self, additional)
    }

    fn push(&mut self, item: T) using alloc: Alloc<'_> {
        Vec::push(self, item);
    }

    fn pop(&mut self) -> Option<T> { Vec::pop(self) }
    fn truncate(&mut self, len: usize) { Vec::truncate(self, len); }
}

/// For idempotent checks over several roots in the same inference state.
/// Start a new generation before changing either the check or any bindings.
pub(crate) struct VisitDag<'a> {
    work: cap::Vec<(Ty, u32)>,
    seen: TermMemo<'a>,
}

impl Drop for VisitDag<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.work, cap::Vec::new()).drop_with(self.seen.alloc);
    }
}

impl<'a> VisitDag<'a> {
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self { work: cap::Vec::new(), seen: TermMemo::new_in(alloc) }
    }

    pub(crate) fn clear(&mut self) {
        self.seen.clear();
    }

    pub(crate) fn visit<T: Tys>(&mut self, tys: &T, root: Ty, mut f: impl FnMut(TyKind) -> bool) -> Result<(), SolveError> {
        let seen = &mut self.seen;
        with alloc = seen.alloc {
            visit_with_fuel(tys, &mut self.work, root, &mut WalkFuel(MAX_WALK), |t, k, _| {
                Ok(seen.insert(t, 0, t)? && f(k))
            })
        }
    }
}

/// Visits every node of `root` (resolving variables at each node) before its children, until
/// `visit` answers `false` for a node (its children are then skipped). Returns `Err(Walk)`
/// past `MAX_WALK` nodes.
pub fn visit<T: Tys>(
    tys: &T,
    work: &mut Vec<(Ty, u32), Alloc<'_>>,
    root: Ty,
    f: impl FnMut(Ty, TyKind) -> bool,
) -> Result<(), SolveError> {
    with alloc = *work.allocator() { visit_cap(tys, work, root, f) }
}

pub(crate) fn visit_cap<T: Tys, #[blaze::linear] W: WorkBuffer<(Ty, u32)>>(
    tys: &T,
    work: &mut W,
    root: Ty,
    mut f: impl FnMut(Ty, TyKind) -> bool,
) -> Result<(), SolveError> using alloc: Alloc<'_> {
    visit_with_fuel(tys, work, root, &mut WalkFuel(MAX_WALK), |t, k, _| Ok(f(t, k)))
}

pub(crate) fn visit_with_fuel<T: Tys, #[blaze::linear] W: WorkBuffer<(Ty, u32)>>(
    tys: &T,
    work: &mut W,
    root: Ty,
    remaining: &mut WalkFuel,
    mut f: impl FnMut(Ty, TyKind, u32) -> Result<bool, SolveError>,
) -> Result<(), SolveError> using alloc: Alloc<'_> {
    // Charge at scheduling time, including siblings still on the stack.
    // No child is read until the entire batch fits.
    remaining.charge(1)?;
    let base = work.len();
    work.try_reserve(1).map_err(SolveError::Allocation)?;
    work.push((root, 0));
    while work.len() > base {
        let (t, depth) = work.pop().ok_or_else(|| SolveError::Malformed(crate::error::bad_pred()))?;
        let t = tys.shallow_resolve(t);
        let k = tys.kind(t);
        if !f(t, k, depth).map_err(|err| {
            work.truncate(base);
            err
        })? {
            continue;
        }
        let c = children(k);
        let width = arity(c);
        let next = remaining.charge(crate::index(width)).and_then(|()| child_depth(k, depth))
            .and_then(|next| {
                work.try_reserve(crate::index(width)).map_err(SolveError::Allocation)?;
                Ok(next)
            })
            .map_err(|e| {
                work.truncate(base);
                e
            })?;
        for i in (0..width).rev() {
            work.push((child(c, i, |l, j| tys.list_get(l, j)), next));
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn adt_prefix_checks_every_argument_within_the_walk_limit() -> Result<(), core::num::TryFromIntError> {
    let args = [TyKind::ReStatic, TyKind::Bool, TyKind::ConstParam(0)];
    let kind = |i: u32| args.get(crate::index(i)).copied();
    assert_eq!(region_prefix(0, kind), Ok(0));
    assert_eq!(region_prefix(1, kind), Ok(1));
    assert_eq!(region_prefix(3, kind), Ok(1));
    assert!(matches!(region_prefix(4, kind), Err(SolveError::Malformed(_))));
    assert_eq!(region_prefix(u32::try_from(MAX_WALK)? + 1, kind), Err(SolveError::Limit(Limit::Walk)));
    Ok(())
}

#[cfg(test)]
#[test]
fn visit_charges_pending_siblings_and_preserves_occurrences() -> Result<(), SolveError> {
    use crate::testing::tys::TestTys;
    let mut tys = TestTys::new();
    let leaf = tys.mk(TyKind::Bool)?;
    let pair = tys.mk_list(&[leaf, leaf])?;
    let child = tys.mk(TyKind::Tuple(pair))?;
    let roots = tys.mk_list(&[child, leaf])?;
    let root = tys.mk(TyKind::Tuple(roots))?;
    let alloc = blaze_own::testing::heap().alloc();
    let mut work = guard(cap::Vec::new(), alloc);
    with alloc = alloc { work.0.push((leaf, 17)); }
    let mut visits = 0;
    let failed = with alloc = alloc {
        visit_with_fuel(&tys, &mut work.0, root, &mut WalkFuel(4), |_, _, _| {
            visits += 1;
            Ok(true)
        })
    };
    assert_eq!(failed, Err(SolveError::Limit(Limit::Walk)));
    assert_eq!(visits, 2);
    assert_eq!(work.0.as_slice(), &[(leaf, 17)]);
    let mut order = guard(cap::Vec::new(), alloc);
    with alloc = alloc {
        visit_with_fuel(&tys, &mut work.0, root, &mut WalkFuel(5), |t, _, _| {
            order.0.push(t);
            Ok(true)
        })?;
    }
    assert_eq!(order.0.as_slice(), &[root, child, leaf, leaf, leaf]);
    assert_eq!(work.0.as_slice(), &[(leaf, 17)]);
    let mut dag = VisitDag::new_in(blaze_own::testing::heap().alloc());
    let mut count = 0;
    for t in [root, child] {
        dag.visit(&tys, t, |_| {
            count += 1;
            true
        })?;
    }
    assert_eq!(count, 3);
    dag.clear();
    dag.visit(&tys, child, |_| {
        count += 1;
        true
    })?;
    assert_eq!(count, 5);
    Ok(())
}

/// `root` with every bound variable resolved, deeply.
pub fn resolve<T: Tys>(tys: &mut T, s: &mut Scratch<'_>, root: Ty) -> Result<Ty, SolveError> {
    if tys.flags(root).no_infer() {
        return Ok(root);
    }
    // Enter the resolved node before scheduling children. Each ancestor is
    // rebuilt once, even when every level exposes another bound variable.
    s.resolved.clear();
    fold_mapped::<true, T>(tys, s, root, |tys, _, t, _| {
        Ok(tys.flags(t).no_infer().then_some(t))
    })
}

#[cfg(test)]
#[test]
fn const_binders_open_by_index_and_preserve_sort_across_roots() -> Result<(), SolveError> {
    use crate::testing::tys::TestTys;
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(blaze_own::testing::heap().alloc());
    let nodes = [TyKind::Bound(0, CONST_SLOT), TyKind::Bound(1, CONST_SLOT), TyKind::ReBound(0, 0)];
    let p = Portable { nodes: &nodes, lists: &[] };
    let n = tys.mk(nodes[0])?;
    let outer = tys.mk(nodes[1])?;
    let seed = tys.fresh(VarKind::Ty)?;
    let with = tys.mk_list(&[seed])?;
    let inst = Inst { args: &[], bound: &[seed] };
    let var = import(&mut tys, &mut s, p, Ty(0), inst)?;
    assert!(matches!(tys.kind(var), TyKind::Infer(v) if v.kind == VarKind::Const));
    assert_eq!(instantiate_bound(&mut tys, &mut s, n, with)?, var);
    let re = import(&mut tys, &mut s, p, Ty(2), inst)?;
    assert!(matches!(tys.kind(re), TyKind::Infer(v) if v.kind == VarKind::Region));
    assert_eq!(instantiate_bound(&mut tys, &mut s, outer, with)?, n);
    assert_eq!(import(&mut tys, &mut s, p, Ty(1), inst)?, n);
    let rigid = tys.mk(TyKind::Placeholder(2, 7))?;
    let with = tys.mk_list(&[rigid])?;
    let opened = instantiate_bound(&mut tys, &mut s, n, with)?;
    assert_eq!(tys.kind(opened), TyKind::Placeholder(2, CONST_SLOT | 7));
    let wrong = tys.mk(TyKind::Bool)?;
    let bad = import(&mut tys, &mut s, p, Ty(0), Inst { args: &[], bound: &[wrong] });
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Sort { met: Met::Ty, .. }))));
    let past = tys.mk(TyKind::Bound(0, CONST_SLOT | 1))?;
    let bad = instantiate_bound(&mut tys, &mut s, past, with);
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Param { index: 1, args: 1, .. }))));
    // Region indices do not use the type/const tag bit.
    let past = tys.mk(TyKind::ReBound(0, CONST_SLOT))?;
    let bad = instantiate_bound(&mut tys, &mut s, past, with);
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Param { index: CONST_SLOT, args: 1, .. }))));
    Ok(())
}

#[cfg(test)]
#[test]
fn portable_lifetimes_use_declaration_order_and_shift_only_under_binders() -> Result<(), SolveError> {
    use crate::term::Def;
    use crate::testing::tys::TestTys;
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(blaze_own::testing::heap().alloc());
    let nodes = [
        TyKind::ReParam(1),
        TyKind::ReParam(0),
        TyKind::ExTrait(Def(1), List { start: 0, len: 2 }),
        TyKind::Dynamic(List { start: 2, len: 1 }, Ty(0)),
        TyKind::Param(0),
        TyKind::Param(1),
        TyKind::ConstParam(0),
    ];
    let p = Portable { nodes: &nodes, lists: &[Ty(0), Ty(1), Ty(2)] };
    let t = tys.mk(TyKind::Bool)?;
    let r = tys.mk(TyKind::ReStatic)?;
    let free = tys.mk(TyKind::ReBound(0, 3))?;
    let inst = Inst { args: &[r, free, t], bound: &[] };
    assert_eq!(import(&mut tys, &mut s, p, Ty(4), inst)?, t);
    let object = import(&mut tys, &mut s, p, Ty(3), inst)?;
    let TyKind::Dynamic(preds, lifetime) = tys.kind(object) else { panic!("lost object") };
    assert_eq!(lifetime, free);
    let TyKind::ExTrait(_, args) = tys.kind(tys.list_get(preds, 0)) else { panic!("lost principal") };
    assert_eq!(tys.kind(tys.list_get(args, 0)), TyKind::ReBound(1, 3));
    assert_eq!(tys.list_get(args, 1), r);
    let other = tys.mk(TyKind::Char)?;
    let trait_ref = Inst { args: &[t, r, free, other], bound: &[] };
    assert_eq!(import(&mut tys, &mut s, p, Ty(4), trait_ref)?, t);
    assert_eq!(import(&mut tys, &mut s, p, Ty(5), trait_ref)?, other);
    assert_eq!(import(&mut tys, &mut s, p, Ty(0), trait_ref)?, free);
    let bad = import(&mut tys, &mut s, p, Ty(0), Inst { args: &[r, t], bound: &[] });
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Param { index: 1, args: 1, .. }))));
    let bad = import(&mut tys, &mut s, p, Ty(6), inst);
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Sort { met: Met::Ty, .. }))));
    let n = tys.fresh(VarKind::Const)?;
    let inst = Inst { args: &[r, n], bound: &[] };
    assert_eq!(import(&mut tys, &mut s, p, Ty(6), inst)?, n);
    let bad = import(&mut tys, &mut s, p, Ty(4), inst);
    assert!(matches!(bad, Err(SolveError::Malformed(Malformed::Sort { met: Met::Const, .. }))));
    Ok(())
}

#[cfg(test)]
#[test]
fn malformed_import_widths_cannot_skip_children() {
    use crate::testing::tys::TestTys;
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(blaze_own::testing::heap().alloc());
    let nodes = [TyKind::Bool, TyKind::Pat(Ty(0), List { start: 0, len: u32::MAX })];
    let p = Portable { nodes: &nodes, lists: &[] };
    let inst = Inst { args: &[], bound: &[] };
    let result = import(&mut tys, &mut s, p, Ty(1), inst);
    assert!(matches!(result, Err(SolveError::Malformed(Malformed::PortableIndex { .. }))));
    let result = import_slice(&mut tys, &mut s, p, &[Ty(0)], inst, &mut [], core::panic::Location::caller());
    assert!(matches!(result, Err(SolveError::Malformed(Malformed::PortableIndex { .. }))));
}

#[cfg(test)]
#[test]
fn resolve_shares_diamonds_only_within_one_inference_state() -> Result<(), SolveError> {
    use crate::testing::tys::TestTys;
    use crate::tys::Relate;
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let leaf = tys.fresh(VarKind::Ty)?;
    let value = tys.mk(TyKind::Bool)?;
    let mut root = leaf;
    let mut expected = value;
    // A tree expansion exceeds MAX_WALK. The DAG has just 25 nodes.
    for _ in 0..24 {
        let pair = tys.mk_list(&[root, root])?;
        root = tys.mk(TyKind::Tuple(pair))?;
        let pair = tys.mk_list(&[expected, expected])?;
        expected = tys.mk(TyKind::Tuple(pair))?;
    }
    let snap = tys.snapshot();
    assert!(tys.unify(leaf, value, Relate::Structural, &mut deferred)?);
    assert_eq!(resolve(&mut tys, &mut s, root)?, expected);
    tys.rollback_to(snap);
    assert_eq!(resolve(&mut tys, &mut s, root)?, root);
    Ok(())
}

#[cfg(test)]
#[test]
fn resolve_descends_through_composite_bindings_in_one_walk() -> Result<(), SolveError> {
    use crate::testing::tys::TestTys;
    use crate::tys::Relate;
    let alloc = blaze_own::testing::heap().alloc();
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(alloc);
    let mut deferred = Vec::new_in(alloc);
    let mut expected = tys.mk(TyKind::Bool)?;
    let mut term = expected;
    for _ in 0..80 {
        let v = tys.fresh(VarKind::Ty)?;
        let value = tys.mk(TyKind::Slice(term))?;
        assert!(tys.unify(v, value, Relate::Structural, &mut deferred)?);
        term = v;
        expected = tys.mk(TyKind::Slice(expected))?;
    }
    assert_eq!(resolve(&mut tys, &mut s, term)?, expected);
    Ok(())
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod list_index_tests;
