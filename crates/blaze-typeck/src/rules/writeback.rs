//! Writeback: the walk's handles resolved and exported into the record's own type table.
//!
//! Follows rustc_hir_typeck/src/writeback.rs (`resolve_type_vars_in_body`, `Resolver`),
//! checked against Relax's port of it @8d1a764 (types/src/typeck/writeback.rs,
//! `resolve_type_vars_in_body` and `WritebackCx::resolve`).
//!
//! Every type is resolved fully and exported children first, each handle once (a cache from
//! handle to portable type), into a hash-consed table, so the record's bytes depend only on
//! what was inferred and the order of first use (rule 25). A type that still holds an
//! unresolved variable becomes the error type as a whole (Relax: `if has_infer(ty) { unresolved
//! = true; ty = error }`), and the body gets one E0282 when it has no other error (Relax reports
//! it once, after every type, at the body's last position; here at the first node holding one,
//! which says where). Sparse tables are sorted by expression, stably, so each expression's
//! adjustments stay in order.

use super::MAX_INITIAL_CAPACITY;
use super::async_fn::bounded_portable_children;
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Soa, Vec};

use crate::columns::{Adjusts, Callees, CapturePlaceRows, CaptureProjs, Captures, Checked, Closures, ConstArgs, ExprDefs, Fields, FruFields, PatConstArgs, PatDefs, UnionPats};
use crate::ty::ClosureKind;

/// `Checked::selected`'s rows (impl-per-call).
mod selected_rows;
use crate::diag::{At, Diag, DiagCode};
use crate::error::{CheckError, Limit, Malformed, table_alloc};
use blaze_hash::{FixedState, HashMap, Map, MapOpts};

use crate::ids::{ExprId, ItemKey, List, PatId};
use crate::machine::{Machine, NAME_HASH_THRESHOLD};
use crate::portable::{PNode, PTy, PortableTys};
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::World;

/// The most steps one body's export may take: far above any real body, a typed error past it.
const EXPORT_STEPS: u64 = 1 << 28;

/// Maximum pending type handles, parameter list width or distinct types per variable search.
const MOST_TYPE_WORK: usize = 1 << 22;

fn writeback_row<T: Copy>(rows: &[T], i: usize, column: &'static str) -> Result<T, CheckError> {
    match rows.get(i) {
        Some(&row) => Ok(row),
        None => {
            let start = crate::table_index(i)?;
            Err(CheckError::Malformed(Malformed::List { column, start, len: 1 }))
        }
    }
}

/// The export state: the table, and the handle-to-portable cache.
struct Export<'a> {
    out: PortableTys<'a>,
    /// Each exported handle: its portable type, and whether it held an unresolved variable
    /// (then the portable type is the error type).
    cache: HashMap<Ty, (PTy, bool), Alloc<'a>>,
    steps: u64,
    /// Whether E0282 was reported by writeback.
    reported: bool,
}

impl<'a> Export<'a> {
    fn cached(&self, t: Ty) -> Option<PTy> {
        self.cache.get(&t).map(|&(p, _)| p)
    }

    fn child(&self, owner: ItemKey, parent: Ty, child: Ty) -> Result<(PTy, bool), CheckError> {
        self.cache.get(&child).copied().ok_or(CheckError::Malformed(Malformed::WritebackChild { owner, parent, child }))
    }

    fn insert(&mut self, t: Ty, p: PTy, holds_var: bool) {
        self.cache.insert(t, (p, holds_var));
    }
}

/// Trailing metadata columns assembled in [`Machine::wb_tail_metadata`].
struct TailMetadata<'a> {
    findings: Vec<crate::rules::args_inline::TypedFinding, Alloc<'a>>,
    undecided: Vec<crate::rules::unsafety::Undecided, Alloc<'a>>,
    index_mut: Vec<ExprId, Alloc<'a>>,
    bounds_elided: Vec<ExprId, Alloc<'a>>,
    call_using_args: Vec<crate::columns::ResolvedUsingArg, Alloc<'a>>,
    local_region_owners: Vec<(PatId, PatId), Alloc<'a>>,
    coroutine_witnesses: Vec<(ExprId, crate::columns::CoroutineWitness), Alloc<'a>>,
    inferred_output: Option<PTy>,
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// Visit a type's immediate children in lowering order, checking the full fanout
    /// before any allocation. The caller supplies the number of additional slots left.
    #[inline(never)]
    pub(super) fn bounded_ty_children(
        &self,
        v: TyView,
        out: &mut blaze_own::cap::Vec<Ty>,
        remaining: usize,
    ) -> Result<(), CheckError> {
        let (first, second, list) = match v {
            TyView::Tuple(l) | TyView::Record(_, l) | TyView::Union(l) | TyView::Adt(_, l)
            | TyView::FnDef(_, l) | TyView::FnPtr(l, _) | TyView::Opaque(_, l)
            | TyView::Alias { args: l, .. } | TyView::ClosureOf { args: l, .. }
            | TyView::Dynamic(l) | TyView::ExTrait(_, l) | TyView::ExProj { args_term: l, .. } => (None, None, Some(l)),
            TyView::CoroutineOf { args, output, interior, .. } => (Some(output), Some(interior), Some(args)),
            TyView::Ref(_, t) | TyView::OutRef(t) | TyView::Ptr(_, t) | TyView::Slice(t)
            | TyView::Closure(_, t) | TyView::ConstValue { ty: t, .. } => (Some(t), None, None),
            TyView::Future(_, o, i) | TyView::Array(o, i) => (Some(o), Some(i), None),
            TyView::Pat(b, l) => (Some(b), None, Some(l)),
            TyView::Bool
            | TyView::Char
            | TyView::Int(_)
            | TyView::Uint(_)
            | TyView::Float(_)
            | TyView::Str
            | TyView::Never
            | TyView::Param(_)
            | TyView::Infer(_)
            | TyView::ConstParam(_)
            | TyView::ConstInfer(_)
            | TyView::ExAuto(_)
            | TyView::Foreign(_)
            | TyView::Error => (None, None, None),
        };
        let prefix = usize::from(first.is_some()) + usize::from(second.is_some());
        let n = list.map_or(0, |l| self.ty.list_len(l));
        if prefix > remaining || idx(n) > remaining.saturating_sub(prefix) {
            return Err(CheckError::Limit(Limit::Steps));
        }
        with alloc = self.alloc { out.try_extend_from_iter(first) }.map_err(table_alloc)?;
        with alloc = self.alloc { out.try_extend_from_iter(second) }.map_err(table_alloc)?;
        if let Some(l) = list {
            for i in 0..n {
                with alloc = self.alloc { out.try_push(self.ty.list_get(l, i)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    fn writeback_list_len(&self, list: TyList) -> Result<u32, CheckError> {
        let len = self.ty.list_len(list);
        if idx(len) > MOST_TYPE_WORK {
            return Err(CheckError::Limit(Limit::Table));
        }
        Ok(len)
    }

    /// Top-level arguments have no parent type. Export each argument before interning the list.
    fn export_top_args(&mut self, ex: &mut Export<'a>, args: TyList, at: At) -> Result<List, CheckError> {
        let n = self.writeback_list_len(args)?;
        let mut v = crate::scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { v.try_reserve_exact(idx(n).min(MAX_INITIAL_CAPACITY)) }.map_err(crate::error::table_alloc)?;
        for i in 0..n {
            let t = self.ty.list_get(args, i);
            let arg = self.export(ex, t, at)?;
            with alloc = self.alloc { v.try_push(arg) }.map_err(|r| crate::error::table_alloc(r.why))?;
        }
        ex.out.intern_list(&v)
    }

    /// An unmet goal of a finding, into the record's table: each argument exported, then the list.
    #[inline(never)]
    fn export_goal(&mut self, ex: &mut Export<'a>, g: crate::diag::PendingGoal, at: At) -> Result<crate::diag::UnmetGoal, CheckError> {
        use crate::diag::{PendingGoal, UnmetGoal};
        let (PendingGoal::Trait { args, .. } | PendingGoal::Projection { args, .. }) = g;
        let list = self.export_top_args(ex, args, at)?;
        Ok(match g {
            PendingGoal::Trait { trait_, .. } => UnmetGoal::Trait { trait_, args: list },
            PendingGoal::Projection { trait_, name, term, .. } => {
                UnmetGoal::Projection { trait_, args: list, name, term: self.export(ex, term, at)? }
            }
        })
    }

    /// An E0282's undecided variable into the record: its origin as kept, each pending goal
    /// exported as an unmet goal is (the variable itself exports as the error type: the
    /// finding is this one).
    #[inline(never)]
    fn export_undecided(&mut self, ex: &mut Export<'a>, u: crate::diag::PendingUndecided, at: At) -> Result<crate::diag::UndecidedVar, CheckError> {
        let mut pending = [None; crate::diag::MOST_PENDING_SHOWN];
        for (slot, goal) in pending.iter_mut().zip(u.pending) {
            if let Some(g) = goal {
                *slot = Some(self.export_goal(ex, g, at)?);
            }
        }
        Ok(crate::diag::UndecidedVar { origin: u.origin, pending, pending_count: u.pending_count })
    }

    /// The variable an E0282 about `t` is about, when `t` holds one (the first met, children
    /// in order): where it was made ([`Machine::var_origins`], the first variable made in its
    /// unification set that a rule named) and the goals still pending that name it (rule 19).
    /// `None` when `t` holds no type variable. Bounded by [`MOST_TYPE_WORK`] (rule 18).
    #[inline(never)]
    pub(crate) fn undecided_of(&mut self, t: Ty) -> Result<Option<crate::diag::PendingUndecided>, CheckError> {
        use crate::diag::{MOST_PENDING_SHOWN, PendingGoal, PendingUndecided, VarOrigin};
        let Some(root) = self.first_ty_var(t)? else { return Ok(None) };
        let mut origin = VarOrigin::Other;
        for &(v, o) in self.var_origins.iter() {
            if self.ty.shallow_resolve(v) == root {
                origin = o;
                break;
            }
        }
        let mut goals = crate::scratch_vec(self.alloc);
        self.ty.pending_goals(&mut goals, self.alloc)?;
        let mut pending = [None; MOST_PENDING_SHOWN];
        let mut shown = 0;
        let mut count = 0u32;
        let mut tys = crate::scratch_vec::<Ty>(self.alloc);
        for &g in goals.iter() {
            tys.clear();
            let (args, extra) = match g {
                crate::ty::Goal::Trait { args, .. } | crate::ty::Goal::ConstHolds { args, .. } => (Some(args), None),
                crate::ty::Goal::Projection { args, term, .. } => (Some(args), Some(term)),
                crate::ty::Goal::ForFields { container, args, .. } => (Some(args), Some(container)),
                crate::ty::Goal::WellFormed(t) => (None, Some(t)),
            };
            if let Some(l) = args {
                for i in 0..self.writeback_list_len(l)? {
                    with alloc = self.alloc { tys.try_push(self.ty.list_get(l, i)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            with alloc = self.alloc { tys.try_extend_from_iter(extra) }.map_err(table_alloc)?;
            if !self.mentions_var(&tys, root)? {
                continue;
            }
            let kept = match g {
                crate::ty::Goal::Trait { trait_, args } => Some(PendingGoal::Trait { trait_, args }),
                crate::ty::Goal::Projection { trait_, args, name, term } => Some(PendingGoal::Projection { trait_, args, name, term }),
                crate::ty::Goal::WellFormed(_) | crate::ty::Goal::ConstHolds { .. } | crate::ty::Goal::ForFields { .. } => None,
            };
            if let (Some(k), Some(slot)) = (kept, pending.get_mut(shown)) {
                *slot = Some(k);
                shown += 1;
            }
            count = count.saturating_add(1);
        }
        Ok(Some(PendingUndecided { origin, pending, pending_count: count }))
    }

    /// The first type variable `t` holds, resolved (itself when it is one), children in order.
    #[inline(never)]
    fn first_ty_var(&mut self, t: Ty) -> Result<Option<Ty>, CheckError> {
        let mut stack = crate::scratch_vec::<Ty>(self.alloc);
        let mut kids = crate::scratch_vec::<Ty>(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        with alloc = self.alloc { stack.try_push(t) }.map_err(|r| table_alloc(r.why))?;
        while let Some(t) = stack.pop() {
            let t = self.ty.shallow_resolve(t);
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > MOST_TYPE_WORK {
                return Err(CheckError::Limit(Limit::Steps));
            }
            let v = self.ty.view(t);
            if matches!(v, TyView::Infer(crate::ty::Var { kind: crate::ty::VarKind::Ty, .. })) {
                return Ok(Some(t));
            }
            kids.clear();
            self.bounded_ty_children(v, &mut kids, MOST_TYPE_WORK.saturating_sub(stack.len()))?;
            // Reversed onto the stack: the first child is met first.
            with alloc = self.alloc { stack.try_extend_from_iter(kids.iter().rev().copied()) }.map_err(table_alloc)?;
        }
        Ok(None)
    }

    /// Whether any of `tys` holds the (resolved) variable `root`.
    #[inline(never)]
    fn mentions_var(&mut self, tys: &[Ty], root: Ty) -> Result<bool, CheckError> {
        let mut stack = crate::scratch_vec::<Ty>(self.alloc);
        let mut kids = crate::scratch_vec::<Ty>(self.alloc);
        let mut seen = blaze_hash::HashSet::new_in(self.alloc);
        with alloc = self.alloc { stack.try_extend_from_slice(tys) }.map_err(table_alloc)?;
        while let Some(t) = stack.pop() {
            let t = self.ty.shallow_resolve(t);
            if t == root {
                return Ok(true);
            }
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > MOST_TYPE_WORK {
                return Err(CheckError::Limit(Limit::Steps));
            }
            kids.clear();
            let v = self.ty.view(t);
            self.bounded_ty_children(v, &mut kids, MOST_TYPE_WORK.saturating_sub(stack.len()))?;
            with alloc = self.alloc { stack.try_extend_from_slice(&kids) }.map_err(table_alloc)?;
        }
        Ok(false)
    }

    /// A finding's why-chain into the record: each step's goal exported as an unmet goal is,
    /// the steps appended to `out` (the record's `why` column), root first.
    #[inline(never)]
    fn export_why(&mut self, ex: &mut Export<'a>, w: crate::diag::PendingWhy, at: At, out: &mut Vec<crate::diag::WhyStep, Alloc<'a>>) -> Result<crate::diag::Why, CheckError> {
        let start = crate::table_index(out.len())?;
        for i in 0..w.len {
            let Some(&step) = w.start.checked_add(i).and_then(|j| self.why_steps.get(idx(j))) else {
                return Err(CheckError::Malformed(Malformed::List { column: "why_steps", start: w.start, len: w.len }));
            };
            let goal = match step.goal {
                Some((trait_, args)) => Some(self.export_goal(ex, crate::diag::PendingGoal::Trait { trait_, args }, at)?),
                None => None,
            };
            out.try_push(crate::diag::WhyStep { goal, reached: step.reached }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(crate::diag::Why { start, len: w.len, leaf: w.leaf })
    }

    #[inline(never)]
    fn export_list(&mut self, ex: &mut Export<'a>, parent: Ty, l: TyList) -> Result<List, CheckError> {
        let n = self.writeback_list_len(l)?;
        let mut v = crate::scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { v.try_reserve_exact(idx(n).min(MAX_INITIAL_CAPACITY)) }.map_err(crate::error::table_alloc)?;
        for i in 0..n {
            let t = self.ty.list_get(l, i);
            let t = self.ty.shallow_resolve(t);
            let arg = ex.child(self.body.owner, parent, t)?.0;
            with alloc = self.alloc { v.try_push(arg) }.map_err(|r| crate::error::table_alloc(r.why))?;
        }
        ex.out.intern_list(&v)
    }

    fn owner_args(&self, out: &mut PortableTys<'a>) -> Result<List, CheckError> {
        if idx(self.own_params) > MOST_TYPE_WORK {
            return Err(CheckError::Limit(Limit::Table));
        }
        let mut ps = crate::scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { ps.try_reserve_exact(idx(self.own_params).min(MAX_INITIAL_CAPACITY)) }.map_err(crate::error::table_alloc)?;
        for i in 0..self.own_params {
            let is_const = self.own_consts.binary_search_by_key(&i, |&(index, _)| index).is_ok();
            let arg = out.intern(if is_const { PNode::ConstParam(i) } else { PNode::Param(i) })?;
            with alloc = self.alloc { ps.try_push(arg) }.map_err(|r| crate::error::table_alloc(r.why))?;
        }
        out.intern_list(&ps)
    }

    /// Exports one resolved type node whose children are already cached in `ex`.
    #[inline(never)]
    fn export_node(&mut self, ex: &mut Export<'a>, x: Ty, x_res: Ty, v: TyView) -> Result<PNode, CheckError> {
        let owner = self.body.owner;
        let one = |ex: &Export<'a>, c: Ty, ctx: &mut C| -> Result<PTy, CheckError> {
            let c = ctx.shallow_resolve(c);
            Ok(ex.child(owner, x_res, c)?.0)
        };
        Ok(match v {
            TyView::Bool => PNode::Bool,
            TyView::Char => PNode::Char,
            TyView::Int(i) => PNode::Int(i),
            TyView::Uint(u) => PNode::Uint(u),
            TyView::Float(f) => PNode::Float(f),
            TyView::Str => PNode::Str,
            TyView::Never => PNode::Never,
            TyView::Tuple(l) => PNode::Tuple(self.export_list(ex, x_res, l)?),
            TyView::Record(s, l) => PNode::Record(s, self.export_list(ex, x_res, l)?),
            TyView::Union(l) => PNode::Union(self.export_list(ex, x_res, l)?),
            TyView::Ref(m, c) => PNode::Ref(m, one(ex, c, self.ty)?),
            TyView::OutRef(c) => PNode::OutRef(one(ex, c, self.ty)?),
            TyView::Ptr(m, c) => PNode::Ptr(m, one(ex, c, self.ty)?),
            TyView::Array(c, n) => PNode::Array(one(ex, c, self.ty)?, one(ex, n, self.ty)?),
            TyView::Slice(c) => PNode::Slice(one(ex, c, self.ty)?),
            TyView::Pat(c, l) => PNode::Pat(one(ex, c, self.ty)?, self.export_list(ex, x_res, l)?),
            TyView::Adt(k, l) => PNode::Adt(k, self.export_list(ex, x_res, l)?),
            TyView::FnDef(k, l) => PNode::FnDef(k, self.export_list(ex, x_res, l)?),
            TyView::FnPtr(l, h) => PNode::FnPtr(self.export_list(ex, x_res, l)?, h),
            // A closure of this body is named by its ordinal at the owner's own parameters
            // (typeck.md, "A closure's identity"); its signature goes to `Checked::closures`.
            TyView::Closure(e, _) => {
                let ordinal = self.closure_ordinal(e)?;
                PNode::Closure { owner: self.body.owner, ordinal, args: self.owner_args(&mut ex.out)? }
            }
            TyView::ClosureOf { owner, ordinal, args, .. } => PNode::Closure { owner, ordinal, args: self.export_list(ex, x_res, args)? },
            TyView::Future(e, o, i) => PNode::Future(e, one(ex, o, self.ty)?, one(ex, i, self.ty)?),
            TyView::CoroutineOf { owner, ordinal, args, .. } => PNode::Coroutine { owner, ordinal, args: self.export_list(ex, x_res, args)? },
            TyView::Param(i) => PNode::Param(i),
            TyView::Alias { trait_, name, args } => PNode::Alias { trait_, name, args: self.export_list(ex, x_res, args)? },
            TyView::Opaque(k, l) => PNode::Opaque(k, self.export_list(ex, x_res, l)?),
            TyView::ConstValue { ty, bits } => PNode::ConstValue { ty: one(ex, ty, self.ty)?, bits },
            TyView::ConstParam(i) => PNode::ConstParam(i),
            TyView::Dynamic(l) => PNode::Dynamic(self.export_list(ex, x_res, l)?),
            TyView::ExTrait(k, l) => PNode::ExTrait(k, self.export_list(ex, x_res, l)?),
            TyView::ExProj { trait_, name, args_term } => {
                let n = self.writeback_list_len(args_term)?;
                let mut v = crate::scratch_vec::<PTy>(self.alloc);
                with alloc = self.alloc { v.try_reserve_exact(idx(n).min(MAX_INITIAL_CAPACITY)) }.map_err(crate::error::table_alloc)?;
                for i in 0..n {
                    let c = self.ty.list_get(args_term, i);
                    let arg = one(ex, c, self.ty)?;
                    with alloc = self.alloc { v.try_push(arg) }.map_err(|r| crate::error::table_alloc(r.why))?;
                }
                let Some((&term, args)) = v.split_last() else {
                    return Err(CheckError::Malformed(crate::error::Malformed::ObjectPreds { node: x.0 }));
                };
                PNode::ExProj { trait_, name, args: ex.out.intern_list(args)?, term }
            }
            TyView::ExAuto(k) => PNode::ExAuto(k),
            TyView::Foreign(k) => PNode::Foreign(k),
            // A variable is `holds_var` above.
            TyView::Infer(_) | TyView::ConstInfer(_) | TyView::Error => PNode::Error,
        })
    }

    /// Exports `t`, resolved, reporting an unresolved variable at `at`.
    #[inline(never)]
    fn export(&mut self, ex: &mut Export<'a>, t: Ty, at: At) -> Result<PTy, CheckError> {
        let owner = self.body.owner;
        let t = self.ty.resolve(t)?;
        if let Some(p) = ex.cached(t) {
            return Ok(p);
        }
        let mut stack = crate::scratch_vec::<(Ty, bool)>(self.alloc);
        let mut kids = crate::scratch_vec::<Ty>(self.alloc);
        with alloc = self.alloc { stack.try_push((t, false)) }.map_err(|r| table_alloc(r.why))?;
        while let Some((x, expanded)) = stack.pop() {
            ex.steps = ex.steps.saturating_add(1);
            if ex.steps > EXPORT_STEPS {
                return Err(CheckError::Limit(Limit::WritebackSteps { owner, node: x, steps: ex.steps, limit: EXPORT_STEPS }));
            }
            if ex.cached(x).is_some() {
                continue;
            }
            let mut x_res = self.ty.shallow_resolve(x);
            if matches!(self.ty.view(x_res), TyView::Record(..)) {
                let norm = match self.normalize_record_for_writeback(x_res) {
                    Ok(norm) => norm,
                    Err(crate::error::Stop::Error(err)) => return Err(err),
                    Err(crate::error::Stop::Need(q)) => return Err(CheckError::Malformed(Malformed::NoRecord(q))),
                };
                if norm != x_res {
                    if let TyView::Record(ns, _) = self.ty.view(norm) {
                        if let Some(names) = self.record_names(ns) {
                            ex.out.register_record_schema(ns, names)?;
                        }
                    }
                    x_res = norm;
                }
            }
            let v = self.ty.view(x_res);
            if !expanded {
                with alloc = self.alloc { stack.try_push((x, true)) }.map_err(|r| table_alloc(r.why))?;
                kids.clear();
                self.bounded_ty_children(v, &mut kids, MOST_TYPE_WORK.saturating_sub(stack.len()))?;
                for &k in kids.iter() {
                    let k = self.ty.shallow_resolve(k);
                    if ex.cached(k).is_none() {
                        with alloc = self.alloc { stack.try_push((k, false)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                continue;
            }
            kids.clear();
            self.bounded_ty_children(v, &mut kids, MOST_TYPE_WORK.saturating_sub(stack.len()))?;
            let mut holds_var = matches!(v, TyView::Infer(_) | TyView::ConstInfer(_));
            for &k in kids.iter() {
                let k = self.ty.shallow_resolve(k);
                holds_var |= ex.child(owner, x_res, k)?.1;
            }
            if holds_var {
                if self.errors == 0 && !ex.reported {
                    // What is undecided (rule 19): the variable's origin and its pending goals.
                    let undecided = self.undecided_of(t)?;
                    self.errors += 1;
                    self.diags.try_push(crate::diag::PendingDiag::new(DiagCode::AnnotationsNeeded, at, crate::diag::About::found(t)).with_undecided(undecided)).map_err(|r| table_alloc(r.why))?;
                    ex.reported = true;
                }
                let p = ex.out.intern(PNode::Error)?;
                ex.insert(x, p, true);
                ex.insert(x_res, p, true);
                continue;
            }
            if let TyView::Record(s, l) = v {
                let list = self.export_list(ex, x_res, l)?;
                let tag = self.ty.record_defaults_tag(x_res);
                let p = ex.out.intern_record_with_defaults(s, list, tag)?;
                ex.insert(x, p, false);
                ex.insert(x_res, p, false);
                continue;
            }
            let node = self.export_node(ex, x, x_res, v)?;
            let p = ex.out.intern(node)?;
            ex.insert(x, p, false);
            ex.insert(x_res, p, false);
        }
        ex.cached(t).ok_or(CheckError::Malformed(Malformed::WritebackRoot { owner, root: t }))
    }

    /// Closure `e`'s ordinal: the number of closure expressions before it in `ExprId` order
    /// (typeck.md, "A closure's identity": nested closures count in the item's sequence),
    /// answered in `O(log C)` from the body's pre-bucketed `ExprArchetype::Closure` slice.
    #[inline(never)]
    fn closure_ordinal(&self, e: ExprId) -> Result<u32, CheckError> {
        if e.ix() >= self.body.exprs.len() {
            return Err(CheckError::Malformed(crate::error::Malformed::Unreached(e)));
        }
        Ok(self.expr_buckets.closure_ordinal(e))
    }

    /// Marks reachable nodes in the caller's bitmap, stopping at each `PNode::Future`
    /// that will be replaced. Returns whether any such node was found.
    #[inline(never)]
    fn mark_reachable_futures(&self, out: &PortableTys<'a>, top: usize, reached: &mut [bool]) -> Result<bool, CheckError> {
        if let Some(slot) = reached.get_mut(top) {
            *slot = true;
        }
        let mut children = crate::scratch_vec::<PTy>(self.alloc);
        let mut has_future = false;
        let view = out.view();
        for at in (0..=top).rev() {
            if !reached.get(at).copied().unwrap_or(false) {
                continue;
            }
            let at_u32 = crate::table_index(at)?;
            let node = view.node(PTy(at_u32))?;
            if matches!(node, PNode::Future(..)) {
                has_future = true;
                continue;
            }
            children.clear();
            bounded_portable_children(view, node, &mut children, MOST_TYPE_WORK, Limit::Steps, self.alloc)?;
            for &child in children.iter() {
                let child_idx = idx(child.0);
                if child_idx >= at {
                    return Err(CheckError::Malformed(Malformed::TypeOrder { node: at_u32, child: child.0 }));
                }
                let Some(slot) = reached.get_mut(child_idx) else {
                    return Err(CheckError::Malformed(Malformed::TypeOrder { node: at_u32, child: child.0 }));
                };
                *slot = true;
            }
        }
        Ok(has_future)
    }

    /// Rewrites one node of `canonicalize_futures` after all its children have been mapped.
    #[inline(never)]
    fn rewrite_future_node(
        &self,
        out: &mut PortableTys<'a>,
        at_u32: u32,
        cur: PTy,
        owner_args: List,
        mapped: &[PTy],
        kids: &mut blaze_own::cap::Vec<PTy>,
    ) -> Result<PTy, CheckError> {
        let lookup = |c: PTy| -> Result<PTy, CheckError> {
            mapped.get(idx(c.0)).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: at_u32, child: c.0 }))
        };
        let map_list = |out: &mut PortableTys<'a>, l: List, kids: &mut blaze_own::cap::Vec<PTy>| -> Result<(List, bool), CheckError> {
            kids.clear();
            let mut changed = false;
            for &c in out.view().list(l)? {
                let m = lookup(c)?;
                changed |= m != c;
                with alloc = self.alloc { kids.try_push(m) }.map_err(|r| crate::error::table_alloc(r.why))?;
            }
            if changed { Ok((out.intern_list(kids)?, true)) } else { Ok((l, false)) }
        };
        let raw = out.view().node(cur)?;
        Ok(match raw {
            PNode::Future(e, ..) => {
                let Some(ordinal) = crate::coroutine_id::coroutine_ordinal(&self.body, e) else {
                    return Err(CheckError::Malformed(crate::error::Malformed::Unreached(e)));
                };
                out.intern(PNode::Coroutine { owner: self.body.owner, ordinal, args: owner_args })?
            }
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Infer
            | PNode::Error
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => cur,
            PNode::Ref(m, c) => {
                let mc = lookup(c)?;
                if mc == c { cur } else { out.intern(PNode::Ref(m, mc))? }
            }
            PNode::OutRef(c) => {
                let mc = lookup(c)?;
                if mc == c { cur } else { out.intern(PNode::OutRef(mc))? }
            }
            PNode::Ptr(m, c) => {
                let mc = lookup(c)?;
                if mc == c { cur } else { out.intern(PNode::Ptr(m, mc))? }
            }
            PNode::Slice(c) => {
                let mc = lookup(c)?;
                if mc == c { cur } else { out.intern(PNode::Slice(mc))? }
            }
            PNode::ConstValue { ty: c, bits } => {
                let mc = lookup(c)?;
                if mc == c { cur } else { out.intern(PNode::ConstValue { ty: mc, bits })? }
            }
            PNode::Array(a, b) => {
                let (ma, mb) = (lookup(a)?, lookup(b)?);
                if ma == a && mb == b { cur } else { out.intern(PNode::Array(ma, mb))? }
            }
            PNode::Pat(c, l) => {
                let mc = lookup(c)?;
                let (ml, ch) = map_list(out, l, kids)?;
                if mc == c && !ch { cur } else { out.intern(PNode::Pat(mc, ml))? }
            }
            PNode::ExProj { trait_, name, args, term } => {
                let mt = lookup(term)?;
                let (ml, ch) = map_list(out, args, kids)?;
                if mt == term && !ch { cur } else { out.intern(PNode::ExProj { trait_, name, args: ml, term: mt })? }
            }
            PNode::Tuple(l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::Tuple(ml))? }
            }
            PNode::Record(s, l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch {
                    cur
                } else {
                    let tag = out.view().record_defaults_tag(cur);
                    out.intern_record_with_defaults(s, ml, tag)?
                }
            }
            PNode::Union(l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::Union(ml))? }
            }
            PNode::Adt(k, l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::Adt(k, ml))? }
            }
            PNode::FnDef(k, l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::FnDef(k, ml))? }
            }
            PNode::FnPtr(l, h) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::FnPtr(ml, h))? }
            }
            PNode::Closure { owner, ordinal, args } => {
                let (ml, ch) = map_list(out, args, kids)?;
                if !ch { cur } else { out.intern(PNode::Closure { owner, ordinal, args: ml })? }
            }
            PNode::Coroutine { owner, ordinal, args } => {
                let (ml, ch) = map_list(out, args, kids)?;
                if !ch { cur } else { out.intern(PNode::Coroutine { owner, ordinal, args: ml })? }
            }
            PNode::Alias { trait_, name, args } => {
                let (ml, ch) = map_list(out, args, kids)?;
                if !ch { cur } else { out.intern(PNode::Alias { trait_, name, args: ml })? }
            }
            PNode::Opaque(k, l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::Opaque(k, ml))? }
            }
            PNode::Dynamic(l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::Dynamic(ml))? }
            }
            PNode::ExTrait(k, l) => {
                let (ml, ch) = map_list(out, l, kids)?;
                if !ch { cur } else { out.intern(PNode::ExTrait(k, ml))? }
            }
        })
    }

    /// Rewrites every `PNode::Future` reachable from `root` (at top level or nested inside an
    /// ADT, tuple, reference, combinator, etc.) to its cross-body identity `PNode::Coroutine`
    /// (`coroutine_id::coroutine_ordinal` at the owner's generic parameters). Types that cross a
    /// body boundary (`Checked::hidden`, `Checked::inferred_output`) must never carry a
    /// body-local expression id.
    #[inline(never)]
    fn canonicalize_futures(&self, out: &mut PortableTys<'a>, root: PTy) -> Result<PTy, CheckError> {
        out.view().node(root)?;
        let top = idx(root.0);
        let len = top.checked_add(1).ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }))?;
        let mut reached = crate::scratch_vec::<bool>(self.alloc);
        with alloc = self.alloc { reached.try_resize(len, false) }.map_err(table_alloc)?;
        if !self.mark_reachable_futures(out, top, &mut reached)? {
            return Ok(root);
        }
        let owner_args = self.owner_args(out)?;
        let mut mapped = crate::scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { mapped.try_resize(len, PTy(u32::MAX)) }.map_err(crate::error::table_alloc)?;
        let mut kids = crate::scratch_vec::<PTy>(self.alloc);
        for at in 0..=top {
            if !reached.get(at).copied().unwrap_or(false) {
                continue;
            }
            let at_u32 = crate::table_index(at)?;
            let next = self.rewrite_future_node(out, at_u32, PTy(at_u32), owner_args, &mapped, &mut kids)?;
            if let Some(slot) = mapped.get_mut(at) {
                *slot = next;
            }
        }
        mapped.get(top).copied().ok_or(CheckError::Malformed(Malformed::TypeOrder { node: root.0, child: root.0 }))
    }

    /// Stage 1: registers structural record schemas in `ex.out`.
    #[inline(never)]
    fn wb_register_record_schemas(&self, ex: &mut Export<'a>) -> Result<(), CheckError> {
        for &(schema, list) in self.record_schemas.iter() {
            let names: &[crate::ids::Name] = if list.len == 0 {
                &[]
            } else {
                crate::body::slice("record_names", &self.record_names, list)?
            };
            ex.out
                .register_record_schema(schema, names)?;
        }
        Ok(())
    }

    /// Stage 2: exports dense per-node type tables (`expr_ty`, `pat_ty`, `local_ty`).
    /// Pre-classifies simple literals via a tight Enum-SoA batch sweep over
    /// `expr_buckets.lit_columns()` and interns in exact ascending `ExprId` order so the
    /// serialized `PortableTys` table stays bit-identical while skipping `self.export` on literals.
    #[inline(never)]
    fn wb_node_tys(
        &mut self,
        ex: &mut Export<'a>,
    ) -> Result<(Vec<PTy, Alloc<'a>>, Vec<PTy, Alloc<'a>>, Vec<PTy, Alloc<'a>>), CheckError> {
        use crate::body::Lit;
        #[derive(Clone, Copy)]
        enum LiteralType {
            General,
            Bool,
            Char,
            Str,
        }
        let alloc = self.alloc;
        let n_exprs = self.expr_ty.len();
        let mut lit_tag = crate::scratch_vec::<LiteralType>(alloc);
        with alloc = alloc { lit_tag.try_resize(n_exprs, LiteralType::General) }.map_err(crate::error::table_alloc)?;
        let (lit_ids, lit_payloads) = self.expr_buckets.lit_columns();
        for (&e, &lit) in lit_ids.iter().zip(lit_payloads.iter()) {
            let ix = e.ix();
            let &t = self.expr_ty.get(ix).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            let tag = lit_tag.get_mut(ix).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            match lit {
                Lit::Bool(_) if t == self.common.bool_ => *tag = LiteralType::Bool,
                Lit::Char if t == self.common.char_ => *tag = LiteralType::Char,
                Lit::Str if t == self.common.static_str => *tag = LiteralType::Str,
                Lit::Bool(_) | Lit::Char | Lit::Str | Lit::ByteStr(_) | Lit::CStr | Lit::Int(_) | Lit::Float(_) => {}
            }
        }
        let mut expr_ty: Vec<PTy, Alloc<'a>> = Vec::try_with_capacity_in(n_exprs.min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        let (mut bool_pty, mut char_pty, mut str_pty) = (None, None, None);
        for (i, &tag) in lit_tag.iter().enumerate() {
            let e = ExprId(crate::table_index(i)?);
            let (ty, cache) = match tag {
                LiteralType::Bool => (self.common.bool_, Some(&mut bool_pty)),
                LiteralType::Char => (self.common.char_, Some(&mut char_pty)),
                LiteralType::Str => (self.common.static_str, Some(&mut str_pty)),
                LiteralType::General => (writeback_row(&self.expr_ty, i, "expr_ty")?, None),
            };
            let p = match cache {
                Some(slot) => match *slot {
                    Some(p) => p,
                    None => {
                        let p = self.export(ex, ty, At::Expr(e))?;
                        *slot = Some(p);
                        p
                    }
                },
                None => self.export(ex, ty, At::Expr(e))?,
            };
            expr_ty.try_push(p).map_err(|r| table_alloc(r.why))?;
        }
        let mut pat_ty: Vec<PTy, Alloc<'a>> = Vec::try_with_capacity_in(self.pat_ty.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.pat_ty.len() {
            let t = writeback_row(&self.pat_ty, i, "pat_ty")?;
            let idx = crate::table_index(i)?;
            pat_ty.try_push(self.export(ex, t, At::Pat(PatId(idx)))?).map_err(|r| table_alloc(r.why))?;
        }
        let mut local_ty: Vec<PTy, Alloc<'a>> = Vec::try_with_capacity_in(self.local_ty.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.local_ty.len() {
            let t = writeback_row(&self.local_ty, i, "local_ty")?;
            let idx = crate::table_index(i)?;
            local_ty.try_push(self.export(ex, t, At::Pat(PatId(idx)))?).map_err(|r| table_alloc(r.why))?;
        }
        Ok((expr_ty, pat_ty, local_ty))
    }

    /// Stage 3: exports adjustments by expression, preserving each coercion chain.
    #[inline(never)]
    fn wb_adjusts(&mut self, ex: &mut Export<'a>) -> Result<Adjusts<'a>, CheckError> {
        let mut adjusts: Adjusts<'a> = Soa::try_with_capacity_in(self.adjust.len().min(MAX_INITIAL_CAPACITY), self.alloc).map_err(table_alloc)?;
        for i in 0..self.adjust.len() {
            let (&e, &kind, &t) = self.adjust.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let p = self.export(ex, t, At::Expr(e))?;
            adjusts.try_push((e, kind, p)).map_err(|r| table_alloc(r.why))?;
        }
        adjusts.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        // Each desugared '?' consumes its pending residual site once. Sort those
        // unique keys in place before splitting the rows into output columns.
        self.try_adjusts.sort_unstable_by_key(|row| row.0);
        for i in 0..self.try_adjusts.len() {
            let &(expr, kind, target) = self.try_adjusts.get(i).ok_or(CheckError::Limit(Limit::Table))?;
            let ty = self.export(ex, target, At::Expr(expr))?;
            ex.out.try_adjusts.try_push((expr, kind, ty)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(adjusts)
    }

    /// Stage 4: exports resolved callees and their generic arguments, stably sorted by expression.
    #[inline(never)]
    fn wb_callees(&mut self, ex: &mut Export<'a>) -> Result<Callees<'a>, CheckError> {
        let mut callees: Callees<'a> = Soa::try_with_capacity_in(self.callees.len().min(MAX_INITIAL_CAPACITY), self.alloc).map_err(table_alloc)?;
        for i in 0..self.callees.len() {
            let (e, item, args) = writeback_row(&self.callees, i, "callees")?;
            // An operator whose final operand types are builtin scalars is the builtin
            // operator: no row (rules/op.rs).
            if self.operator_settled_builtin(e, args)? {
                continue;
            }
            let l = self.export_top_args(ex, args, At::Expr(e))?;
            callees.try_push((e, item, l)).map_err(|r| table_alloc(r.why))?;
        }
        callees.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        Ok(callees)
    }

    /// Stage 5: exports constant-path generic arguments for expressions and patterns.
    #[inline(never)]
    fn wb_const_args(&mut self, ex: &mut Export<'a>) -> Result<(ConstArgs<'a>, PatConstArgs<'a>), CheckError> {
        // A constant path's arguments, resolved like a callee's: an argument still unknown here
        // is the export's ordinary "type annotations needed" at the path, never an empty list.
        let alloc = self.alloc;
        let mut const_args: ConstArgs<'a> = Soa::try_with_capacity_in(self.const_args.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        let mut pat_const_args: PatConstArgs<'a> = Soa::new_in(alloc);
        for i in 0..self.const_args.len() {
            let (at, args) = writeback_row(&self.const_args, i, "const_args")?;
            let l = self.export_top_args(ex, args, at)?;
            match at {
                At::Expr(e) => const_args.try_push((e, l)).map_err(|r| table_alloc(r.why))?,
                At::Pat(p) => pat_const_args.try_push((p, l)).map_err(|r| table_alloc(r.why))?,
                At::Body | At::Written(_) => {}
            }
        }
        const_args.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        pat_const_args.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        Ok((const_args, pat_const_args))
    }

    /// Stage 6: partitions and sorts resolved path definitions (`expr_defs`, `pat_defs`).
    #[inline(never)]
    fn wb_defs(&self) -> Result<(ExprDefs<'a>, PatDefs<'a>), CheckError> {
        let alloc = self.alloc;
        let mut expr_defs: ExprDefs<'a> = Soa::new_in(alloc);
        let mut pat_defs: PatDefs<'a> = Soa::new_in(alloc);
        for &(at, d) in self.defs.iter() {
            match at {
                At::Expr(e) => expr_defs.try_push((e, d)).map_err(|r| table_alloc(r.why))?,
                At::Pat(p) => pat_defs.try_push((p, d)).map_err(|r| table_alloc(r.why))?,
                At::Body | At::Written(_) => {}
            }
        }
        expr_defs.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        pat_defs.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        Ok((expr_defs, pat_defs))
    }

    /// Stage 7: copies and sorts union patterns, field accesses, and whole-binding captures.
    #[inline(never)]
    fn wb_fields_and_captures(&self) -> Result<(UnionPats<'a>, Fields<'a>, Captures<'a>), CheckError> {
        let alloc = self.alloc;
        let mut union_pats: UnionPats<'a> = Soa::try_with_capacity_in(self.union_pats.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for &(p, kind) in self.union_pats.iter() {
            union_pats.try_push((p, kind)).map_err(|r| table_alloc(r.why))?;
        }
        union_pats.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        let mut fields: Fields<'a> = Soa::try_with_capacity_in(self.fields.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for &(e, v, f) in self.fields.iter() {
            fields.try_push((e, v, f)).map_err(|r| table_alloc(r.why))?;
        }
        fields.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        let mut captures: Captures<'a> = Soa::try_with_capacity_in(self.captures.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for &(c, p, k) in self.captures.iter() {
            captures.try_push((c, p, k)).map_err(|r| table_alloc(r.why))?;
        }
        Ok((union_pats, fields, captures))
    }

    /// Stage 8: exports captured places and their projection runs.
    #[inline(never)]
    fn wb_capture_places(
        &mut self,
        ex: &mut Export<'a>,
    ) -> Result<(CapturePlaceRows<'a>, CaptureProjs<'a>), CheckError> {
        // The captured places, one row per environment field: sorted by closure, stable, so a
        // closure's rows stay in field order; the projection runs stay where they were filed.
        // Each place's run was filed just before its row (capture_places.rs `file_places`), so
        // the runs, taken in row order, are the projection rows in order.
        let alloc = self.alloc;
        let mut capture_places: CapturePlaceRows<'a> = Soa::try_with_capacity_in(self.capture_place_rows.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        let mut capture_projs: CaptureProjs<'a> = Soa::try_with_capacity_in(self.capture_proj_rows.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.capture_place_rows.len() {
            let (c, p, start, len, k, t) = writeback_row(&self.capture_place_rows, i, "capture_place_rows")?;
            let malformed = CheckError::Malformed(Malformed::List { column: "capture_projs", start, len });
            let end = start.checked_add(len).ok_or(malformed)?;
            if idx(start) != capture_projs.len() || idx(end) > self.capture_proj_rows.len() {
                return Err(malformed);
            }
            for j in start..end {
                let (pk, v, f, pt) = writeback_row(&self.capture_proj_rows, idx(j), "capture_projs")?;
                let pt = self.export(ex, pt, At::Expr(c))?;
                capture_projs.try_push((pk, v, f, pt)).map_err(|r| table_alloc(r.why))?;
            }
            let t = self.export(ex, t, At::Expr(c))?;
            capture_places.try_push((c, p, start, len, k, t)).map_err(|r| table_alloc(r.why))?;
        }
        capture_places.sort_by_key(|rows, i| rows.column::<0>().get(i).copied());
        Ok((capture_places, capture_projs))
    }

    /// Stage 9: exports one row per closure expression in `ExprId` order.
    #[inline(never)]
    fn wb_closures(&mut self, ex: &mut Export<'a>) -> Result<Closures<'a>, CheckError> {
        // One row per closure expression, in `ExprId` order: row `i` is ordinal `i`. The kind
        // is the strongest of its captures' (`analyze_closures`'s rule, which settled it).
        let alloc = self.alloc;
        let closure_kinds_map = if self.closure_kinds.len() > NAME_HASH_THRESHOLD {
            let mut m = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(self.closure_kinds.len().min(MAX_INITIAL_CAPACITY)) });
            for &(c, k, env) in self.closure_kinds.iter() {
                m.entry(c).or_insert((k, env));
            }
            Some(m)
        } else {
            None
        };
        let closure_sig_from_map = if self.closures.len() > NAME_HASH_THRESHOLD {
            let mut m = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(self.closures.len().min(MAX_INITIAL_CAPACITY)) });
            for c in self.closures.iter() {
                m.entry(c.expr).or_insert(c.sig_from);
            }
            Some(m)
        } else {
            None
        };
        let mut closures: Closures<'a> = Soa::new_in(alloc);
        let closure_exprs = self.expr_buckets.of(crate::expr_buckets::ExprArchetype::Closure);
        let mut closure_ids = crate::scratch_vec::<ExprId>(alloc);
        with alloc = alloc { closure_ids.try_extend_from_slice(closure_exprs) }.map_err(table_alloc)?;
        for &e in closure_ids.iter() {
            let i = e.ix();
            let (kind, upvars) = match &closure_kinds_map {
                Some(m) => m.get(&e).copied().unwrap_or((ClosureKind::Fn, None)),
                None => self
                    .closure_kinds
                    .iter()
                    .find(|&&(c, _, _)| c == e)
                    .map_or((ClosureKind::Fn, None), |&(_, k, env)| (k, env)),
            };
            let &raw = self.expr_ty.get(i).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            let t = self.ty.resolve(raw)?;
            let sig = if let TyView::Closure(_, sig) = self.ty.view(t) {
                self.export(ex, sig, At::Expr(e))?
            } else {
                ex.out.intern(PNode::Error)?
            };
            let upvars = upvars.map(|t| self.export(ex, t, At::Expr(e))).transpose()?;
            // Where its signature came from (D148): a closure the walk never reached took no
            // expectation, so every region of it is its maker's (`Inferred`).
            let sig_from = match &closure_sig_from_map {
                Some(m) => m.get(&e).copied().unwrap_or(crate::columns::SigFrom::Inferred),
                None => self.closures.iter().find(|c| c.expr == e).map_or(crate::columns::SigFrom::Inferred, |c| c.sig_from),
            };
            closures.try_push((e, kind, sig, upvars, sig_from)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(closures)
    }

    /// Stage 10: exports struct-update (`fru_fields`) and RFC 3681 (`default_fields`) rows.
    #[inline(never)]
    fn wb_struct_fields(
        &mut self,
        ex: &mut Export<'a>,
    ) -> Result<(FruFields<'a>, crate::columns::DefaultFields<'a>), CheckError> {
        // The fields each struct update takes from its base, exported before the diagnostics
        // are made so a field type still unknown is the export's E0282 at the struct
        // expression, never a missing row the flow lowering would read as "not taken".
        let alloc = self.alloc;
        let mut fru_fields: FruFields<'a> = Soa::try_with_capacity_in(self.fru_fields.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.fru_fields.len() {
            let (e, at, t) = writeback_row(&self.fru_fields, i, "fru_fields")?;
            let p = self.export(ex, t, At::Expr(e))?;
            fru_fields.try_push((e, at, p)).map_err(|r| table_alloc(r.why))?;
        }
        fru_fields.sort_by_key(|rows, i| (rows.column::<0>().get(i).copied(), rows.column::<1>().get(i).copied()));
        let mut default_fields: crate::columns::DefaultFields<'a> = Soa::try_with_capacity_in(self.default_fields.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for &row in self.default_fields.iter() {
            default_fields.try_push(row).map_err(|r| table_alloc(r.why))?;
        }
        default_fields.sort_by_key(|rows, i| (rows.column::<0>().get(i).copied(), rows.column::<1>().get(i).copied()));
        Ok((fru_fields, default_fields))
    }

    /// Stage 11: exports stalled auto-trait goals for deferred exact-interior checks.
    #[inline(never)]
    fn wb_stalled(&mut self, ex: &mut Export<'a>) -> Result<Vec<crate::stalled::Stalled, Alloc<'a>>, CheckError> {
        // The stalled auto-trait goals (src/stalled.rs), each with the finding it becomes when it
        // fails on the exact interior, made as a finding of `diags` is made below.
        let mut stalled: Vec<crate::stalled::Stalled, Alloc<'a>> = Vec::try_with_capacity_in(self.stalled.len().min(MAX_INITIAL_CAPACITY), self.alloc).map_err(table_alloc)?;
        for si in 0..self.stalled.len() {
            let s = writeback_row(&self.stalled, si, "stalled")?;
            let d = s.diag;
            let ty = self.export(ex, s.ty, d.at)?;
            let found = match d.found {
                Some(t) => Some(self.export(ex, t, d.at)?),
                None => None,
            };
            let at = self.range_of(d.at);
            if at.end <= at.start {
                return Err(CheckError::DiagWithoutPlace { code: d.code, name: d.name });
            }
            let because = match d.unmet {
                Some((goal, leaf)) => {
                    let goal = self.export_goal(ex, goal, d.at)?;
                    let leaf = match leaf {
                        Some(l) => Some(self.export_goal(ex, l, d.at)?),
                        None => None,
                    };
                    Some(crate::diag::Because::Unmet { goal, leaf })
                }
                None => d.because,
            };
            // No chain: one walked on the superset interior is not the exact interior's.
            let diag = d.export(at, None, found, because, None, None);
            stalled.try_push(crate::stalled::Stalled { trait_: s.trait_, ty, diag }).map_err(|r| table_alloc(r.why))?;
        }
        Ok(stalled)
    }

    /// Stage 12: exports body diagnostics and their why-chains.
    #[inline(never)]
    fn wb_diags(
        &mut self,
        ex: &mut Export<'a>,
    ) -> Result<(Vec<Diag, Alloc<'a>>, Vec<crate::diag::WhyStep, Alloc<'a>>), CheckError> {
        let alloc = self.alloc;
        let mut diags: Vec<Diag, Alloc<'a>> = Vec::try_with_capacity_in(self.diags.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        // The findings' why-chains, each finding's `Why` a range of it.
        let mut why_rows: Vec<crate::diag::WhyStep, Alloc<'a>> = Vec::try_with_capacity_in(self.why_steps.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        let mut i = 0;
        // Exporting a diagnostic's types may add an E0282 diagnostic once; the loop reaches it.
        while i < self.diags.len() {
            let d = writeback_row(&self.diags, i, "diags")?;
            i += 1;
            let expected = match d.expected {
                Some(t) => Some(self.export(ex, t, d.at)?),
                None => None,
            };
            let found = match d.found {
                Some(t) => Some(self.export(ex, t, d.at)?),
                None => None,
            };
            let at = self.range_of(d.at);
            if at.end <= at.start && !d.code.covers_the_item() {
                return Err(CheckError::DiagWithoutPlace { code: d.code, name: d.name });
            }
            let because = match d.unmet {
                Some((goal, leaf)) => {
                    let goal = self.export_goal(ex, goal, d.at)?;
                    let leaf = match leaf {
                        Some(l) => Some(self.export_goal(ex, l, d.at)?),
                        None => None,
                    };
                    Some(crate::diag::Because::Unmet { goal, leaf })
                }
                None => d.because,
            };
            let why = match d.why {
                Some(w) => Some(self.export_why(ex, w, d.at, &mut why_rows)?),
                None => None,
            };
            let undecided = match d.undecided {
                Some(u) => Some(self.export_undecided(ex, u, d.at)?),
                None => None,
            };
            diags.try_push(d.export(at, expected, found, because, why, undecided)).map_err(|r| table_alloc(r.why))?;
        }
        Ok((diags, why_rows))
    }

    /// Stage 13: verifies a diagnostic-free body has no unknown/error types recorded.
    #[inline(never)]
    fn wb_verify_clean_body(
        &self,
        ex: &Export<'a>,
        expr_ty: &[PTy],
        pat_ty: &[PTy],
        local_ty: &[PTy],
        adjusts: &Adjusts<'a>,
        callees: &Callees<'a>,
    ) -> Result<(), CheckError> {
        let alloc = self.alloc;
        // `local_ty` has a row per pattern; only a binding's row is a recorded type.
        let mut binds = crate::scratch_vec::<bool>(alloc);
        for p in self.body.pats {
            with alloc = alloc { binds.try_push(matches!(p, crate::body::Pat::Bind { .. })) }.map_err(|r| table_alloc(r.why))?;
        }
        let mut holes = crate::scratch_vec::<bool>(alloc);
        with alloc = alloc { holes.try_resize(self.body.exprs.len(), false) }.map_err(table_alloc)?;
        for &e in self.expr_buckets.of(crate::expr_buckets::ExprArchetype::Missing) {
            if let Some(slot) = holes.get_mut(e.ix()) {
                *slot = true;
            }
        }
        // A pattern hole (`Pat::Missing`: a tuple's or struct's `..`, in no list) has no
        // value, as an expression hole has none.
        let mut pat_holes = crate::scratch_vec::<bool>(alloc);
        for p in self.body.pats {
            with alloc = alloc { pat_holes.try_push(matches!(p, crate::body::Pat::Missing)) }.map_err(|r| table_alloc(r.why))?;
        }
        let r = Recs { types: &ex.out, expr_ty, pat_ty, local_ty, binds: &binds, holes: &holes, pat_holes: &pat_holes, adjusts, callees };
        if let Some(at) = first_unknown(r, alloc)? {
            // A node the walk never reached is the lowering's, not an unknown type.
            if let crate::error::Recorded::ExprTy(x) = at {
                if !self.reached.get(x.ix()).copied().unwrap_or(true) {
                    return Err(CheckError::Malformed(crate::error::Malformed::Unreached(x)));
                }
            }
            return Err(CheckError::UnknownInCleanBody { at });
        }
        Ok(())
    }

    /// Stage 14: exports unresolved one-segment name expectations and collects fix candidates.
    #[inline(never)]
    fn wb_suggests(
        &mut self,
        ex: &mut Export<'a>,
        expr_ty: &[PTy],
        local_ty: &[PTy],
        diags: &[Diag],
    ) -> Result<crate::rules::suggest::Suggests<'a>, CheckError> {
        // The fixes' facts (rules/suggest.rs): only where a one-segment name did not resolve.
        let alloc = self.alloc;
        let mut expects = crate::scratch_vec::<(ExprId, Option<PTy>)>(alloc);
        for i in 0..self.named_holes.len() {
            let (e, expect) = writeback_row(&self.named_holes, i, "named_holes")?;
            let expected = match expect.only_has_type() {
                Some(t) => {
                    let t = self.ty.resolve(t)?;
                    if self.is_ty_var(t) {
                        None
                    } else {
                        // Exporting may report an unknown type once (E0282): a fix's facts add
                        // no finding, so that one is taken back and the hole has no expectation.
                        let n = self.diags.len();
                        let p = self.export(ex, t, At::Expr(e))?;
                        if self.diags.len() == n {
                            Some(p)
                        } else {
                            self.diags.truncate(n);
                            None
                        }
                    }
                }
                None => None,
            };
            with alloc = alloc { expects.try_push((e, expected)) }.map_err(|r| table_alloc(r.why))?;
        }
        crate::rules::suggest::collect(&crate::rules::suggest::Facts {
            body: &self.body,
            types: ex.out.view(),
            expr_ty,
            local_ty,
            diags,
            holes: &expects,
            alloc,
        })
    }

    /// Stage 15: exports defined opaque hidden types, promoted borrows, and awaited futures.
    #[inline(never)]
    fn wb_hidden_and_awaited(
        &mut self,
        ex: &mut Export<'a>,
    ) -> Result<(Vec<(ItemKey, PTy), Alloc<'a>>, Vec<ExprId, Alloc<'a>>, Vec<(ExprId, PTy), Alloc<'a>>), CheckError> {
        let alloc = self.alloc;
        // The hidden type of each opaque this body defines (rules/opaque_def.rs): the Reference,
        // "Abstract return types": "Each possible return value from the function must resolve
        // to the same concrete type": that type, per opaque key. A hidden type that is not
        // wholly known adds no finding here (the body's own diagnostics say why) and no row.
        let defined = self.defined_hidden()?;
        let mut hidden: Vec<(ItemKey, PTy), Alloc<'a>> = Vec::try_with_capacity_in(defined.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for &(k, t) in defined.iter() {
            let n = self.diags.len();
            let p = self.export(ex, t, At::Body)?;
            let p = self.canonicalize_futures(&mut ex.out, p)?;
            if self.diags.len() == n {
                hidden.try_push((k, p)).map_err(|r| table_alloc(r.why))?;
            } else {
                self.diags.truncate(n);
            }
        }
        let mut promoted: Vec<ExprId, Alloc<'a>> = Vec::try_with_capacity_in(self.promoted.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        promoted.try_extend_from_slice(&self.promoted).map_err(table_alloc)?;
        // The future each `.await` holds while suspended (rules/async_fmt.rs `expr_await`):
        // what the flow lowering's `.await` holds across its suspension (borrow lowering
        // coroutine.rs). A future not wholly known adds no finding here (the body's own
        // diagnostics say why) and no row: the lowering refuses that `.await` by name.
        let mut awaited: Vec<(ExprId, PTy), Alloc<'a>> = Vec::try_with_capacity_in(self.awaited.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.awaited.len() {
            let (e, t) = writeback_row(&self.awaited, i, "awaited")?;
            let n = self.diags.len();
            let p = self.export(ex, t, At::Expr(e))?;
            if self.diags.len() == n {
                awaited.try_push((e, p)).map_err(|r| table_alloc(r.why))?;
            } else {
                self.diags.truncate(n);
            }
        }
        awaited.sort_unstable_by_key(|r| r.0);
        Ok((hidden, promoted, awaited))
    }

    /// Stage 16: computes `Checked::selected` rows, returning `Ok(None)` when a read hit a hole.
    #[inline(never)]
    fn wb_selected(
        &mut self,
        ex: &mut Export<'a>,
        closures: &Closures<'a>,
        expr_ty: &[PTy],
        adjusts: &Adjusts<'a>,
    ) -> Result<Option<Vec<crate::selected::Projected, Alloc<'a>>>, CheckError> {
        // The impl chosen for each projection of a callee's signature at each call
        // (writeback/selected_rows.rs), over the body's own reads: before they are finished.
        let selected = self.selected_rows(ex, closures, expr_ty, adjusts);
        // Reading an unfiled coroutine supplies a stand-in. Any result of selection
        // using it (including a missing-facts error) belongs to this unfinished round.
        if self.reads.holed() {
            return Ok(None);
        }
        Ok(Some(selected?))
    }

    /// Stage 17: sorts trailing lint/unsafety/index/witness lists and exports `inferred_output`.
    #[inline(never)]
    fn wb_tail_metadata(&mut self, ex: &mut Export<'a>) -> Result<TailMetadata<'a>, CheckError> {
        let alloc = self.alloc;
        let mut findings: Vec<crate::rules::args_inline::TypedFinding, Alloc<'a>> = Vec::try_with_capacity_in(self.typed_findings.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        findings.try_extend_from_slice(&self.typed_findings).map_err(table_alloc)?;
        findings.sort_unstable_by_key(|f| f.order());
        let mut undecided: Vec<crate::rules::unsafety::Undecided, Alloc<'a>> = Vec::try_with_capacity_in(self.undecided.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        undecided.try_extend_from_slice(&self.undecided).map_err(table_alloc)?;
        undecided.sort_unstable_by_key(|u| u.order());
        // The overloaded indexes that are mutable places (rules/mut_places.rs), sorted.
        let mut index_mut: Vec<ExprId, Alloc<'a>> = Vec::try_with_capacity_in(self.index_mut.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        index_mut.try_extend_from_slice(&self.index_mut).map_err(table_alloc)?;
        index_mut.sort_unstable();
        // Statically proven in-bounds index expressions (`SoaLenEnv`), sorted and deduplicated.
        let witnesses = self.soa_len_env.witnesses();
        let mut bounds_elided: Vec<ExprId, Alloc<'a>> = Vec::try_with_capacity_in(witnesses.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for w in witnesses {
            bounds_elided.try_push(w.expr).map_err(|r| table_alloc(r.why))?;
        }
        bounds_elided.sort_unstable();
        bounds_elided.dedup();
        let mut call_using_args: Vec<crate::columns::ResolvedUsingArg, Alloc<'a>> =
            Vec::try_with_capacity_in(self.call_using_args.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for i in 0..self.call_using_args.len() {
            let (call, ordinal, binding, pass, target_ty) = writeback_row(&self.call_using_args, i, "call_using_args")?;
            let exported = self.export(ex, target_ty, At::Expr(call))?;
            let exported = self.canonicalize_futures(&mut ex.out, exported)?;
            call_using_args.try_push(crate::columns::ResolvedUsingArg {
                call,
                ordinal,
                binding,
                pass,
                target_ty: exported,
            }).map_err(|r| table_alloc(r.why))?;
        }
        call_using_args.sort_unstable_by_key(|a| (a.call, a.ordinal));
        let mut local_region_owners: Vec<(PatId, PatId), Alloc<'a>> =
            Vec::try_with_capacity_in(self.local_region_owners.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        local_region_owners.try_extend_from_slice(&self.local_region_owners).map_err(table_alloc)?;
        local_region_owners.sort_unstable_by_key(|&(pat, _)| pat);
        local_region_owners.dedup_by_key(|(pat, _)| *pat);
        let mut coroutine_witnesses = Vec::try_with_capacity_in(self.futures.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        for f in self.futures.iter() {
            coroutine_witnesses.try_push((f.expr, f.witness)).map_err(|r| table_alloc(r.why))?;
        }
        coroutine_witnesses.sort_unstable_by_key(|r| r.0);
        let inferred_output = match self.inferred_output_ty {
            Some(t) => {
                let p = self.export(ex, t, At::Expr(self.body.root))?;
                Some(self.canonicalize_futures(&mut ex.out, p)?)
            }
            None => None,
        };
        Ok(TailMetadata {
            findings,
            undecided,
            index_mut,
            bounds_elided,
            call_using_args,
            local_region_owners,
            coroutine_witnesses,
            inferred_output,
        })
    }

    /// `resolve_type_vars_in_body`: the record, or the needs when writeback's own reads met a
    /// hole (a run past a hole makes no record: world.rs `Hole`).
    pub(crate) fn writeback(
        mut self, log: &mut Option<crate::zir::Guarded<'a, crate::AskLog>>,
    ) -> Result<crate::Outcome<'a>, CheckError> {
        let alloc = self.alloc;
        let mut ex = Export {
            out: PortableTys::new_in(alloc),
            cache: HashMap::new_in(alloc),
            steps: 0,
            reported: false,
        };
        self.wb_register_record_schemas(&mut ex)?;
        let (expr_ty, pat_ty, local_ty) = self.wb_node_tys(&mut ex)?;
        // Use the same concrete ADT instantiations as the checked record.
        let layout = self.pod_zeroable_adts(&ex.out, &expr_ty, &pat_ty);
        *log = self.reads.take_log();
        match layout {
            Err(crate::error::Stop::Need(q)) => {
                return Ok(crate::Outcome::Need(self.reads.finish_need(Some(q), alloc)));
            }
            Ok(()) | Err(crate::error::Stop::Error(_)) if self.reads.holed() => {
                return Ok(crate::Outcome::Need(self.reads.finish_need(None, alloc)));
            }
            Err(crate::error::Stop::Error(err)) => return Err(err),
            Ok(()) => {}
        }
        let adjusts = self.wb_adjusts(&mut ex)?;
        let callees = self.wb_callees(&mut ex)?;
        let (const_args, pat_const_args) = self.wb_const_args(&mut ex)?;
        let (expr_defs, pat_defs) = self.wb_defs()?;
        let (union_pats, fields, captures) = self.wb_fields_and_captures()?;
        let (capture_places, capture_projs) = self.wb_capture_places(&mut ex)?;
        let closures = self.wb_closures(&mut ex)?;
        let (fru_fields, default_fields) = self.wb_struct_fields(&mut ex)?;
        let stalled = self.wb_stalled(&mut ex)?;
        let (diags, why_rows) = self.wb_diags(&mut ex)?;
        // Writeback runs only when the walk finished (`needs` here are prefetch hints for next
        // time, not open questions): with no diagnostic, every recorded type must be named.
        if diags.is_empty() {
            self.wb_verify_clean_body(&ex, &expr_ty, &pat_ty, &local_ty, &adjusts, &callees)?;
        }
        let suggests = self.wb_suggests(&mut ex, &expr_ty, &local_ty, &diags)?;
        let (hidden, promoted, awaited) = self.wb_hidden_and_awaited(&mut ex)?;
        let Some(selected) = self.wb_selected(&mut ex, &closures, &expr_ty, &adjusts)? else {
            return Ok(crate::Outcome::Need(self.reads.finish_need(None, alloc)));
        };
        let tail = self.wb_tail_metadata(&mut ex)?;
        let (reads, needs) = self.reads.finish(alloc);
        Ok(crate::Outcome::Done(Checked {
            findings: tail.findings,
            undecided: tail.undecided,
            inferred_output: tail.inferred_output,
            suspends: self.suspends,
            index_mut: tail.index_mut,
            bounds_elided: tail.bounds_elided,
            call_using_args: tail.call_using_args,
            local_region_owners: tail.local_region_owners,
            suggests,
            hidden,
            promoted,
            stalled,
            coroutine_witnesses: tail.coroutine_witnesses,
            awaited,
            selected,
            fru_fields,
            default_fields,
            types: ex.out,
            expr_ty,
            pat_ty,
            local_ty,
            adjusts,
            callees,
            expr_defs,
            const_args,
            pat_const_args,
            pat_defs,
            union_pats,
            fields,
            captures,
            capture_places,
            capture_projs,
            closures,
            diags,
            why: why_rows,
            reads,
            needs,
        }))
    }
}

/// The recorded facts of one body, as written back: what [`first_unknown`] scans.
#[derive(Clone, Copy)]
struct Recs<'r, 'a> {
    types: &'r PortableTys<'a>,
    expr_ty: &'r [PTy],
    pat_ty: &'r [PTy],
    local_ty: &'r [PTy],
    /// Whether each pattern is a binding (whose `local_ty` row is recorded).
    binds: &'r [bool],
    /// Whether each expression is `Expr::Missing`: a hole carries no value, so its row records
    /// nothing. The lowering writes one for every node a desugaring orphaned (a destructuring
    /// assignment's assignee: Reference, "Assignee expressions": not a value expression).
    holes: &'r [bool],
    pat_holes: &'r [bool],
    adjusts: &'r Adjusts<'a>,
    callees: &'r Callees<'a>,
}

/// The first recorded fact of a clean body that holds the error type or a hole, in the order
/// expression types, pattern types, binding types, adjustments, callees' arguments. A table's
/// children come before their parent (`Malformed::TypeOrder`), so one pass in index order
/// marks every node holding one: no recursion, linear in the table.
#[inline(never)]
fn first_unknown(r: Recs<'_, '_>, alloc: Alloc<'_>) -> Result<Option<crate::error::Recorded>, CheckError> {
    use crate::error::Recorded;
    let v = r.types.view();
    let mut bad = crate::scratch_vec::<bool>(alloc);
    with alloc = alloc { bad.try_reserve_exact(v.len().min(MAX_INITIAL_CAPACITY)) }.map_err(crate::error::table_alloc)?;
    for &n in v.nodes() {
        let any = |l: List| -> Result<bool, CheckError> { Ok(v.list(l)?.iter().any(|c| bad.get(idx(c.0)).copied().unwrap_or(true))) };
        let one = |c: PTy| bad.get(idx(c.0)).copied().unwrap_or(true);
        let held = match n {
            PNode::Error | PNode::Infer => true,
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::ExAuto(_)
            | PNode::Foreign(_) => false,
            PNode::Ref(_, c) | PNode::OutRef(c) | PNode::Ptr(_, c) | PNode::Slice(c) | PNode::ConstValue { ty: c, .. } => one(c),
            PNode::Closure { args, .. } | PNode::Coroutine { args, .. } => any(args)?,
            PNode::Array(a, b) | PNode::Future(_, a, b) => one(a) || one(b),
            PNode::Pat(c, l) => one(c) || any(l)?,
            PNode::ExProj { args, term, .. } => one(term) || any(args)?,
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Alias { args: l, .. }
            | PNode::Opaque(_, l)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => any(l)?,
        };
        with alloc = alloc { bad.try_push(held) }.map_err(|r| crate::error::table_alloc(r.why))?;
    }
    let is_bad = |t: PTy| bad.get(idx(t.0)).copied().unwrap_or(true);
    if let Some(i) = r.expr_ty.iter().enumerate().position(|(i, &t)| !r.holes.get(i).copied().unwrap_or(false) && is_bad(t)) {
        return Ok(Some(Recorded::ExprTy(ExprId(crate::table_index(i)?))));
    }
    if let Some(i) = r.pat_ty.iter().enumerate().position(|(i, &t)| !r.pat_holes.get(i).copied().unwrap_or(false) && is_bad(t)) {
        return Ok(Some(Recorded::PatTy(PatId(crate::table_index(i)?))));
    }
    if let Some(i) = r.local_ty.iter().enumerate().position(|(i, &t)| r.binds.get(i).copied().unwrap_or(false) && is_bad(t)) {
        return Ok(Some(Recorded::LocalTy(PatId(crate::table_index(i)?))));
    }
    for (&e, &t) in r.adjusts.column::<0>().iter().zip(r.adjusts.column::<2>()) {
        if is_bad(t) {
            return Ok(Some(Recorded::Adjust(e)));
        }
    }
    for (&e, &args) in r.callees.column::<0>().iter().zip(r.callees.column::<2>()) {
        if v.list(args)?.iter().any(|&t| is_bad(t)) {
            return Ok(Some(Recorded::Callee(e)));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::{
        At, CheckError, ClosureKind, EXPORT_STEPS, Export, HashMap, ItemKey, Limit, Machine,
        Malformed, PNode, PortableTys, TyView, TypeCtx, Vec,
    };
    use crate::tests::success;
    use crate::fixture::{Bb, Fx};
    use crate::infer::InferCtx;
    use crate::machine::Plant;
    use crate::world::Reads;

    #[test]
    fn callee_first_and_last_survive_probe_rollback_and_stable_writeback() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut body = Bb::new();
        let path = body.path(&["f"]);
        let inner = body.call(path, &[]);
        let outer = body.call(path, &[inner]);
        let world = Fx::new();
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&world, alloc);
        let mut m = success(Machine::new_in(body.view(ItemKey(42), outer), reads, &mut cx, Plant::None, alloc));
        let empty = m.common.empty;
        let args = success(m.mk_list(&[m.common.bool_]));
        assert_eq!(m.first_callee_row(outer), None);
        assert_eq!(m.last_callee(outer), None);
        m.record_callee(outer, ItemKey(1), empty);
        m.probe(|m| {
            m.record_callee(outer, ItemKey(2), args);
            m.record_callee(inner, ItemKey(3), empty);
            m.record_callee(outer, ItemKey(4), empty);
            assert_eq!(m.first_callee_row(outer), Some(0));
            assert_eq!(m.last_callee(outer), Some((ItemKey(4), empty)));
        });
        assert!(!m.has_callee(inner));
        assert_eq!(m.last_callee(outer), Some((ItemKey(1), empty)));
        m.record_callee(inner, ItemKey(5), empty);
        m.record_callee(outer, ItemKey(6), args);
        let Some(first) = m.first_callee_row(outer) else { panic!("missing await row") };
        assert_eq!(m.callees[first], (outer, ItemKey(1), empty));
        m.callees[first] = (outer, ItemKey(7), empty);
        assert_eq!(m.last_callee(outer), Some((ItemKey(6), args)));

        let mut ex = Export { out: PortableTys::new_in(alloc), cache: HashMap::new_in(alloc), steps: 0, reported: false };
        let rows = success(m.wb_callees(&mut ex));
        assert_eq!(rows.column::<0>(), &[inner, outer, outer]);
        assert_eq!(rows.column::<1>(), &[ItemKey(5), ItemKey(7), ItemKey(6)]);
    }

    #[test]
    fn writeback_distinguishes_a_missing_tuple_child_from_step_exhaustion() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut body = Bb::new();
        let boolean = body.bool();
        let root = body.tuple(&[boolean]);
        let world = Fx::new();
        let owner = ItemKey(42);
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&world, alloc);
        let mut machine = success(Machine::new_in(body.view(owner, root), reads, &mut cx, Plant::None, alloc));
        let child = machine.common.bool_;
        let children = success(machine.ty.mk_list(&[child]));
        let parent = success(machine.ty.mk(TyView::Tuple(children)));
        let mut ex = Export { out: PortableTys::new_in(alloc), cache: HashMap::new_in(alloc), steps: 0, reported: false };

        // Plant the traversal bug: assemble the list before its child was visited.
        assert_eq!(machine.export_list(&mut ex, parent, children), Err(CheckError::Malformed(Malformed::WritebackChild { owner, parent, child })));
        ex.steps = EXPORT_STEPS;
        assert_eq!(
            machine.export(&mut ex, parent, At::Expr(root)),
            Err(CheckError::Limit(Limit::WritebackSteps { owner, node: parent, steps: EXPORT_STEPS + 1, limit: EXPORT_STEPS })),
        );

        // The ordinary walk of `(true,)` records the one element and gives it type bool.
        ex.steps = 0;
        let tuple = success(machine.export(&mut ex, parent, At::Expr(root)));
        let types = ex.out.view();
        let Ok(PNode::Tuple(list)) = types.node(tuple) else { panic!("expected (bool,)") };
        let Ok(&[element]) = types.list(list) else { panic!("expected one element") };
        assert_eq!(types.node(element), Ok(PNode::Bool));
    }

    #[test]
    fn many_closures_200_writeback_ordinals_and_hints_are_exact() {
        use crate::ids::{LangItem, Name, UintTy};
        use crate::world::PClause;

        const N: usize = 200;
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, Default::default(), &[]);
        fx.lang(LangItem::Sized, sized);
        let u8_ = fx.ty(PNode::Uint(UintTy::U8));
        let unit = fx.unit();
        let (p0, p1) = (fx.param(0), fx.param(1));
        let fn_once = fx.tr("FnOnce", 2, Default::default(), &["Output"]);
        fx.lang(LangItem::FnOnce, fn_once);
        let sup_once = fx.bound(fn_once, &[p0, p1]);
        let fn_mut = fx.tr("FnMut", 2, [sup_once].into(), &[]);
        fx.lang(LangItem::FnMut, fn_mut);
        let sup_mut = fx.bound(fn_mut, &[p0, p1]);
        let fn_ = fx.tr("Fn", 2, [sup_mut].into(), &[]);
        fx.lang(LangItem::Fn, fn_);
        let args_tuple = fx.tuple(&[u8_]);
        let fn_args = fx.list(&[p0, args_tuple]);
        let take_clauses = [
            PClause::Trait { trait_: fn_, args: fn_args },
            PClause::Projection { trait_: fn_once, args: fn_args, name: Name::of("Output"), term: u8_ },
        ]
        .into();
        fx.func("take", 1, &[p0], u8_, take_clauses);
        let main = fx.func("main", 0, &[], unit, Default::default());
        fx.finish();

        let mut b = Bb::new();
        let mut stmts = Vec::with_capacity_in(N, alloc);
        let mut closure_exprs = Vec::with_capacity_in(N, alloc);
        for _ in 0..N {
            let x = b.bind("x");
            let x_use = b.local(x);
            let cl = b.closure(&[x], x_use);
            closure_exprs.push(cl);
            let callee = b.path(&["take"]);
            let call = b.call(callee, &[cl]);
            stmts.push(b.semi(call));
        }
        let root = b.block(&stmts, None);

        let mut cx = InferCtx::new_in(alloc);
        let needs = crate::world::Needs::new_in(alloc);
        let c = match success(crate::check_with(&b.view(main, root), &fx, &mut cx, &needs, Plant::None, alloc)) {
            crate::Outcome::Done(c) => c,
            crate::Outcome::Need(n) => panic!("unexpected need: {n:?}"),
        };
        assert!(c.diags.is_empty(), "expected no diags, got {:?}", c.diags);
        assert_eq!(c.closures.len(), N);
        let view = c.types.view();
        for (ord, &cl_expr) in closure_exprs.iter().enumerate() {
            assert_eq!(c.closures.column::<0>()[ord], cl_expr);
            assert_eq!(c.closures.column::<1>()[ord], ClosureKind::Fn);
            let Ok(PNode::Closure { ordinal, .. }) = view.node(c.expr_ty[cl_expr.ix()]) else {
                panic!("expected PNode::Closure for closure {ord}");
            };
            assert_eq!(Ok(ordinal), u32::try_from(ord));
        }
    }
}
