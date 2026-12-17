//! Writeback of [`Checked::selected`](crate::Checked): each projection a callee's signature
//! named at a call and each of its trait bounds whose instance may relate a region, their
//! arguments resolved and exported, and the impl that gives the projection its value or proves
//! the bound when the arguments are ground (crate::selected's module doc); then each selected
//! impl's own where-clauses at its arguments, as further bound rows at the same call.

use blaze_hash::{HashMap, HashSet, IndexSet};
use blaze_own::{Alloc, Vec};

use super::super::MAX_INITIAL_CAPACITY;
use super::{Export, writeback_row};
use blaze_own::blaze_int::idx;
use crate::body::Expr;
use crate::columns::{AdjustKind, Adjusts, Closures};
use crate::diag::At;
use crate::error::{CheckError, Limit, Malformed, ParamSite, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, LangItem, List, Name};
use crate::instance::{OwnClosures, ResolveError};
use crate::machine::Machine;
use crate::rules::async_fn::bounded_portable_children;
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::selected::{MOST_NODES, MOST_PROJECTED, MOST_ROW_NESTING, Projected, Selected, TypeStack, holds_alias, may_relate};
use crate::ty::TypeCtx;
use crate::world::{Def, PClause, Predicates, World};

/// The most traits the caller's environment check holds (its clauses' traits and their
/// supertraits; rule 18): past it the check stops with `Limit::Solver`.
const MOST_ENV_TRAITS: usize = 1 << 12;

/// The traits every proof of which relates nothing, by lang item: `Sized`, `MetaSized`,
/// `PointeeSized`, `Destruct` (the same four as blaze-ladder front2 borrows.rs
/// `BorrowLangs::relates_nothing`). No bound row is kept for them.
#[derive(Clone, Copy)]
struct Inert([Option<ItemKey>; 4]);

impl Inert {
    fn has(self, trait_: ItemKey) -> bool {
        self.0.contains(&Some(trait_))
    }
}

/// What the caller's own where-clauses can answer at a ground row. rustc's selection
/// (rustc_trait_selection select/mod.rs `winnow_candidates`): "The next highest priority is
/// for non-global where-bounds. However, while we don't prefer global where-clauses here, we
/// do bail with ambiguity when encountering both a global and a non-global where-clause";
/// global where-bounds "get ignored" in favor of an impl. A where-clause is a candidate only
/// where it unifies with the goal (`match_where_clause_trait_ref`). So at a ground goal (no
/// type parameter, no inference variable) a clause naming a type parameter outside a
/// projection is never a candidate (the parameter is a placeholder); a clause naming none
/// (`&'a u8: Marker`, `Vec<&'a u8>: Tr`) is one only where its types equal the goal's up to
/// regions, and with regions erased here such an equal clause cannot be told from the impl's
/// lifetimes (`'a` against `'static`). A clause whose types differ from the goal's past
/// regions (`&'static u16: Marker` at `&'x u8: Marker`) is no candidate: the impl applies.
struct CallEnv<'a> {
    /// The caller assumes only `Sized` ([`Projected::global_env`]).
    global: bool,
    /// The caller's clauses were not read: any trait may be answered by one.
    all: bool,
    /// The traits a clause of the caller may answer at ANY ground row: a clause naming a
    /// projection (it normalizes to what this does not compute), and every supertrait the
    /// caller's parameter-free clauses elaborate to (the Reference, "Supertraits"; their
    /// arguments are not substituted here).
    traits: IndexSet<ItemKey, Alloc<'a>>,
    /// The traits of the caller's ground clauses (no type parameter, no projection): such a
    /// clause answers a ground row only where its erased types may equal the row's
    /// ([`may_equal`]).
    exact: IndexSet<ItemKey, Alloc<'a>>,
    /// Complete projection equalities of this owner, shared only within a hole-free run.
    proj_eqs: Option<ProjEqs<'a>>,
}

/// What every row's selection at one writeback shares.
struct Rows<'s, 'a> {
    /// The body's own closures, for a row whose arguments hold one.
    own: OwnClosures<'s>,
    env: CallEnv<'a>,
    /// Each `(trait, arguments, name)` already decided: one selection per instance and body
    /// (a `Vec<_, Global>`'s `Global: Allocator` at each of thirty calls is selected once).
    memo: HashMap<(ItemKey, List, Option<Name>), Selected, Alloc<'a>>,
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    /// The rows of `Checked::selected`, sorted by expression, each call's rows in the order its
    /// signature was lowered (numbered by `at`), its bound rows after its projections, an
    /// impl's where-clause rows after the call's own. A row whose arguments did not resolve
    /// adds no finding here (the body's own diagnostics say why) and is not kept: the borrow
    /// check finds fewer rows than hidden positions and refuses that call by name.
    /// `closures` is the record's `Checked::closures` (row `i` is closure `i`, its signature a
    /// type of `ex.out`): a closure of this body among a row's arguments (`iter.filter(|b| ..)
    /// .count()`) is selected with its facts from there, since the world holds no record of a
    /// body still being checked.
    ///
    /// A bound row (`name: None`) is kept only where its trait relates something ([`Inert`])
    /// and its instance may hold a region or a caller's type parameter
    /// ([`may_relate`](crate::selected::may_relate)). The filter is here, not where the call
    /// notes the clause: there the instance still holds inference variables (`need(&n)`'s `T`
    /// is a variable until the argument is typed), here it is resolved, and the notes are a
    /// tuple each while the export and the selection are the cost.
    pub(super) fn selected_rows(
        &mut self,
        ex: &mut Export<'a>,
        closures: &Closures<'a>,
        expr_ty: &[PTy],
        adjusts: &Adjusts<'a>,
    ) -> Result<Vec<Projected, Alloc<'a>>, CheckError> {
        let alloc = self.alloc;
        if self.projected.len() > MOST_PROJECTED {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let has_unsize = adjusts.column::<1>().iter().any(|&k| k == AdjustKind::Unsize);
        let mut has_fn_path = false;
        for &(at, def) in self.defs.iter() {
            let (At::Expr(e), Def::Fn(_)) = (at, def) else { continue };
            if matches!(self.body.exprs.get(e.ix()), Some(Expr::Path(_))) {
                let &t = expr_ty.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
                if matches!(ex.out.view().node(t)?, PNode::FnDef(_, args) if args.len > 0) {
                    has_fn_path = true;
                    break;
                }
            }
        }
        let mut out: Vec<Projected, Alloc<'a>> = Vec::try_with_capacity_in(self.projected.len().min(MAX_INITIAL_CAPACITY), alloc).map_err(table_alloc)?;
        if self.projected.is_empty() && !has_unsize && !has_fn_path {
            return Ok(out);
        }
        let own = OwnClosures {
            owner: self.body.owner,
            body: self.body,
            params: self.own_params,
            consts: self.own_consts,
            kinds: closures.column::<1>(),
            sigs: closures.column::<2>(),
            upvars: closures.column::<3>(),
            expr_ty,
        };
        let inert = self.inert()?;
        let env = self.call_env(inert)?;
        // In a world that stops at holes (`World::stops_at_holes`), a stop met here (each
        // `Err(Stop::Need)` arm below that would go on) ends the rows: nothing runs past a
        // missing fact, and the caller (writeback.rs) returns the run's need, as it does for any
        // holed run.
        if self.reads.stopped() {
            return Ok(out);
        }
        let mut rows = Rows { own, env, memo: HashMap::new_in(alloc) };
        // Each row once per call: the call's own, then an impl's where-clauses and nested aliases.
        let mut seen: HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>> = HashMap::new_in(alloc);
        let mut ps = crate::scratch_vec::<PTy>(alloc);
        for i in 0..self.projected.len() {
            let (e, trait_, name, args) = writeback_row(&self.projected, i, "projected")?;
            if name.is_none() && inert.has(trait_) {
                continue;
            }
            ps.clear();
            let n = self.diags.len();
            for j in 0..self.writeback_list_len(args)? {
                let t = self.ty.list_get(args, j);
                with alloc = alloc { ps.try_push(self.export(ex, t, At::Expr(e))?) }.map_err(|r| table_alloc(r.why))?;
            }
            if self.diags.len() != n {
                self.diags.truncate(n);
                continue;
            }
            if name.is_none() && !may_relate(ex.out.view(), &ps, alloc)? && !self.trait_has_lifetimes(trait_)? {
                if self.reads.stopped() {
                    return Ok(out);
                }
                continue;
            }
            if self.reads.stopped() {
                return Ok(out);
            }
            let list = ex.out.intern_list(&ps)?;
            if seen.insert((e, trait_, name, list), ()).is_some() && name.is_none() {
                continue;
            }
            let selected = self.select_row(ex, &mut rows, inert, &ps, (trait_, list, name), e)?;
            if self.reads.stopped() {
                return Ok(out);
            }
            out.try_push(Projected { expr: e, at: 0, trait_, name, args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
        }
        if has_fn_path {
            self.fn_path_rows(ex, &mut rows, inert, expr_ty, &mut seen, &mut out)?;
            if self.reads.stopped() {
                return Ok(out);
            }
        }
        if has_unsize {
            self.unsize_rows(ex, &mut rows, inert, expr_ty, adjusts, &mut seen, &mut out)?;
            if self.reads.stopped() {
                return Ok(out);
            }
        }
        self.impl_where_rows(ex, &mut rows, inert, &mut seen, &mut out)?;
        // Stable: each call's rows keep their lowering order, an impl's where-clause rows
        // (pushed last) after the call's own.
        out.sort_by_key(|r| (r.expr, r.name.is_none()));
        let mut at = 0u32;
        let mut previous = None;
        for row in out.iter_mut() {
            at = if previous == Some(row.expr) {
                at.checked_add(1).ok_or(CheckError::Limit(Limit::Table))?
            } else {
                0
            };
            row.at = at;
            previous = Some(row.expr);
        }
        Ok(out)
    }

    /// Trait selections for `Expr::Path` expressions used as `FnDef` values (e.g.
    /// `opt.and_then(Iterator::next)`): direct call callees already filed their predicates in
    /// `fn_def_sig` (`record_lifetime_impls`), while a `FnDef` passed as a value never enters
    /// `fn_def_sig`, so its predicates (`Keys<'_, N, E, RcK>: Iterator`) are recorded here at the
    /// path expression.
    fn fn_path_rows(
        &mut self,
        ex: &mut Export<'a>,
        rows: &mut Rows<'_, 'a>,
        inert: Inert,
        expr_ty: &[PTy],
        seen: &mut HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>>,
        out: &mut Vec<Projected, Alloc<'a>>,
    ) -> Result<(), CheckError> {
        let alloc = self.alloc;
        let mut direct_callee = crate::scratch_vec::<bool>(alloc);
        with alloc = alloc { direct_callee.try_resize(self.body.exprs.len(), false) }.map_err(table_alloc)?;
        for expr in self.body.exprs {
            if let Expr::Call { callee, .. } = *expr {
                *direct_callee.get_mut(callee.ix()).ok_or(CheckError::Malformed(Malformed::Expr(callee)))? = true;
            }
        }
        let mut fargs = crate::scratch_vec::<PTy>(alloc);
        let mut ps = crate::scratch_vec::<PTy>(alloc);
        for di in 0..self.defs.len() {
            let (At::Expr(e), Def::Fn(k)) = writeback_row(&self.defs, di, "defs")? else { continue };
            if *direct_callee.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? {
                continue;
            }
            if !matches!(self.body.exprs.get(e.ix()), Some(Expr::Path(_))) {
                continue;
            }
            let &ty = expr_ty.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))?;
            let PNode::FnDef(fk, fargs_list) = ex.out.view().node(ty)? else { continue };
            if fk != k || fargs_list.len == 0 {
                continue;
            }
            fargs.clear();
            with alloc = alloc { fargs.try_extend_from_slice(ex.out.view().list(fargs_list)?) }.map_err(table_alloc)?;
            let fargs_len = crate::table_index(fargs.len())?;
            let wc = match self.reads.predicates(k) {
                Ok(wc) => wc,
                // A `Need` is the run's hole, already recorded (world.rs `record_with`): the
                // run makes no result and writeback.rs returns its need, so the driver comes
                // back with the answer. No row is filed past it.
                Err(Stop::Need(_)) => return Ok(()),
                Err(Stop::Error(err)) => return Err(err),
            };
            for &clause in wc.clauses {
                let (trait_, cname, formal) = match clause {
                    PClause::Trait { trait_, args: formal } => (trait_, None, formal),
                    PClause::Projection { trait_, args: formal, name, .. } => (trait_, Some(name), formal),
                    PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                    | PClause::ForFields { .. } | PClause::RowLacks { .. } => continue,
                };
                if cname.is_none() && inert.has(trait_) {
                    continue;
                }
                let formal_list = wc.types.list(formal)?;
                if !params_in_bounds(wc.types, formal_list, fargs_len, alloc)? {
                    continue;
                }
                ps.clear();
                for &t in formal_list {
                    with alloc = alloc { ps.try_push(copy_into(wc.types, t, Params::Substitute(&fargs), &mut ex.out, alloc)?) }.map_err(|r| table_alloc(r.why))?;
                }
                if cname.is_none() && !may_relate(ex.out.view(), &ps, alloc)? && !self.trait_has_lifetimes(trait_)? {
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    continue;
                }
                if self.reads.stopped() {
                    return Ok(());
                }
                let list = ex.out.intern_list(&ps)?;
                if seen.insert((e, trait_, cname, list), ()).is_some() {
                    continue;
                }
                if out.len() >= MOST_PROJECTED {
                    return Err(CheckError::Limit(Limit::Solver));
                }
                let selected = self.select_row(ex, rows, inert, &ps, (trait_, list, cname), e)?;
                if self.reads.stopped() {
                    return Ok(());
                }
                out.try_push(Projected { expr: e, at: 0, trait_, name: cname, args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Trait selections for `AdjustKind::Unsize` coercions from a concrete type `T` to a trait
    /// object `dyn Trait<Args>` (behind `&`/`&mut`/raw pointers or `CoerceUnsized` ADTs such as
    /// `Box<T> -> Box<dyn Trait<Args>>`): records `T: Trait<Args>` (and any object `ExProj`
    /// projections) at the coerced expression `e` so borrow lowering (`unsize_to_object`) can
    /// read the exact selected impl.
    fn unsize_rows(
        &mut self,
        ex: &mut Export<'a>,
        rows: &mut Rows<'_, 'a>,
        inert: Inert,
        expr_ty: &[PTy],
        adjusts: &Adjusts<'a>,
        seen: &mut HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>>,
        out: &mut Vec<Projected, Alloc<'a>>,
    ) -> Result<(), CheckError> {
        let alloc = self.alloc;
        let exprs = adjusts.column::<0>();
        let kinds = adjusts.column::<1>();
        let targets = adjusts.column::<2>();
        let mut pred_list = crate::scratch_vec::<PTy>(alloc);
        let mut ps = crate::scratch_vec::<PTy>(alloc);
        let mut previous = None;
        for ((&e, &kind), &to_ty) in exprs.iter().zip(kinds).zip(targets) {
            let prior = previous.replace((e, to_ty));
            if kind != AdjustKind::Unsize {
                continue;
            }
            let from_ty = match prior {
                Some((prev, target)) if prev == e => target,
                Some(_) | None => *expr_ty.get(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))?,
            };
            let Some((src, preds)) = portable_unsize_dyn_pair(ex.out.view(), from_ty, to_ty, alloc)? else {
                continue;
            };
            pred_list.clear();
            with alloc = alloc { pred_list.try_extend_from_slice(ex.out.view().list(preds)?) }.map_err(table_alloc)?;
            for &pred in pred_list.iter() {
                let (trait_, cname, ex_args) = match ex.out.view().node(pred)? {
                    PNode::ExTrait(trait_, args) => (trait_, None, args),
                    PNode::ExProj { trait_, name, args, .. } => (trait_, Some(name), args),
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                    | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                    | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                    | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExAuto(..) | PNode::Foreign(..) => continue,
                };
                if cname.is_none() && inert.has(trait_) {
                    continue;
                }
                ps.clear();
                with alloc = alloc { ps.try_push(src) }.map_err(|r| table_alloc(r.why))?;
                with alloc = alloc { ps.try_extend_from_slice(ex.out.view().list(ex_args)?) }.map_err(table_alloc)?;
                if cname.is_none() && !may_relate(ex.out.view(), &ps, alloc)? && !self.trait_has_lifetimes(trait_)? {
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    continue;
                }
                if self.reads.stopped() {
                    return Ok(());
                }
                let list = ex.out.intern_list(&ps)?;
                if seen.insert((e, trait_, cname, list), ()).is_some() {
                    continue;
                }
                if out.len() >= MOST_PROJECTED {
                    return Err(CheckError::Limit(Limit::Solver));
                }
                let selected = self.select_row(ex, rows, inert, &ps, (trait_, list, cname), e)?;
                if self.reads.stopped() {
                    return Ok(());
                }
                out.try_push(Projected { expr: e, at: 0, trait_, name: cname, args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// The selected impls' own where-clauses as bound rows at the same call, breadth first:
    /// the Reference, "Implementations": an impl applies only where its where-clauses hold,
    /// so `impl<T: Clone> Clone for Vec<T>` selected at `Vec<&'x u8>` proves `&'x u8: Clone`
    /// at that call too, through the impl that applies there. Each clause is the impl's
    /// written `PClause::Trait` at the impl's arguments (`Selected::Impl::args`), kept by the
    /// call's filter ([`Inert`], [`holds_alias`], [`may_relate`]) and selected the same way;
    /// one selected `Impl` brings its own impl's clauses in turn, to [`MOST_ROW_NESTING`]
    /// (past it no row: a gap the borrow check refuses by name, never a decided answer).
    fn impl_where_rows(
        &mut self,
        ex: &mut Export<'a>,
        rows: &mut Rows<'_, 'a>,
        inert: Inert,
        seen: &mut HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>>,
        out: &mut Vec<Projected, Alloc<'a>>,
    ) -> Result<(), CheckError> {
        let alloc = self.alloc;
        // `(row, depth)`: a row selected `Impl` whose impl's clauses and nested assoc aliases are still to file.
        let mut nest = crate::scratch_vec::<(usize, u32)>(alloc);
        let initial_len = out.len();
        for (i, r) in out.iter().enumerate() {
            if matches!(r.selected, Selected::Impl { .. }) {
                with alloc = alloc { nest.try_push((i, 0)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let mut iargs = crate::scratch_vec::<PTy>(alloc);
        let mut ps = crate::scratch_vec::<PTy>(alloc);
        // Normalize any concrete or caller-bound aliases inside initial call rows (e.g.
        // `<N as FullNodeTypes>::Types: NodeTypes` under `where N: FullNodeTypes<Types = TempoNode>`,
        // or `<Self::ReturnTuple<'_> as SolType>::abi_decode_sequence`) and file the normalized
        // selection row alongside the original.
        for i in 0..initial_len {
            let Some(&Projected { expr: e, trait_, name: cname, args: rargs, selected: rsel, .. }) = out.get(i) else { continue };
            let has_alias = holds_alias(ex.out.view(), rargs, alloc)?;
            let is_non_impl_proj = cname.is_some() && !matches!(rsel, Selected::Impl { .. });
            if !has_alias && !is_non_impl_proj {
                continue;
            }
            iargs.clear();
            with alloc = alloc { iargs.try_extend_from_slice(ex.out.view().list(rargs)?) }.map_err(table_alloc)?;
            ps.clear();
            let mut changed = false;
            if has_alias {
                for &t in iargs.iter() {
                    let norm = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, 0, t, 0)?;
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    if norm != t {
                        changed = true;
                    }
                    with alloc = alloc { ps.try_push(norm) }.map_err(|r| table_alloc(r.why))?;
                }
            } else {
                with alloc = alloc { ps.try_extend_from_slice(&iargs) }.map_err(table_alloc)?;
            }
            let mut final_sel = rsel;
            if changed {
                let list = ex.out.intern_list(&ps)?;
                if seen.insert((e, trait_, cname, list), ()).is_none() {
                    if out.len() >= MOST_PROJECTED {
                        return Err(CheckError::Limit(Limit::Solver));
                    }
                    let selected = self.select_row(ex, rows, inert, &ps, (trait_, list, cname), e)?;
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    out.try_push(Projected { expr: e, at: 0, trait_, name: cname, args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
                    if matches!(selected, Selected::Impl { .. }) {
                        with alloc = alloc { nest.try_push((out.len() - 1, 0)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    final_sel = selected;
                }
            }
            // If a projection row was not selected via an impl (e.g. `<Node::Provider as
            // ChainSpecProvider>::ChainSpec`), elaborate any projection equality from the caller's
            // environment / assoc-type bounds / supertraits and normalize its RHS so downstream
            // impl projection rows (e.g. `NodeTypes` for `NodeTypesWithDBAdapter` & `TempoNode`)
            // are filed at `e` for `blaze-borrow`.
            if let Some(an) = cname.filter(|_| !matches!(final_sel, Selected::Impl { .. })) {
                if let Some(rhs) = self.normalize_from_env_or_assoc(ex, inert, trait_, an, &ps)? {
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    let _ = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, 0, rhs, 0)?;
                    if self.reads.stopped() {
                        return Ok(());
                    }
                }
            }
        }
        let mut next = 0usize;
        while let Some(&(row, depth)) = nest.get(next) {
            next += 1;
            let Projected { expr: e, name: row_name, selected: Selected::Impl { imp, args }, .. } = writeback_row(out, row, "projected")? else { continue };
            if depth >= MOST_ROW_NESTING {
                continue;
            }
            iargs.clear();
            with alloc = alloc { iargs.try_extend_from_slice(ex.out.view().list(args)?) }.map_err(table_alloc)?;
            // Scan the selected impl's header (`self_ty` and `trait_args`, e.g.
            // `impl<'a, T: AsContextMut> From<&'a mut T> for StoreContextMut<'a, <T as AsContext>::Data>`)
            // and, for a projection row, its `type Assoc = V;` value (e.g.
            // `impl<T, U: TryFrom<T>> TryInto<U> for T { type Error = U::Error; }`) for nested
            // `PNode::Alias` nodes, selecting them so `blaze-borrow` can normalize through impl
            // headers and chained associated types.
            let hdr = match self.reads.impl_header(imp) {
                Ok(h) => h,
                Err(Stop::Need(_)) if self.reads.stopped() => return Ok(()),
                Err(Stop::Need(_)) => None,
                Err(Stop::Error(err)) => return Err(err),
            };
            if let Some(h) = hdr {
                let mut aliases = crate::scratch_vec::<(ItemKey, Name, List)>(alloc);
                let mut astack = crate::scratch_vec::<PTy>(alloc);
                with alloc = alloc { astack.try_push(h.self_ty) }.map_err(|r| table_alloc(r.why))?;
                let args = h.types.list(h.trait_args.list())?;
                if args.len() >= idx(MOST_NODES) {
                    return Err(CheckError::Limit(Limit::Solver));
                }
                with alloc = alloc { astack.try_extend_from_slice(args) }.map_err(table_alloc)?;
                if let Some(assoc_name) = row_name {
                    if let Some(&(_, val_ty)) = h.assoc_types.iter().find(|&&(n, _)| n == assoc_name) {
                        with alloc = alloc { astack.try_push(val_ty) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                let mut asteps = 0u32;
                while let Some(t) = astack.pop() {
                    asteps += 1;
                    if asteps > MOST_NODES {
                        return Err(CheckError::Limit(Limit::Solver));
                    }
                    let node = h.types.node(t)?;
                    if let PNode::Alias { trait_: nt, name: nn, args: na } = node {
                        with alloc = alloc { aliases.try_push((nt, nn, na)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    let remaining = idx(MOST_NODES - asteps).saturating_sub(astack.len());
                    bounded_portable_children(h.types, node, &mut astack, remaining, Limit::Solver, alloc)?;
                }
                let iargs_u32 = crate::table_index(iargs.len())?;
                for &(nt, nn, na) in aliases.iter() {
                    let formal_list = h.types.list(na)?;
                    if !params_in_bounds(h.types, formal_list, iargs_u32, alloc)? {
                        continue;
                    }
                    ps.clear();
                    for &t in formal_list {
                        let sub = copy_into(h.types, t, Params::Substitute(&iargs), &mut ex.out, alloc)?;
                        let norm = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, depth, sub, 0)?;
                        if self.reads.stopped() {
                            return Ok(());
                        }
                        with alloc = alloc { ps.try_push(norm) }.map_err(|r| table_alloc(r.why))?;
                    }
                    let list = ex.out.intern_list(&ps)?;
                    if seen.insert((e, nt, Some(nn), list), ()).is_some() {
                        continue;
                    }
                    if out.len() >= MOST_PROJECTED {
                        return Err(CheckError::Limit(Limit::Solver));
                    }
                    let selected = self.select_row(ex, rows, inert, &ps, (nt, list, Some(nn)), e)?;
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    if matches!(selected, Selected::Impl { .. }) {
                        out.try_push(Projected { expr: e, at: 0, trait_: nt, name: Some(nn), args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
                        with alloc = alloc { nest.try_push((out.len() - 1, depth + 1)) }.map_err(|r| table_alloc(r.why))?;
                    } else if let Some(rhs) = self.normalize_from_env_or_assoc(ex, inert, nt, nn, &ps)? {
                        if self.reads.stopped() {
                            return Ok(());
                        }
                        let _ = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, depth, rhs, 0)?;
                        if self.reads.stopped() {
                            return Ok(());
                        }
                    }
                }
            }
            // The impl's predicates were read by the solver when it held the impl (instance.rs
            // `try_impl`); one not answered here files no row (never a wait at writeback).
            let wc = match self.reads.predicates(imp) {
                Ok(wc) => wc,
                // A `Need` is the run's hole, already recorded (world.rs `record_with`): the
                // run makes no result and writeback.rs returns its need ([`Self::selected_rows`]).
                Err(Stop::Need(_)) => return Ok(()),
                Err(Stop::Error(err)) => return Err(err),
            };
            let iargs_len = crate::table_index(iargs.len())?;
            for &clause in wc.clauses {
                let (trait_, cname, formal, proj_term) = match clause {
                    PClause::Trait { trait_, args: formal } => (trait_, None, formal, None),
                    PClause::Projection { trait_, args: formal, name, term } => (trait_, Some(name), formal, Some(term)),
                    PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                    | PClause::ForFields { .. } | PClause::RowLacks { .. } => continue,
                };
                if cname.is_none() && inert.has(trait_) {
                    continue;
                }
                let formal_list = wc.types.list(formal)?;
                if !params_in_bounds(wc.types, formal_list, iargs_len, alloc)? {
                    continue;
                }
                ps.clear();
                for &t in formal_list {
                    let sub = copy_into(wc.types, t, Params::Substitute(&iargs), &mut ex.out, alloc)?;
                    let norm = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, depth, sub, 0)?;
                    if self.reads.stopped() {
                        return Ok(());
                    }
                    with alloc = alloc { ps.try_push(norm) }.map_err(|r| table_alloc(r.why))?;
                }
                // Normalize any alias on the RHS `term` of an impl where-clause projection
                // equality (e.g. `PoolTransaction<Consensus = TxTy<Node::Types>>`) so downstream
                // impl projection rows are filed for `blaze-borrow`.
                if let Some(term) = proj_term {
                    if params_in_bounds(wc.types, &[term], iargs_len, alloc)? {
                        let sub_term = copy_into(wc.types, term, Params::Substitute(&iargs), &mut ex.out, alloc)?;
                        let _ = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, depth, sub_term, 0)?;
                        if self.reads.stopped() {
                            return Ok(());
                        }
                    }
                }
                if cname.is_none() && !may_relate(ex.out.view(), &ps, alloc)? && !self.trait_has_lifetimes(trait_)? {
                    if self.reads.stopped() {
                        return Ok(())
                    }
                    continue;
                }
                if self.reads.stopped() {
                    return Ok(());
                }
                let list = ex.out.intern_list(&ps)?;
                if seen.insert((e, trait_, cname, list), ()).is_some() {
                    continue;
                }
                if out.len() >= MOST_PROJECTED {
                    return Err(CheckError::Limit(Limit::Solver));
                }
                let selected = self.select_row(ex, rows, inert, &ps, (trait_, list, cname), e)?;
                if self.reads.stopped() {
                    return Ok(());
                }
                if let Some(an) = cname.filter(|_| !matches!(selected, Selected::Impl { .. })) {
                    if let Some(rhs) = self.normalize_from_env_or_assoc(ex, inert, trait_, an, &ps)? {
                        if self.reads.stopped() {
                            return Ok(());
                        }
                        let _ = self.normalize_portable(ex, rows, inert, seen, out, &mut nest, e, depth, rhs, 0)?;
                        if self.reads.stopped() {
                            return Ok(());
                        }
                    }
                    continue;
                }
                out.try_push(Projected { expr: e, at: 0, trait_, name: cname, args: list, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
                if matches!(selected, Selected::Impl { .. }) {
                    with alloc = alloc { nest.try_push((out.len() - 1, depth + 1)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        Ok(())
    }

    /// Normalize any `PNode::Alias` inside `ty` (in `ex.out`) through `select_row`, filing each
    /// normalized alias row into `out` and enqueueing its selected impl into `nest` so chained
    /// associated-type bounds like `I::Item: IntoIterator` and
    /// `<I::Item as IntoIterator>::IntoIter: DoubleEndedIterator` in `Flatten<I>` are answered.
    fn normalize_portable(
        &mut self,
        ex: &mut Export<'a>,
        rows: &mut Rows<'_, 'a>,
        inert: Inert,
        seen: &mut HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>>,
        out: &mut Vec<Projected, Alloc<'a>>,
        nest: &mut blaze_own::cap::Vec<(usize, u32)>,
        e: ExprId,
        depth: u32,
        ty: PTy,
        norm_depth: u32,
    ) -> Result<PTy, CheckError> {
        struct NormFrame {
            orig: PTy,
            node: PNode,
            base: usize,
            next: usize,
            changed: bool,
            norm_depth: u32,
        }
        let alloc = self.alloc;
        let mut stack = crate::scratch_vec::<NormFrame>(alloc);
        // Each frame owns the suffix of the child stack starting at its base.
        let mut kids = crate::scratch_vec::<PTy>(alloc);
        let mut cur_ty = ty;
        let mut cur_depth = norm_depth;
        let mut fuel = MOST_NODES;
        loop {
            fuel = fuel.checked_sub(1).ok_or(CheckError::Limit(Limit::Solver))?;
            // Descend into `cur_ty` at `cur_depth`.
            let mut res = if cur_depth >= 16 {
                cur_ty
            } else {
                let node = ex.out.view().node(cur_ty)?;
                let base = kids.len();
                bounded_portable_children(ex.out.view(), node, &mut kids, idx(fuel), Limit::Solver, alloc)?;
                if let Some(&first_kid) = kids.get(base) {
                    let next_depth = cur_depth + 1;
                    with alloc = alloc { stack.try_push(NormFrame { orig: cur_ty, node, base, next: base, changed: false, norm_depth: cur_depth }) }.map_err(|r| table_alloc(r.why))?;
                    cur_ty = first_kid;
                    cur_depth = next_depth;
                    continue;
                }
                if let Some(sub) = self.normalize_portable_alias(ex, rows, inert, seen, out, nest, e, depth, cur_ty)? {
                    cur_ty = sub;
                    cur_depth += 1;
                    continue;
                }
                if self.reads.stopped() {
                    return Ok(cur_ty);
                }
                cur_ty
            };

            // Ascend with `res` until either a sibling needs descending, an alias expands, or
            // the stack empties.
            let mut descend: Option<(PTy, u32)> = None;
            while let Some(mut frame) = stack.pop() {
                let slot = kids.get_mut(frame.next).ok_or(CheckError::Limit(Limit::Solver))?;
                if *slot != res {
                    *slot = res;
                    frame.changed = true;
                }
                frame.next += 1;
                if let Some(&next_kid) = kids.get(frame.next) {
                    let next_depth = frame.norm_depth + 1;
                    with alloc = alloc { stack.try_push(frame) }.map_err(|r| table_alloc(r.why))?;
                    descend = Some((next_kid, next_depth));
                    break;
                }
                let rebuilt = if frame.changed {
                    let dtag = ex.out.view().record_defaults_tag(frame.orig);
                    ex.out.rebuild(frame.node, kids.get(frame.base..).ok_or(CheckError::Limit(Limit::Solver))?, dtag)?
                } else {
                    frame.orig
                };
                kids.truncate(frame.base);
                if let Some(sub) = self.normalize_portable_alias(ex, rows, inert, seen, out, nest, e, depth, rebuilt)? {
                    descend = Some((sub, frame.norm_depth + 1));
                    break;
                }
                if self.reads.stopped() {
                    return Ok(rebuilt);
                }
                res = rebuilt;
            }
            if let Some((next_ty, next_depth)) = descend {
                cur_ty = next_ty;
                cur_depth = next_depth;
            } else {
                return Ok(res);
            }
        }
    }

    fn normalize_portable_alias(
        &mut self,
        ex: &mut Export<'a>,
        rows: &mut Rows<'_, 'a>,
        inert: Inert,
        seen: &mut HashMap<(ExprId, ItemKey, Option<Name>, List), (), Alloc<'a>>,
        out: &mut Vec<Projected, Alloc<'a>>,
        nest: &mut blaze_own::cap::Vec<(usize, u32)>,
        e: ExprId,
        depth: u32,
        cur: PTy,
    ) -> Result<Option<PTy>, CheckError> {
        let alloc = self.alloc;
        let PNode::Alias { trait_: at, name: an, args: al } = ex.out.view().node(cur)? else {
            return Ok(None);
        };
        let mut aps = crate::scratch_vec::<PTy>(alloc);
        with alloc = alloc { aps.try_extend_from_slice(ex.out.view().list(al)?) }.map_err(table_alloc)?;
        let selected = self.select_row(ex, rows, inert, &aps, (at, al, Some(an)), e)?;
        if self.reads.stopped() {
            return Ok(None);
        }
        if seen.insert((e, at, Some(an), al), ()).is_none() {
            if out.len() >= MOST_PROJECTED {
                return Err(CheckError::Limit(Limit::Solver));
            }
            out.try_push(Projected { expr: e, at: 0, trait_: at, name: Some(an), args: al, global_env: rows.env.global, selected }).map_err(|r| table_alloc(r.why))?;
            if matches!(selected, Selected::Impl { .. }) && depth < MOST_ROW_NESTING {
                with alloc = alloc { nest.try_push((out.len() - 1, depth + 1)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let Selected::Impl { imp, args: imp_args } = selected else {
            // Also normalize through the caller's `where`-clauses, associated-type item bounds
            // along the `Self` alias chain, and their transitive supertraits (e.g.
            // `where Node: FullNodeTypes<Types = TempoNode>` -> `Node::Provider: FullProvider<
            // NodeTypesWithDBAdapter<Node::Types, Node::DB>>` ->
            // `<Node::Provider as ChainSpecProvider>::ChainSpec = <NodeTypesWithDBAdapter<..> as NodeTypes>::ChainSpec`),
            // so downstream impls (`NodeTypes` for `NodeTypesWithDBAdapter`, `NodeTypes` for
            // `TempoNode`, `TempoHardforks` for `TempoChainSpec`) are selected at writeback.
            return self.normalize_from_env_or_assoc(ex, inert, at, an, &aps);
        };
        let hdr = match self.reads.impl_header(imp) {
            Ok(h) => h,
            Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
            Err(Stop::Need(_)) => None,
            Err(Stop::Error(err)) => return Err(err),
        };
        let Some(h) = hdr else { return Ok(None) };
        let Some(&(_, val_ty)) = h.assoc_types.iter().find(|&&(n, _)| n == an) else {
            return Ok(None);
        };
        let mut ia = crate::scratch_vec::<PTy>(alloc);
        with alloc = alloc { ia.try_extend_from_slice(ex.out.view().list(imp_args)?) }.map_err(table_alloc)?;
        let Ok(ia_len) = u32::try_from(ia.len()) else {
            return Ok(None);
        };
        if !params_in_bounds(h.types, &[val_ty], ia_len, alloc)? {
            return Ok(None);
        }
        let sub = copy_into(h.types, val_ty, Params::Substitute(&ia), &mut ex.out, alloc)?;
        Ok(Some(sub))
    }

    /// Look up a projection equality `<aps[0] as at>::an = term` in the caller's `where`-clauses,
    /// the associated-type item bounds of any `PNode::Alias` prefix of `aps[0]`, and their
    /// transitive supertraits and trait predicates (bounded worklist, no recursion).
    fn normalize_from_env_or_assoc(
        &mut self,
        ex: &mut Export<'a>,
        inert: Inert,
        at: ItemKey,
        an: Name,
        aps: &[PTy],
    ) -> Result<Option<PTy>, CheckError> {
        const MOST_PROJ_WORK: usize = 256;
        let alloc = self.alloc;
        let Some(&self_ty) = aps.first() else { return Ok(None) };

        // Walk the `Self` alias chain of `aps[0]` (e.g. `[<Node as FullNodeTypes>::Provider, Node]`).
        let mut chain = [None; 8];
        let mut cur = self_ty;
        for i in 0..chain.len() {
            if chain.contains(&Some(cur)) {
                break;
            }
            *chain.get_mut(i).ok_or(CheckError::Limit(Limit::Solver))? = Some(cur);
            let PNode::Alias { args, .. } = ex.out.view().node(cur)? else { break };
            let Some(&first) = ex.out.view().list(args)?.first() else { break };
            cur = first;
        }

        let mut work = crate::scratch_vec::<(ItemKey, List)>(alloc);
        let mut visited: HashMap<(ItemKey, List), (), Alloc<'a>> = HashMap::new_in(alloc);
        let mut scratch = crate::scratch_vec::<PTy>(alloc);

        // Seed 1: caller's own `where`-clauses (no substitution).
        let own = match self.reads.predicates(self.body.owner) {
            Ok(own) => Some(own),
            Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
            Err(Stop::Need(_)) => None,
            Err(Stop::Error(err)) => return Err(err),
        };
        if let Some(own) = own {
            if let Some(rhs) = scan_proj_clauses(
                own.types, own.clauses, None, at, an, aps, &chain, inert,
                &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
            )? {
                return Ok(Some(rhs));
            }
        }

        // Seed 2: associated-type item bounds, opaque type bounds, and trait predicates along `chain`.
        let mut sub_args = crate::scratch_vec::<PTy>(alloc);
        for &anc in chain.iter().flatten() {
            match ex.out.view().node(anc)? {
                PNode::Opaque(op, op_list) => {
                    sub_args.clear();
                    with alloc = alloc { sub_args.try_extend_from_slice(ex.out.view().list(op_list)?) }.map_err(table_alloc)?;
                    let op_wc = match self.reads.predicates(op) {
                        Ok(wc) => Some(wc),
                        Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                        Err(Stop::Need(_)) => None,
                        Err(Stop::Error(err)) => return Err(err),
                    };
                    if let Some(wc) = op_wc {
                        if let Some(rhs) = scan_proj_clauses(
                            wc.types, wc.clauses, Some(&sub_args), at, an, aps, &chain, inert,
                            &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                        )? {
                            return Ok(Some(rhs));
                        }
                    }
                }
                PNode::Alias { trait_: sub_tr, name: sub_name, args: sub_list } => {
                    sub_args.clear();
                    with alloc = alloc { sub_args.try_extend_from_slice(ex.out.view().list(sub_list)?) }.map_err(table_alloc)?;
                    let def = match self.reads.trait_def(sub_tr) {
                        Ok(def) => def,
                        Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                        Err(Stop::Need(_)) => None,
                        Err(Stop::Error(err)) => return Err(err),
                    };
                    if let Some(def) = def {
                        if let Some(rhs) = scan_proj_clauses(
                            def.types, def.supertraits, Some(&sub_args), at, an, aps, &chain, inert,
                            &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                        )? {
                            return Ok(Some(rhs));
                        }
                        if let Some(assoc) = def.assoc_types.iter().find(|a| a.name == sub_name) {
                            let assoc_wc = match self.reads.predicates(assoc.item) {
                                Ok(wc) => Some(wc),
                                Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                                Err(Stop::Need(_)) => None,
                                Err(Stop::Error(err)) => return Err(err),
                            };
                            if let Some(wc) = assoc_wc {
                                if let Some(rhs) = scan_proj_clauses(
                                    wc.types, wc.clauses, Some(&sub_args), at, an, aps, &chain, inert,
                                    &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                                )? {
                                    return Ok(Some(rhs));
                                }
                            }
                        }
                    }
                    let tr_wc = match self.reads.predicates(sub_tr) {
                        Ok(wc) => Some(wc),
                        Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                        Err(Stop::Need(_)) => None,
                        Err(Stop::Error(err)) => return Err(err),
                    };
                    if let Some(wc) = tr_wc {
                        if let Some(rhs) = scan_proj_clauses(
                            wc.types, wc.clauses, Some(&sub_args), at, an, aps, &chain, inert,
                            &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                        )? {
                            return Ok(Some(rhs));
                        }
                    }
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => continue,
            }
        }

        // Transitive supertrait & trait-predicate elaboration.
        let mut next = 0usize;
        let mut cur_args = crate::scratch_vec::<PTy>(alloc);
        while let Some(&(cur_tr, cur_list)) = work.get(next) {
            next += 1;
            cur_args.clear();
            with alloc = alloc { cur_args.try_extend_from_slice(ex.out.view().list(cur_list)?) }.map_err(table_alloc)?;
            let def = match self.reads.trait_def(cur_tr) {
                Ok(def) => def,
                Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                Err(Stop::Need(_)) => None,
                Err(Stop::Error(err)) => return Err(err),
            };
            if let Some(def) = def {
                if let Some(rhs) = scan_proj_clauses(
                    def.types, def.supertraits, Some(&cur_args), at, an, aps, &chain, inert,
                    &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                )? {
                    return Ok(Some(rhs));
                }
            }
            let tr_wc = match self.reads.predicates(cur_tr) {
                Ok(wc) => Some(wc),
                Err(Stop::Need(_)) if self.reads.stopped() => return Ok(None),
                Err(Stop::Need(_)) => None,
                Err(Stop::Error(err)) => return Err(err),
            };
            if let Some(wc) = tr_wc {
                if let Some(rhs) = scan_proj_clauses(
                    wc.types, wc.clauses, Some(&cur_args), at, an, aps, &chain, inert,
                    &mut ex.out, &mut work, &mut visited, &mut scratch, MOST_PROJ_WORK, alloc,
                )? {
                    return Ok(Some(rhs));
                }
            }
        }
        Ok(None)
    }

    /// How the row `key` (`(trait, [Self, trait args..], name)`, its arguments `ps` in
    /// `ex.out`) at `e` is decided: by its source where its arguments are not ground, else by
    /// the one selection home for ground arguments, over the body's own reads.
    fn select_row(&mut self, ex: &mut Export<'a>, rows: &mut Rows<'_, 'a>, inert: Inert, ps: &[PTy], key: (ItemKey, List, Option<Name>), e: ExprId) -> Result<Selected, CheckError> {
        if let Some(&s) = rows.memo.get(&key) {
            return Ok(s);
        }
        let (trait_, _, name) = key;
        let alloc = self.alloc;
        // Projection rows for GATs with type params or generic RPITITs carry `[Self, trait_args..,
        // assoc_or_fn_args..]`; impl selection matches only the trait's own `generics` arguments.
        let trait_arity = if name.is_some() { self.trait_generics(trait_)? } else { None };
        if self.reads.stopped() {
            return Ok(Selected::Unanswered);
        }
        let sel_ps = match trait_arity.map(idx) {
            Some(n) if n > 0 && n < ps.len() => ps.get(..n).unwrap_or(ps),
            Some(_) | None => ps,
        };
        let selected = if !ground(ex.out.view(), sel_ps, name.is_none(), alloc)? {
            // Even when `sel_ps` contains the body's own type parameters (e.g. `RChunksMut<'a, T>:
            // ExactSizeIterator`, `(A, B): Default`, `Foo<E>: DiscriminantKind`, `E: ToString`
            // via blanket impl), select the owning impl or builtin rule whenever no caller
            // where-clause can match `sel_ps`.
            let self_node = sel_ps.first().map(|&s| ex.out.view().node(s)).transpose()?;
            let try_impl = self_node.is_some_and(|n| !matches!(n, PNode::Infer | PNode::Error));
            let self_is_abstract = matches!(
                self_node,
                Some(PNode::Param(_) | PNode::ConstParam(_) | PNode::Opaque(..) | PNode::Dynamic(_) | PNode::Alias { .. })
            );
            let mut decided = None;
            if try_impl && !self.any_clause_may_match(ex.out.view(), sel_ps, trait_, inert, &rows.env)? {
                let res = self.ty.select_writeback_impl(&mut self.reads, rows.own, trait_, sel_ps, &mut ex.out, true);
                match res {
                    Ok(Some((imp, iargs))) => decided = Some(Selected::Impl { imp, args: iargs }),
                    Ok(None) | Err(ResolveError::NoImpl { .. }) if !self_is_abstract => {
                        decided = Some(Selected::Builtin);
                    }
                    Ok(None) | Err(ResolveError::NoImpl { .. } | ResolveError::NotGround { .. }
                    | ResolveError::Missing(_) | ResolveError::Overlap { .. } | ResolveError::Check(_)) => {}
                }
            }
            match decided {
                Some(s) => s,
                None => self.source_not_ground(ex.out.view(), sel_ps, trait_, name, inert, &rows.env)?,
            }
        } else {
            // A where-clause of the caller may be the candidate that applies (`CallEnv`).
            let env = rows.env.all
                || rows.env.traits.contains(&trait_)
                || (rows.env.exact.contains(&trait_) && self.ground_clause_may_equal(ex.out.view(), sel_ps, trait_, inert)?);
            // Part of the body's own check, recorded for its borrow check: analysis.
            let res = self.ty.select_writeback_impl(&mut self.reads, rows.own, trait_, sel_ps, &mut ex.out, false);
            match res {
                Ok(Some((imp, iargs))) if !env => Selected::Impl { imp, args: iargs },
                // An impl holds, and so may the caller's clause, which rustc prefers: which
                // one applies is not decided here (its lifetimes are erased).
                Ok(Some(_)) => Selected::Generic,
                // No written impl and no clause of the caller can answer: a builtin rule.
                Ok(None) | Err(ResolveError::NoImpl { .. }) if !env => Selected::Builtin,
                // No written impl: a builtin rule or the caller's where-clause.
                Ok(None) | Err(ResolveError::NoImpl { .. }) => Selected::NotImpl,
                // A fact not read, or two impls (coherence refuses that elsewhere): not
                // decided here; the borrow check refuses the call by name.
                // Undecided at GROUND arguments (`ground` above: no parameter, hole, alias
                // or opaque inside): an impl's where-clause still ambiguous there (instance.rs
                // `try_impl`), or impl arguments that did not export. Not `Generic` ("decided
                // per instance": these ARE the instance's arguments) and never `NotImpl` or
                // `Builtin` (a guessed no): a choice not made, refused by name downstream.
                Err(ResolveError::Missing(_) | ResolveError::Overlap { .. } | ResolveError::NotGround { .. }) => Selected::Unanswered,
                Err(ResolveError::Check(err)) => return Err(err.at_coroutine_import(self.body.owner, self.body.expr_range(e))),
            }
        };
        rows.memo.insert(key, selected);
        Ok(selected)
    }

    /// How many generic arguments `trait_` declares (`Self` included), when its def is readable.
    fn trait_generics(&mut self, trait_: ItemKey) -> Result<Option<u32>, CheckError> {
        match self.reads.trait_def(trait_) {
            Ok(Some(def)) => Ok(Some(def.generics)),
            Ok(None) => Ok(None),
            Err(Stop::Need(_)) => Ok(None),
            Err(Stop::Error(err)) => Err(err),
        }
    }

    /// Whether `trait_` declares lifetime parameters (`TraitFlags::LIFETIME_PARAMS`): a trait
    /// like `Deserialize<'de>` or `Arbitrary<'a>` carries region slots even when `Self` is a
    /// primitive (`usize`, `bool`, `u64`) whose erased type holds no region.
    fn trait_has_lifetimes(&mut self, trait_: ItemKey) -> Result<bool, CheckError> {
        match self.reads.trait_def(trait_) {
            Ok(Some(def)) => Ok(def.flags.has(crate::world::TraitFlags::LIFETIME_PARAMS)),
            Ok(None) => Ok(false),
            Err(Stop::Need(_)) if self.reads.stopped() => Ok(false),
            Err(Stop::Need(_)) => Ok(true),
            Err(Stop::Error(err)) => Err(err),
        }
    }

    /// The four relates-nothing traits of this world ([`Inert`]).
    fn inert(&mut self) -> Result<Inert, CheckError> {
        let mut items = [None; 4];
        let langs = [LangItem::Sized, LangItem::MetaSized, LangItem::PointeeSized, LangItem::Destruct];
        for (slot, l) in items.iter_mut().zip(langs) {
            *slot = match self.lang(l) {
                Ok(k) => k,
                // Not answered at writeback (never a wait here): that trait's rows are kept
                // and selected, which decides nothing they would not.
                Err(Stop::Need(_)) => None,
                Err(Stop::Error(err)) => return Err(err),
            };
        }
        Ok(Inert(items))
    }

    /// The caller's environment for ground rows ([`CallEnv`]): whether it assumes only `Sized`,
    /// and the traits a clause of it naming no type parameter (outside a projection) may
    /// answer, with their supertraits (a bounded work list).
    fn call_env(&mut self, inert: Inert) -> Result<CallEnv<'a>, CheckError> {
        let alloc = self.alloc;
        let mut env = CallEnv { global: false, all: false, traits: IndexSet::new_in(alloc), exact: IndexSet::new_in(alloc), proj_eqs: None };
        let own = match self.reads.predicates(self.body.owner) {
            Ok(own) => own,
            Err(Stop::Need(_)) => {
                env.all = true;
                return Ok(env);
            }
            Err(Stop::Error(err)) => return Err(err),
        };
        let [sized, ..] = inert.0;
        let global = own.clauses.iter().all(|c| matches!(c, PClause::Trait { trait_, .. } if Some(*trait_) == sized));
        env.global = global;
        let mut fresh = None;
        let rigid_ctx = self.rigid_alias_ctx(own, inert, None, &mut fresh)?;
        for c in own.clauses {
            let (trait_, args) = match *c {
                PClause::Trait { trait_, args } | PClause::Projection { trait_, args, .. } => (trait_, args),
                PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. } => continue,
            };
            if inert.has(trait_) || env.traits.contains(&trait_) || names_param(own.types, args, alloc)? {
                continue;
            }
            if holds_alias(own.types, args, alloc)? {
                if let Some(ctx) = rigid_ctx {
                    if has_rigid_param_alias(own.types, args, ctx, alloc)? {
                        continue;
                    }
                }
                env.traits.insert(trait_);
            } else {
                env.exact.insert(trait_);
            }
        }
        // A missing predicate or supertrait can supply an ordinary-looking stand-in.
        // It applies to this walk only, even in worlds that continue past holes.
        if self.reads.hole_count() == 0 {
            env.proj_eqs = fresh;
        }
        // Supertraits of parameter-free clauses:
        // - From an alias-bearing clause (`env.traits`), or any non-`Self` supertrait predicate
        //   (`Self::Assoc: St`), the supertrait goes into `env.traits` (may match any ground row).
        // - From a plain ground clause (`env.exact`, e.g. `Signed<TxLegacy>: DeserializeOwned`)
        //   through a `Self: Super` chain (`DeserializeOwned: for<'de> Deserialize<'de>`), the
        //   supertrait stays in `env.exact` so `ground_clause_may_equal` matches it ONLY against
        //   rows whose `Self` may equal `Signed<TxLegacy>` (never shadowing `u32: Deserialize` or
        //   `Value: Deserialize`).
        let mut work = IndexSet::new_in(alloc);
        for &t in env.traits.iter() {
            work.insert((t, false));
        }
        for &t in env.exact.iter() {
            if !env.traits.contains(&t) {
                work.insert((t, true));
            }
        }
        let mut next = 0usize;
        while let Some(&(t, exact_self)) = work.get_index(next) {
            if work.len() > MOST_ENV_TRAITS * 2 {
                return Err(CheckError::Limit(Limit::Solver));
            }
            next += 1;
            let def = match self.reads.trait_def(t) {
                Ok(Some(def)) => def,
                Ok(None) => continue,
                Err(Stop::Need(_)) => {
                    env.all = true;
                    return Ok(env);
                }
                Err(Stop::Error(err)) => return Err(err),
            };
            for s in def.supertraits {
                let (PClause::Trait { trait_: st, args: sargs } | PClause::Projection { trait_: st, args: sargs, .. }) = *s else { continue };
                if inert.has(st) {
                    continue;
                }
                let self_is_param0 = def
                    .types
                    .list(sargs)?
                    .first()
                    .map(|&a| def.types.node(a))
                    .transpose()?
                    .is_some_and(|n| matches!(n, PNode::Param(0)));
                let st_exact = exact_self && self_is_param0;
                if st_exact {
                    if !env.traits.contains(&st) {
                        env.exact.insert(st);
                    }
                } else {
                    env.traits.insert(st);
                }
                work.insert((st, st_exact));
            }
        }
        Ok(env)
    }

    /// Whether a ground clause of the caller of `trait_` (or a subtrait whose `Self`-supertrait
    /// chain reaches `trait_`, [`CallEnv::exact`]) may equal the ground row `ps` (types of `tys`)
    /// up to regions, so may be the candidate rustc prefers.
    /// The caller's predicates were read by `call_env`; one not answered now may answer
    /// (never a wait at writeback).
    fn ground_clause_may_equal(&mut self, tys: PTys<'_>, ps: &[PTy], trait_: ItemKey, inert: Inert) -> Result<bool, CheckError> {
        let alloc = self.alloc;
        let own = match self.reads.predicates(self.body.owner) {
            Ok(own) => own,
            Err(Stop::Need(_)) => return Ok(true),
            Err(Stop::Error(err)) => return Err(err),
        };
        let Some(&ps0) = ps.first() else { return Ok(true) };
        for c in own.clauses {
            let (t, args) = match *c {
                PClause::Trait { trait_, args } | PClause::Projection { trait_, args, .. } => (trait_, args),
                PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. } => continue,
            };
            if names_param(own.types, args, alloc)? || holds_alias(own.types, args, alloc)? {
                continue;
            }
            let l = own.types.list(args)?;
            if t == trait_ {
                if l.len() != ps.len() {
                    continue;
                }
                let mut equal = true;
                for (&a, &b) in l.iter().zip(ps) {
                    if !may_equal(own.types, a, tys, b, alloc)? {
                        equal = false;
                        break;
                    }
                }
                if equal {
                    return Ok(true);
                }
            } else if let Some(&a0) = l.first() {
                if may_equal(own.types, a0, tys, ps0, alloc)? && self.trait_has_self_super(t, trait_, inert)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether `target` is reachable from `start` via `Self: Super` (`Param(0)`) supertrait edges.
    fn trait_has_self_super(&mut self, start: ItemKey, target: ItemKey, inert: Inert) -> Result<bool, CheckError> {
        let alloc = self.alloc;
        let mut work = IndexSet::new_in(alloc);
        work.insert(start);
        let mut next = 0usize;
        while let Some(&t) = work.get_index(next) {
            if work.len() > MOST_ENV_TRAITS {
                return Err(CheckError::Limit(Limit::Solver));
            }
            next += 1;
            let def = match self.reads.trait_def(t) {
                Ok(Some(def)) => def,
                Ok(None) => continue,
                Err(Stop::Need(_)) => return Ok(true),
                Err(Stop::Error(err)) => return Err(err),
            };
            for s in def.supertraits {
                let (PClause::Trait { trait_: st, args: sargs } | PClause::Projection { trait_: st, args: sargs, .. }) = *s else { continue };
                if inert.has(st) {
                    continue;
                }
                let self_is_param0 = def
                    .types
                    .list(sargs)?
                    .first()
                    .map(|&a| def.types.node(a))
                    .transpose()?
                    .is_some_and(|n| matches!(n, PNode::Param(0)));
                if !self_is_param0 {
                    continue;
                }
                if st == target {
                    return Ok(true);
                }
                work.insert(st);
            }
        }
        Ok(false)
    }

    /// Whether any clause of the caller (including parametric ones and their transitive
    /// supertraits) could match `ps` for `trait_`. Used before selecting an impl or builtin for
    /// non-ground rows so a caller where-clause is never shadowed by a blanket impl or builtin.
    fn any_clause_may_match(&mut self, tys: PTys<'_>, ps: &[PTy], trait_: ItemKey, inert: Inert, env: &CallEnv<'a>) -> Result<bool, CheckError> {
        let alloc = self.alloc;
        let own = match self.reads.predicates(self.body.owner) {
            Ok(own) => own,
            Err(Stop::Need(_)) => return Ok(true),
            Err(Stop::Error(err)) => return Err(err),
        };
        let Some(&ps0) = ps.first() else { return Ok(true) };
        // Collect projection equalities `(trait_, name)` from `own.clauses` and their transitive
        // supertraits so rigid parameter aliases (`<P as T1>::A1`, `<<P as T1>::A1 as T2>::A2`, ...)
        // with no equating projection clause do not shadow concrete impls.
        let mut fresh = None;
        let rigid_ctx = self.rigid_alias_ctx(own, inert, env.proj_eqs.as_ref(), &mut fresh)?;
        for c in own.clauses {
            let (ct, args) = match *c {
                PClause::Trait { trait_: ct, args } | PClause::Projection { trait_: ct, args, .. } => (ct, args),
                PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. } => continue,
            };
            if inert.has(ct) {
                continue;
            }
            let same = ct == trait_;
            if !same && !self.trait_has_super(ct, trait_, inert)? {
                continue;
            }
            let l = own.types.list(args)?;
            let Some(&a0) = l.first() else { return Ok(true) };
            if !may_equal_in_env(own.types, a0, tys, ps0, rigid_ctx, alloc)? {
                continue;
            }
            if same && l.len() == ps.len() {
                let mut all_ok = true;
                for (&a, &b) in l.iter().skip(1).zip(ps.iter().skip(1)) {
                    if !may_equal_in_env(own.types, a, tys, b, rigid_ctx, alloc)? {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    return Ok(true);
                }
            } else if !same {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Borrow the completed index or build a local one at the original read site. A
    /// holed run must repeat the reads, including any unanswered supertrait questions.
    fn rigid_alias_ctx<'s>(
        &mut self,
        own: Predicates<'s>,
        inert: Inert,
        cached: Option<&'s ProjEqs<'a>>,
        fresh: &'s mut Option<ProjEqs<'a>>,
    ) -> Result<Option<RigidAliasCtx<'s, 'a>>, CheckError> {
        let eqs = match cached {
            Some(eqs) if self.reads.hole_count() == 0 => Some(eqs),
            Some(_) | None => {
                *fresh = self.owner_proj_eqs(own.types, own.clauses, inert)?;
                fresh.as_ref()
            }
        };
        Ok(eqs.map(|proj_eqs| RigidAliasCtx { proj_eqs, own_tys: own.types, own_clauses: own.clauses }))
    }

    /// Collects every `(subject_kind, trait_, name)` that has a projection equality clause in
    /// `own_clauses` or any transitive supertrait of traits named in `own_clauses`.
    /// `ProjEqSubject::Param(p)` means `<Param(p) as trait_>::name` is equated directly in
    /// `own_clauses`; `ProjEqSubject::NonParam` means a non-`Param` subject (e.g.
    /// `for<'a> &'a G: GraphBase<NodeId = G::NodeId>`) is equated directly in `own_clauses`
    /// (never equating a bare `Param(p)` subject); `ProjEqSubject::Any` comes from a supertrait
    /// bound and conservatively applies to any subject of `(trait_, name)`. Returns `None` if a
    /// supertrait definition is unanswered or the worklist cap is hit, so callers stay
    /// conservative.
    fn owner_proj_eqs(
        &mut self,
        own_tys: PTys<'_>,
        own_clauses: &[PClause],
        inert: Inert,
    ) -> Result<Option<ProjEqs<'a>>, CheckError> {
        let alloc = self.alloc;
        let mut eqs = HashSet::new_in(alloc);
        let mut work = IndexSet::new_in(alloc);
        for c in own_clauses {
            match *c {
                PClause::Projection { trait_, name, args, .. } => {
                    let subj = match own_tys.list(args)?.first() {
                        Some(&s) => if let PNode::Param(p) = own_tys.node(s)? {
                            ProjEqSubject::Param(p)
                        } else {
                            ProjEqSubject::NonParam
                        },
                        None => ProjEqSubject::Any,
                    };
                    eqs.insert((subj, trait_, name));
                    if !inert.has(trait_) {
                        work.insert(trait_);
                    }
                }
                PClause::Trait { trait_, .. } => {
                    if !inert.has(trait_) {
                        work.insert(trait_);
                    }
                }
                PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
            }
        }
        let mut next = 0usize;
        while let Some(&t) = work.get_index(next) {
            if work.len() > MOST_ENV_TRAITS * 2 {
                return Ok(None);
            }
            next += 1;
            let def = match self.reads.trait_def(t) {
                Ok(Some(def)) => def,
                Ok(None) => continue,
                Err(Stop::Need(_)) => return Ok(None),
                Err(Stop::Error(err)) => return Err(err),
            };
            for s in def.supertraits {
                match *s {
                    PClause::Projection { trait_: st, name, .. } => {
                        eqs.insert((ProjEqSubject::Any, st, name));
                        if !inert.has(st) {
                            work.insert(st);
                        }
                    }
                    PClause::Trait { trait_: st, .. } => {
                        if !inert.has(st) {
                            work.insert(st);
                        }
                    }
                    PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                    | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
                }
            }
        }
        Ok(Some(eqs))
    }

    /// Whether `target` is a transitive supertrait of `start` (bounded BFS).
    fn trait_has_super(&mut self, start: ItemKey, target: ItemKey, inert: Inert) -> Result<bool, CheckError> {
        let alloc = self.alloc;
        let mut work = IndexSet::new_in(alloc);
        work.insert(start);
        let mut next = 0usize;
        while let Some(&t) = work.get_index(next) {
            if work.len() > MOST_ENV_TRAITS {
                return Err(CheckError::Limit(Limit::Solver));
            }
            next += 1;
            let def = match self.reads.trait_def(t) {
                Ok(Some(def)) => def,
                Ok(None) => continue,
                Err(Stop::Need(_)) => return Ok(true),
                Err(Stop::Error(err)) => return Err(err),
            };
            for s in def.supertraits {
                let (PClause::Trait { trait_: st, .. } | PClause::Projection { trait_: st, .. }) = *s else { continue };
                if inert.has(st) {
                    continue;
                }
                if st == target {
                    return Ok(true);
                }
                work.insert(st);
            }
        }
        Ok(false)
    }

    /// The source of a row whose arguments are not ground, by the head of its `Self` (`ps[0]`):
    /// an opaque type's bounds, a trait object's predicates, or the body's own where-clause on
    /// its parameter where exactly one applies ([`Selected::ParamEnv`]); else
    /// [`Selected::Generic`] (a generic impl, or a choice this does not make).
    fn source_not_ground(
        &mut self,
        tys: PTys<'_>,
        ps: &[PTy],
        trait_: ItemKey,
        name: Option<Name>,
        inert: Inert,
        env: &CallEnv<'a>,
    ) -> Result<Selected, CheckError> {
        let Some(&self_ty) = ps.first() else { return Ok(Selected::Generic) };
        let p = match tys.node(self_ty)? {
            PNode::Opaque(..) => return Ok(Selected::OpaqueBound),
            PNode::Dynamic(_) => return Ok(Selected::ObjectBound),
            PNode::Param(p) => p,
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
            | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(Selected::Generic),
        };
        // The owner's predicates were read for its param env before the walk; a question not
        // answered here names no source (never a wait at writeback).
        let own = match self.reads.predicates(self.body.owner) {
            Ok(own) => own,
            Err(Stop::Need(_)) => return Ok(Selected::Generic),
            Err(Stop::Error(e)) => return Err(e),
        };
        let alloc = self.alloc;
        let mut fresh = None;
        let rigid_ctx = self.rigid_alias_ctx(own, inert, env.proj_eqs.as_ref(), &mut fresh)?;
        // A clause on `Param(p)` of `trait_` whose arguments can match `ps`.
        let on_p = |args: List| -> Result<bool, CheckError> {
            let l = own.types.list(args)?;
            if l.len() != ps.len() {
                return Ok(false);
            }
            if !matches!(l.first().map(|&s| own.types.node(s)).transpose()?, Some(PNode::Param(q)) if q == p) {
                return Ok(false);
            }
            for (&a, &b) in l.iter().skip(1).zip(ps.iter().skip(1)) {
                if !may_equal_in_env(own.types, a, tys, b, rigid_ctx, alloc)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        let mut proj: Option<u32> = None;
        let mut proj_n = 0u32;
        let mut tr: Option<u32> = None;
        let mut tr_n = 0u32;
        for (i, c) in own.clauses.iter().enumerate() {
            let nth = crate::table_index(i)?;
            match *c {
                PClause::Projection { trait_: t, args, name: n, .. } if t == trait_ && Some(n) == name && on_p(args)? => {
                    proj = Some(nth);
                    proj_n = proj_n.saturating_add(1);
                }
                PClause::Trait { trait_: t, args } if t == trait_ && on_p(args)? => {
                    tr = Some(nth);
                    tr_n = tr_n.saturating_add(1);
                }
                PClause::Trait { .. } | PClause::Projection { .. }
                | PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
                | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
            }
        }
        if let (Some(clause), 1, _, _) | (None, 0, Some(clause), 1) = (proj, proj_n, tr, tr_n) {
            return Ok(Selected::ParamEnv { clause });
        }
        Ok(Selected::Generic)
    }
}

/// Whether every `Param`/`ConstParam` inside `roots` has index `< len`.
fn params_in_bounds(tys: PTys<'_>, roots: &[PTy], len: u32, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = TypeStack::new(roots, alloc)?;
    while let Some(t) = stack.pop() {
        let node = tys.node(t)?;
        if matches!(node, PNode::Param(i) | PNode::ConstParam(i) if i >= len) {
            return Ok(false);
        }
        stack.children(tys, t, node)?;
    }
    Ok(true)
}

/// Whether `roots` name nothing the call does not fix: no type parameter, inference variable,
/// projection or opaque type (a bounded work list, no recursion).
fn ground(tys: PTys<'_>, roots: &[PTy], bound: bool, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = TypeStack::new(roots, alloc)?;
    while let Some(t) = stack.pop() {
        let node = tys.node(t)?;
        // A bound-only row is evidence about a written impl. A closure, coroutine or
        // dynamic type can instead depend on a builtin witness or the caller's environment.
        if bound && matches!(node, PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Dynamic(_)) {
            return Ok(false);
        }
        if matches!(node, PNode::Param(_) | PNode::ConstParam(_) | PNode::Infer | PNode::Error | PNode::Alias { .. } | PNode::Opaque(..)) {
            return Ok(false);
        }
        stack.children(tys, t, node)?;
    }
    Ok(true)
}

/// Whether the list `l` of `tys` (a clause of the caller) names a type or const parameter
/// outside a projection: such a clause names a placeholder no ground goal unifies with. A
/// parameter inside a projection does not count (the param env normalizes
/// `<T as Tr>::Out: Marker` under `T: Tr<Out = &'a u8>` to `&'a u8: Marker`).
fn names_param(tys: PTys<'_>, l: List, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = TypeStack::new(tys.list(l)?, alloc)?;
    while let Some(t) = stack.pop() {
        let node = tys.node(t)?;
        if matches!(node, PNode::Param(_) | PNode::ConstParam(_)) {
            return Ok(true);
        }
        if matches!(node, PNode::Alias { .. }) {
            continue;
        }
        stack.children(tys, t, node)?;
    }
    Ok(false)
}

/// Subject shape of a projection equality clause in the caller's environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ProjEqSubject {
    /// Direct `where <Param(p) as Trait>::Name = ...` in the caller's `where`-clauses.
    Param(u32),
    /// Direct `where <NonParam as Trait>::Name = ...` (e.g. `for<'a> &'a G: GraphBase<NodeId = G::NodeId>`).
    /// Never matches a bare `PNode::Param(p)` subject.
    NonParam,
    /// Supertrait projection equality: conservatively applies to any subject of `(Trait, Name)`.
    Any,
}

type ProjEqs<'a> = HashSet<(ProjEqSubject, ItemKey, Name), Alloc<'a>>;

/// Caller environment context for identifying rigid unnormalized associated-type projections.
#[derive(Clone, Copy)]
struct RigidAliasCtx<'s, 'a> {
    proj_eqs: &'s ProjEqs<'a>,
    own_tys: PTys<'s>,
    own_clauses: &'s [PClause],
}

/// Whether `t` contains any type or const parameter anywhere in its tree.
fn type_has_param(tys: PTys<'_>, t: PTy, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = TypeStack::new(&[t], alloc)?;
    while let Some(t) = stack.pop() {
        let node = tys.node(t)?;
        if matches!(node, PNode::Param(_) | PNode::ConstParam(_)) {
            return Ok(true);
        }
        stack.children(tys, t, node)?;
    }
    Ok(false)
}

/// Strict erased structural equality between `a` (in `at`) and `b` (in `bt`) sharing the caller's
/// generic parameter numbering (no wildcard matching for `Alias`, `Infer`, or `Error`).
fn erased_exact_in_env(at: PTys<'_>, a: PTy, bt: PTys<'_>, b: PTy, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = crate::scratch_vec::<(PTy, PTy)>(alloc);
    let mut ka = crate::scratch_vec::<PTy>(alloc);
    let mut kb = crate::scratch_vec::<PTy>(alloc);
    with alloc = alloc { stack.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
    let mut steps = 0u32;
    while let Some((x, y)) = stack.pop() {
        steps += 1;
        if steps > MOST_NODES {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let (nx, ny) = (at.node(x)?, bt.node(y)?);
        match (nx, ny) {
            (PNode::Param(p), PNode::Param(q)) | (PNode::ConstParam(p), PNode::ConstParam(q)) => {
                if p != q {
                    return Ok(false);
                }
                continue;
            }
            (PNode::Opaque(k1, _), PNode::Opaque(k2, _)) => {
                if k1 != k2 {
                    return Ok(false);
                }
            }
            (PNode::Closure { owner: o1, ordinal: i1, .. }, PNode::Closure { owner: o2, ordinal: i2, .. }) => {
                if o1 != o2 || i1 != i2 {
                    return Ok(false);
                }
            }
            (PNode::Alias { .. } | PNode::Infer | PNode::Error, _)
            | (_, PNode::Alias { .. } | PNode::Infer | PNode::Error) => return Ok(false),
            (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Opaque(..) | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => match (head(nx), head(ny)) {
                (Some(hx), Some(hy)) if hx == hy => {}
                (Some(_), Some(_)) | (None, _) | (_, None) => return Ok(false),
            },
        }
        ka.clear();
        kb.clear();
        let remaining = idx(MOST_NODES - steps).saturating_sub(stack.len());
        bounded_portable_children(at, nx, &mut ka, remaining, Limit::Solver, alloc)?;
        bounded_portable_children(bt, ny, &mut kb, remaining, Limit::Solver, alloc)?;
        if ka.len() != kb.len() {
            return Ok(false);
        }
        for (&cx, &cy) in ka.iter().zip(kb.iter()) {
            with alloc = alloc { stack.try_push((cx, cy)) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(true)
}

/// Whether `t` is a rigid associated-type projection rooted at a type parameter
/// (`<P as T1>::A1`, `<<P as T1>::A1 as T2>::A2`, ...) or at a non-ground compound type bounded
/// by a caller `where`-clause (`<PubKey<U> as Decode<'a>>::Error`, `<&'a T as IntoIterator>::IntoIter`)
/// where no projection equality in `ctx.proj_eqs` equates any step along the chain. Such a
/// projection cannot normalize to a concrete/ground type in the caller's param-env.
fn is_rigid_param_alias(tys: PTys<'_>, mut t: PTy, ctx: RigidAliasCtx<'_, '_>, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut inner_trait: Option<ItemKey> = None;
    for _ in 0..16 {
        match tys.node(t)? {
            PNode::Alias { trait_, name, args } => {
                let Some(&self_ty) = tys.list(args)?.first() else {
                    return Ok(false);
                };
                let subject = if let PNode::Param(p) = tys.node(self_ty)? {
                    ProjEqSubject::Param(p)
                } else {
                    ProjEqSubject::NonParam
                };
                if ctx.proj_eqs.contains(&(subject, trait_, name)) || ctx.proj_eqs.contains(&(ProjEqSubject::Any, trait_, name)) {
                    return Ok(false);
                }
                inner_trait = Some(trait_);
                t = self_ty;
            }
            PNode::Param(_) => return Ok(true),
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
            | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => {
                let Some(tr) = inner_trait else { return Ok(false) };
                if !type_has_param(tys, t, alloc)? {
                    return Ok(false);
                }
                for c in ctx.own_clauses {
                    let PClause::Trait { trait_: ct, args } = *c else { continue };
                    if ct != tr {
                        continue;
                    }
                    let Some(&c_self) = ctx.own_tys.list(args)?.first() else { continue };
                    if erased_exact_in_env(ctx.own_tys, c_self, tys, t, alloc)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
        }
    }
    Ok(false)
}

/// Whether `l` contains any rigid parameter alias outside projections that have a matching
/// projection equality in `ctx.proj_eqs` (bounded work list, no recursion).
fn has_rigid_param_alias(tys: PTys<'_>, l: List, ctx: RigidAliasCtx<'_, '_>, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = TypeStack::new(tys.list(l)?, alloc)?;
    while let Some(t) = stack.pop() {
        let node = tys.node(t)?;
        if let PNode::Alias { .. } = node {
            if is_rigid_param_alias(tys, t, ctx, alloc)? {
                return Ok(true);
            }
        } else {
            stack.children(tys, t, node)?;
        }
    }
    Ok(false)
}

/// The `(source, dyn_preds)` pair of a concrete-to-object unsizing coercion `from -> to` in
/// portable types (`&T -> &dyn Tr`, `Box<T> -> Box<dyn Tr>`, `Pin<Box<T>> -> Pin<Box<dyn Tr>>`,
/// struct-tail unsizing `Wrap<T> -> Wrap<dyn Tr>`), bounded by `MAX_PAIRS` (rule 18). Returns
/// `None` for slice unsizing (`&[T; N] -> &[T]`) or object-to-object upcasting (`dyn Sub -> dyn Sup`).
fn portable_unsize_dyn_pair(tys: PTys<'_>, from: PTy, to: PTy, alloc: Alloc<'_>) -> Result<Option<(PTy, List)>, CheckError> {
    const MAX_PAIRS: u32 = 256;
    let mut work = crate::scratch_vec::<(PTy, PTy)>(alloc);
    with alloc = alloc { work.try_push((from, to)) }.map_err(|r| table_alloc(r.why))?;
    let mut seen = 0u32;
    while let Some((x, y)) = work.pop() {
        seen += 1;
        if seen > MAX_PAIRS {
            return Err(CheckError::Limit(Limit::Solver));
        }
        match (tys.node(x)?, tys.node(y)?) {
            (PNode::Dynamic(_) | PNode::Infer | PNode::Error, _) => {}
            (_, PNode::Dynamic(preds)) => return Ok(Some((x, preds))),
            (PNode::Adt(kx, lx), PNode::Adt(ky, ly)) if kx == ky => {
                let (ax, ay) = (tys.list(lx)?, tys.list(ly)?);
                if ax.len() != ay.len() {
                    return Ok(None);
                }
                for (&a, &b) in ax.iter().zip(ay).rev() {
                    if a != b {
                        if work.len() >= idx(MAX_PAIRS) {
                            return Err(CheckError::Limit(Limit::Solver));
                        }
                        with alloc = alloc { work.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            (PNode::Ref(_, px) | PNode::OutRef(px) | PNode::Ptr(_, px), PNode::Ref(_, py) | PNode::OutRef(py) | PNode::Ptr(_, py)) => {
                with alloc = alloc { work.try_push((px, py)) }.map_err(|r| table_alloc(r.why))?;
            }
            (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => {}
        }
    }
    Ok(None)
}

/// Whether `a` (of `at`, a caller's where-clause) and `b` (of `bt`, a row of the same caller body)
/// may be the same type up to regions in the caller's generic environment. Unlike [`may_equal`]
/// (which treats `Param` as an unknown wildcard), both sides share the caller's parameter numbering,
/// so `Param(p)` and `ConstParam(p)` are rigid placeholders (matching only themselves or an alias
/// that is not rigid under `proj_eqs`), and a rigid parameter alias (`I::IntoIter` with no equating
/// projection clause) cannot match a concrete type constructor or another rigid parameter/alias.
fn may_equal_in_env(
    at: PTys<'_>,
    a: PTy,
    bt: PTys<'_>,
    b: PTy,
    rigid_ctx: Option<RigidAliasCtx<'_, '_>>,
    alloc: Alloc<'_>,
) -> Result<bool, CheckError> {
    let mut stack = crate::scratch_vec::<(PTy, PTy)>(alloc);
    let mut ka = crate::scratch_vec::<PTy>(alloc);
    let mut kb = crate::scratch_vec::<PTy>(alloc);
    with alloc = alloc { stack.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
    let mut steps = 0u32;
    while let Some((x, y)) = stack.pop() {
        steps += 1;
        if steps > MOST_NODES {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let (nx, ny) = (at.node(x)?, bt.node(y)?);
        match (nx, ny) {
            (PNode::Infer | PNode::Error, _) | (_, PNode::Infer | PNode::Error) => continue,
            (PNode::Param(p), PNode::Param(q)) => {
                if p != q {
                    return Ok(false);
                }
                continue;
            }
            (PNode::ConstParam(p), PNode::ConstParam(q)) => {
                if p != q {
                    return Ok(false);
                }
                continue;
            }
            (PNode::Alias { trait_: t1, name: n1, .. }, PNode::Alias { trait_: t2, name: n2, .. }) => {
                let Some(ctx) = rigid_ctx else { continue };
                if is_rigid_param_alias(at, x, ctx, alloc)? && is_rigid_param_alias(bt, y, ctx, alloc)? {
                    if t1 != t2 || n1 != n2 {
                        return Ok(false);
                    }
                } else {
                    continue;
                }
            }
            (PNode::Alias { .. }, _) => {
                if let Some(ctx) = rigid_ctx {
                    if is_rigid_param_alias(at, x, ctx, alloc)? {
                        return Ok(false);
                    }
                }
                continue;
            }
            (_, PNode::Alias { .. }) => {
                if let Some(ctx) = rigid_ctx {
                    if is_rigid_param_alias(bt, y, ctx, alloc)? {
                        return Ok(false);
                    }
                }
                continue;
            }
            (PNode::Opaque(k1, _), PNode::Opaque(k2, _)) => {
                if k1 != k2 {
                    return Ok(false);
                }
            }
            (PNode::Opaque(..), _) | (_, PNode::Opaque(..)) => return Ok(false),
            (PNode::Param(_) | PNode::ConstParam(_), _)
            | (_, PNode::Param(_) | PNode::ConstParam(_)) => return Ok(false),
            (PNode::Closure { owner: o1, ordinal: i1, .. }, PNode::Closure { owner: o2, ordinal: i2, .. }) => {
                if o1 != o2 || i1 != i2 {
                    return Ok(false);
                }
            }
            (PNode::Closure { .. }, _) | (_, PNode::Closure { .. }) => return Ok(false),
            (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Future(..) | PNode::Coroutine { .. } | PNode::ConstValue { .. }
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => match (head(nx), head(ny)) {
                (Some(hx), Some(hy)) if hx == hy => {}
                (Some(_), Some(_)) => return Ok(false),
                (None, _) | (_, None) => continue,
            },
        }
        ka.clear();
        kb.clear();
        let remaining = idx(MOST_NODES - steps).saturating_sub(stack.len());
        bounded_portable_children(at, nx, &mut ka, remaining, Limit::Solver, alloc)?;
        bounded_portable_children(bt, ny, &mut kb, remaining, Limit::Solver, alloc)?;
        if ka.len() != kb.len() {
            return Ok(false);
        }
        with alloc = alloc { stack.try_extend_from_iter(ka.iter().copied().zip(kb.iter().copied())) }.map_err(table_alloc)?;
    }
    Ok(true)
}

/// Whether `a` (of `at`, a caller's ground clause) and `b` (of `bt`, a ground row) may be the
/// same type up to regions (both tables erase them): `false` only where a node tells them
/// apart (another constructor, ADT, scalar, mutability, length, value or arity); a node whose
/// identity this does not compare (a closure, a coroutine or future, a trait object, an alias
/// or opaque type, a parameter, a hole, the error type) may equal anything, so the clause is
/// kept as a candidate. A bounded work list of pairs, no recursion (rule 18).
fn may_equal(at: PTys<'_>, a: PTy, bt: PTys<'_>, b: PTy, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = crate::scratch_vec::<(PTy, PTy)>(alloc);
    let mut ka = crate::scratch_vec::<PTy>(alloc);
    let mut kb = crate::scratch_vec::<PTy>(alloc);
    with alloc = alloc { stack.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
    let mut steps = 0u32;
    while let Some((x, y)) = stack.pop() {
        steps += 1;
        if steps > MOST_NODES {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let (nx, ny) = (at.node(x)?, bt.node(y)?);
        match (head(nx), head(ny)) {
            (Some(hx), Some(hy)) if hx == hy => {}
            (Some(_), Some(_)) => return Ok(false),
            (None, _) | (_, None) => continue,
        }
        ka.clear();
        kb.clear();
        let remaining = idx(MOST_NODES - steps).saturating_sub(stack.len());
        bounded_portable_children(at, nx, &mut ka, remaining, Limit::Solver, alloc)?;
        bounded_portable_children(bt, ny, &mut kb, remaining, Limit::Solver, alloc)?;
        if ka.len() != kb.len() {
            return Ok(false);
        }
        with alloc = alloc { stack.try_extend_from_iter(ka.iter().copied().zip(kb.iter().copied())) }.map_err(table_alloc)?;
    }
    Ok(true)
}

/// `node` with its children's ids (table-relative) cleared, for comparing nodes of two
/// tables; `None` for a node whose identity [`may_equal`] does not compare.
fn head(node: PNode) -> Option<PNode> {
    let p = PTy(0);
    let l = List::EMPTY;
    Some(match node {
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_) | PNode::Str | PNode::Never
        | PNode::Foreign(_) => node,
        PNode::Tuple(_) => PNode::Tuple(l),
        PNode::Record(s, _) => PNode::Record(s, l),
        PNode::Union(_) => PNode::Union(l),
        PNode::Ref(m, _) => PNode::Ref(m, p),
        PNode::OutRef(_) => PNode::OutRef(p),
        PNode::Ptr(m, _) => PNode::Ptr(m, p),
        PNode::Array(..) => PNode::Array(p, p),
        PNode::Slice(_) => PNode::Slice(p),
        PNode::Pat(..) => PNode::Pat(p, l),
        PNode::Adt(k, _) => PNode::Adt(k, l),
        PNode::FnDef(k, _) => PNode::FnDef(k, l),
        PNode::FnPtr(_, h) => PNode::FnPtr(l, h),
        PNode::ConstValue { bits, .. } => PNode::ConstValue { ty: p, bits },
        PNode::Closure { .. }
        | PNode::Future(..)
        | PNode::Coroutine { .. }
        | PNode::Param(_)
        | PNode::ConstParam(_)
        | PNode::Alias { .. }
        | PNode::Opaque(..)
        | PNode::Infer
        | PNode::Error
        | PNode::Dynamic(_)
        | PNode::ExTrait(..)
        | PNode::ExProj { .. }
        | PNode::ExAuto(_) => return None,
    })
}

#[derive(Clone, Copy)]
enum Params<'s> {
    /// The caller's own type and const parameters keep their indices.
    Preserve,
    /// Replace both kinds of parameters with arguments already in the destination.
    Substitute(&'s [PTy]),
}

/// Rebuild `root` across tables in post-order, bounded by `MOST_NODES` (rule 18).
fn copy_into(src: PTys<'_>, root: PTy, params: Params<'_>, out: &mut PortableTys<'_>, alloc: Alloc<'_>) -> Result<PTy, CheckError> {
    let order = |node: PTy, child: PTy| CheckError::Malformed(Malformed::TypeOrder { node: node.0, child: child.0 });
    let mut mapped: HashMap<PTy, PTy, Alloc<'_>> = HashMap::new_in(alloc);
    let mut stack = crate::scratch_vec::<(PTy, bool)>(alloc);
    let mut kids = crate::scratch_vec::<PTy>(alloc);
    let mut steps = 0u32;
    with alloc = alloc { stack.try_push((root, false)) }.map_err(|r| table_alloc(r.why))?;
    while let Some((at, expanded)) = stack.pop() {
        if mapped.contains_key(&at) {
            continue;
        }
        steps += 1;
        if steps > MOST_NODES {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let node = src.node(at)?;
        if let Params::Substitute(args) = params {
            if let PNode::Param(index) | PNode::ConstParam(index) = node {
                let site = ParamSite::PortableSubstitution { root, node: at };
                let arity = crate::table_index(args.len())?;
                let &arg = args.get(idx(index)).ok_or(CheckError::Malformed(Malformed::Param { index, args: arity, site }))?;
                mapped.insert(at, arg);
                continue;
            }
        }
        kids.clear();
        // A shared child can already be pending. Limit the pending work as well as
        // the number of distinct nodes expanded, before copying a wide argument list.
        let remaining = if expanded { idx(MOST_NODES) } else { idx(MOST_NODES).saturating_sub(stack.len()).saturating_sub(1) };
        bounded_portable_children(src, node, &mut kids, remaining, Limit::Solver, alloc)?;
        if !expanded && !kids.is_empty() {
            with alloc = alloc { stack.try_push((at, true)) }.map_err(|r| table_alloc(r.why))?;
            for &child in kids.iter().rev() {
                if child.0 >= at.0 {
                    return Err(order(at, child));
                }
                with alloc = alloc { stack.try_push((child, false)) }.map_err(|r| table_alloc(r.why))?;
            }
            continue;
        }
        for child in kids.iter_mut() {
            *child = *mapped.get(&*child).ok_or(order(at, *child))?;
        }
        let made = out.rebuild(node, &kids, src.record_defaults_tag(at))?;
        mapped.insert(at, made);
    }
    mapped.get(&root).copied().ok_or(order(root, root))
}

/// Exact structural equality of two erased portable types across two tables (including `Param`,
/// `ConstParam`, `Opaque`, `Alias`; never equating `Infer`/`Error`). Bounded by `MOST_NODES`.
fn exact_equal(at: PTys<'_>, a: PTy, bt: PTys<'_>, b: PTy, alloc: Alloc<'_>) -> Result<bool, CheckError> {
    let mut stack = crate::scratch_vec::<(PTy, PTy)>(alloc);
    let mut ka = crate::scratch_vec::<PTy>(alloc);
    let mut kb = crate::scratch_vec::<PTy>(alloc);
    with alloc = alloc { stack.try_push((a, b)) }.map_err(|r| table_alloc(r.why))?;
    let mut steps = 0u32;
    while let Some((x, y)) = stack.pop() {
        steps += 1;
        if steps > MOST_NODES {
            return Err(CheckError::Limit(Limit::Solver));
        }
        let (nx, ny) = (at.node(x)?, bt.node(y)?);
        let same_head = match (nx, ny) {
            (PNode::Infer | PNode::Error, _) | (_, PNode::Infer | PNode::Error) => false,
            (PNode::Param(p), PNode::Param(q)) => p == q,
            (PNode::ConstParam(p), PNode::ConstParam(q)) => p == q,
            (PNode::Opaque(p, _), PNode::Opaque(q, _)) => p == q,
            (PNode::Alias { trait_: t1, name: n1, .. }, PNode::Alias { trait_: t2, name: n2, .. }) => t1 == t2 && n1 == n2,
            (PNode::Dynamic(_), PNode::Dynamic(_)) => true,
            (PNode::ExTrait(t1, _), PNode::ExTrait(t2, _)) => t1 == t2,
            (PNode::ExProj { trait_: t1, name: n1, .. }, PNode::ExProj { trait_: t2, name: n2, .. }) => t1 == t2 && n1 == n2,
            (PNode::ExAuto(t1), PNode::ExAuto(t2)) => t1 == t2,
            (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str | PNode::Never
                | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => matches!((head(nx), head(ny)), (Some(hx), Some(hy)) if hx == hy),
        };
        if !same_head {
            return Ok(false);
        }
        ka.clear();
        kb.clear();
        let remaining = idx(MOST_NODES - steps).saturating_sub(stack.len());
        bounded_portable_children(at, nx, &mut ka, remaining, Limit::Solver, alloc)?;
        bounded_portable_children(bt, ny, &mut kb, remaining, Limit::Solver, alloc)?;
        if ka.len() != kb.len() {
            return Ok(false);
        }
        with alloc = alloc { stack.try_extend_from_iter(ka.iter().copied().zip(kb.iter().copied())) }.map_err(table_alloc)?;
    }
    Ok(true)
}

/// Scan `clauses` (in `src`, optionally substituting `Param(i)` from `subst`) for either a
/// projection equality matching `(at, an, aps)` (returning its instantiated RHS in `out`), or
/// trait bounds whose `Self` argument belongs to `chain` (enqueueing them onto `work`).
fn scan_proj_clauses<'a>(
    src: PTys<'_>,
    clauses: &[PClause],
    subst: Option<&[PTy]>,
    at: ItemKey,
    an: Name,
    aps: &[PTy],
    chain: &[Option<PTy>; 8],
    inert: Inert,
    out: &mut PortableTys<'a>,
    work: &mut blaze_own::cap::Vec<(ItemKey, List)>,
    visited: &mut HashMap<(ItemKey, List), (), Alloc<'a>>,
    scratch: &mut blaze_own::cap::Vec<PTy>,
    limit: usize,
    alloc: Alloc<'a>,
) -> Result<Option<PTy>, CheckError> {
    let sub_len = match subst {
        Some(s) => crate::table_index(s.len())?,
        None => 0,
    };
    for &clause in clauses {
        match clause {
            PClause::Projection { trait_: pt, name: pn, args: pargs, term } => {
                let plist = src.list(pargs)?;
                let Some(&p0) = plist.first() else { continue };
                if let Some(sub_args) = subst {
                    if !params_in_bounds(src, plist, sub_len, alloc)? {
                        continue;
                    }
                    let c0 = copy_into(src, p0, Params::Substitute(sub_args), out, alloc)?;
                    let want_proj = pt == at && pn == an && plist.len() == aps.len() && Some(&c0) == aps.first();
                    let want_work = !inert.has(pt) && work.len() < limit && chain.contains(&Some(c0));
                    if !want_proj && !want_work {
                        continue;
                    }
                    scratch.clear();
                    with alloc = alloc { scratch.try_push(c0) }.map_err(|r| table_alloc(r.why))?;
                    for &p in plist.iter().skip(1) {
                        with alloc = alloc { scratch.try_push(copy_into(src, p, Params::Substitute(sub_args), out, alloc)?) }.map_err(|r| table_alloc(r.why))?;
                    }
                    if want_proj && scratch.as_slice() == aps && params_in_bounds(src, &[term], sub_len, alloc)? {
                        return Ok(Some(copy_into(src, term, Params::Substitute(sub_args), out, alloc)?));
                    }
                    if want_work {
                        let list = out.intern_list(scratch)?;
                        if visited.insert((pt, list), ()).is_none() {
                            with alloc = alloc { work.try_push((pt, list)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                } else {
                    if pt == at && pn == an && plist.len() == aps.len() {
                        let mut all_eq = true;
                        for (&pa, &aa) in plist.iter().zip(aps.iter()) {
                            if !exact_equal(src, pa, out.view(), aa, alloc)? {
                                all_eq = false;
                                break;
                            }
                        }
                        if all_eq {
                            return Ok(Some(copy_into(src, term, Params::Preserve, out, alloc)?));
                        }
                    }
                    if !inert.has(pt) && work.len() < limit {
                        let mut in_chain = false;
                        for &ch in chain.iter().flatten() {
                            if exact_equal(src, p0, out.view(), ch, alloc)? {
                                in_chain = true;
                                break;
                            }
                        }
                        if in_chain {
                            scratch.clear();
                            for &p in plist {
                                with alloc = alloc { scratch.try_push(copy_into(src, p, Params::Preserve, out, alloc)?) }.map_err(|r| table_alloc(r.why))?;
                            }
                            let list = out.intern_list(scratch)?;
                            if visited.insert((pt, list), ()).is_none() {
                                with alloc = alloc { work.try_push((pt, list)) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                    }
                }
            }
            PClause::Trait { trait_: ct, args: cargs } => {
                if inert.has(ct) || work.len() >= limit {
                    continue;
                }
                let clist = src.list(cargs)?;
                let Some(&c0_raw) = clist.first() else { continue };
                if let Some(sub_args) = subst {
                    if !params_in_bounds(src, clist, sub_len, alloc)? {
                        continue;
                    }
                    let c0 = copy_into(src, c0_raw, Params::Substitute(sub_args), out, alloc)?;
                    if !chain.contains(&Some(c0)) {
                        continue;
                    }
                    scratch.clear();
                    with alloc = alloc { scratch.try_push(c0) }.map_err(|r| table_alloc(r.why))?;
                    for &p in clist.iter().skip(1) {
                        with alloc = alloc { scratch.try_push(copy_into(src, p, Params::Substitute(sub_args), out, alloc)?) }.map_err(|r| table_alloc(r.why))?;
                    }
                    let list = out.intern_list(scratch)?;
                    if visited.insert((ct, list), ()).is_none() {
                        with alloc = alloc { work.try_push((ct, list)) }.map_err(|r| table_alloc(r.why))?;
                    }
                } else {
                    let mut in_chain = false;
                    for &ch in chain.iter().flatten() {
                        if exact_equal(src, c0_raw, out.view(), ch, alloc)? {
                            in_chain = true;
                            break;
                        }
                    }
                    if in_chain {
                        scratch.clear();
                        for &p in clist {
                            with alloc = alloc { scratch.try_push(copy_into(src, p, Params::Preserve, out, alloc)?) }.map_err(|r| table_alloc(r.why))?;
                        }
                        let list = out.intern_list(scratch)?;
                        if visited.insert((ct, list), ()).is_none() {
                            with alloc = alloc { work.try_push((ct, list)) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
            }
            PClause::Const { .. } | PClause::TypeOutlives { .. } | PClause::RegionOutlives { .. }
            | PClause::ForFields { .. } | PClause::RowLacks { .. } => {}
        }
    }
    Ok(None)
}

#[cfg(test)]
#[test]
fn portable_array_preserves_or_substitutes_both_parameter_kinds() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut src = PortableTys::new_in(alloc);
    let elem = src.intern(PNode::Param(0)).expect("element");
    let len = src.intern(PNode::ConstParam(1)).expect("length");
    let root = src.intern(PNode::Array(elem, len)).expect("array");
    let mut out = PortableTys::new_in(alloc);
    let boolean = out.intern(PNode::Bool).expect("bool");
    let size = out.intern(PNode::ConstParam(3)).expect("caller length");
    let copied = copy_into(src.view(), root, Params::Preserve, &mut out, alloc).expect("copy");
    let PNode::Array(e, n) = out.view().node(copied).expect("copied array") else { panic!("expected array") };
    assert_eq!(out.view().node(e), Ok(PNode::Param(0)));
    assert_eq!(out.view().node(n), Ok(PNode::ConstParam(1)));
    let applied = copy_into(src.view(), root, Params::Substitute(&[boolean, size]), &mut out, alloc).expect("substitution");
    assert_eq!(out.view().node(applied), Ok(PNode::Array(boolean, size)));
    assert_eq!(
        copy_into(src.view(), root, Params::Substitute(&[boolean]), &mut out, alloc),
        Err(CheckError::Malformed(Malformed::Param { index: 1, args: 1, site: ParamSite::PortableSubstitution { root, node: len } })),
    );
}
