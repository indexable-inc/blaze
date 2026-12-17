//! Structural rules (solve.md, "Candidates and how they merge", helper 1): the builtin auto-trait
//! impl (`consider_auto_trait_candidate` of the reference's solve/trait_goals.rs, with
//! `disqualify_auto_trait_candidate_due_to_possible_impl` and
//! `instantiate_constituent_tys_for_auto_trait` of solve/assembly/structural_traits.rs), and
//! well-formedness (`compute_well_formed_goal` of solve/eval_ctxt/mod.rs).
//!
//! Well-formedness: the reference asks `well_formed_goals`, which the trait-selection crate
//! answers with `rustc_trait_selection::traits::wf::unnormalized_obligations`; that module is not
//! vendored, so its obligations are ported from memory of the pinned nightly's wf.rs and each
//! is named where it is made. wf.rs walks the whole term; here one level is taken and every
//! non-leaf child gets its own `WellFormed` goal, which proves the same set of obligations
//! with the engine's explicit stack in place of the walk (no recursion on a term's depth).
//!
//! Not ported: coroutines (`try_stall_coroutine`, the coroutine and coroutine-witness arms of
//! the constituent types, `Unpin` for coroutines), unsafe binders (no
//! `TyKind`), the unsafe-fields check of unsafe auto traits (`has_unsafe_fields`: `AdtDef` does
//! not carry it), `experimental_default_bounds` (`is_default_trait`), and in well-formedness:
//! the where-clauses of fn items (`FnSigDef` does not carry them), of a closure's parent, and of
//! inherent, free and opaque aliases (their arguments are still checked), and `ConstArgHasType`
//! for const parameters (their types are not known here).
//!
//! The where-clauses of an associated type's own item (a generic associated type's `type
//! Out<T: Clone>` and `where` clauses, decision D89 (b)) ARE proved: they arrive in the
//! trait's `item_bounds` range of that associated type, after its item bounds, and are told
//! from them by one rule the front end applies too (blaze-ladder front2/preds.rs
//! `assoc_own_clauses`, which refuses an own clause that would break it): an item bound's
//! self type is the alias itself or a projection whose self chain reaches it; an own
//! clause's is not ([`is_item_bound`]).

use blaze_own::{Alloc, DropWith, cap};
use crate::guarded::guard;

use crate::assembly::{BuiltinSource, Cand, Cx, Rule as CandRule, Step};
use crate::builtin::{
    adt_fields, assoc_bounds, cand, certain, malformed, require_lang, seeded, trait_pred, usize_ty,
};
use crate::why_no::Reach;
use crate::error::{ParamHead, Stop};
use crate::facts::{AdtFlags, Facts, ImplFlags, TraitDef};
use crate::term::{
    AliasKind, Certainty, Def, Flags, GoalSource, Lang, Polarity, Pred, Shape, Ty, TyKind, TypingMode, UintTy, Var, VarKind,
    Mutbl, is_region,
};
use crate::trait_goals::TraitGoal;
use crate::tys::Tys;

/// The rules of this module's candidates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// `consider_auto_trait_candidate`: `a` is the self type, `d` its constituents' trait.
    Auto,
    /// `compute_well_formed_goal`: `a` is the term.
    WellFormed,
}

/// Pointer rules where decomposing to the same trait on the pointee is wrong.
/// Summaries leave these goals intact, including when core has explicit impls.
pub(crate) enum PointerRule {
    Excluded,
    PointeeSync,
    Unconditional,
}

pub(crate) fn pointer_rule(k: TyKind, lang: Option<Lang>) -> Option<PointerRule> {
    if matches!(k, TyKind::RawPtr(..)) && matches!(lang, Some(Lang::Send | Lang::Sync)) {
        Some(PointerRule::Excluded)
    } else if matches!(k, TyKind::Ref(_, _, Mutbl::Not)) && lang == Some(Lang::Send) {
        Some(PointerRule::PointeeSync)
    } else if matches!(k, TyKind::RawPtr(..) | TyKind::Ref(..) | TyKind::OutRef(..)) && lang == Some(Lang::Unpin) {
        Some(PointerRule::Unconditional)
    } else {
        None
    }
}

/// `consider_auto_trait_candidate` (trait_goals.rs): for a positive goal of an auto trait, one
/// `Misc` candidate whose step takes the constituent types, unless the self type has no
/// structural impl (`disqualify_auto_trait_candidate_due_to_possible_impl`) or is an opaque
/// type whose own bounds name the trait (the alias-bound candidate answers it).
pub fn assemble_auto<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    def: TraitDef<'_>,
    out: &mut cap::Vec<Cand>,
) -> Result<(), Stop> {
    if g.polarity != Polarity::Positive {
        return Ok(());
    }
    // The structural rule has exactly one argument, Self. Never erase extra constraints.
    if g.args.len != 1 {
        return Err(malformed());
    }
    let self_ty = cx.resolve(g.self_ty);
    let k = cx.tys.kind(self_ty);
    // "Coroutines can only be `Unpin` if they are movable": an async block's coroutine is
    // immovable (it may borrow its own locals across an `.await`), so never `Unpin`.
    if matches!(k, TyKind::Coroutine(..)) && def.lang == Some(Lang::Unpin) {
        return Ok(());
    }
    let row = || seeded(cand(BuiltinSource::Misc, CandRule::Structural(Rule::Auto)), self_ty, Ty::NONE, g.trait_);
    // `disqualify_auto_trait_candidate_due_to_possible_impl`.
    match k {
        // "Stall int and float vars until they are resolved to a concrete numerical type."
        TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. }) => {
            cx.push_candidate(out, certain(Certainty::Ambiguous))?;
            return Ok(());
        }
        // The reference never reaches here with a type variable (its assembly answers a
        // variable self type with `forced_ambiguity` first); the same answer here.
        TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Const, .. }) => {
            cx.push_candidate(out, certain(Certainty::Ambiguous))?;
            return Ok(());
        }
        // "These types cannot be structurally decomposed into constituent types, and therefore
        // have no built-in auto impl."
        TyKind::Dynamic(..) | TyKind::Param(_) | TyKind::Foreign(_) | TyKind::Placeholder(..) => return Ok(()),
        TyKind::Alias(_, AliasKind::Opaque, d, _) => {
            // "We leak the implemented auto traits of opaques outside of their defining scope",
            // unless the opaque's own bounds name the trait.
            let op = cx.opaque(d)?;
            for p in op.bounds {
                if matches!(*p, Pred::Trait { trait_, .. } if trait_ == g.trait_) {
                    return Ok(());
                }
            }
            cx.push_candidate(out, row())?;
            return Ok(());
        }
        // A rigid projection, inherent or free alias: nothing to look into.
        TyKind::Alias(..) => return Ok(()),
        TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::Infer(Var { kind: VarKind::Region, .. })
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => return Err(malformed()),
        TyKind::Uint(_) | TyKind::Int(_) | TyKind::Bool | TyKind::Float(_) | TyKind::Never
        | TyKind::Char | TyKind::Str | TyKind::Error | TyKind::Tuple(_) | TyKind::Record(..)
        | TyKind::Union(_) | TyKind::Ref(..) | TyKind::OutRef(..) | TyKind::RawPtr(..)
        | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Pat(..) | TyKind::Adt(..)
        | TyKind::FnDef(..) | TyKind::FnPtr(..) | TyKind::Closure(..) | TyKind::Coroutine(..) => {}
    }
    // "For rigid types, any possible implementation that could apply to the type (even if
    // after unification and processing nested goals it does not hold) will disqualify the
    // built-in auto impl" (`for_each_relevant_impl`: the impls of the self type's simplified
    // type, and the blanket ones).
    let Some(shape) = crate::object_shape::shape_with_principal(k, |l| if l.len > 0 { Some(cx.tys.kind(cx.tys.list_get(l, 0))) } else { None }) else {
        return Err(malformed());
    };
    // `simplify_type` takes a pattern type as its base (fast_reject.rs: "ty::Pat(ty, ..) =>
    // simplify_type(cx, ty, treat_params)"): core's `impl<T> Unpin for pattern_type!(*const T
    // is !null)` (core/src/pat.rs) is relevant to a `*const _` pattern type only, never to
    // `usize is 0..=isize::MAX` (alloc's `Cap`), whose structural candidate stays.
    let goal_base = if let TyKind::Pat(b, _) = k {
        crate::object_shape::shape_of_ty(&*cx.tys, b)
    } else {
        None
    };
    if possible_impl(cx, g.trait_, shape, goal_base)? {
        return Ok(());
    }
    // A minimal Facts world can lack core's pointer impls. Only after excluding
    // explicit impls can the language rules below supply their obligations.
    if let TyKind::Adt(d, _) = k {
        if def.lang == Some(Lang::Unpin) && cx.adt(d)?.flags.has(AdtFlags::IMMOVABLE) {
            return Ok(());
        }
    }
    match pointer_rule(k, def.lang) {
        Some(PointerRule::Excluded) => {}
        Some(PointerRule::Unconditional) => cx.push_candidate(out, certain(Certainty::Yes))?,
        Some(PointerRule::PointeeSync) => {
            // Moving a shared borrow across threads exposes the pointee concurrently.
            let Some(sync) = cx.lang(Lang::Sync)? else {
                cx.push_candidate(out, certain(Certainty::Ambiguous))?;
                return Ok(());
            };
            cx.push_candidate(out, Cand { d: sync, ..row() })?;
        }
        None => cx.push_candidate(out, row())?,
    }
    Ok(())
}

/// Whether an impl of `trait_` filed under `shape` or as a blanket impl may apply to a type of
/// that shape (`for_each_relevant_impl`), which disqualifies the structural auto-trait
/// candidate. `goal_base`: a pattern type's base shape. The one test of it: assembly's, and
/// the auto-trait summaries' (auto_summary.rs), which take a structural step only where this
/// says the structural candidate is the type's.
pub(crate) fn possible_impl<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, trait_: Def, shape: Shape, goal_base: Option<Shape>) -> Result<bool, Stop> {
    let set = cx.impls(trait_, shape)?;
    for &i in set.impls {
        let h = cx.impl_header(i)?.for_trait(trait_)?;
        // A scoped impl cannot compete with the ambient structural candidate.
        if h.flags.has(ImplFlags::SCOPED) {
            continue;
        }
        if h.args.len != 1 {
            return Err(malformed());
        }
        let Some(&s) = h.portable.lists.get(crate::index(h.args.start)) else { return Err(malformed()) };
        let Some(&sk) = h.portable.nodes.get(crate::index(s.0)) else { return Err(malformed()) };
        // The header's self type in its portable nodes: an object's principal is the node of
        // its list's first entry.
        let first = |l: crate::term::List| if l.len > 0 { h.portable.lists.get(crate::index(l.start)).and_then(|p| h.portable.nodes.get(crate::index(p.0))).copied() } else { None };
        match crate::object_shape::shape_with_principal(sk, first) {
            Some(Shape::Blanket) => return Ok(true),
            Some(Shape::Pat) if shape == Shape::Pat => {
                // Both pattern types: relevant when the bases simplify alike (a parameter
                // base, or one not read, is relevant to every base: it may be any).
                let Some(goal_base) = goal_base else { return Ok(true) };
                let TyKind::Pat(hb, _) = sk else { return Err(malformed()) };
                let Some(&hbk) = h.portable.nodes.get(crate::index(hb.0)) else { return Err(malformed()) };
                let first = |l: crate::term::List| if l.len > 0 { h.portable.lists.get(crate::index(l.start)).and_then(|p| h.portable.nodes.get(crate::index(p.0))).copied() } else { None };
                match crate::object_shape::shape_with_principal(hbk, first) {
                    Some(Shape::Blanket) | None => return Ok(true),
                    Some(x) => {
                        if x == goal_base || goal_base == Shape::Blanket {
                            return Ok(true);
                        }
                    }
                }
            }
            Some(x) => {
                if x == shape {
                    return Ok(true);
                }
            }
            None => return Err(malformed()),
        }
    }
    Ok(false)
}

/// `compute_well_formed_goal` (eval_ctxt/mod.rs): one candidate whose step adds the term's
/// well-formedness obligations as `Misc` goals.
pub fn assemble_wf<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, t: Ty, out: &mut cap::Vec<Cand>) -> Result<(), Stop> {
    let c = cand(BuiltinSource::Misc, CandRule::Structural(Rule::WellFormed));
    cx.push_candidate(out, Cand { a: t, ..c })?;
    Ok(())
}

/// Runs `rule`'s stage `stage` for `cand` in its probe. Every rule here has one stage.
pub fn step<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    if stage != 0 {
        return Err(malformed());
    }
    match rule {
        Rule::Auto => step_auto(cx, cand),
        Rule::WellFormed => step_wf(cx, cand),
    }
}

#[blaze::linear]
pub(crate) struct Buffers {
    tys: cap::Vec<Ty>,
    reach: cap::Vec<Reach>,
    params: cap::Vec<u32>,
    opaque: cap::Vec<u32>,
    preds: cap::Vec<Pred>,
    kids: cap::Vec<Ty>,
}

impl Buffers {
    pub(crate) fn new() -> Self {
        Self {
            tys: cap::Vec::new(),
            reach: cap::Vec::new(),
            params: cap::Vec::new(),
            opaque: cap::Vec::new(),
            preds: cap::Vec::new(),
            kids: cap::Vec::new(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Buffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { tys, reach, params, opaque, preds, kids } = self;
        tys.drop_with(alloc);
        reach.drop_with(alloc);
        params.drop_with(alloc);
        opaque.drop_with(alloc);
        preds.drop_with(alloc);
        kids.drop_with(alloc);
    }
}

/// `instantiate_constituent_tys_for_auto_trait` (structural_traits.rs), then
/// `probe_and_evaluate_goal_for_constituent_tys`: `ty: Auto` for each constituent, as
/// `ImplWhereBound` goals. A cycle through them is coinductive (auto traits are), which the
/// search graph answers.
fn step_auto<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let mut buffers = core::mem::replace(&mut cx.scratch.structural, guard(Buffers::new(), cx.alloc));
    let res = with alloc = buffers.1 { step_auto_in(cx, cand, &mut buffers.0) };
    cx.scratch.structural = buffers;
    res
}

fn step_auto_in<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    cand: &Cand,
    buffers: &mut Buffers,
) -> Result<Step, Stop> using alloc: Alloc<'_> {
    let Buffers { tys, reach, params, opaque, .. } = buffers;
    tys.clear();
    reach.clear();
    params.clear();
    opaque.clear();
    match cx.kind(cand.a) {
        TyKind::Uint(_)
        | TyKind::Int(_)
        | TyKind::Bool
        | TyKind::Float(_)
        | TyKind::FnDef(..)
        | TyKind::FnPtr(..)
        | TyKind::Error
        | TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float, .. })
        | TyKind::Never
        | TyKind::Char => {}
        // `str` is `[u8]`.
        TyKind::Str => {
            let u8_ = cx.mk(TyKind::Uint(UintTy::U8))?;
            tys.push(cx.mk(TyKind::Slice(u8_))?);
            reach.push(Reach::Pointee);
        }
        // A pattern type holds its base's bits (typeck.md "Pattern types").
        TyKind::RawPtr(e, _) | TyKind::Ref(_, e, _) | TyKind::OutRef(_, e) | TyKind::Array(e, _) | TyKind::Slice(e) | TyKind::Pat(e, _) => {
            tys.push(e);
            reach.push(Reach::Pointee);
        }
        TyKind::Tuple(l) | TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                tys.push(cx.arg(l, i));
                reach.push(Reach::Element(i));
            }
        }
        // The closure's tupled upvars.
        TyKind::Closure(def, args) => {
            tys.push(crate::builtin::closure_upvars(cx, def, args)?);
            reach.push(Reach::Captures);
        }
        // An async block's future: its interior, the tuple of its captures and the values it
        // holds across an `.await` (rustc's upvars and witness in one).
        TyKind::Coroutine(_, args) => {
            if args.len < 2 {
                return Err(malformed());
            }
            tys.push(cx.arg(args, 1));
            reach.push(Reach::Interior);
        }
        TyKind::Adt(d, args) => {
            let adt = cx.adt(d)?;
            if adt.flags.has(AdtFlags::PHANTOM_DATA) {
                if args.len != 1 {
                    return Err(malformed());
                }
                // PhantomData models ownership of T for auto traits, including Unpin.
                tys.push(cx.arg(args, 0));
                reach.push(Reach::Phantom);
            } else if let Some(row) = adt_summary(cx, d, cand.d)? {
                // The fields by the ADT's summary (auto_summary.rs): its parameters' goals,
                // and the goals of the fields it does not see through.
                {
                    let s = cx.scratch.auto.get(row).ok_or_else(malformed)?;
                    params.extend_from_slice(s.params);
                    opaque.extend_from_slice(s.opaque);
                }
                // Summary parameters are type/const ordinals, not physical argument slots.
                let start = crate::fold::region_prefix(args.len, |i| Some(cx.kind(cx.arg(args, i))))?;
                for &i in params.iter() {
                    let i = start.checked_add(i).ok_or_else(malformed)?;
                    if i >= args.len {
                        return Err(malformed());
                    }
                    tys.push(cx.arg(args, i));
                    reach.push(Reach::AdtArg(i));
                }
                cx.scratch.stats.adt_fields += crate::len64(opaque.len());
                for &j in opaque.iter() {
                    let Some(&f) = adt.fields.get(crate::index(j)) else { return Err(malformed()) };
                    tys.push(cx.import_head(ParamHead::Field { adt: d, field: j }, adt.portable, f, args)?);
                    reach.push(Reach::Field(j));
                }
            } else {
                // Every field, in the ADT's order (`adt_fields`).
                let lo = tys.len();
                adt_fields(cx, d, args, tys)?;
                let added = tys.len().checked_sub(lo).ok_or_else(malformed)?;
                for j in 0..crate::error::row(added)? {
                    reach.push(Reach::Field(j));
                }
            }
        }
        // `type_of(opaque).instantiate(args)`: the hidden type. Outside the defining scope the
        // world does not give it yet (`OpaqueDef::hidden` is `None`): ambiguous until it does.
        TyKind::Alias(_, AliasKind::Opaque, d, args) => {
            let op = cx.opaque_hidden(d)?;
            let Some(h) = op.hidden else { return Ok(Step::Done(Certainty::Ambiguous)) };
            tys.push(cx.import(op.portable, h, args)?);
            reach.push(Reach::Hidden);
        }
        // Disqualified in assembly ("panic!(unexpected type)").
        TyKind::Alias(_, AliasKind::Const | AliasKind::Free | AliasKind::Inherent | AliasKind::Projection, ..)
        | TyKind::Dynamic(..) | TyKind::Param(_) | TyKind::Foreign(_) | TyKind::Placeholder(..)
        | TyKind::Bound(..) | TyKind::Canonical(_)
        | TyKind::Infer(Var { kind: VarKind::Region | VarKind::Ty | VarKind::Const, .. })
        | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased | TyKind::ReBound(..)
        | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExAuto(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => return Err(malformed()),
    }
    // One reach per type by construction above; a mismatch is the rule's own bug.
    if reach.len() != tys.len() {
        return Err(malformed());
    }
    // `add_constituent_goals`, each goal with what it is of the self type.
    for (&t, &r) in tys.iter().zip(reach.iter()) {
        let p = trait_pred(cx, cand.d, &[t])?;
        cx.add_from(GoalSource::ImplWhereBound, p, r)?;
    }
    Ok(Step::Done(Certainty::Yes))
}

/// The summary of `d: trait_` (auto_summary.rs) where it gives the rule's answer: in analysis
/// (coherence adds the unknowable candidate to the goals it skips) and with no where-clause of
/// the trait in the environment (a param-env candidate would compete there), as the ground
/// fast path's condition (eval.rs `marker_of`).
fn adt_summary<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, d: Def, trait_: Def) -> Result<Option<u32>, Stop> {
    if cx.mode != TypingMode::Analysis || cx.scratch.off.summaries {
        return Ok(None);
    }
    if cx.env.iter().any(|c| matches!(c.pred, Pred::Trait { trait_: t, .. } if t == trait_)) {
        return Ok(None);
    }
    crate::auto_summary::summary(cx, d, trait_)
}

/// A term whose well-formedness holds with no obligation and no child to check (wf.rs: "Bool |
/// Char | Int | Uint | Float | Error | Str | Never | Param | Bound | Placeholder | Foreign =>
/// {}", and evaluated or parameter consts).
fn is_wf_leaf(k: TyKind) -> bool {
    matches!(
        k,
        TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Error
            | TyKind::Str
            | TyKind::Never
            | TyKind::Param(_)
            | TyKind::Placeholder(..)
            | TyKind::Foreign(_)
            | TyKind::ConstValue(..)
            | TyKind::ConstParam(_)
            | TyKind::Infer(Var { kind: VarKind::Int | VarKind::Float | VarKind::Region, .. })
    ) || is_region(k)
}

/// `compute_well_formed_goal` (eval_ctxt/mod.rs) over `wf::unnormalized_obligations` (ported
/// from memory, see the module doc): ambiguous for an unresolved variable ("we are not able to
/// make any progress at all"), else the obligations of the term's own level and `WellFormed`
/// of each non-leaf child, all `Misc`.
fn step_wf<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &Cand) -> Result<Step, Stop> {
    let t = cx.resolve(cand.a);
    let k = cx.tys.kind(t);
    // `term.is_non_region_infer()`: no progress.
    if matches!(k, TyKind::Infer(Var { kind: VarKind::Ty | VarKind::Int | VarKind::Float | VarKind::Const, .. })) {
        return Ok(Step::Done(Certainty::Ambiguous));
    }
    let mut buffers = core::mem::replace(&mut cx.scratch.structural, guard(Buffers::new(), cx.alloc));
    let res = with alloc = buffers.1 { step_wf_in(cx, t, k, &mut buffers.0) };
    cx.scratch.structural = buffers;
    res
}

fn step_wf_in<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    t: Ty,
    k: TyKind,
    buffers: &mut Buffers,
) -> Result<Step, Stop> using alloc: Alloc<'_> {
    let Buffers { preds, kids, .. } = buffers;
    preds.clear();
    kids.clear();
    let mut signature_width = 0;
    match k {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_)
        | TyKind::Str | TyKind::Never | TyKind::Foreign(_) | TyKind::Param(_) | TyKind::Placeholder(..)
        | TyKind::Infer(_) | TyKind::Error | TyKind::ReStatic | TyKind::ReParam(_) | TyKind::ReErased
        | TyKind::ReBound(..) | TyKind::RePlaceholder(..) | TyKind::ConstValue(..) | TyKind::ConstParam(_)
        | TyKind::ExAuto(_) => {}
        TyKind::Pat(base, ranges) => {
            // LenRefinedIdx uses symbolic u32 endpoints even when the base is usize.
            kids.push(base);
            kids.extend_from_slice(cx.list_small(ranges)?.as_slice());
        }
        // wf.rs: "ty::Slice(subty) => self.require_sized(subty, SliceOrArrayElem)".
        TyKind::Slice(e) => {
            let sized = require_lang(cx, Lang::Sized)?;
            preds.push(trait_pred(cx, sized, &[e])?);
            kids.push(e);
        }
        // wf.rs: "ty::Array(subty, len) => { self.require_sized(subty, ..); ..
        // ClauseKind::ConstArgHasType(len, usize) }".
        TyKind::Array(e, len) => {
            let sized = require_lang(cx, Lang::Sized)?;
            preds.push(trait_pred(cx, sized, &[e])?);
            let usize_ = usize_ty(cx)?;
            preds.push(Pred::ConstArgHasType { ct: len, ty: usize_ });
            kids.push(e);
            kids.push(len);
        }
        // wf.rs: "ty::Tuple(tys) => if let Some((_last, rest)) = tys.split_last() { for elem
        // in rest { self.require_sized(elem, TupleElem) } }".
        TyKind::Tuple(l) => {
            for i in 0..l.len {
                let e = cx.arg(l, i);
                if i + 1 < l.len {
                    let sized = require_lang(cx, Lang::Sized)?;
                    preds.push(trait_pred(cx, sized, &[e])?);
                }
                kids.push(e);
            }
        }
        TyKind::Record(_, _, l) | TyKind::Union(l) => {
            for i in 0..l.len {
                let e = cx.arg(l, i);
                let sized = require_lang(cx, Lang::Sized)?;
                preds.push(trait_pred(cx, sized, &[e])?);
                kids.push(e);
            }
        }
        // wf.rs: "ty::Ref(r, rty, _) => .. ClauseKind::TypeOutlives(OutlivesPredicate(rty, r))".
        TyKind::Ref(r, e, _) | TyKind::OutRef(r, e) => {
            if !cx.tys.flags(e).has(Flags::HAS_BOUND) {
                preds.push(Pred::TypeOutlives { ty: e, region: r });
            }
            kids.push(e);
        }
        TyKind::RawPtr(e, _) => kids.push(e),
        // wf.rs: "ty::Adt(def, args) => { let obligations = self.nominal_obligations(def.did(),
        // args); .. }": the ADT's where-clauses (with the implicit `Sized` of its parameters).
        TyKind::Adt(d, args) => {
            let adt = cx.adt(d)?;
            for &p in adt.where_clauses {
                preds.push(cx.import_pred(adt.portable, p, args)?);
            }
            kids.extend_from_slice(cx.list_small(args)?.as_slice());
        }
        // wf.rs: "ty::FnDef(did, args) => { .. nominal_obligations(did, args) .. }": the fn's
        // where-clauses are not in `FnSigDef` (module doc); its arguments are checked.
        TyKind::FnDef(_, args) => kids.extend_from_slice(cx.list_small(args)?.as_slice()),
        // wf.rs: "ty::FnPtr(..) => {}", then its inputs and output are visited.
        TyKind::FnPtr(l, _) => {
            signature_width = crate::builtin::signature_width(cx, t, l)?;
            kids.extend_from_slice(cx.list_small(l)?.as_slice());
        }
        // wf.rs: "ty::Closure(did, args) => { .. Only check the upvar types for WF, not the
        // rest of the types (#93611) .. }".
        TyKind::Closure(_, args) => {
            if args.len < 3 {
                return Err(malformed());
            }
            kids.push(cx.arg(args, args.len - 1));
        }
        // wf.rs: "ty::Coroutine(did, args) => { .. Only check the upvar types for WF .. }": the
        // interior here.
        TyKind::Coroutine(_, args) => {
            if args.len < 2 {
                return Err(malformed());
            }
            kids.push(cx.arg(args, 1));
        }
        // wf.rs: "ty::Dynamic(data, r) => { .. if let Some(principal) = data.principal_def_id()
        // { ClauseKind::DynCompatible(principal) } .. }", then the predicates' terms.
        TyKind::Dynamic(l, _) => {
            for i in 0..l.len {
                let existential = cx.tys.kind(cx.arg(l, i));
                if let TyKind::ExTrait(d, a) = existential {
                    preds.push(Pred::DynCompatible(d));
                    kids.extend_from_slice(cx.list_small(a)?.as_slice());
                } else if let TyKind::ExProj(_, a, term) = existential {
                    kids.extend_from_slice(cx.list_small(a)?.as_slice());
                    kids.push(term);
                } else if !matches!(existential, TyKind::ExAuto(_)) {
                    return Err(malformed());
                }
            }
        }
        // wf.rs `add_wf_preds_for_alias_term` / `nominal_obligations` of the projection: the
        // trait ref `args[0]: Trait<args[1..parent]>` (the trait's `Self: Trait` predicate) and
        // the trait's where-clauses, then the item's own where-clauses ("predicates of the
        // alias's own item", D89 (b)): each own clause of the associated type with the
        // projection's whole list substituted (the trait's arguments, then the item's own).
        TyKind::Alias(_, AliasKind::Projection, d, args) => {
            let (tr, parent, assoc) = crate::alias::checked_projection(cx, d, AliasKind::Projection, args)?;
            let all = cx.list_small(args)?;
            let trait_args = cx.mk_list(all.as_slice().get(..crate::index(parent)).ok_or_else(malformed)?)?;
            preds.push(Pred::Trait { trait_: tr, args: trait_args, polarity: Polarity::Positive });
            let td = cx.trait_def(tr)?;
            let at = crate::alias::checked_member(tr, d, assoc, td)?;
            for &p in td.where_clauses {
                preds.push(cx.import_pred(td.portable, p, trait_args)?);
            }
            for &p in assoc_bounds(td.item_bounds, at)? {
                let p = cx.import_pred(td.portable, p, args)?;
                if !is_item_bound(cx, p, t)? {
                    preds.push(p);
                }
            }
            kids.extend_from_slice(all.as_slice());
        }
        // wf.rs: an unevaluated const is `ConstEvaluatable`, then its arguments.
        TyKind::Alias(_, AliasKind::Const, _, args) => {
            preds.push(Pred::ConstEvaluatable(t));
            kids.extend_from_slice(cx.list_small(args)?.as_slice());
        }
        // Inherent, free and opaque aliases: their arguments (module doc).
        TyKind::Alias(_, AliasKind::Inherent | AliasKind::Free | AliasKind::Opaque, _, args) => {
            kids.extend_from_slice(cx.list_small(args)?.as_slice());
        }
        TyKind::Bound(..) | TyKind::Canonical(_) | TyKind::ExTrait(..) | TyKind::ExProj(..) => return Err(malformed()),
    }
    for &p in preds.iter() {
        cx.add(GoalSource::Misc, p)?;
    }
    for &c in kids.iter() {
        let ck = cx.kind(c);
        if !is_wf_leaf(ck) {
            // Signature children and existential predicate operands have just
            // crossed one binder. Open it in the nested goal's fresh universe.
            // The object's own lifetime is outside those binders and is not
            // among the children queued above.
            let bound = if matches!(k, TyKind::Dynamic(..)) {
                crate::fold::bound_width(cx.tys, cx.scratch, c)?
            } else {
                signature_width
            };
            cx.add_bound(GoalSource::Misc, Pred::WellFormed(c), bound)?;
        }
    }
    Ok(Step::Done(Certainty::Yes))
}

#[cfg(test)]
#[test]
fn wf_opens_signature_and_existential_binders() -> Result<(), Stop> {
    use crate::assembly::Goal;
    use crate::eval::{Answer, Solver};
    use crate::term::{FnPtrHeader, List};
    use crate::testing::{tys::TestTys, world::World};
    use crate::tys::FnBinder;

    let alloc = blaze_own::testing::heap().alloc();
    let mut solver = Solver::new_in(alloc);
    let mut tys = TestTys::new();
    let Ok(world) = World::build(&[]) else { panic!("invalid empty world") };
    let mut reads = blaze_own::Vec::new_in(alloc);
    let env = solver.env(&mut tys, &world, &[], &mut reads)?;
    let slot = tys.mk(TyKind::Bound(0, 0))?;
    let io = tys.mk_list(&[slot])?;
    let ptr = tys.mk_fn_ptr(io, FnPtrHeader::RUST, FnBinder { bound_vars: 1, effects: None })?;
    let projection = tys.mk(TyKind::ExProj(Def(1), List::EMPTY, slot))?;
    let predicates = tys.mk_list(&[projection])?;
    let region = tys.mk(TyKind::ReStatic)?;
    let object = tys.mk(TyKind::Dynamic(predicates, region))?;
    for ty in [ptr, object] {
        let goal = Goal { env, pred: Pred::WellFormed(ty), bound: 0 };
        assert_eq!(solver.evaluate(&mut tys, &world, TypingMode::Analysis, goal, &mut reads)?, Answer::Yes);
    }
    Ok(())
}

/// Whether the clause `p` of the projection `alias`'s item-bounds range (imported with the
/// projection's list) is an ITEM BOUND (a fact of every implementation, assumed for a rigid
/// alias: alias.rs `push_alias_bounds`) rather than one of the associated type's OWN clauses
/// (a requirement proved by [`step_wf`]): its self type is `alias`, or a projection whose self
/// chain (each list's first argument, in turn) reaches `alias`. The module doc's rule, the same
/// one blaze-ladder front2/preds.rs `reaches_alias` applies. A clause with no self type is
/// taken as an own clause: proving it is never unsound.
fn is_item_bound<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, p: Pred, alias: Ty) -> Result<bool, Stop> {
    let first = match p {
        Pred::Trait { args, .. } | Pred::HostEffect { args, .. } => {
            if args.len == 0 {
                return Err(malformed());
            }
            Some(cx.arg(args, 0))
        }
        Pred::ForFields { container, .. } => Some(container),
        Pred::Projection { alias: a, .. } => {
            let TyKind::Alias(_, _, _, l) = cx.kind(a) else { return Err(malformed()) };
            if l.len == 0 { None } else { Some(cx.arg(l, 0)) }
        },
        Pred::TypeOutlives { ty, .. } => Some(ty),
        Pred::NormalizesTo { .. } | Pred::RegionOutlives { .. } | Pred::WellFormed(_)
        | Pred::ConstEvaluatable(_) | Pred::Subtype { .. } | Pred::Coerce { .. }
        | Pred::DynCompatible(_) | Pred::ConstHolds { .. } | Pred::ConstArgHasType { .. }
        | Pred::Eq { .. } => None,
    };
    let Some(mut s) = first else { return Ok(false) };
    // Each round moves to a strict subterm, so the rounds are at most the term's size.
    for _ in 0..crate::fold::MAX_WALK {
        if same_projection(cx, s, alias) {
            return Ok(true);
        }
        let TyKind::Alias(_, AliasKind::Projection, _, l) = cx.kind(s) else { return Ok(false) };
        if l.len == 0 {
            return Err(malformed());
        }
        s = cx.arg(l, 0);
    }
    Err(Stop::Error(crate::error::SolveError::Limit(crate::error::Limit::Walk)))
}

/// Whether `x` and `y` are the same projection, rigid or not, their arguments compared after
/// `resolve`.
fn same_projection<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, x: Ty, y: Ty) -> bool {
    let (TyKind::Alias(_, AliasKind::Projection, d1, l1), TyKind::Alias(_, AliasKind::Projection, d2, l2)) = (cx.kind(x), cx.kind(y)) else {
        return false;
    };
    d1 == d2 && l1.len == l2.len && (0..l1.len).all(|i| cx.resolve(cx.arg(l1, i)) == cx.resolve(cx.arg(l2, i)))
}
