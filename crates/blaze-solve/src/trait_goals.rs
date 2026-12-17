//! Trait goals (rustc_next_trait_solver solve/trait_goals.rs and the trait half of
//! solve/assembly/mod.rs): assembly in the reference's order (normalize the self type, forced
//! ambiguity on a variable, coherence's unknowable candidate, alias bounds, the param env,
//! builtins, then impls and objects), the param-env and impl candidates' rules, and
//! `merge_trait_candidates`. Builtin and object candidates are `builtin.rs`'s, alias bounds
//! `alias.rs`'s, the unknowable candidate `coherence.rs`'s.
//!
//! Impl candidates come from the trait's impls bucketed by the self type's shape, through the
//! fingerprint prefilter (`prefilter.rs`, the reference's `DeepRejectCtxt::args_may_unify` in
//! `assemble_impl_candidates`).

use blaze_own::{Alloc, Vec};

use crate::assembly::{AStep, BuiltinSource, Cand, Cx, Done, MergeInfo, Merger, Source, Step, Via};
use crate::canon::RespId;
use crate::error::{SolveError, Stop};
use crate::facts::{Facts, ImplFlags, ImplHeader, ImplPolarity, TraitFlags};
use crate::term::{Certainty, Def, Flags, GoalSource, Lang, List, Polarity, Pred, Ty, TyKind, TypingMode, VarKind};
use crate::tys::Tys;

/// A trait goal with its self type resolved and, where it was an alias, normalized
/// (`structurally_normalize_ty` in `assemble_and_evaluate_candidates`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TraitGoal {
    pub trait_: Def,
    /// The trait's arguments, the self type first (`args[0]` is `self_ty` as it was given).
    pub args: List,
    pub polarity: Polarity,
    /// `args[0]`, resolved and normalized.
    pub self_ty: Ty,
}

/// The rules of this module's candidates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// The param env's clause at this index (`probe_and_match_goal_against_assumption`).
    Env(u32),
    /// The impl in `Cand::d` (`consider_impl_candidate`).
    Impl,
}

/// What a trait goal's frame keeps between its assembly stages and for its merge.
#[derive(Clone, Copy, Debug)]
pub struct State {
    /// The self type, or the variable it is normalized into.
    pub self_ty: Ty,
    /// The trait is `#[marker]`.
    pub marker: bool,
    /// `CandidatePreferenceMode::Marker`: a sizedness or auto trait.
    pub prefer_alias_bounds: bool,
    /// Assembly returned early (forced ambiguity, unknowable): no impls after.
    pub early: bool,
    /// Goal arguments are global ground (non-coherence, non-alias self type, no params/infer/
    /// non-rigid aliases): every `bound == 0` `ParamEnv` candidate is `global: true`, which
    /// `merge` discards whenever any `Builtin`/`Impl` candidate succeeds, so we defer them until
    /// after `assemble_impls` and skip them whenever `dones` is non-empty (#2964).
    pub defer_global_env: bool,
    /// Whether deferred global `ParamEnv` candidates have been checked/assembled.
    pub global_env_done: bool,
}

impl State {
    pub const NEW: State = State {
        self_ty: Ty::NONE,
        marker: false,
        prefer_alias_bounds: false,
        early: false,
        defer_global_env: false,
        global_env_done: false,
    };
}

#[track_caller]
fn malformed() -> Stop { Stop::Error(SolveError::Malformed(crate::error::bad_pred())) }

fn parts(p: Pred) -> Result<(Def, List, Polarity), Stop> {
    let Pred::Trait { trait_, args, polarity } = p else { return Err(malformed()) };
    Ok((trait_, args, polarity))
}

/// The goal as a [`TraitGoal`] with the frame's self type.
pub fn goal_of<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, st: &State) -> Result<TraitGoal, Stop> {
    let (trait_, args, polarity) = parts(cx.goal.pred)?;
    Ok(TraitGoal { trait_, args, polarity, self_ty: cx.resolve(st.self_ty) })
}

/// The first assembly stages (`assemble_and_evaluate_candidates` up to the builtin
/// candidates). Stage 0 normalizes a non-rigid alias self type through a `Projection` goal
/// (`structurally_normalize_ty`, solve/mod.rs); stage 1 assembles.
pub fn assemble<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    stage: u8,
    st: &mut State,
    out: &mut Vec<Cand, Alloc<'_>>,
) -> Result<AStep, Stop> {
    let (trait_, args, _) = parts(cx.goal.pred)?;
    if args.len == 0 {
        return Err(malformed());
    }
    if stage == 0 {
        let self_ty = cx.resolve(cx.arg(args, 0));
        st.self_ty = self_ty;
        if crate::alias::needs_normalizing(cx, self_ty)? {
            let v = cx.fresh_ty()?;
            cx.add(GoalSource::NormalizeGoal, Pred::Projection { alias: self_ty, term: v });
            st.self_ty = v;
            return Ok(AStep::Then(1));
        }
    }
    let def = cx.trait_def(trait_)?;
    st.marker = def.flags.has(TraitFlags::MARKER);
    st.prefer_alias_bounds = def.flags.has(TraitFlags::AUTO)
        || matches!(def.lang, Some(Lang::Sized | Lang::MetaSized | Lang::PointeeSized));
    let g = goal_of(cx, st)?;
    // A self type that is still a type variable: forced ambiguity
    // (`try_assemble_bounds_via_registered_opaques`; no opaques are registered here).
    if matches!(cx.kind(g.self_ty), TyKind::Infer(v) if v.kind == VarKind::Ty) {
        out.push(Cand::new(Source::Builtin(BuiltinSource::Misc), crate::assembly::Rule::Certain(Certainty::Ambiguous)));
        st.early = true;
        return Ok(AStep::Done);
    }
    if crate::coherence::unknowable(cx, g, out)? {
        st.early = true;
        return Ok(AStep::Done);
    }
    st.defer_global_env = is_global_ground_goal(cx, g);
    // For `Sized`/`MetaSized`, assemble the `BuiltinSource::Trivial` candidate ahead of alias
    // bounds and `ParamEnv` so `end_probe` can short-circuit trivial sizedness (e.g. primitives)
    // and rigid alias self-bounds before probing unrelated `ParamEnv` alias clauses (#2964).
    if matches!(def.lang, Some(Lang::Sized | Lang::MetaSized)) {
        crate::builtin::assemble(cx, g, def, out)?;
        crate::alias::assemble_alias_bounds(cx, g, out)?;
        assemble_env(cx, g, st.defer_global_env, out)?;
    } else {
        crate::alias::assemble_alias_bounds(cx, g, out)?;
        assemble_env(cx, g, st.defer_global_env, out)?;
        crate::builtin::assemble(cx, g, def, out)?;
    }
    Ok(AStep::Done)
}

/// Whether `g` is a non-coherence, non-alias global ground goal: every `bound == 0` `ParamEnv`
/// assumption matching `g` necessarily normalizes to `g.args` (global), so `merge` discards all
/// of them whenever any `Builtin`/`Impl` candidate succeeds.
fn is_global_ground_goal<T: Tys, F: Facts>(cx: &Cx<'_, '_, T, F>, g: TraitGoal) -> bool {
    if cx.mode == TypingMode::Coherence || matches!(cx.kind(g.self_ty), TyKind::Alias(..)) {
        return false;
    }
    let non_global = Flags::HAS_PARAM
        | Flags::HAS_PLACEHOLDER
        | Flags::HAS_FREE_REGION
        | Flags::HAS_INFER
        | Flags::HAS_RE_INFER
        | Flags::HAS_NON_RIGID_ALIAS
        | Flags::HAS_BOUND;
    if cx.tys.flags(g.self_ty).has(non_global) {
        return false;
    }
    // `g.self_ty` is the normalized `args[0]` (already checked above), so only check `args[1..]`.
    (1..g.args.len).all(|i| !cx.tys.flags(cx.resolve(cx.arg(g.args, i))).has(non_global))
}

/// Whether `clause_self` directly matches `self_ty` (exact term equality, or the same alias
/// ignoring rigidity: Stage 0 normalizes rigid aliases while `ParamEnv` stores non-rigid ones).
fn direct_self_match<T: Tys>(tys: &T, scratch: &mut crate::fold::Scratch<'_>, self_ty: Ty, clause_self: Ty) -> Result<bool, Stop> {
    if clause_self == self_ty {
        return Ok(true);
    }
    let stack = &mut scratch.prematch_work;
    let seen = &mut scratch.direct_pairs;
    stack.clear();
    seen.clear();
    stack.push((self_ty, clause_self));
    let mut fuel = crate::fold::MAX_WALK;
    while let Some((a, b)) = stack.pop() {
        let (TyKind::Alias(_, k1, d1, l1), TyKind::Alias(_, k2, d2, l2)) = (tys.kind(a), tys.kind(b)) else {
            return Ok(false);
        };
        if k1 != k2 || d1 != d2 || l1.len != l2.len {
            return Ok(false);
        }
        fuel = fuel.checked_sub(crate::index(l1.len)).ok_or(SolveError::Limit(crate::error::Limit::Walk))?;
        for i in 0..l1.len {
            let next_a = tys.shallow_resolve(tys.list_get(l1, i));
            let next_b = tys.shallow_resolve(tys.list_get(l2, i));
            // Shared aliases can double the number of paths at every level.
            // Schedule each nontrivial pair once, independent of fanout.
            if next_a != next_b && seen.insert((next_a, next_b)) {
                stack.push((next_a, next_b));
            }
        }
    }
    Ok(true)
}

/// `assemble_param_env_candidates`: every clause of the env the goal may match
/// (`fast_reject_assumption`: the same trait and polarity, or a positive `MetaSized` goal against
/// a positive `Sized` clause). When `skip_unquantified` is true, `bound == 0` clauses are deferred to
/// [`assemble_deferred_global_env`].
///
/// Clauses are ordered in three tiers: (0) direct self-type matches (`direct_self_match`,
/// including rigid-vs-non-rigid alias self types), (1) other non-alias-headed clauses, and
/// (2) remaining alias-headed clauses. Paired with `end_probe`'s short-circuit on an
/// unconstrained `Yes` non-global `ParamEnv` match, this avoids O(K^2) probing of unrelated
/// `<P_i as QueryData>::ReadOnly` / `<P_i as WorldQuery>::State` clauses in large `ParamEnv`s
/// (#1636).
fn assemble_env<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    g: TraitGoal,
    skip_unquantified: bool,
    out: &mut Vec<Cand, Alloc<'_>>,
) -> Result<(), Stop> {
    let meta = cx.lang(Lang::MetaSized)? == Some(g.trait_);
    let sized = if meta { cx.lang(Lang::Sized)? } else { None };
    let mut need_tier1 = false;
    let mut need_tier2 = false;
    for tier in 0..3u8 {
        if (tier == 1 && !need_tier1) || (tier == 2 && !need_tier2) {
            continue;
        }
        for (i, c) in cx.env.iter().enumerate() {
            if skip_unquantified && c.bound == 0 {
                continue;
            }
            let Pred::Trait { trait_, args, polarity } = c.pred else { continue };
            let same = trait_ == g.trait_ && polarity == g.polarity;
            let sizedness = meta && Some(trait_) == sized && polarity == Polarity::Positive && g.polarity == Polarity::Positive;
            if !same && !sizedness {
                continue;
            }
            if args.len == 0 {
                return Err(malformed());
            }
            let clause_self = cx.arg(args, 0);
            let c_tier = if direct_self_match(&*cx.tys, cx.scratch, g.self_ty, clause_self)? {
                0u8
            } else if cx.tys.flags(clause_self).has(Flags::HAS_NON_RIGID_ALIAS) {
                2u8
            } else {
                1u8
            };
            if c_tier != tier {
                if tier == 0 {
                    if c_tier == 1 {
                        need_tier1 = true;
                    } else if c_tier == 2 {
                        need_tier2 = true;
                    }
                }
                continue;
            }
            let idx = crate::error::row(i)?;
            // The probe classifies the matched assumption in its parameter environment.
            out.push(Cand::new(Source::ParamEnv { global: false }, crate::assembly::Rule::Trait(Rule::Env(idx))));
        }
    }
    Ok(())
}

/// Assembles the `bound == 0` `ParamEnv` candidates deferred by [`assemble_env`] for a global
/// ground goal when no `Builtin`/`Impl` candidate succeeded (last-resort global `ParamEnv` match).
pub fn assemble_deferred_global_env<T: Tys, F: Facts>(
    cx: &mut Cx<'_, '_, T, F>,
    st: &State,
    out: &mut Vec<Cand, Alloc<'_>>,
) -> Result<(), Stop> {
    let g = goal_of(cx, st)?;
    let meta = cx.lang(Lang::MetaSized)? == Some(g.trait_);
    let sized = if meta { cx.lang(Lang::Sized)? } else { None };
    for (i, c) in cx.env.iter().enumerate() {
        if c.bound != 0 {
            continue;
        }
        let Pred::Trait { trait_, polarity, .. } = c.pred else { continue };
        let same = trait_ == g.trait_ && polarity == g.polarity;
        let sizedness = meta && Some(trait_) == sized && polarity == Polarity::Positive && g.polarity == Polarity::Positive;
        if !same && !sizedness {
            continue;
        }
        out.push(Cand::new(Source::ParamEnv { global: true }, crate::assembly::Rule::Trait(Rule::Env(crate::error::row(i)?))));
    }
    Ok(())
}

/// Whether the impls and objects are assembled after the first candidates were evaluated:
/// always in coherence, else unless a non-global where-bound or an alias bound holds with no
/// constraints (`assemble_and_evaluate_candidates`).
pub fn wants_impls(mode: TypingMode, st: &State, resps: &crate::canon::Responses<'_>, done: &[Done]) -> bool {
    if st.early {
        return false;
    }
    if mode == TypingMode::Coherence {
        return true;
    }
    !done.iter().any(|d| {
        matches!(d.cand.source, Source::ParamEnv { global: false } | Source::AliasBound { .. })
            && resps.is_identity(d.resp)
            && resps.certainty(d.resp) == Certainty::Yes
    })
}

/// `assemble_impl_candidates` and `assemble_object_bound_candidates`: the impls of the trait
/// for the self type's shape that survive the prefilter, then the object candidates.
pub fn assemble_impls<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, st: &State, out: &mut Vec<Cand, Alloc<'_>>) -> Result<(), Stop> {
    let g = goal_of(cx, st)?;
    // An object's impls are filed by its principal (object_shape.rs).
    let Some(shape) = crate::object_shape::shape_of_ty(&*cx.tys, g.self_ty) else {
        // An unresolved self type never gets here (forced ambiguity above).
        return Err(malformed());
    };
    let set = cx.impls(g.trait_, shape)?;
    let fp = crate::prefilter::fingerprint_goal(&*cx.tys, g.args);
    let mut keep = core::mem::replace(&mut cx.scratch.impl_keep, Vec::new_in(cx.alloc));
    keep.clear();
    if crate::index(set.columns.len) == set.impls.len() {
        crate::prefilter::filter(&fp, set.columns, &mut keep);
    } else {
        // The world gave no columns: every impl is a candidate.
        for i in 0..set.impls.len() {
            keep.push(crate::error::row(i)?);
        }
    }
    let mut push_err = Ok(());
    for &i in keep.iter() {
        let Some(&d) = set.impls.get(crate::index(i)) else {
            push_err = Err(malformed());
            break;
        };
        let mut c = Cand::new(Source::Impl(d), crate::assembly::Rule::Trait(Rule::Impl));
        c.d = d;
        out.push(c);
    }
    cx.scratch.impl_keep = keep;
    push_err?;
    let def = cx.trait_def(g.trait_)?;
    crate::builtin::assemble_object(cx, g, def, out)
}

/// A candidate's stage.
pub fn step<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, rule: Rule, stage: u8) -> Result<Step, Stop> {
    match rule {
        Rule::Env(i) => step_env(cx, cand, i, stage),
        Rule::Impl if stage == 0 => step_impl(cx, cand.d),
        Rule::Impl => Err(malformed()),
    }
}

/// `probe_and_match_goal_against_assumption` with `match_assumption` (trait_goals.rs): the
/// clause's binder instantiated with fresh variables, its trait ref related with the goal's
/// (only the self types for a `MetaSized` goal against a `Sized` clause).
fn step_env<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, cand: &mut Cand, i: u32, stage: u8) -> Result<Step, Stop> {
    let Some(&clause) = cx.env.get(crate::index(i)) else { return Err(malformed()) };
    let (trait_, args, polarity) = parts(clause.pred)?;
    if stage == 0 {
        let (gt, gargs, gpol) = parts(cx.goal.pred)?;
        if trait_ == gt {
            if polarity != gpol {
                return Ok(Step::No);
            }
        } else if polarity != Polarity::Positive || gpol != Polarity::Positive {
            return Ok(Step::No);
        }
        let args = if clause.bound > 0 {
            let with = cx.fresh_args(clause.bound)?;
            let mut f = |cx: &mut Cx<'_, '_, T, F>, t: Ty| cx.instantiate_bound(t, with);
            cx.map_list(args, &mut f)?
        } else {
            args
        };
        let ok = if trait_ == gt {
            cx.eq_lists(gargs, args)?
        } else {
            if args.len != 1 || gargs.len != 1 {
                return Err(malformed());
            }
            cx.eq(cx.arg(gargs, 0), cx.arg(args, 0))?
        };
        if !ok {
            return Ok(Step::No);
        }
        if clause.bound > 0 || matches!(cand.source, Source::ParamEnv { global: true }) {
            return Ok(Step::Done(Certainty::Yes));
        }
    }

    // characterize_param_env_assumption: under `A: Api<Net = Marker>`, the
    // elaborated `A::Net: RpcTypes` is global. Only a still-generic assumption
    // may shadow the impl when deciding `<Marker as RpcTypes>::Receipt`.
    // n is the argument being classified; a holds its term across nested goals.
    let mut depth = stage;
    while cand.n < args.len {
        let arg = if depth == 0 { cx.arg(args, cand.n) } else { cx.resolve_deep(cand.a)? };
        let normalized = crate::alias::normalize(cx, arg)?;
        if normalized != arg {
            cand.a = normalized;
            let next = depth.checked_add(1).ok_or(Stop::Error(SolveError::Limit(crate::error::Limit::Walk)))?;
            return Ok(Step::Then(next));
        }
        let flags = cx.tys.flags(arg);
        if flags.has(Flags::HAS_INFER | Flags::HAS_RE_INFER) {
            return Ok(Step::Done(Certainty::Ambiguous));
        }
        if flags.has(Flags::HAS_PARAM | Flags::HAS_PLACEHOLDER | Flags::HAS_FREE_REGION) {
            return Ok(Step::Done(Certainty::Yes));
        }
        cand.n += 1;
        depth = 0;
    }
    cand.source = Source::ParamEnv { global: true };
    Ok(Step::Done(Certainty::Yes))
}

/// `consider_impl_candidate` (trait_goals.rs): polarity, the impl's header related with the
/// goal's trait ref, its where-clauses as `ImplWhereBound` goals.
fn step_impl<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, impl_: Def) -> Result<Step, Stop> {
    let (trait_, gargs, polarity) = parts(cx.goal.pred)?;
    let h = cx.impl_header(impl_)?.for_trait(trait_)?;
    // `#[blaze::scoped_impl]` impls never enter ambient global trait selection; they are
    // injected strictly through explicit lexical `with` scopes.
    if h.flags.has(ImplFlags::SCOPED) {
        return Ok(Step::No);
    }
    let max = match (h.polarity, polarity) {
        (ImplPolarity::Reservation, Polarity::Positive | Polarity::Negative) => match cx.mode {
            TypingMode::Coherence => Certainty::Ambiguous,
            TypingMode::Analysis | TypingMode::PostAnalysis => return Ok(Step::No),
        },
        (ImplPolarity::Positive, Polarity::Positive) | (ImplPolarity::Negative, Polarity::Negative) => Certainty::Yes,
        // A negative impl for a positive goal (or the reverse): not this goal's impl. Whether
        // its header names the goal's type is what `why_no` asks (a negative impl naming the
        // type is that leaf's reason): the header is related below, in its own probe.
        (ImplPolarity::Negative, Polarity::Positive) => {
            if cx.scratch.why_no && header_names(cx, impl_, &h, gargs)? {
                cx.scratch.stats.impl_polarity_refused += 1;
            }
            return Ok(Step::No);
        }
        (ImplPolarity::Positive, Polarity::Negative) => return Ok(Step::No),
    };
    // The header against the goal in place, before importing it: a rigid head that differs at
    // any depth fails the relation below anyway.
    if !cx.scratch.off.prematch {
        let mut work = core::mem::replace(&mut cx.scratch.prematch_work, Vec::new_in(cx.alloc));
        work.clear();
        let matched = crate::prefilter::header_may_match(&*cx.tys, gargs, h.portable, h.args, &mut work);
        cx.scratch.prematch_work = work;
        if !matched? {
            cx.scratch.stats.impl_prematch_rejected += 1;
            return Ok(Step::No);
        }
    }
    let args = cx.fresh_impl_args_of(impl_, &h)?;
    let header = cx.import_list(h.portable, h.args, args)?;
    if !cx.eq_lists(gargs, header)? {
        cx.scratch.stats.impl_header_mismatch += 1;
        return Ok(Step::No);
    }
    for (i, &w) in h.where_clauses.iter().enumerate() {
        let p = cx.import_pred(h.portable, w, args)?;
        let bound = if h.where_clause_bounds.is_empty() {
            0
        } else {
            *h.where_clause_bounds.get(i).ok_or_else(malformed)?
        };
        cx.add_bound_from(GoalSource::ImplWhereBound, p, bound, crate::why_no::Reach::Clause(crate::error::row(i)?));
    }
    Ok(Step::Done(max))
}

/// Whether impl `impl_`'s header (`h`) relates with the goal's arguments `gargs`, in a probe
/// rolled back after: a negative impl that names the goal's type (why_no.rs `Leaf::NegativeImpl`).
fn header_names<T: Tys, F: Facts>(cx: &mut Cx<'_, '_, T, F>, impl_: Def, h: &ImplHeader<'_>, gargs: List) -> Result<bool, Stop> {
    let snap = cx.tys.snapshot();
    let added = cx.added.len();
    let r = (|| -> Result<bool, Stop> {
        let args = cx.fresh_impl_args_of(impl_, h)?;
        let header = cx.import_list(h.portable, h.args, args)?;
        cx.eq_lists(gargs, header)
    })();
    // The relation's deferred alias goals belong to no candidate: dropped with its variables.
    cx.added.truncate(added);
    cx.tys.rollback_to(snap);
    r
}

/// `try_merge_impl_candidates`.
fn try_merge_impl(m: &mut Merger<'_, '_>, marker: bool, cands: &[Done]) -> Option<RespId> {
    let all_builtin = cands.iter().all(|c| matches!(c.cand.source, Source::Builtin(_)));
    if marker || all_builtin {
        m.try_merge(cands).map(|(r, _)| r)
    } else if cands.len() > 1 {
        None
    } else {
        cands.first().map(|c| c.resp)
    }
}

fn merge_or_bail(m: &mut Merger<'_, '_>, cands: &[Done], via: Via) -> Result<(RespId, Via), SolveError> {
    match m.try_merge(cands) {
        Some((r, _)) => Ok((r, via)),
        None => Ok((m.bail_with_ambiguity(cands)?, Via::None)),
    }
}

fn merge_impls_or_bail(m: &mut Merger<'_, '_>, marker: bool, cands: &[Done]) -> Result<(RespId, Via), SolveError> {
    match try_merge_impl(m, marker, cands) {
        Some(r) => Ok((r, Via::Misc)),
        None => Ok((m.bail_with_ambiguity(cands)?, Via::None)),
    }
}

/// `merge_trait_candidates` (trait_goals.rs). `None`: no solution. Specialization drops the
/// impl candidates another impl candidate specializes (`filter_specialized_impls`, with no
/// inference constraints allowed), as the reference does past the where-bounds and alias
/// bounds; `specializes` answers `Facts::specializes`.
pub fn merge(
    m: &mut Merger<'_, '_>,
    mode: TypingMode,
    st: &State,
    cands: &mut Vec<Done, Alloc<'_>>,
    specializes: &mut dyn FnMut(Def, Def) -> Result<bool, Stop>,
) -> Result<Option<(RespId, Via)>, Stop> {
    if cands.is_empty() {
        return Ok(None);
    }
    if mode == TypingMode::Coherence {
        return Ok(Some(merge_impls_or_bail(m, st.marker, cands)?));
    }
    if let Some(c) = cands.iter().find(|c| c.cand.source == Source::Builtin(BuiltinSource::Trivial)) {
        return Ok(Some((c.resp, Via::Misc)));
    }
    if st.prefer_alias_bounds && cands.iter().any(|c| c.cand.source == Source::AliasBound { self_bounds: true }) {
        cands.retain(|c| matches!(c.cand.source, Source::AliasBound { .. }));
        return Ok(Some(merge_or_bail(m, cands, Via::AliasBound)?));
    }
    if cands.iter().any(|c| c.cand.source == Source::ParamEnv { global: false }) {
        cands.retain(|c| matches!(c.cand.source, Source::ParamEnv { .. }));
        return Ok(Some(match m.try_merge(cands) {
            Some((r, MergeInfo::AlwaysApplicable(_) | MergeInfo::EqualResponse)) => (r, Via::ParamEnv),
            None => (m.bail_with_ambiguity(cands)?, Via::None),
        }));
    }
    if cands.iter().any(|c| matches!(c.cand.source, Source::AliasBound { .. })) {
        cands.retain(|c| matches!(c.cand.source, Source::AliasBound { .. }));
        return Ok(Some(merge_or_bail(m, cands, Via::AliasBound)?));
    }
    crate::assembly::filter_specialized_impls(m, mode, crate::assembly::InferenceConstraints::NotAllowed, cands, specializes)?;
    // An object candidate with no inference constraints does not establish
    // that its vtable and a competing impl agree on associated items.
    // Keep both for the ordinary non-marker ambiguity check below.
    if cands.iter().all(|c| c.cand.source == Source::ParamEnv { global: true }) {
        return Ok(Some(merge_or_bail(m, cands, Via::ParamEnv)?));
    }
    cands.retain(|c| c.cand.source != Source::ParamEnv { global: true });
    Ok(Some(merge_impls_or_bail(m, st.marker, cands)?))
}

#[cfg(test)]
#[test]
fn direct_match_walks_shared_alias_pairs_once() {
    use crate::term::{AliasKind, Rigid};
    let mut tys = crate::testing::tys::TestTys::new();
    let mut scratch = crate::fold::Scratch::new_in(blaze_own::testing::heap().alloc());
    let mut a = tys.mk(TyKind::Bool).unwrap();
    let mut b = a;
    for _ in 0..48 {
        let left = tys.mk_list(&[a, a]).unwrap();
        let right = tys.mk_list(&[b, b]).unwrap();
        a = tys.mk(TyKind::Alias(Rigid::Yes, AliasKind::Free, Def(1), left)).unwrap();
        b = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Free, Def(1), right)).unwrap();
    }
    assert!(direct_self_match(&tys, &mut scratch, a, b).unwrap());
    assert_eq!(scratch.direct_pairs.len(), 47);
    let other = tys.mk(TyKind::Alias(Rigid::No, AliasKind::Free, Def(2), List::EMPTY)).unwrap();
    assert!(!direct_self_match(&tys, &mut scratch, a, other).unwrap());
}

#[cfg(test)]
#[test]
fn object_candidate_cannot_hide_a_competing_impl() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut resps = crate::canon::Responses::new_in(alloc);
    let resp = resps.no_constraints(0, Certainty::Yes, Via::None).unwrap();
    let mut m = Merger { resps: &mut resps, vars: 0, bail: None };
    let mut rows = Vec::new_in(alloc);
    for source in [Source::Builtin(BuiltinSource::Object), Source::Impl(Def(1))] {
        rows.push(Done { cand: Cand::new(source, crate::assembly::Rule::Certain(Certainty::Yes)), resp });
    }
    let (answer, via) = merge(&mut m, TypingMode::Analysis, &State::NEW, &mut rows, &mut |_, _| Ok(false))
        .unwrap()
        .unwrap();
    assert_eq!(m.certainty(answer), Certainty::Ambiguous);
    assert_eq!(via, Via::None);
}
