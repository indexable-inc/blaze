//! Method calls: the probe and the confirmation.
//!
//! Follows rustc_hir_typeck/src/method/probe.rs (`probe_op`, `create_steps`, `pick_all_method`,
//! `pick_by_value_method`, `pick_autorefd_method`, `pick_method`,
//! `assemble_inherent_candidates_from_param`) and method/confirm.rs (`confirm`,
//! `adjust_self_ty`, `instantiate_method_args`); Relax maps them in typeck/method.rs.
//!
//! The order is rustc's, checked against Relax's line-for-line port of probe.rs @8d1a764
//! (types/src/typeck/probe.rs: `method_autoderef_steps`, `assemble_probe_candidates`,
//! `pick_all_method`): the receiver is checked with no expectation and resolved structurally
//! (E0282 on a variable: a method call is never deferred). The steps are its autoderef steps;
//! an array step is followed by its `[T]` step and autoderef stops there (an array does not
//! deref, so this is the last step). The inherent candidates of every step (the steps' inherent
//! impls, and the bound traits of a parameter) are assembled once, before any is tried. At each
//! step, by value (a reborrow at a reference step; not on the `[T]` step), then `&`, then
//! `&mut`, then, at a `*mut T` step, as `*const T` (`pick_const_ptr_method`: a method whose
//! `self` is `*const T` takes a `*mut T` receiver); at each of those, the inherent candidates before the extension candidates (the
//! traits in scope). Two applicable candidates
//! in one group is E0034; none at all is E0599. Confirmation re-instantiates the pick for real,
//! records the receiver's adjustments (derefs, the autoref with two-phase for `&mut`, the
//! unsize), the callee, the method's where-clauses and the trait obligation, then checks the
//! arguments as a call does.
//!
//! An inherent candidate the body may not name ([`World::member_visible`]) is set aside before
//! any is tried (probe.rs `push_candidate`'s `private_candidates`); only when nothing visible
//! applies does one that applies make the error E0624.
//!
//! An inherent candidate unstable under a library feature the body's crate does not turn on
//! ([`World::member_unstable`]) is left out of a first pass and taken only by a second when the
//! first picks nothing (probe.rs `pick_core`, `consider_candidates`). The stability of a TRAIT's
//! method is not asked yet (std's unstable `Iterator::intersperse` beside itertools'
//! `Itertools::intersperse` would still be E0034 here, where rustc picks itertools').
//!
//! Omitted for now: the 2021 `into_iter` array
//! shadowing, unstable-candidate reporting (rustc's E0658 and the
//! `unstable_name_collisions` lint), and `self: Box<Self>`-style receivers beyond what
//! autoderef reaches.

use blaze_hash::HashSet;
use blaze_own::Alloc;
#[cfg(test)]
use blaze_own::Vec;

use crate::body::Segment;
use crate::columns::AdjustKind;
use crate::diag::{About, At, DiagCode, PendingDiag, PendingGoal, PendingWhyStep, WhyReached};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, List, Mutbl, Name, ScopeId};
use crate::machine::{Expectation, Flow, Frame, Lower, Machine, NAME_HASH_THRESHOLD, Step, Then};
use crate::ty::{Cause, Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::{AssocKind, World};

/// A candidate: the impl or trait holding the item, and whether it takes `self`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cand {
    container: ItemKey,
    item: ItemKey,
    /// For a candidate of a parameter's bound or an object's principal (and their
    /// supertraits): the step type it was found at, which is the trait's `Self` (probe.rs
    /// `WhereClauseCandidate` and `ObjectCandidate`: their `xform_self_ty` is the method's
    /// `self` with `Self` the parameter or the object). `None`: an impl's item, or a trait in
    /// scope, whose `Self` is a fresh variable the receiver decides. Without it a bound
    /// candidate applied at every step as if in scope, AND in the inherent group: tempo's
    /// zone_sequencer settlement.rs:96 `error.fmt(f)` on a `&eyre::Report` (whose deref step
    /// `dyn Error + Send + Sync` brings `Debug::fmt` and `Display::fmt`) matched both at the
    /// `&Report` step, a false E0034 ("found `&Report`, about `fmt`").
    on: Option<Ty>,
    /// For trait candidates the container already holds the trait key.
    is_trait: bool,
    is_method: bool,
    /// An inherent candidate unstable under a library feature the body's crate does not turn
    /// on ([`World::member_unstable`]): left out of the first pass ([`Machine::pick_pass`]).
    denied: bool,
}

impl Cand {
    fn trait_key(self) -> Option<ItemKey> {
        self.is_trait.then_some(self.container)
    }
}

/// The vectors own probe order. An inherent lookup checks the item across both
/// vectors, even if a bound already contributed that item. A bound lookup checks
/// just its (item, step) pair. Only inherent candidates can be private.
fn first_candidate(
    seen: &mut HashSet<(ItemKey, Option<Ty>), Alloc<'_>>,
    inh: &[Cand],
    private: &[Cand],
    c: Cand,
) -> bool {
    if inh.len() + private.len() <= NAME_HASH_THRESHOLD {
        return !inh.iter().chain(private).any(|x| x.item == c.item && (c.on.is_none() || x.on == c.on));
    }
    if seen.is_empty() {
        for x in inh.iter().chain(private) {
            seen.insert((x.item, None));
            if x.on.is_some() {
                seen.insert((x.item, x.on));
            }
        }
    }
    if c.on.is_some() {
        seen.insert((c.item, None));
    }
    seen.insert((c.item, c.on))
}

#[cfg(test)]
#[test]
fn candidate_index_preserves_item_and_bound_identity_across_promotion() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut inh = Vec::new_in(alloc);
    let mut private = Vec::new_in(alloc);
    let mut seen = HashSet::new_in(alloc);
    let base = Cand { container: ItemKey(0), item: ItemKey(1), is_trait: false, is_method: true, on: None, denied: false };
    let bound = Cand { is_trait: true, on: Some(Ty(1)), ..base };
    assert_eq!(base.trait_key(), None);
    assert_eq!(bound.trait_key(), Some(ItemKey(0)));
    let hidden = Cand { item: ItemKey(2), ..base };
    inh.push(bound);
    private.push(hidden);
    for n in 2..=NAME_HASH_THRESHOLD {
        assert!(!first_candidate(&mut seen, &inh, &private, base));
        assert!(!first_candidate(&mut seen, &inh, &private, bound));
        assert!(!first_candidate(&mut seen, &inh, &private, hidden));
        assert!(seen.is_empty());
        inh.push(Cand { item: ItemKey(blaze_own::blaze_int::Cast::<usize, u128>::widen(n) + 1), ..base });
    }
    assert!(!first_candidate(&mut seen, &inh, &private, base));
    assert!(!seen.is_empty());
    assert!(!first_candidate(&mut seen, &inh, &private, bound));
    assert!(!first_candidate(&mut seen, &inh, &private, hidden));
    for c in [Cand { on: Some(Ty(2)), ..bound }, Cand { item: hidden.item, ..bound }] {
        assert!(first_candidate(&mut seen, &inh, &private, c));
        inh.push(c);
        assert!(!first_candidate(&mut seen, &inh, &private, c));
    }
}

/// Why the probe found no method: the code. For a plain "no method" (`DiagCode::NoMethod`),
/// also the first candidate whose `self` matched at some step but whose impl's where-clause
/// cannot hold (an inherent impl's, or the impl a trait candidate's trait ref selects), with
/// that adjusted receiver (rustc's `NoMatchData::unsatisfied_predicates`).
struct Miss {
    code: DiagCode,
    unmet: Option<(Cand, Ty)>,
}

/// How the receiver is adjusted at a step after its derefs, in the order tried (probe.rs
/// `pick_all_method`: `pick_by_value_method`, `pick_autorefd_method` with `Not` then `Mut`,
/// `pick_const_ptr_method`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Autoref {
    /// The step as it is (a reborrow at a reference step).
    ByValue,
    /// `&step` or `&mut step`.
    Ref(Mutbl),
    /// A `*mut T` step as `*const T` (`AdjustKind::MutToConstPointer`); at no other step.
    ConstPtr,
}

impl Autoref {
    const ORDER: [Autoref; 4] = [Autoref::ByValue, Autoref::Ref(Mutbl::Not), Autoref::Ref(Mutbl::Mut), Autoref::ConstPtr];
}

/// One pass's answer ([`Machine::pick_pass`]).
enum Pass {
    Picked { cand: Cand, step: usize, autoref: Autoref, unsize: bool },
    Ambiguous,
    Nothing,
}

#[cfg(test)]
#[test]
fn picking_a_method_only_evaluates_each_matched_candidate_once() -> Result<(), Stop> {
    use crate::fixture::{Bb, Fx};

    let alloc = blaze_own::testing::heap().alloc();
    let mut fx = Fx::new();
    let p0 = fx.param(0);
    let byte = fx.u8();
    let missing = fx.tr("Missing", 1, Default::default(), &[]);
    let bad = fx.tr("Bad", 1, Default::default(), &[]);
    let good = fx.tr("Good", 1, Default::default(), &[]);
    let bad_item = fx.trait_fn(bad, "pick", true, &[p0], byte);
    let good_item = fx.trait_fn(good, "pick", true, &[p0], byte);
    let clause = fx.bound(missing, &[byte]);
    fx.imp("Bad for u8", 0, byte, Some((bad, &[])), &[], [clause].into());
    fx.imp("Good for u8", 0, byte, Some((good, &[])), &[], Default::default());
    fx.use_trait(bad);
    fx.use_trait(good);
    fx.finish();

    let mut body = Bb::new();
    let root = body.bool();
    let mut cx = crate::InferCtx::analysis_in(alloc);
    let reads = crate::world::Reads::new_in(&fx, alloc);
    let mut machine = Machine::new_in(body.view(ItemKey(42), root), reads, &mut cx, crate::machine::Plant::None, alloc)?;
    let recv = machine.common.u8_;
    let (mut steps, limit) = machine.autoderef(recv, false)?;
    let pick = machine.probe_method(steps.value_mut(), limit, Name::of("pick"), ScopeId(0))?;
    assert!(matches!(pick, Ok(pick) if pick.cand.item == good_item && pick.cand.item != bad_item));
    let mut solve = crate::asks::Solve::default();
    machine.ty.add_solver_counts(&mut solve);
    // The failed trait and the applicable trait each get one root evaluation.
    // Either an eager why_no or a second hidden-stall evaluation increases this count.
    assert_eq!(solve.stats.evaluations, 2);
    Ok(())
}

/// The probe's answer.
struct Pick<'a> {
    cand: Cand,
    steps: &'a [Step],
    step: usize,
    autoref: Autoref,
    unsize: bool,
}

const _: () = assert!(core::mem::size_of::<Cand>() <= 48);
// Allow explicit tags before 16-byte-aligned payloads. The unmet pair can
// occupy 64 bytes plus a tag block, followed by the diagnostic code.
const _: () = assert!(core::mem::size_of::<Miss>() <= 96);
const _: () = assert!(core::mem::size_of::<Pass>() <= 80);
const _: () = assert!(core::mem::size_of::<Pick<'static>>() <= 96);

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    pub(crate) fn expr_method_call(
        &mut self,
        f: Frame,
        e: ExprId,
        receiver: ExprId,
        name: Name,
        generic_args: List,
        args: List,
        scope: ScopeId,
    ) -> Result<Flow, Stop> {
        let arg_ids = self.body.expr_list(args)?;
        match f.state {
            0 => {
                self.resume(f, 1)?;
                self.push_expr(receiver, Expectation::None, Then::Nothing)?;
                Ok(Flow::Wait)
            }
            1 => {
                let recv = self.structurally_resolve(self.ret, At::Expr(receiver))?;
                if self.is_err(recv) {
                    let errs = self.err_list(arg_ids.len())?;
                    return self.start_args(f, e, arg_ids, errs, self.common.err, 2, false);
                }
                let seg = Segment { name, generic_args, has_args: generic_args.len > 0 };
                let (mut steps, limit) = self.autoderef(recv, false)?;
                match self.probe_method(steps.value_mut(), limit, name, scope)? {
                    Ok(pick) => {
                        let Some((inputs, output)) = self.confirm(e, receiver, &pick, seg)? else {
                            self.diag(DiagCode::NoMethod, At::Expr(e), About::found_named(recv, name));
                            let errs = self.err_list(arg_ids.len())?;
                            return self.start_args(f, e, arg_ids, errs, self.common.err, 2, false);
                        };
                        // The call's expected type decides what it can of the formal inputs
                        // before an argument is typed, as for a call (rules/expect_inputs.rs;
                        // rustc's `check_method_argument_types` passes its expectation to the
                        // same `check_argument_types`). mime_guess 2.0.5's `MimeGuess::iter`:
                        // `Iter(self.iter_raw().map(expect_mime))`, the field
                        // `Map<IterRaw, fn(&'static str) -> Mime>`: the expected output makes
                        // `F` the fn pointer, and the fn item `expect_mime` then coerces to it
                        // ("Coercion types": a fn item to a fn pointer) instead of making `F`
                        // the fn item's own type, which the field refuses (E0308).
                        self.on_soa_method_call(receiver, name)?;
                        match pick.autoref {
                            Autoref::Ref(Mutbl::Mut) => {
                                self.smartcast_on_borrow(Mutbl::Mut, receiver)?;
                            }
                            Autoref::ByValue if pick.step == 0 && !matches!(self.view(recv), TyView::Ref(..)) => {
                                self.smartcast_on_move(receiver)?;
                            }
                            Autoref::ByValue | Autoref::Ref(Mutbl::Not) | Autoref::ConstPtr => {}
                        }
                        let inputs = self.bind_call_site(e, pick.cand.item, args, true, inputs)?;
                        self.expected_inputs(f.expect, inputs, output, arg_ids)?;
                        self.start_args(f, e, arg_ids, inputs, output, 2, true)
                    }
                    // rustc's E0599 for a method whose bounds fail (method/suggest.rs): "the
                    // method `get` exists for struct `W<B>`, but its trait bounds were not
                    // satisfied", at the method's name, naming the bound (rule 19).
                    Err(Miss { code, unmet }) => {
                        if code == DiagCode::NoMethod && unmet.is_none() {
                            if let Some(output) = self.try_soa_virtual_method(e, receiver, recv, name, arg_ids.len())? {
                                self.reject_arg_labels(e, args)?;
                                self.check_call_mode(e, blaze_zir::FnMode::Exec);
                                return self.start_args(f, e, arg_ids, self.common.empty, output, 2, false);
                            }
                        }
                        let goal = match unmet {
                            Some((c, adjusted)) if code == DiagCode::NoMethod => self.unmet_impl_clause(c, adjusted)?,
                            Some(_) | None => None,
                        };
                        match goal {
                            Some((goal, leaf)) => {
                                let at = self.body.method_name_range(e).map_or(At::Expr(e), At::Written);
                                self.errors = self.errors.saturating_add(1);
                                self.diags.try_push(PendingDiag::unmet(DiagCode::NoMethod, at, Some(recv), goal, leaf).with_name(Some(name)))
                                    .map_err(|r| table_alloc(r.why))?;
                            }
                            None => self.diag(code, At::Expr(e), About::found_named(recv, name)),
                        }
                        let errs = self.err_list(arg_ids.len())?;
                        self.start_args(f, e, arg_ids, errs, self.common.err, 2, false)
                    }
                }
            }
            2..=u8::MAX => {
                if self.next_arg(f, arg_ids, 2)? { Ok(Flow::Wait) } else { Ok(Flow::Done(f.u)) }
            }
        }
    }

    /// The trait of the impl whose item this body is (`impl Tr for T { fn f() { .. } }` gives
    /// `Tr`), or `None` outside a trait impl. rustc_resolve counts it among the traits in scope
    /// of every body in the impl (`traits_in_scope` adds `current_trait_ref`), so a method or
    /// path of that trait needs no `use`; both the method probe and a type-relative path
    /// (rules/lit_path.rs) take it from here.
    pub(super) fn current_impl_trait(&mut self) -> Result<Option<ItemKey>, Stop> {
        let Some(parent) = self.reads.assoc_parent(self.body.owner)? else { return Ok(None) };
        Ok(self.reads.impl_header(parent.container)?.and_then(|h| h.trait_))
    }

    /// One `pick_all_method` over the steps: at each step by value, `&`, then `&mut`; at each,
    /// the inherent group before the extension group; two applicable in one group is E0034.
    /// With `stable_only` (rustc's first pass, `pick_diag_hints.unstable_candidates` some), a
    /// candidate unstable under a feature this crate does not turn on ([`Cand::denied`]) is
    /// probed but not counted, as `consider_candidates` drops it after `consider_probe`.
    fn pick_pass(
        &mut self,
        steps: &[Step],
        unsize_at: Option<usize>,
        inh: &[Cand],
        ext: &[Cand],
        stable_only: bool,
        not_method: &mut bool,
    ) -> Result<Pass, Stop> {
        for (i, &step) in steps.iter().enumerate() {
            let unsize = unsize_at == Some(i);
            for autoref in Autoref::ORDER {
                let Some(adjusted) = self.autoref_ty(step.ty, autoref, unsize)? else { continue };
                for group in 0..2 {
                    let mut found = None;
                    let mut count = 0usize;
                    let cands = if group == 0 { inh } else { ext };
                    // A trait in scope is tried here even when a bound candidate names the same
                    // item: that one's `Self` is its own step's type, this one's the receiver's.
                    for &c in cands.iter() {
                        if !c.is_method {
                            *not_method = true;
                            continue;
                        }
                        if self.probe(|m| m.instantiate_method(c, adjusted, None))?.is_some() {
                            if stable_only && c.denied {
                                continue;
                            }
                            count += 1;
                            if found.is_none() {
                                found = Some(c);
                            }
                        }
                    }
                    if count > 1 {
                        return Ok(Pass::Ambiguous);
                    }
                    if let Some(cand) = found {
                        return Ok(Pass::Picked { cand, step: i, autoref, unsize });
                    }
                }
            }
        }
        Ok(Pass::Nothing)
    }

    /// Finds the first candidate (in `pick_pass` order) whose receiver matches `adjusted` but
    /// whose impl's where-clause fails (for E0599 `unsatisfied_predicates`). Called only when the
    /// probe finds no applicable method, so valid method calls never run `why_chain` on competing
    /// in-scope traits (e.g. `sha2::Digest` beside `hmac::Mac`).
    fn first_unmet_candidate(
        &mut self,
        steps: &[Step],
        unsize_at: Option<usize>,
        inh: &[Cand],
        ext: &[Cand],
    ) -> Result<Option<(Cand, Ty)>, Stop> {
        for (i, &step) in steps.iter().enumerate() {
            let unsize = unsize_at == Some(i);
            for autoref in Autoref::ORDER {
                let Some(adjusted) = self.autoref_ty(step.ty, autoref, unsize)? else { continue };
                for cands in [inh, ext] {
                    for &c in cands.iter() {
                        if !c.is_method {
                            continue;
                        }
                        if self.probe(|m| m.candidate_has_unmet_clause(c, adjusted))? {
                            return Ok(Some((c, adjusted)));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Whether candidate `c`'s `self` parameter unifies with `adjusted` and its impl's
    /// where-clause fails (trait candidate: `failed_impl_clause`; inherent: `impl_clauses_may_hold`).
    fn candidate_has_unmet_clause(&mut self, c: Cand, adjusted: Ty) -> Result<bool, Stop> {
        let Some((parent, _)) = self.prepare_receiver(c, adjusted, None)? else { return Ok(false) };
        if let Some(tr) = c.trait_key() {
            let goal = Goal::Trait { trait_: tr, args: parent };
            if !self.ty.may_hold(goal, &mut self.reads)? {
                return Ok(self.failed_impl_clause(tr, parent)?.is_some());
            }
        } else if !self.impl_clauses_may_hold(c.container, parent, Cause::Body)? {
            return Ok(true);
        }
        Ok(false)
    }

    /// The receiver's type at step type `step` under `autoref`, or `None` where that adjustment
    /// is not tried: an unsize step only autorefs (probe.rs: `pick_by_value_method` and
    /// `pick_const_ptr_method` return `None` on `step.unsize`), and `ConstPtr` only at a
    /// `*mut T` step, as `*const T` (`pick_const_ptr_method`: "Don't convert an unsized
    /// reference to ptr" / "if the self type is `*mut T`, try `*const T`"; the Reference,
    /// "Type coercions": `*mut T` to `*const T`).
    fn autoref_ty(&mut self, step: Ty, autoref: Autoref, unsize: bool) -> Result<Option<Ty>, Stop> {
        Ok(match autoref {
            Autoref::Ref(m) => Some(self.mk(TyView::Ref(m, step))?),
            Autoref::ByValue | Autoref::ConstPtr if unsize => None,
            Autoref::ByValue => Some(step),
            Autoref::ConstPtr => {
                let TyView::Ptr(Mutbl::Mut, pointee) = self.view(step) else { return Ok(None) };
                Some(self.mk(TyView::Ptr(Mutbl::Not, pointee))?)
            }
        })
    }

    /// `probe_op` in `Mode::MethodCall`: the pick, or the code of the error.
    fn probe_method<'s>(
        &mut self, steps: &'s mut blaze_own::cap::Vec<Step>, limit: bool, name: Name, scope: ScopeId,
    ) -> Result<Result<Pick<'s>, Miss>, Stop> {
        let mut unsize_at = None;
        if let Some(last) = steps.last().copied() {
            if let TyView::Array(elem, _) = self.view(last.ty) {
                let slice = self.mk(TyView::Slice(elem))?;
                unsize_at = Some(steps.len());
                with alloc = self.alloc { steps.try_push(Step { ty: slice, overloaded: false }) }
                    .map_err(|r| table_alloc(r.why))?;
            }
        }
        // The extension candidates: one per trait in scope with an item of this name.
        let mut ext = crate::scratch_vec::<Cand>(self.alloc);
        for &tr in self.reads.traits_in_scope(scope)? {
            if let Some(it) = self.reads.assoc_item(tr, name)? {
                if let AssocKind::Fn { self_param } = it.kind {
                    let c = Cand { container: tr, item: it.item, is_trait: true, is_method: self_param, on: None, denied: false };
                    with alloc = self.alloc { ext.try_push(c) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        // The trait of the impl this body is an item of is in scope too, imported or not
        // (`Self::current_impl_trait`): inside `impl fmt::Display for E` with only `fmt`
        // imported, `inner.fmt(f)` on a `&eyre::Report` is `Display::fmt` (tempo's
        // zone_sequencer settlement.rs:96, a false "found `&Report`, about `fmt`").
        if let Some(tr) = self.current_impl_trait()?.filter(|tr| !ext.iter().any(|c| c.container == *tr)) {
            if let Some(it) = self.reads.assoc_item(tr, name)? {
                if let AssocKind::Fn { self_param } = it.kind {
                    let c = Cand { container: tr, item: it.item, is_trait: true, is_method: self_param, on: None, denied: false };
                    with alloc = self.alloc { ext.try_push(c) }.map_err(|r| table_alloc(r.why))?;
                }
            }
        }
        // The inherent candidates of every step, assembled once before any is tried
        // (`assemble_inherent_candidates` over all steps, as Relax's `assemble_probe_candidates`):
        // an inherent `fn m(&self)` of `Foo` is found by value at the `&Foo` step, before any
        // extension candidate of `&Foo`.
        let mut not_method = false;
        let mut inh = crate::scratch_vec::<Cand>(self.alloc);
        // The inherent candidates the body may not name (the Reference, "Visibility and
        // privacy"): set aside, never tried, as rustc's probe.rs `push_candidate` puts an
        // inaccessible candidate in `private_candidates`. So a visible method of the name
        // further on (an extension candidate, a later step) is the pick: reth's private
        // `impl Tx<RW> { fn put<T>(&self, kind: PutKind, key, value) }` beside the trait
        // method `DbTxMut::put<T>(&self, key, value)` that `tx.put::<T>(k, v)` calls from
        // another crate. Only when nothing visible applies is it E0624.
        let mut private = crate::scratch_vec::<Cand>(self.alloc);
        let mut seen = HashSet::new_in(self.alloc);
        let mut bounds = crate::scratch_vec::<ItemKey>(self.alloc);
        let mut inh_buf = crate::scratch_vec(self.alloc);
        for &step in steps.iter() {
            if let Some(shape) = self.shape(step.ty) {
                inh_buf.clear();
                self.ty.inherent_into(shape, name, &mut self.reads, &mut inh_buf, self.alloc)?;
                for it in inh_buf.as_slice() {
                    if let AssocKind::Fn { self_param } = it.kind {
                        let c = Cand { container: it.container, item: it.item, is_trait: false, is_method: self_param, on: None, denied: false };
                        if !first_candidate(&mut seen, &inh, &private, c) {
                            continue;
                        }
                        if self.reads.member_visible(it.container, name)? {
                            let denied = self.reads.member_unstable(it.container, name)?;
                            with alloc = self.alloc { inh.try_push(Cand { denied, ..c }) }.map_err(|r| table_alloc(r.why))?;
                        } else {
                            with alloc = self.alloc { private.try_push(c) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
            }
            // A parameter's bound traits, and an object's principal with its supertraits, are
            // found at their step whether or not in scope (typeck.md "Trait objects" (c)), with
            // `Self` that step's type (`Cand::on`): they apply where the receiver's adjusted
            // type is the method's `self` of THAT type (`x: &T` still picks `T`'s bound method
            // at the `&T` step, by value), never with another `Self`.
            let view = self.view(step.ty);
            bounds.clear();
            if let TyView::Param(p) = view {
                self.param_bound_traits(p, &mut bounds)?;
            } else if let TyView::Dynamic(l) = view {
                if let Some((k, _)) = self.principal_args(l) {
                    with alloc = self.alloc { bounds.try_push(k) }.map_err(|r| table_alloc(r.why))?;
                    self.elaborate_bound_traits(&mut bounds, 0)?;
                }
            } else {
                continue;
            }
            for &tr in bounds.iter() {
                if let Some(it) = self.reads.assoc_item(tr, name)? {
                    if let AssocKind::Fn { self_param } = it.kind {
                        let c = Cand { container: tr, item: it.item, is_trait: true, is_method: self_param, on: Some(step.ty), denied: false };
                        if first_candidate(&mut seen, &inh, &private, c) {
                            with alloc = self.alloc { inh.try_push(c) }.map_err(|r| table_alloc(r.why))?;
                        }
                    }
                }
            }
        }
        // rustc_hir_typeck method/probe.rs `pick_core`: "Pick stable methods only first, and
        // consider unstable candidates if not found." The second pass runs only when the first
        // left a candidate out (work once), and its unmet bounds go to a throwaway list ("no
        // need to duplicate ourselves in the unsatisifed predicates list"). turso's
        // `spill_state.distinct_key_places[i].try_insert(hash, place)?` on a `HashMap`: std's
        // `#[unstable(feature = "map_try_insert")]` inherent `try_insert` is left out, and the
        // in-scope `TursoHashMapExt::try_insert` is the pick.
        let any_denied = inh.iter().any(|c| c.denied);
        let mut pass = self.pick_pass(&steps, unsize_at, &inh, &ext, any_denied, &mut not_method)?;
        if any_denied && matches!(pass, Pass::Nothing) {
            pass = self.pick_pass(&steps, unsize_at, &inh, &ext, false, &mut not_method)?;
        }
        match pass {
            Pass::Picked { cand, step, autoref, unsize } => return Ok(Ok(Pick { cand, steps, step, autoref, unsize })),
            Pass::Ambiguous => return Ok(Err(Miss { code: DiagCode::AmbiguousMethod, unmet: None })),
            Pass::Nothing => {}
        }
        // Nothing visible applies: a set-aside candidate that applies at some step makes it
        // E0624 (rustc's `MethodError::PrivateMatch`), not "no method".
        for (i, &step) in steps.iter().enumerate() {
            let unsize = unsize_at == Some(i);
            for autoref in Autoref::ORDER {
                let Some(adjusted) = self.autoref_ty(step.ty, autoref, unsize)? else { continue };
                for &c in private.iter() {
                    if c.is_method && self.probe(|m| m.instantiate_method(c, adjusted, None))?.is_some() {
                        return Ok(Err(Miss { code: DiagCode::PrivateMethod, unmet: None }));
                    }
                }
            }
        }
        Ok(Err(if not_method {
            Miss { code: DiagCode::NotAMethod, unmet: None }
        } else if limit {
            Miss { code: DiagCode::RecursionLimit, unmet: None }
        } else {
            let unmet = self.first_unmet_candidate(&steps, unsize_at, &inh, &ext)?;
            Miss { code: DiagCode::NoMethod, unmet }
        }))
    }

    /// The impl's arguments with its self type unified with `self_ty`, or `None`.
    pub(crate) fn impl_args(&mut self, imp: ItemKey, self_ty: Ty, cause: Cause) -> Result<Option<TyList>, Stop> {
        let Some(header) = self.reads.impl_header(imp)? else { return Ok(None) };
        let args = self.explicit_args(At::of(cause), None, imp, 0, header.generics)?;
        let impl_self = self.lower(header.types, header.self_ty, Lower::Args(args), cause)?;
        Ok(if self.unify(impl_self, self_ty)? { Some(args) } else { None })
    }

    /// Instantiates candidate `c` with fresh parent arguments (an impl's, or a trait's `Self`)
    /// and its `self` parameter unified with `adjusted` (probe.rs `xform_self_ty` against the
    /// receiver, `consider_probe`): the parent's arguments and all of them, or `None` when it
    /// does not apply. A candidate is so matched at every step, whichever step it was assembled
    /// from; a bound candidate's `Self` is fixed to its own step's type (`Cand::on`), so it
    /// applies only where the adjusted receiver is its `self` of that type. With `seg`, the method's own arguments are the written ones (confirmation);
    /// without, fresh (the probe, where no diagnostic may be made).
    fn prepare_receiver(
        &mut self,
        c: Cand,
        adjusted: Ty,
        seg: Option<(At, Segment)>,
    ) -> Result<Option<(TyList, TyList)>, Stop> {
        // A bound candidate's `Self` is the step it was found at (`Cand::on`).
        let self_ty = match c.on {
            Some(t) => t,
            None => self.fresh()?,
        };
        // Confirmation reports at the call; the probe makes no diagnostic and is rolled back.
        let cause = seg.map_or(Cause::Body, |(at, _)| at.cause());
        let (parent, sig) = match c.trait_key() {
            None => {
                let Some(parent) = self.impl_args(c.container, self_ty, cause)? else { return Ok(None) };
                (parent, self.reads.fn_sig(c.item)?)
            }
            Some(_) => {
                let holes = self.reads.hole_count();
                let sig = self.reads.fn_sig(c.item)?;
                let missing = self.reads.hole_count() != holes;
                let parent = self.trait_args_for(c.item, self_ty, sig.as_ref())?;
                // A hole stands in as None. Keep its second ask after the parent arguments.
                let sig = if missing { self.reads.fn_sig(c.item)? } else { sig };
                (parent, sig)
            }
        };
        let Some(sig) = sig else { return Ok(None) };
        let own = match seg {
            Some((at, s)) => self.explicit_fn_args(at, Some(s), c.item, &sig)?,
            None => self.explicit_fn_args(At::Body, None, c.item, &sig)?,
        };
        let args = self.concat(parent, own)?;
        let Some(&first) = sig.inputs.first() else { return Ok(None) };
        let self_in = self.lower(sig.types, first, Lower::Args(args), cause)?;
        if !self.unify(self_in, adjusted)? {
            return Ok(None);
        }
        Ok(Some((parent, args)))
    }

    fn instantiate_method(
        &mut self,
        c: Cand,
        adjusted: Ty,
        seg: Option<(At, Segment)>,
    ) -> Result<Option<(TyList, TyList)>, Stop> {
        let Some((parent, args)) = self.prepare_receiver(c, adjusted, seg)? else { return Ok(None) };
        // A trait candidate applies only where its trait ref may hold: the solver selects the
        // impl and evaluates its where-clauses, nested auto-trait goals on a type's fields and
        // a closure's captures included; an undecided goal (a variable, captures not yet
        // inferred) keeps it, as rustc's `predicate_may_hold` does.
        if let Some(tr) = c.trait_key() {
            let goal = Goal::Trait { trait_: tr, args: parent };
            if !self.method_goal_may_hold(goal)? {
                return Ok(None);
            }
        } else if !self.impl_clauses_may_hold(c.container, parent, seg.map_or(Cause::Body, |(at, _)| at.cause()))? {
            return Ok(None);
        }
        Ok(Some((parent, args)))
    }

    /// The where-clause that fails of the impl `args[0]: trait_<args[1..]>` selects: the
    /// solver's first step under the goal when it is [`WhyReached::ImplClause`], with that
    /// clause's goal. This is rustc's `consider_probe` for a `TraitCandidate` whose trait ref
    /// does not hold (method/probe.rs): when `select_trait_candidate` picks an impl, the
    /// impl's failing nested obligations become `possibly_unsatisfied_predicates`, which E0599
    /// names ("the method `ok` exists for reference `&P<Cell<i32>>`, but its trait bounds
    /// were not satisfied ... `Cell<i32>: Pure` which is required by `P<Cell<i32>>: Yes`");
    /// a trait ref that selects no impl drops the candidate with nothing to say. `None` in
    /// that case, when the goal does not fail under the walk, and when the step's goal names
    /// a variable the walk made or is not a positive trait goal ([`TypeCtx::why_chain`]).
    fn failed_impl_clause(&mut self, trait_: ItemKey, args: TyList) -> Result<Option<(ItemKey, TyList)>, Stop> {
        let mut steps = crate::scratch_vec::<PendingWhyStep>(self.alloc);
        if self.ty.why_chain(Goal::Trait { trait_, args }, &mut steps, &mut self.reads, self.alloc)?.is_none() {
            return Ok(None);
        }
        let Some(&PendingWhyStep { goal, reached: WhyReached::ImplClause { .. } }) = steps.get(1) else {
            return Ok(None);
        };
        Ok(goal)
    }

    /// Whether every where-clause of the inherent impl `imp` may hold at its arguments `args`:
    /// an inherent candidate whose impl's clause is decided false does not apply, at this step
    /// and autoref, and the probe goes on (rustc_hir_typeck method/probe.rs `consider_probe`,
    /// `InherentImplCandidate`: "Check whether the impl imposes obligations we have to worry
    /// about", the impl's `clauses_of` registered and any error `ProbeResult::NoMatch`). So the
    /// "autoref specialization" two crates turso reaches rely on picks as rustc does:
    /// - pyo3 0.29 impl_/wrap.rs: `converter(&r).wrap(r)` at the step
    ///   `IntoPyObjectConverter<Result<(), PyErr>>` finds `impl<T: IntoPyObject> ..<T>` and
    ///   `impl<T: IntoPyObject, E> ..<Result<T, E>>`; only the second's clauses hold, so it is
    ///   the pick, not E0034 (turso c1851p, 22 errors).
    /// - miette 7.6 macro_helpers.rs: `OptionalWrapper::<SourceSpan>::new().to_option(&s)` finds
    ///   `impl<T: IsOption> OptionalWrapper<T>` by value, refused since `SourceSpan: IsOption`
    ///   does not hold, and then the trait `ToOption for &OptionalWrapper<T>` at the autoref,
    ///   not E0277 at the inherent pick.
    /// The answer has three values (end-state.md D193 point 5: unknown is not absent):
    /// - `Ok(false)`: some clause is decided false. The candidate is dropped (rustc's NoMatch).
    /// - `Ok(true)`: every clause holds or may hold. A clause still undecided because an
    ///   argument is a variable keeps the candidate, as rustc's `try_evaluate_obligations`
    ///   reports only true errors.
    /// - `Err(Stop)`: a clause the world could not read or answer (`Stop::Need`, or the gap
    ///   it becomes). This is the candidate kept as unknown. The probe tries clauses only after
    ///   the candidate's `self` matched the adjusted receiver, and it stops at the first group
    ///   where any candidate applies. So an unknown candidate is always either the pick or one
    ///   of an ambiguous group, and the body is "not checked: <the gap>" (a note), never an
    ///   error and never a quiet drop. A candidate whose `self` does not match is never asked,
    ///   so the right pick beside it stands (suite/inherent_impl_clauses.rs, `r` and `s`).
    pub(super) fn impl_clauses_may_hold(&mut self, imp: ItemKey, args: TyList, cause: Cause) -> Result<bool, Stop> {
        let wc = self.reads.predicates(imp)?;
        for &clause in wc.clauses.iter() {
            let Some(goal) = self.clause_goal(wc.types, clause, args, cause)? else { continue };
            if !self.method_goal_may_hold(goal)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The first where-clause of `imp` (instantiated at `args`) that cannot hold, as a
    /// `PendingGoal` for E0599's unmet-bound diagnostic. Runs outside a probe so the goal's terms
    /// stay in the table for writeback.
    pub(super) fn first_unmet_impl_clause(&mut self, imp: ItemKey, args: TyList) -> Result<Option<PendingGoal>, Stop> {
        let wc = self.reads.predicates(imp)?;
        for &clause in wc.clauses.iter() {
            let Some(goal) = self.clause_goal(wc.types, clause, args, Cause::Body)? else { continue };
            if !self.ty.may_hold(goal, &mut self.reads)? {
                return Ok(match goal {
                    Goal::Trait { trait_, args } => Some(PendingGoal::Trait { trait_, args }),
                    Goal::Projection { trait_, args, name, term } => Some(PendingGoal::Projection { trait_, args, name, term }),
                    // A well-formedness, `where const`, or `for<F in fields(..)>` clause: no trait goal to name.
                    Goal::WellFormed(_) | Goal::ConstHolds { .. } | Goal::ForFields { .. } => None,
                });
            }
        }
        Ok(None)
    }

    /// The first where-clause of inherent candidate `c`'s impl that cannot hold, with its
    /// `self` matched to `adjusted`. These are the probe's `unsatisfied_predicates`, which
    /// rustc's E0599 lists: "the method `get` exists for struct `W<B>`, but its trait bounds
    /// were not satisfied". It runs outside a probe, so the goal's terms stay in the table
    /// for writeback. It is asked only after the probe found nothing, for the candidate it
    /// dropped by this clause. The answer is [`PendingDiag::unmet`]'s goal and leaf: an
    /// inherent candidate's failing clause with no leaf, or a trait candidate's trait ref with
    /// its selected impl's failing clause as the leaf (`P<Cell<i32>>: Yes` and `Cell<i32>:
    /// Pure`, read "`Cell<i32>: Pure` which is required by `P<Cell<i32>>: Yes`").
    fn unmet_impl_clause(&mut self, c: Cand, adjusted: Ty) -> Result<Option<(PendingGoal, Option<PendingGoal>)>, Stop> {
        let Some((parent, _)) = self.prepare_receiver(c, adjusted, None)? else { return Ok(None) };
        if let Some(tr) = c.trait_key() {
            let Some((trait_, clause)) = self.failed_impl_clause(tr, parent)? else { return Ok(None) };
            return Ok(Some((PendingGoal::Trait { trait_: tr, args: parent }, Some(PendingGoal::Trait { trait_, args: clause }))));
        }
        Ok(self.first_unmet_impl_clause(c.container, parent)?.map(|goal| (goal, None)))
    }

    /// `ConfirmContext::confirm`: the inputs after `self` and the output.
    fn confirm(&mut self, e: ExprId, receiver: ExprId, pick: &Pick<'_>, seg: Segment) -> Result<Option<(TyList, Ty)>, Stop> {
        let bad_receiver = CheckError::Malformed(Malformed::Expr(receiver));
        let step_ty = pick.steps.get(pick.step).ok_or(bad_receiver)?.ty;
        let Some(adjusted) = self.autoref_ty(step_ty, pick.autoref, pick.unsize)? else {
            // The probe picked it only where `autoref_ty` gave a type.
            return Err(Stop::Error(CheckError::Malformed(Malformed::Expr(receiver))));
        };
        let Some((parent, args)) = self.instantiate_method(pick.cand, adjusted, Some((At::Expr(e), seg)))? else {
            return Ok(None);
        };
        // The receiver's adjustments: derefs to the step (to the array before an unsize), the
        // autoref, the unsize.
        let last_deref = if pick.unsize { pick.step.checked_sub(1).ok_or(bad_receiver)? } else { pick.step };
        self.adjust_autoderef(receiver, pick.steps, last_deref);
        // A by-value pick at a `&T` or `&mut T` step reborrows: one more deref and the borrow
        // again (probe.rs `pick_by_value_method`; Relax's `pick_all_method`, adjustment 0).
        if pick.autoref == Autoref::ByValue && !pick.unsize {
            if let TyView::Ref(m, inner) = self.view(step_ty) {
                self.adjust.push((receiver, AdjustKind::Deref { overloaded: None }, inner));
                let kind = AdjustKind::Borrow { mutbl: m, two_phase: m == Mutbl::Mut, raw: false };
                self.adjust.push((receiver, kind, step_ty));
            }
        }
        if pick.autoref == Autoref::ConstPtr {
            self.adjust.push((receiver, AdjustKind::MutToConstPointer, adjusted));
        }
        if let Autoref::Ref(m) = pick.autoref {
            let base = pick.steps.get(last_deref).ok_or(bad_receiver)?.ty;
            let borrowed = self.mk(TyView::Ref(m, base))?;
            let kind = AdjustKind::Borrow { mutbl: m, two_phase: m == Mutbl::Mut, raw: false };
            self.adjust.push((receiver, kind, borrowed));
            if pick.unsize {
                self.adjust.push((receiver, AdjustKind::Unsize, adjusted));
            }
        }
        self.record_callee(e, pick.cand.item, args);
        self.check_convergent_callee(e, pick.cand.item)?;
        #[cfg(test)]
        let drop_clauses = self.plant == crate::machine::Plant::MethodClausesDropped;
        #[cfg(not(test))]
        let drop_clauses = false;
        if !drop_clauses {
            self.register_predicates(pick.cand.item, args, Cause::Expr(e))?;
        }
        if let Some(tr) = pick.cand.trait_key() {
            self.register_trait(tr, parent, Cause::Expr(e))?;
        }
        let Some((all, output)) = self.fn_def_sig(pick.cand.item, args, Cause::Expr(e))? else { return Ok(None) };
        let all = self.list(all)?;
        let using_len = self.check_item_call(e, pick.cand.item)?;
        let bad_call = CheckError::Malformed(Malformed::Expr(e));
        let explicit_end = all.len().checked_sub(using_len).ok_or(bad_call)?;
        let rest = all.get(1..explicit_end).ok_or(bad_call)?;
        if using_len > 0 {
            let using_tys = self.mk_list(all.get(explicit_end..).ok_or(bad_call)?)?;
            self.record_pending_using_call(e, pick.cand.item, using_tys);
        }
        let rest = self.mk_list(rest)?;
        Ok(Some((rest, output)))
    }
}
